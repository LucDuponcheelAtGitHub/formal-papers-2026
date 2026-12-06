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

public import CslibFrontier.Computability.Complexity.Reduction
public import Papers.arxiv_2610_15478.TimedAutomata
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryOrder
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Basic.NNReal.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Inter-Reducibility of Weak and Full Execution-Time Opacity (Proposition 1)

This module formalizes Proposition 1 (`prop:weak-full`, `ET-opacity.tex:1193-1284`) and its
uncontrolled analogue: weak and full execution-time opacity are polynomial-time inter-reducible
for both controlled and uncontrolled timed automata.

## Main definitions

* `weakToFullTA`: polynomial-time reduction from weak to full ET-opacity via two copies of `A`
  (copy 1 unchanged, copy 2 marked private on entry) behind a fresh zero-delay initial location.
* `timeSlice`: the time-slicing embedding `f(t) = ⌊t⌋ + t + 1 = 2⌊t⌋ + 1 + frac(t)` mapping
  `[n, n + 1)` onto `[2n + 1, 2n + 2)` while preserving all doubled clock constraints.
* `fullToWeakTA`: polynomial-time reduction from full to weak ET-opacity using four time-sliced
  copies `(priv/pub label) × (A_priv / A_pub)` with a slice clock `x` (reset at `x = 2`) and
  an exit-delay clock `z` (`z = 0` checkpoint into a `+1` wait state on matching copies).

## Main results

* `computableInPolyTime_wellFormedBool`: syntactic well-formedness of `ConcreteTA` is in `P`.
* `polyTimeReducible_controlledWeak_controlledFull`, `polyTimeReducible_weak_full`:
  weak ET-opacity reduces in polynomial time to full ET-opacity (controlled and uncontrolled).
* `polyTimeReducible_controlledFull_controlledWeak`, `polyTimeReducible_full_weak`:
  full ET-opacity reduces in polynomial time to weak ET-opacity (controlled and uncontrolled).
-/

open scoped NNReal BigOperators
open Cslib.Complexity Turing.MultiTapeTM

public section

namespace Papers.arxiv_2610_15478

/-! ### Polynomial-time well-formedness and shared syntactic helpers -/

/-- A fixed syntactically invalid `ConcreteTA` (0 locations, so `initLoc < numLocs` fails). -/
@[expose] def invalidConcreteTA : ConcreteTA :=
  ⟨0, 0, 0, 0, [], [], [], []⟩

theorem not_invalidConcreteTA_wellFormed : ¬ invalidConcreteTA.WellFormed := by
  simp [invalidConcreteTA, ConcreteTA.WellFormed_def, ConcreteTA.wellFormedBool_def]

private instance : Finite CompOp :=
  Finite.of_injective (fun op : CompOp ↦ match op with
    | .lt => (0 : Fin 5) | .le => 1 | .eq => 2 | .ge => 3 | .gt => 4)
    (by intro a b h; cases a <;> cases b <;> simp at h <;> rfl)

/-- `CompOp.evalZero` is polynomial-time computable on binary bounds `encNat`. -/
@[fun_prop]
theorem computableInPolyTime_evalZero :
    ComputableInPolyTime (fun p : CompOp × ℕ ↦ p.1.evalZero p.2)
      (encPair encCompOp encNat) encBool := by
  let f : CompOp × Bool → Bool := fun q ↦ match q.1 with
    | .lt => !q.2
    | .le => true
    | .eq => q.2
    | .ge => q.2
    | .gt => false
  have hcomp : (fun p : CompOp × ℕ ↦ p.1.evalZero p.2) =
      f ∘ (fun p : CompOp × ℕ ↦ (p.1, decide (p.2 = 0))) := by
    funext ⟨op, d⟩
    cases op <;> cases d <;> simp [CompOp.evalZero_def, f]
  rw [hcomp]
  have hf : ComputableInPolyTime f (encPair encCompOp encBool) encBool :=
    ComputableInPolyTime.of_finite f
  have harg : ComputableInPolyTime (fun p : CompOp × ℕ ↦ (p.1, decide (p.2 = 0)))
      (encPair encCompOp encNat) (encPair encCompOp encBool) := by
    have hdec : ComputableInPolyTime (fun p : CompOp × ℕ ↦ decide (p.2 = 0))
        (encPair encCompOp encNat) encBool := by
      have h0 : ComputableInPolyTime (fun n : ℕ ↦ decide (n = 0)) encNat encBool := by fun_prop
      exact h0.comp (ComputableInPolyTime.snd encCompOp encNat)
    exact (ComputableInPolyTime.fst encCompOp encNat).prod hdec
  exact hf.comp harg

/-- `ConcreteAtom.wellFormedBool` is polynomial-time computable. -/
@[fun_prop]
theorem computableInPolyTime_atomWellFormedBool :
    ComputableInPolyTime (fun p : ℕ × ConcreteAtom ↦ p.2.wellFormedBool p.1)
      (encPair encUnary encConcreteAtom) encBool := by
  simp only [ConcreteAtom.wellFormedBool_def]
  fun_prop

/-- `ConcreteEdge.wellFormedBool` is polynomial-time computable. -/
@[fun_prop]
theorem computableInPolyTime_edgeWellFormedBool :
    ComputableInPolyTime
      (fun p : ((ℕ × ℕ) × ℕ) × ConcreteEdge ↦ p.2.wellFormedBool p.1.1.1 p.1.1.2 p.1.2)
      (encPair (encPair (encPair encUnary encUnary) encUnary) encConcreteEdge) encBool := by
  let encP := encPair (encPair encUnary encUnary) encUnary
  have heq : (fun p : ((ℕ × ℕ) × ℕ) × ConcreteEdge ↦
        p.2.wellFormedBool p.1.1.1 p.1.1.2 p.1.2) =
      fun p ↦
        decide (p.2.src < p.1.1.2) &&
        decide (p.2.dst < p.1.1.2) &&
        (p.2.guard.all (ConcreteAtom.wellFormedBool p.1.2)) &&
        (p.2.action.elim true fun a ↦ decide (a < p.1.1.1)) &&
        (p.2.reset.all fun c ↦ decide (c < p.1.2)) := by
    funext ⟨⟨⟨na, nl⟩, nc⟩, e⟩
    cases hact : e.action <;> simp [ConcreteEdge.wellFormedBool_def, hact]
  rw [heq]
  have hguard : ComputableInPolyTime
      (fun p : ((ℕ × ℕ) × ℕ) × ConcreteEdge ↦ p.2.guard.all (ConcreteAtom.wellFormedBool p.1.2))
      (encPair encP encConcreteEdge) encBool :=
    ComputableInPolyTime.allWith (encP := encUnary)
      (par := fun p : ((ℕ × ℕ) × ℕ) × ConcreteEdge ↦ p.1.2)
      (list := fun p ↦ p.2.guard)
      (test := fun q : ℕ × ConcreteAtom ↦ q.2.wellFormedBool q.1)
      computableInPolyTime_atomWellFormedBool (by fun_prop) (by fun_prop)
  have hact : ComputableInPolyTime
      (fun p : ((ℕ × ℕ) × ℕ) × ConcreteEdge ↦ p.2.action.elim true fun a ↦ decide (a < p.1.1.1))
      (encPair encP encConcreteEdge) encBool := by
    have helim : ComputableInPolyTime
        (fun q : ℕ × Option ℕ ↦ q.2.elim true fun a ↦ decide (a < q.1))
        (encPair encUnary encUnaryOption) encBool := by
      have : (fun q : ℕ × Option ℕ ↦ q.2.elim true fun a ↦ decide (a < q.1)) =
          fun q ↦ if q.2.isSome then decide (q.2.getD 0 < q.1) else true := by
        funext ⟨n, o⟩; cases o <;> simp
      rw [this]
      fun_prop
    exact helim.comp (show ComputableInPolyTime
      (fun p : ((ℕ × ℕ) × ℕ) × ConcreteEdge ↦ (p.1.1.1, p.2.action))
      (encPair encP encConcreteEdge) (encPair encUnary encUnaryOption) by fun_prop)
  have hrst : ComputableInPolyTime
      (fun p : ((ℕ × ℕ) × ℕ) × ConcreteEdge ↦ p.2.reset.all fun c ↦ decide (c < p.1.2))
      (encPair encP encConcreteEdge) encBool :=
    ComputableInPolyTime.allWith (encP := encUnary)
      (par := fun p : ((ℕ × ℕ) × ℕ) × ConcreteEdge ↦ p.1.2)
      (list := fun p ↦ p.2.reset)
      (test := fun q : ℕ × ℕ ↦ decide (q.2 < q.1))
      (by fun_prop) (by fun_prop) (by fun_prop)
  fun_prop

/-- Syntactic well-formedness `ConcreteTA.wellFormedBool` is polynomial-time computable. -/
@[fun_prop]
theorem computableInPolyTime_wellFormedBool :
    ComputableInPolyTime ConcreteTA.wellFormedBool encConcreteTA encBool := by
  change ComputableInPolyTime (fun A : ConcreteTA ↦ A.wellFormedBool) encConcreteTA encBool
  simp only [ConcreteTA.wellFormedBool_def]
  have h1 : ComputableInPolyTime (fun A : ConcreteTA ↦ decide (A.initLoc < A.numLocs))
      encConcreteTA encBool := by fun_prop
  have h2 : ComputableInPolyTime (fun A : ConcreteTA ↦ decide (A.invariants.length = A.numLocs))
      encConcreteTA encBool := by fun_prop
  have h3 : ComputableInPolyTime
      (fun A : ConcreteTA ↦ A.privLocs.all fun l ↦ decide (l < A.numLocs))
      encConcreteTA encBool :=
    ComputableInPolyTime.allWith (encP := encUnary)
      (par := ConcreteTA.numLocs) (list := ConcreteTA.privLocs)
      (test := fun p : ℕ × ℕ ↦ decide (p.2 < p.1)) (by fun_prop) (by fun_prop) (by fun_prop)
  have h4 : ComputableInPolyTime
      (fun A : ConcreteTA ↦ A.finalLocs.all fun l ↦ decide (l < A.numLocs))
      encConcreteTA encBool :=
    ComputableInPolyTime.allWith (encP := encUnary)
      (par := ConcreteTA.numLocs) (list := ConcreteTA.finalLocs)
      (test := fun p : ℕ × ℕ ↦ decide (p.2 < p.1)) (by fun_prop) (by fun_prop) (by fun_prop)
  have h5 : ComputableInPolyTime
      (fun A : ConcreteTA ↦ A.invariants.all fun inv ↦
        inv.all (ConcreteAtom.wellFormedBool A.numClocks))
      encConcreteTA encBool := by
    have hinner : ComputableInPolyTime
        (fun p : ℕ × List ConcreteAtom ↦ p.2.all (ConcreteAtom.wellFormedBool p.1))
        (encPair encUnary encConcreteAtomList) encBool :=
      ComputableInPolyTime.allWith (encP := encUnary) (par := Prod.fst) (list := Prod.snd)
        (test := fun q : ℕ × ConcreteAtom ↦ q.2.wellFormedBool q.1)
        computableInPolyTime_atomWellFormedBool (by fun_prop) (by fun_prop)
    exact ComputableInPolyTime.allWith (encP := encUnary)
      (par := ConcreteTA.numClocks) (list := ConcreteTA.invariants)
      (test := fun p : ℕ × List ConcreteAtom ↦ p.2.all (ConcreteAtom.wellFormedBool p.1))
      hinner (by fun_prop) (by fun_prop)
  have h6 : ComputableInPolyTime
      (fun A : ConcreteTA ↦ A.edges.all (ConcreteEdge.wellFormedBool A.numActions A.numLocs
        A.numClocks))
      encConcreteTA encBool :=
    ComputableInPolyTime.allWith (encP := encPair (encPair encUnary encUnary) encUnary)
      (par := fun A : ConcreteTA ↦ ((A.numActions, A.numLocs), A.numClocks))
      (list := ConcreteTA.edges)
      (test := fun p : ((ℕ × ℕ) × ℕ) × ConcreteEdge ↦
        p.2.wellFormedBool p.1.1.1 p.1.1.2 p.1.2)
      computableInPolyTime_edgeWellFormedBool (by fun_prop) (by fun_prop)
  have h7 : ComputableInPolyTime
      (fun A : ConcreteTA ↦ (A.invariants.getD A.initLoc []).all fun a ↦ a.op.evalZero a.bound)
      encConcreteTA encBool := by
    have hinv : ComputableInPolyTime
        (fun A : ConcreteTA ↦ A.invariants.getD A.initLoc [])
        encConcreteTA encConcreteAtomList :=
      ComputableInPolyTime.listGetDWithInput (fallback := []) (by fun_prop) (by fun_prop)
    have htest : ComputableInPolyTime (fun p : Unit × ConcreteAtom ↦ p.2.op.evalZero p.2.bound)
        (encPair encUnit encConcreteAtom) encBool :=
      computableInPolyTime_evalZero.comp (show ComputableInPolyTime
        (fun p : Unit × ConcreteAtom ↦ (p.2.op, p.2.bound))
        (encPair encUnit encConcreteAtom) (encPair encCompOp encNat) by fun_prop)
    exact ComputableInPolyTime.allWith (encP := encUnit) (par := fun _ : ConcreteTA ↦ ())
      (list := fun A : ConcreteTA ↦ A.invariants.getD A.initLoc [])
      (test := fun p : Unit × ConcreteAtom ↦ p.2.op.evalZero p.2.bound)
      htest (by fun_prop) hinv
  fun_prop

/-! ### Part 1: Weak → Full ET-opacity (`weakToFullTA`) -/

/-- Shift the source and target location indices of a concrete edge by `offset`. -/
@[expose] def shiftConcreteEdge (offset : ℕ) (e : ConcreteEdge) : ConcreteEdge :=
  ⟨e.src + offset, e.guard, e.action, e.reset, e.dst + offset⟩

/-- Raw (unguarded) weak-to-full construction on a well-formed `ConcreteTA`:
copy 1 (`0 .. L-1`) is unchanged, copy 2 (`L .. 2L-1`) marks `L + initLoc` private,
and fresh initial location `2L` branches to either copy at time `0` via fresh clock `z = C`. -/
@[expose] def weakToFullTARaw (A : ConcreteTA) : ConcreteTA :=
  let L := A.numLocs
  let C := A.numClocks
  let zGuard : List ConcreteAtom := [⟨C, .eq, 0⟩]
  let e1 : ConcreteEdge := ⟨2 * L, zGuard, none, [], A.initLoc⟩
  let e2 : ConcreteEdge := ⟨2 * L, zGuard, none, [], L + A.initLoc⟩
  { numActions := A.numActions
    numLocs := 2 * L + 1
    numClocks := C + 1
    initLoc := 2 * L
    privLocs := A.privLocs ++ [L + A.initLoc]
    finalLocs := A.finalLocs ++ A.finalLocs.map (· + L)
    invariants := A.invariants ++ A.invariants ++ [[]]
    edges := e1 :: e2 :: (A.edges ++ A.edges.map (shiftConcreteEdge L)) }

/-- Polynomial-time reduction from weak to full ET-opacity (`ET-opacity.tex:1198-1200`). -/
@[expose] def weakToFullTA (A : ConcreteTA) : ConcreteTA :=
  if A.wellFormedBool then weakToFullTARaw A else invalidConcreteTA

/-- Unpack all fields of an edge produced by `ConcreteEdge.toEdge?`. -/
theorem ConcreteEdge.toEdge?_eq_some {na nl nc : ℕ} {ce : ConcreteEdge}
    {e : Edge (Fin na) (Fin nl) (Fin nc)} (h : ce.toEdge? na nl nc = some e) :
    e.src.val = ce.src ∧ e.dst.val = ce.dst ∧
    e.guard = toConstraint nc ce.guard ∧
    e.reset = {c : Fin nc | c.val ∈ ce.reset} ∧
    (ce.action = none → e.action = none) ∧
    (∀ a, ce.action = some a → ∃ ha : a < na, e.action = some ⟨a, ha⟩) := by
  simp only [ConcreteEdge.toEdge?_def] at h
  split_ifs at h with hsrc hdst
  cases hact : ce.action with
  | none =>
    rw [hact] at h
    simp only [Option.some.injEq] at h
    subst h
    exact ⟨rfl, rfl, rfl, rfl, fun _ ↦ rfl, fun a ha ↦ absurd ha (by simp)⟩
  | some a =>
    rw [hact] at h
    dsimp only at h
    split_ifs at h with ha
    simp only [Option.some.injEq] at h
    subst h
    exact ⟨rfl, rfl, rfl, rfl, fun h' ↦ absurd h' (by simp),
      fun a' ha' ↦ ⟨by injection ha' with h'; subst h'; exact ha,
        by injection ha' with h'; subst h'; rfl⟩⟩

theorem weakToFullTARaw_wellFormed {A : ConcreteTA} (h : A.WellFormed) :
    (weakToFullTARaw A).WellFormed := by
  have hw := h
  simp only [ConcreteTA.WellFormed_def, ConcreteTA.wellFormedBool_def, Bool.and_eq_true,
    decide_eq_true_eq, List.all_eq_true, ConcreteEdge.wellFormedBool_def,
    ConcreteAtom.wellFormedBool_def] at hw
  obtain ⟨⟨⟨⟨⟨⟨hinit, hlen⟩, hpriv⟩, hfin⟩, hinv⟩, hedges⟩, _⟩ := hw
  dsimp only [ConcreteTA.WellFormed_def, ConcreteTA.wellFormedBool_def, weakToFullTARaw]
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.length_append,
    List.length_singleton, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
    List.mem_map, ConcreteEdge.wellFormedBool_def, ConcreteAtom.wellFormedBool_def]
  refine ⟨⟨⟨⟨⟨⟨by omega, by omega⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
  · rintro l (hl | rfl)
    · have := hpriv l hl; omega
    · omega
  · rintro l (hl | ⟨l', hl', rfl⟩)
    · have := hfin l hl; omega
    · have := hfin l' hl'; omega
  · rintro inv ((h1 | h1) | rfl) a ha
    · have := hinv inv h1 a ha; omega
    · have := hinv inv h1 a ha; omega
    · simp at ha
  · rintro e (rfl | rfl | he | ⟨e', he', rfl⟩)
    · refine ⟨⟨⟨⟨by dsimp; omega, by dsimp; omega⟩, ?_⟩, rfl⟩, by simp⟩
      intro a ha; simp only [List.mem_singleton] at ha; subst ha; dsimp; omega
    · refine ⟨⟨⟨⟨by dsimp; omega, by dsimp; omega⟩, ?_⟩, rfl⟩, by simp⟩
      intro a ha; simp only [List.mem_singleton] at ha; subst ha; dsimp; omega
    · obtain ⟨⟨⟨⟨hs, hd⟩, hg⟩, ha⟩, hr⟩ := hedges e he
      exact ⟨⟨⟨⟨by omega, by omega⟩, fun a hma ↦ by have := hg a hma; omega⟩, ha⟩,
        fun c hmc ↦ by have := hr c hmc; omega⟩
    · obtain ⟨⟨⟨⟨hs, hd⟩, hg⟩, ha⟩, hr⟩ := hedges e' he'
      simp only [shiftConcreteEdge]
      exact ⟨⟨⟨⟨by omega, by omega⟩, fun a hma ↦ by have := hg a hma; omega⟩, ha⟩,
        fun c hmc ↦ by have := hr c hmc; omega⟩
  · have hget : (A.invariants ++ A.invariants ++ [[]]).getD (2 * A.numLocs) [] = [] := by
      rw [List.getD_eq_getElem?_getD]
      have hlen2 : (A.invariants ++ A.invariants).length = 2 * A.numLocs := by
        simp [hlen]; omega
      rw [List.getElem?_append_right (by omega), hlen2, Nat.sub_self]
      rfl
    rw [hget]
    intro a ha; simp at ha

theorem weakToFullTA_wellFormed_iff (A : ConcreteTA) :
    (weakToFullTA A).WellFormed ↔ A.WellFormed := by
  unfold weakToFullTA
  by_cases h : A.wellFormedBool = true
  · simp only [h, ↓reduceIte, ConcreteTA.WellFormed_def, iff_true]
    exact weakToFullTARaw_wellFormed h
  · simp only [h, Bool.false_eq_true, ↓reduceIte, ConcreteTA.WellFormed_def, iff_false]
    exact not_invalidConcreteTA_wellFormed

private theorem getD_weakToFull_left {A : ConcreteTA} (h : A.WellFormed) {l : ℕ}
    (hl : l < A.numLocs) :
    (weakToFullTARaw A).invariants.getD l [] = A.invariants.getD l [] := by
  have hlen : A.invariants.length = A.numLocs := by
    have hw := h
    simp only [ConcreteTA.WellFormed_def, ConcreteTA.wellFormedBool_def, Bool.and_eq_true,
      decide_eq_true_eq] at hw
    exact hw.1.1.1.1.1.2
  simp only [weakToFullTARaw, List.getD_eq_getElem?_getD]
  rw [List.append_assoc, List.getElem?_append_left (by omega)]

private theorem getD_weakToFull_right {A : ConcreteTA} (h : A.WellFormed) {l : ℕ}
    (hl : l < A.numLocs) :
    (weakToFullTARaw A).invariants.getD (l + A.numLocs) [] = A.invariants.getD l [] := by
  have hlen : A.invariants.length = A.numLocs := by
    have hw := h
    simp only [ConcreteTA.WellFormed_def, ConcreteTA.wellFormedBool_def, Bool.and_eq_true,
      decide_eq_true_eq] at hw
    exact hw.1.1.1.1.1.2
  simp only [weakToFullTARaw, List.getD_eq_getElem?_getD]
  rw [List.append_assoc, List.getElem?_append_right (by omega)]
  have hsub : l + A.numLocs - A.invariants.length = l := by omega
  rw [hsub, List.getElem?_append_left (by omega)]

private theorem satisfies_toConstraint_cast {C : ℕ} {cs : List ConcreteAtom}
    (hcs : ∀ a ∈ cs, a.clock < C) {v : Fin (C + 1) → ℝ≥0} :
    satisfies v (toConstraint (C + 1) cs) ↔
      satisfies (fun c : Fin C ↦ v c.castSucc) (toConstraint C cs) := by
  constructor
  · intro h a ha
    rw [mem_toConstraint_iff] at ha
    rcases ha with ⟨c, hc, hclk, hop, hbd⟩
    have ha' : ⟨a.clock.castSucc, a.op, a.bound⟩ ∈ toConstraint (C + 1) cs := by
      rw [mem_toConstraint_iff]
      exact ⟨c, hc, hclk, hop, hbd⟩
    exact h _ ha'
  · intro h a ha
    rw [mem_toConstraint_iff] at ha
    rcases ha with ⟨c, hc, hclk, hop, hbd⟩
    have hlt : a.clock.val < C := hclk ▸ hcs c hc
    have ha' : ⟨⟨a.clock.val, hlt⟩, a.op, a.bound⟩ ∈ toConstraint C cs := by
      rw [mem_toConstraint_iff]
      exact ⟨c, hc, hclk, hop, hbd⟩
    have hval : v (⟨a.clock.val, hlt⟩ : Fin C).castSucc = v a.clock := rfl
    simpa [hval] using h _ ha'

private theorem lift_run_weakToFull {A : ConcreteTA} (h : A.WellFormed) (copy2 : Bool)
    (ρ : Run (A.toTA h)) :
    ∃ ρ' : Run ((weakToFullTARaw A).toTA (weakToFullTARaw_wellFormed h)),
      ρ'.duration = ρ.duration ∧
      (ρ'.isPrivate ↔ copy2 = true ∨ ρ.isPrivate) ∧
      (∀ σ : SequentialStrategy (Fin A.numActions),
        ρ.IsCompatible σ → ρ'.IsCompatible σ) := by
  have hw := h
  simp only [ConcreteTA.WellFormed_def, ConcreteTA.wellFormedBool_def, Bool.and_eq_true,
    decide_eq_true_eq, List.all_eq_true, ConcreteEdge.wellFormedBool_def,
    ConcreteAtom.wellFormedBool_def] at hw
  obtain ⟨⟨⟨⟨⟨⟨hinit, hlen⟩, hpriv_wf⟩, hfin_wf⟩, hinv_wf⟩, hedges_wf⟩, _⟩ := hw
  let h' := weakToFullTARaw_wellFormed h
  let A' := (weakToFullTARaw A).toTA h'
  let off : ℕ := if copy2 then A.numLocs else 0
  have hoff_lt : ∀ l : Fin A.numLocs, l.val + off < (weakToFullTARaw A).numLocs := by
    intro l; simp only [weakToFullTARaw, off]; split_ifs <;> omega
  let mapLoc : Fin A.numLocs → Fin (weakToFullTARaw A).numLocs :=
    fun l ↦ ⟨l.val + off, hoff_lt l⟩
  have hinv_eq : ∀ l : Fin A.numLocs,
      (weakToFullTARaw A).invariants.getD (mapLoc l).val [] = A.invariants.getD l.val [] := by
    intro l
    cases copy2
    · simpa [mapLoc, off] using getD_weakToFull_left h l.isLt
    · simpa [mapLoc, off] using getD_weakToFull_right h l.isLt
  have hinv_clks : ∀ l : Fin A.numLocs,
      ∀ a ∈ A.invariants.getD l.val [], a.clock < A.numClocks := by
    intro l a ha
    have hmem : A.invariants.getD l.val [] ∈ A.invariants := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]
      simp
    exact hinv_wf _ hmem a ha
  let extVal : (Fin A.numClocks → ℝ≥0) → ℝ≥0 → (Fin (A.numClocks + 1) → ℝ≥0) :=
    fun v t c ↦ if hc : c.val < A.numClocks then v ⟨c.val, hc⟩ else t
  have hext_cast : ∀ v t (c : Fin A.numClocks), extVal v t c.castSucc = v c := by
    intro v t c; simp [extVal, c.isLt]
  let timeAt : Fin (ρ.len + 1) → ℝ≥0 :=
    fun k ↦ ∑ j : Fin ρ.len, if j.val < k.val then ρ.delays j else 0
  have htimeAt_zero : timeAt 0 = 0 := by simp [timeAt]
  have htimeAt_succ : ∀ i : Fin ρ.len, timeAt i.succ = timeAt i.castSucc + ρ.delays i := by
    intro i
    dsimp only [timeAt]
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i)]
    have hi1 : i.val < i.val + 1 := Nat.lt_succ_self i.val
    simp only [Fin.val_succ, hi1, ↓reduceIte]
    congr 1
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i)]
    have hi0 : ¬ i.val < i.val := Nat.lt_irrefl i.val
    simp only [Fin.val_castSucc, hi0, ↓reduceIte, add_zero]
    apply Finset.sum_congr rfl
    intro j hj
    have hne : j.val ≠ i.val := fun heq ↦ (Finset.mem_erase.mp hj).1 (Fin.ext heq)
    have hiff : j.val < i.val + 1 ↔ j.val < i.val := by omega
    simp [hiff]
  let liftCfg : Fin (ρ.len + 1) → Config A' := fun k ↦
    ⟨mapLoc (ρ.configs k).loc, extVal (ρ.configs k).val (timeAt k), by
      change satisfies (extVal (ρ.configs k).val (timeAt k))
        (toConstraint (A.numClocks + 1) ((weakToFullTARaw A).invariants.getD (mapLoc _).val []))
      rw [hinv_eq, satisfies_toConstraint_cast (hinv_clks _)]
      have hfun : (fun c : Fin A.numClocks ↦
          extVal (ρ.configs k).val (timeAt k) c.castSucc) = (ρ.configs k).val := by
        funext c; exact hext_cast _ _ c
      rw [hfun]
      exact (ρ.configs k).inv⟩
  let entryCE : ConcreteEdge :=
    ⟨2 * A.numLocs, [⟨A.numClocks, .eq, 0⟩], none, [], A.initLoc + off⟩
  let entryE : Edge (Fin A.numActions) (Fin (weakToFullTARaw A).numLocs)
      (Fin (weakToFullTARaw A).numClocks) :=
    ⟨⟨2 * A.numLocs, by simp [weakToFullTARaw]⟩,
      [⟨⟨A.numClocks, Nat.lt_succ_self _⟩, .eq, 0⟩], none, ∅,
      mapLoc (A.toTA h).init⟩
  have hentry_mem : entryE ∈ A'.edges := by
    refine ⟨entryCE, ?_, ?_⟩
    · cases copy2 <;> simp [entryCE, off, weakToFullTARaw, Nat.add_comm]
    · simp only [entryCE, entryE, ConcreteEdge.toEdge?_def, toConstraint_def, List.filterMap_cons,
        List.filterMap_nil, weakToFullTARaw, mapLoc, ConcreteTA.toTA_def]
      have h1 : 2 * A.numLocs < 2 * A.numLocs + 1 := Nat.lt_succ_self _
      have h2 : A.initLoc + off < 2 * A.numLocs + 1 := hoff_lt ⟨A.initLoc, hinit⟩
      have h3 : A.numClocks < A.numClocks + 1 := Nat.lt_succ_self _
      simp only [h1, h2, h3, ↓reduceDIte, Option.some.injEq]
      refine Edge.ext rfl rfl rfl ?_ rfl
      ext c; exact ⟨List.not_mem_nil, False.elim⟩
  have hlifted_edge : ∀ i : Fin ρ.len,
      ∃ e' ∈ A'.edges,
        e'.src = mapLoc (ρ.edges i).src ∧
        e'.dst = mapLoc (ρ.edges i).dst ∧
        e'.action = (ρ.edges i).action ∧
        (∀ c : Fin (A.numClocks + 1), c ∈ e'.reset ↔
          ∃ hc : c.val < A.numClocks, ⟨c.val, hc⟩ ∈ (ρ.edges i).reset) ∧
        (∀ v t, satisfies (extVal v t) e'.guard ↔ satisfies v (ρ.edges i).guard) := by
    intro i
    rcases ρ.steps i with ⟨_, _, hdisc⟩
    rcases hdisc.1 with ⟨ce, hce_mem, hce_eq⟩
    have hce_wf := hedges_wf ce hce_mem
    obtain ⟨hsrc_e, hdst_e, hgrd_e, hrst_e, hnone_e, hsome_e⟩ := ConcreteEdge.toEdge?_eq_some hce_eq
    let ce' : ConcreteEdge := if copy2 then shiftConcreteEdge A.numLocs ce else ce
    have hce'_mem : ce' ∈ (weakToFullTARaw A).edges := by
      cases copy2
      · simp [ce', weakToFullTARaw, hce_mem]
      · simp only [ce', ↓reduceIte, weakToFullTARaw, List.mem_cons, List.mem_append, List.mem_map]
        right; right; right; exact ⟨ce, hce_mem, rfl⟩
    have hsrc_lt : ce'.src < (weakToFullTARaw A).numLocs := by
      cases copy2 <;> simp [ce', shiftConcreteEdge, weakToFullTARaw] <;> omega
    have hdst_lt : ce'.dst < (weakToFullTARaw A).numLocs := by
      cases copy2 <;> simp [ce', shiftConcreteEdge, weakToFullTARaw] <;> omega
    have hgrd' : ce'.guard = ce.guard := by cases copy2 <;> simp [ce', shiftConcreteEdge]
    have hrst' : ce'.reset = ce.reset := by cases copy2 <;> simp [ce', shiftConcreteEdge]
    have hact_eq : ce'.action = ce.action := by cases copy2 <;> simp [ce', shiftConcreteEdge]
    have hsrc' : ce'.src = ce.src + off := by cases copy2 <;> simp [ce', shiftConcreteEdge, off]
    have hdst' : ce'.dst = ce.dst + off := by cases copy2 <;> simp [ce', shiftConcreteEdge, off]
    cases hact : ce.action with
    | none =>
      let e' : Edge (Fin A.numActions) (Fin (weakToFullTARaw A).numLocs)
          (Fin (weakToFullTARaw A).numClocks) :=
        ⟨⟨ce'.src, hsrc_lt⟩, toConstraint (A.numClocks + 1) ce.guard, none,
          {c | c.val ∈ ce.reset}, ⟨ce'.dst, hdst_lt⟩⟩
      refine ⟨e', ⟨ce', hce'_mem, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
      · simp only [ConcreteEdge.toEdge?_def, hsrc_lt, hdst_lt, ↓reduceDIte, hact_eq, hact, hgrd',
          hrst']
        rfl
      · apply Fin.ext; dsimp only [e', mapLoc]; rw [hsrc', hsrc_e]
      · apply Fin.ext; dsimp only [e', mapLoc]; rw [hdst', hdst_e]
      · exact (hnone_e hact).symm
      · intro c; rw [hrst_e]
        exact ⟨fun hc ↦ ⟨hce_wf.2 c.val hc, hc⟩, fun ⟨_, hc⟩ ↦ hc⟩
      · intro v t; rw [hgrd_e]
        change satisfies (extVal v t) (toConstraint (A.numClocks + 1) ce.guard) ↔ _
        rw [satisfies_toConstraint_cast hce_wf.1.1.2]
        have hfun : (fun c : Fin A.numClocks ↦ extVal v t c.castSucc) = v := by
          funext c; exact hext_cast v t c
        rw [hfun]
    | some a =>
      obtain ⟨ha_lt, hact_e⟩ := hsome_e a hact
      have ha_lt' : a < (weakToFullTARaw A).numActions := ha_lt
      let e' : Edge (Fin A.numActions) (Fin (weakToFullTARaw A).numLocs)
          (Fin (weakToFullTARaw A).numClocks) :=
        ⟨⟨ce'.src, hsrc_lt⟩, toConstraint (A.numClocks + 1) ce.guard, some ⟨a, ha_lt⟩,
          {c | c.val ∈ ce.reset}, ⟨ce'.dst, hdst_lt⟩⟩
      refine ⟨e', ⟨ce', hce'_mem, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
      · simp only [ConcreteEdge.toEdge?_def, hsrc_lt, hdst_lt, ha_lt', ↓reduceDIte, hact_eq, hact,
          hgrd', hrst']
        rfl
      · apply Fin.ext; dsimp only [e', mapLoc]; rw [hsrc', hsrc_e]
      · apply Fin.ext; dsimp only [e', mapLoc]; rw [hdst', hdst_e]
      · exact hact_e.symm
      · intro c; rw [hrst_e]
        exact ⟨fun hc ↦ ⟨hce_wf.2 c.val hc, hc⟩, fun ⟨_, hc⟩ ↦ hc⟩
      · intro v t; rw [hgrd_e]
        change satisfies (extVal v t) (toConstraint (A.numClocks + 1) ce.guard) ↔ _
        rw [satisfies_toConstraint_cast hce_wf.1.1.2]
        have hfun : (fun c : Fin A.numClocks ↦ extVal v t c.castSucc) = v := by
          funext c; exact hext_cast v t c
        rw [hfun]
  let liftE : Fin ρ.len → Edge (Fin A.numActions) (Fin (weakToFullTARaw A).numLocs)
      (Fin (weakToFullTARaw A).numClocks) := fun i ↦ (hlifted_edge i).choose
  have hliftE_spec := fun i ↦ (hlifted_edge i).choose_spec
  have hfinal_iff : ∀ l : Fin A.numLocs, mapLoc l ∈ A'.final ↔ l ∈ (A.toTA h).final := by
    intro l
    change (l.val + off) ∈ A.finalLocs ++ A.finalLocs.map (· + A.numLocs) ↔ l.val ∈ A.finalLocs
    rw [List.mem_append, List.mem_map]
    cases copy2
    · simp only [off, Bool.false_eq_true, ↓reduceIte, add_zero]
      constructor
      · rintro (hl | ⟨l', hl', heq⟩)
        · exact hl
        · exfalso; have := l.isLt; omega
      · exact Or.inl
    · simp only [off, ↓reduceIte]
      constructor
      · rintro (hl | ⟨l', hl', heq⟩)
        · exfalso; have := hfin_wf _ hl; omega
        · have : l' = l.val := by omega
          exact this ▸ hl'
      · intro hl; right; exact ⟨l.val, hl, rfl⟩
  let ρ' : Run A' :=
    { len := ρ.len + 1
      configs := Fin.cons A'.initConfig liftCfg
      delays := Fin.cons 0 ρ.delays
      edges := Fin.cons entryE liftE
      init_eq := rfl
      final_last := by
        simpa [Fin.cons_succ, liftCfg, hfinal_iff] using ρ.final_last
      nonfinal_init := fun i ↦ by
        refine Fin.cases ?_ ?_ i
        · change (2 * A.numLocs) ∉ A.finalLocs ++ A.finalLocs.map (· + A.numLocs)
          rw [List.mem_append, List.mem_map]
          rintro (hl | ⟨l', hl', heq⟩)
          · have := hfin_wf _ hl; omega
          · have := hfin_wf _ hl'; omega
        · intro j
          simpa [Fin.castSucc_succ, Fin.cons_succ, liftCfg, hfinal_iff] using ρ.nonfinal_init j
      steps := fun i ↦ by
        refine Fin.cases ?_ ?_ i
        · refine ⟨A'.initConfig, ?_, ?_⟩
          · rw [delayStep_iff]; exact ⟨rfl, (shiftVal_zero _).symm⟩
          · refine ⟨hentry_mem, rfl, ?_, ?_, ?_⟩
            · change entryE.dst = (liftCfg 0).loc
              dsimp only [entryE, liftCfg]
              rw [ρ.init_eq]; rfl
            · intro a ha
              change a ∈ [⟨⟨A.numClocks, Nat.lt_succ_self _⟩, .eq, 0⟩] at ha
              rw [List.mem_singleton] at ha
              subst ha
              simp [CompOp.eval_def, TimedAutomaton.initConfig_def, zeroVal_def]
            · refine ⟨fun _ hx ↦ False.elim hx, fun c _ ↦ ?_⟩
              change extVal (ρ.configs 0).val (timeAt 0) c = zeroVal c
              rw [ρ.init_eq, htimeAt_zero]
              dsimp only [extVal, TimedAutomaton.initConfig_def, zeroVal_def]
              split_ifs <;> rfl
        · intro j
          rcases ρ.steps j with ⟨c'', hdel, hdisc⟩
          let c''_lift : Config A' :=
            ⟨mapLoc c''.loc, extVal c''.val (timeAt j.castSucc + ρ.delays j), by
              change satisfies (extVal c''.val (timeAt j.castSucc + ρ.delays j))
                (toConstraint (A.numClocks + 1)
                  ((weakToFullTARaw A).invariants.getD (mapLoc c''.loc).val []))
              rw [hinv_eq, satisfies_toConstraint_cast (hinv_clks _)]
              have hfun : (fun c : Fin A.numClocks ↦
                  extVal c''.val (timeAt j.castSucc + ρ.delays j) c.castSucc) = c''.val := by
                funext c; exact hext_cast _ _ c
              rw [hfun]
              exact c''.inv⟩
          refine ⟨c''_lift, ?_, ?_⟩
          · rw [delayStep_iff]
            refine ⟨by simp [c''_lift, liftCfg, hdel.1], ?_⟩
            funext c
            simp only [Fin.castSucc_succ, Fin.cons_succ, c''_lift, liftCfg, extVal]
            change (if hc : c.val < A.numClocks then c''.val ⟨c.val, hc⟩ else
              timeAt j.castSucc + ρ.delays j) =
              (if hc : c.val < A.numClocks then (ρ.configs j.castSucc).val ⟨c.val, hc⟩ else
                timeAt j.castSucc) + ρ.delays j
            split_ifs with hc
            · exact congrFun hdel.2.1 ⟨c.val, hc⟩
            · rfl
          · obtain ⟨he_mem, hsrc, hdst, _, hrst, hgrd⟩ := hliftE_spec j
            refine ⟨he_mem, ?_, ?_, ?_, ?_⟩
            · change (liftE j).src = mapLoc c''.loc
              rw [hsrc, hdisc.2.1]
            · change (liftE j).dst = mapLoc (ρ.configs j.succ).loc
              rw [hdst, hdisc.2.2.1]
            · exact (hgrd _ _).mpr hdisc.2.2.2.1
            · constructor
              · intro c hc
                obtain ⟨hlt, hc'⟩ := (hrst c).mp hc
                simp only [Fin.cons_succ, liftCfg, extVal, hlt, ↓reduceDIte]
                exact hdisc.2.2.2.2.1 ⟨c.val, hlt⟩ hc'
              · intro c hc
                simp only [Fin.cons_succ, liftCfg, c''_lift, extVal]
                split_ifs with hlt
                · have hnot : ⟨c.val, hlt⟩ ∉ (ρ.edges j).reset := fun hmem ↦
                    hc ((hrst c).mpr ⟨hlt, hmem⟩)
                  exact hdisc.2.2.2.2.2 ⟨c.val, hlt⟩ hnot
                · exact htimeAt_succ j }
  refine ⟨ρ', ?_, ?_, ?_⟩
  · simp [Run.duration_def, ρ', Fin.sum_univ_succ]
  · cases copy2
    · simp only [Bool.false_eq_true, false_or]
      constructor
      · rintro ⟨k, hk⟩
        refine Fin.cases (fun h0 ↦ ?_) (fun j hj ↦ ?_) k hk
        · change (2 * A.numLocs) ∈ A.privLocs ++ [A.numLocs + A.initLoc] at h0
          rw [List.mem_append, List.mem_singleton] at h0
          rcases h0 with h0 | h0
          · have := hpriv_wf _ h0; omega
          · omega
        · refine ⟨j, ?_⟩
          change (ρ.configs j).loc.val + 0 ∈ A.privLocs ++ [A.numLocs + A.initLoc] at hj
          rw [add_zero, List.mem_append, List.mem_singleton] at hj
          rcases hj with hj | hj
          · exact hj
          · exfalso; have := (ρ.configs j).loc.isLt; omega
      · rintro ⟨j, hj⟩
        refine ⟨j.succ, ?_⟩
        change (ρ.configs j).loc.val + 0 ∈ A.privLocs ++ [A.numLocs + A.initLoc]
        rw [add_zero, List.mem_append]
        exact Or.inl hj
    · simp only [true_or, iff_true]
      refine ⟨⟨1, Nat.succ_lt_succ (Nat.succ_pos _)⟩, ?_⟩
      change (ρ.configs 0).loc.val + A.numLocs ∈ A.privLocs ++ [A.numLocs + A.initLoc]
      rw [ρ.init_eq]
      change A.initLoc + A.numLocs ∈ A.privLocs ++ [A.numLocs + A.initLoc]
      simp [Nat.add_comm]
  · intro σ ⟨ν, hν⟩
    refine ⟨ν, fun i ↦ ?_⟩
    refine Fin.cases ?_ ?_ i
    · trivial
    · intro j
      have hact : (ρ'.edges j.succ).action = (ρ.edges j).action := (hliftE_spec j).2.2.2.1
      have htime : ρ'.transitionTime j.succ = ρ.transitionTime j := by
        simp only [Run.transitionTime_def]
        dsimp only [ρ']
        simp only [Fin.cons_succ, Fin.sum_univ_succ, Fin.val_zero, Nat.zero_le, ↓reduceIte,
          Fin.cons_zero, zero_add, Fin.val_succ, Nat.add_le_add_iff_right]
      have hνj := hν j
      rw [← hact, ← htime] at hνj
      exact hνj

private theorem project_run_weakToFull {A : ConcreteTA} (h : A.WellFormed)
    (ρ' : Run ((weakToFullTARaw A).toTA (weakToFullTARaw_wellFormed h))) :
    ∃ (copy2 : Bool) (ρ : Run (A.toTA h)),
      ρ.duration = ρ'.duration ∧
      (ρ'.isPrivate ↔ copy2 = true ∨ ρ.isPrivate) ∧
      (∀ σ : SequentialStrategy (Fin A.numActions),
        ρ'.IsCompatible σ → ρ.IsCompatible σ) := by
  have hw := h
  simp only [ConcreteTA.WellFormed_def, ConcreteTA.wellFormedBool_def, Bool.and_eq_true,
    decide_eq_true_eq, List.all_eq_true, ConcreteEdge.wellFormedBool_def,
    ConcreteAtom.wellFormedBool_def] at hw
  obtain ⟨⟨⟨⟨⟨⟨hinit, hlen⟩, hpriv_wf⟩, hfin_wf⟩, hinv_wf⟩, hedges_wf⟩, _⟩ := hw
  let h' := weakToFullTARaw_wellFormed h
  let A' := (weakToFullTARaw A).toTA h'
  have hlen_pos : 0 < ρ'.len := by
    by_contra h0
    have hl0 : ρ'.len = 0 := Nat.eq_zero_of_le_zero (not_lt.mp h0)
    have hf := ρ'.final_last
    have hlast0 : Fin.last ρ'.len = 0 := Fin.ext (by simp [hl0])
    rw [hlast0, ρ'.init_eq] at hf
    change (2 * A.numLocs) ∈ A.finalLocs ++ A.finalLocs.map (· + A.numLocs) at hf
    rw [List.mem_append, List.mem_map] at hf
    rcases hf with hf | ⟨l', hl', heq⟩
    · have := hfin_wf _ hf; omega
    · have := hfin_wf _ hl'; omega
  -- Inspect step 0 from `initLoc = 2 * A.numLocs`.
  let i0 : Fin ρ'.len := ⟨0, hlen_pos⟩
  rcases ρ'.steps i0 with ⟨c0'', hdel0, hdisc0⟩
  have hsrc0 : (ρ'.edges i0).src.val = 2 * A.numLocs := by
    have hs := hdisc0.2.1
    rw [hdel0.1] at hs
    have hcfg0 : ρ'.configs i0.castSucc = A'.initConfig := ρ'.init_eq
    rw [hcfg0] at hs
    simpa [TimedAutomaton.initConfig_def, A', ConcreteTA.toTA_def, weakToFullTARaw] using
      congrArg Fin.val hs
  rcases hdisc0.1 with ⟨ce0, hce0_mem, hce0_eq⟩
  obtain ⟨hsrc0_ce, hdst0_ce, hgrd0_ce, hrst0_ce, _, _⟩ := ConcreteEdge.toEdge?_eq_some hce0_eq
  have hce0_cases : ce0 = ⟨2 * A.numLocs, [⟨A.numClocks, .eq, 0⟩], none, [], A.initLoc⟩ ∨
      ce0 = ⟨2 * A.numLocs, [⟨A.numClocks, .eq, 0⟩], none, [], A.numLocs + A.initLoc⟩ := by
    simp only [weakToFullTARaw, List.mem_cons, List.mem_append, List.mem_map] at hce0_mem
    rcases hce0_mem with rfl | rfl | he | ⟨e', he', rfl⟩
    · exact Or.inl rfl
    · exact Or.inr rfl
    · exfalso
      have hs := (hedges_wf ce0 he).1.1.1.1
      omega
    · exfalso
      have hs := (hedges_wf e' he').1.1.1.1
      simp only [shiftConcreteEdge] at hsrc0_ce
      omega
  have hdelay0 : ρ'.delays i0 = 0 := by
    have hgrd0 : ⟨⟨A.numClocks, Nat.lt_succ_self _⟩, .eq, 0⟩ ∈ (ρ'.edges i0).guard := by
      rw [hgrd0_ce, mem_toConstraint_iff]
      rcases hce0_cases with rfl | rfl <;>
        exact ⟨⟨A.numClocks, .eq, 0⟩, List.mem_singleton_self _, rfl, rfl, rfl⟩
    have hev := hdisc0.2.2.2.1 _ hgrd0
    have hvalz : c0''.val ⟨A.numClocks, Nat.lt_succ_self _⟩ = ρ'.delays i0 := by
      rw [hdel0.2.1]
      have hcfg0 : ρ'.configs i0.castSucc = A'.initConfig := ρ'.init_eq
      rw [hcfg0]
      simp [shiftVal_def, TimedAutomaton.initConfig_def, zeroVal_def]
    simpa [CompOp.eval_def, hvalz] using hev
  -- Determine which copy `copy2` was entered at index 1.
  let copy2 : Bool := decide (A.numLocs ≤ (ρ'.configs i0.succ).loc.val)
  let off : ℕ := if copy2 then A.numLocs else 0
  have hcfg1_val : ∀ c : Fin A.numClocks, (ρ'.configs i0.succ).val c.castSucc = 0 := by
    intro c
    have hnot : c.castSucc ∉ (ρ'.edges i0).reset := by
      rw [hrst0_ce]
      rcases hce0_cases with rfl | rfl <;> exact List.not_mem_nil
    rw [hdisc0.2.2.2.2.2 _ hnot, hdel0.2.1]
    have hcfg0 : ρ'.configs i0.castSucc = A'.initConfig := ρ'.init_eq
    rw [hcfg0]
    simp [shiftVal_def, TimedAutomaton.initConfig_def, zeroVal_def, hdelay0]
  have hcfg1_loc : (ρ'.configs i0.succ).loc.val = A.initLoc + off := by
    have hdst_eq : (ρ'.configs i0.succ).loc.val = ce0.dst := by
      rw [← hdst0_ce, hdisc0.2.2.1]
    rcases hce0_cases with rfl | rfl
    · have hnc : copy2 = false := by
        simp only [copy2, hdst_eq, decide_eq_false_iff_not]; omega
      simp [hdst_eq, off, hnc]
    · have hc2 : copy2 = true := by
        simp only [copy2, hdst_eq, decide_eq_true_eq]; omega
      simp [hdst_eq, off, hc2, Nat.add_comm]
  -- Every suffix configuration `k ≥ 1` stays strictly in `[off, off + A.numLocs)`.
  let len' : ℕ := ρ'.len - 1
  have hlen_eq : len' + 1 = ρ'.len := Nat.sub_add_cancel hlen_pos
  have hstay : ∀ k : Fin (len' + 1),
      off ≤ (ρ'.configs ⟨k.val + 1, by omega⟩).loc.val ∧
      (ρ'.configs ⟨k.val + 1, by omega⟩).loc.val < off + A.numLocs := by
    intro ⟨k, hk⟩
    induction k with
    | zero =>
      change off ≤ (ρ'.configs i0.succ).loc.val ∧ (ρ'.configs i0.succ).loc.val < off + A.numLocs
      rw [hcfg1_loc]; omega
    | succ m ih =>
      have hm_stay := ih (by omega)
      let idx : Fin ρ'.len := ⟨m + 1, by omega⟩
      rcases ρ'.steps idx with ⟨cm'', hdelm, hdiscm⟩
      rcases hdiscm.1 with ⟨cem, hcem_mem, hcem_eq⟩
      obtain ⟨hsrc_ce, hdst_ce, _, _, _, _⟩ := ConcreteEdge.toEdge?_eq_some hcem_eq
      have hsrcm : (ρ'.edges idx).src.val = (ρ'.configs ⟨m + 1, by omega⟩).loc.val := by
        rw [hdiscm.2.1, hdelm.1]; rfl
      have hdstm : (ρ'.configs ⟨m + 2, by omega⟩).loc.val = (ρ'.edges idx).dst.val :=
        (congrArg Fin.val hdiscm.2.2.1).symm
      simp only [weakToFullTARaw, List.mem_cons, List.mem_append, List.mem_map] at hcem_mem
      rcases hcem_mem with rfl | rfl | he | ⟨e', he', rfl⟩
      · exfalso
        dsimp only at hsrc_ce
        simp only [off] at hm_stay; split_ifs at hm_stay <;> omega
      · exfalso
        dsimp only at hsrc_ce
        simp only [off] at hm_stay; split_ifs at hm_stay <;> omega
      · have hwf := hedges_wf cem he
        rw [hdstm, hdst_ce]
        simp only [off] at hm_stay ⊢; split_ifs at hm_stay ⊢ <;> omega
      · have hwf := hedges_wf e' he'
        simp only [shiftConcreteEdge] at hsrc_ce hdst_ce
        rw [hdstm, hdst_ce]
        simp only [off] at hm_stay ⊢; split_ifs at hm_stay ⊢ <;> omega
  -- Project configurations and edges back to `A.toTA h`.
  have hinv_clks : ∀ l : Fin A.numLocs,
      ∀ a ∈ A.invariants.getD l.val [], a.clock < A.numClocks := by
    intro l a ha
    have hmem : A.invariants.getD l.val [] ∈ A.invariants := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]
      simp
    exact hinv_wf _ hmem a ha
  let projLoc : ∀ k : Fin (len' + 1), Fin A.numLocs := fun k ↦
    ⟨(ρ'.configs ⟨k.val + 1, by omega⟩).loc.val - off, by have := hstay k; omega⟩
  have hproj_inv : ∀ k : Fin (len' + 1),
      (weakToFullTARaw A).invariants.getD (ρ'.configs ⟨k.val + 1, by omega⟩).loc.val [] =
        A.invariants.getD (projLoc k).val [] := by
    intro k
    have hs := hstay k
    cases hc2 : copy2
    · have hoff0 : off = 0 := by simp [off, hc2]
      have hlt : (ρ'.configs ⟨k.val + 1, by omega⟩).loc.val < A.numLocs := by omega
      simpa [projLoc, hoff0] using getD_weakToFull_left h hlt
    · have hoffL : off = A.numLocs := by simp [off, hc2]
      have hadd : (projLoc k).val + A.numLocs = (ρ'.configs ⟨k.val + 1, by omega⟩).loc.val := by
        dsimp [projLoc]; omega
      rw [← hadd]
      exact getD_weakToFull_right h (projLoc k).isLt
  let projCfg : Fin (len' + 1) → Config (A.toTA h) := fun k ↦
    ⟨projLoc k, fun c ↦ (ρ'.configs ⟨k.val + 1, by omega⟩).val c.castSucc, by
      have hinv' := (ρ'.configs ⟨k.val + 1, by omega⟩).inv
      change satisfies (ρ'.configs ⟨k.val + 1, by omega⟩).val
        (toConstraint (A.numClocks + 1)
          ((weakToFullTARaw A).invariants.getD (ρ'.configs ⟨k.val + 1, by omega⟩).loc.val []))
        at hinv'
      rw [hproj_inv k] at hinv'
      exact (satisfies_toConstraint_cast (hinv_clks (projLoc k))).mp hinv'⟩
  have hproj_edge : ∀ j : Fin len',
      ∃ e ∈ (A.toTA h).edges,
        e.src = projLoc j.castSucc ∧
        e.dst = projLoc j.succ ∧
        e.action = (ρ'.edges ⟨j.val + 1, by omega⟩).action ∧
        (∀ v : Fin (A.numClocks + 1) → ℝ≥0,
          satisfies v (ρ'.edges ⟨j.val + 1, by omega⟩).guard →
          satisfies (fun c : Fin A.numClocks ↦ v c.castSucc) e.guard) ∧
        (∀ c : Fin A.numClocks, c ∈ e.reset ↔
          c.castSucc ∈ (ρ'.edges ⟨j.val + 1, by omega⟩).reset) := by
    intro j
    let idx : Fin ρ'.len := ⟨j.val + 1, by omega⟩
    rcases ρ'.steps idx with ⟨cm'', hdelm, hdiscm⟩
    rcases hdiscm.1 with ⟨cem, hcem_mem, hcem_eq⟩
    obtain ⟨hsrc_ce, hdst_ce, hgrd_ce, hrst_ce, hnone_ce, hsome_ce⟩ :=
      ConcreteEdge.toEdge?_eq_some hcem_eq
    have hsrcm : (ρ'.edges idx).src.val = (ρ'.configs ⟨j.val + 1, by omega⟩).loc.val := by
      rw [hdiscm.2.1, hdelm.1]; rfl
    have hdstm : (ρ'.edges idx).dst.val = (ρ'.configs ⟨j.val + 1 + 1, by omega⟩).loc.val := by
      rw [hdiscm.2.2.1]; rfl
    have hs1 := hstay j.castSucc
    simp only [Fin.val_castSucc] at hs1
    have hmk : ∀ (e0 : ConcreteEdge), e0 ∈ A.edges →
        e0.src + off = cem.src → e0.dst + off = cem.dst →
        e0.guard = cem.guard → e0.reset = cem.reset → e0.action = cem.action →
        ∃ e ∈ (A.toTA h).edges,
          e.src = projLoc j.castSucc ∧ e.dst = projLoc j.succ ∧
          e.action = (ρ'.edges idx).action ∧
          (∀ v : Fin (A.numClocks + 1) → ℝ≥0,
            satisfies v (ρ'.edges idx).guard →
            satisfies (fun c : Fin A.numClocks ↦ v c.castSucc) e.guard) ∧
          (∀ c : Fin A.numClocks, c ∈ e.reset ↔ c.castSucc ∈ (ρ'.edges idx).reset) := by
      intro e0 he0 hs_eq hd_eq hg_eq hr_eq ha_eq
      have hwf := hedges_wf e0 he0
      have hso : e0.src < A.numLocs := hwf.1.1.1.1
      have hdo : e0.dst < A.numLocs := hwf.1.1.1.2
      cases hact : e0.action with
      | none =>
        let e : Edge (Fin A.numActions) (Fin A.numLocs) (Fin A.numClocks) :=
          ⟨⟨e0.src, hso⟩, toConstraint A.numClocks e0.guard, none,
            {c | c.val ∈ e0.reset}, ⟨e0.dst, hdo⟩⟩
        refine ⟨e, ⟨e0, he0, by simp [ConcreteEdge.toEdge?_def, hso, hdo, hact, e]⟩,
          ?_, ?_, ?_, ?_, ?_⟩
        · apply Fin.ext; dsimp only [e, projLoc]; simp only [Fin.val_castSucc]; omega
        · apply Fin.ext; dsimp only [e, projLoc]; simp only [Fin.val_succ]; omega
        · exact (hnone_ce (ha_eq.symm.trans hact)).symm
        · intro v hv; rw [hgrd_ce, ← hg_eq] at hv
          exact (satisfies_toConstraint_cast hwf.1.1.2).mp hv
        · intro c; rw [hrst_ce, ← hr_eq]; rfl
      | some a =>
        obtain ⟨ha, hact'⟩ := hsome_ce a (ha_eq.symm.trans hact)
        let e : Edge (Fin A.numActions) (Fin A.numLocs) (Fin A.numClocks) :=
          ⟨⟨e0.src, hso⟩, toConstraint A.numClocks e0.guard, some ⟨a, ha⟩,
            {c | c.val ∈ e0.reset}, ⟨e0.dst, hdo⟩⟩
        have ha' : a < A.numActions := ha
        refine ⟨e, ⟨e0, he0, by simp [ConcreteEdge.toEdge?_def, hso, hdo, hact, ha', e]⟩,
          ?_, ?_, ?_, ?_, ?_⟩
        · apply Fin.ext; dsimp only [e, projLoc]; simp only [Fin.val_castSucc]; omega
        · apply Fin.ext; dsimp only [e, projLoc]; simp only [Fin.val_succ]; omega
        · exact hact'.symm
        · intro v hv; rw [hgrd_ce, ← hg_eq] at hv
          exact (satisfies_toConstraint_cast hwf.1.1.2).mp hv
        · intro c; rw [hrst_ce, ← hr_eq]; rfl
    simp only [weakToFullTARaw, List.mem_cons, List.mem_append, List.mem_map] at hcem_mem
    rcases hcem_mem with rfl | rfl | he | ⟨e', he', rfl⟩
    · exfalso; dsimp only at hsrc_ce; simp only [off] at hs1; split_ifs at hs1 <;> omega
    · exfalso; dsimp only at hsrc_ce; simp only [off] at hs1; split_ifs at hs1 <;> omega
    · have hwf := hedges_wf cem he
      have hoff0 : off = 0 := by simp only [off] at hs1 ⊢; split_ifs at hs1 ⊢ <;> omega
      exact hmk cem he (by omega) (by omega) rfl rfl rfl
    · have hwf := hedges_wf e' he'
      simp only [shiftConcreteEdge] at hsrc_ce hdst_ce
      have hoffL : off = A.numLocs := by simp only [off] at hs1 ⊢; split_ifs at hs1 ⊢ <;> omega
      exact hmk e' he' (by simp [shiftConcreteEdge, hoffL]) (by simp [shiftConcreteEdge, hoffL])
        rfl rfl rfl
  let projE : Fin len' → Edge (Fin A.numActions) (Fin A.numLocs) (Fin A.numClocks) :=
    fun j ↦ (hproj_edge j).choose
  have hprojE_spec := fun j ↦ (hproj_edge j).choose_spec
  have hfinal_proj : ∀ k : Fin (len' + 1),
      projLoc k ∈ (A.toTA h).final ↔ (ρ'.configs ⟨k.val + 1, by omega⟩).loc ∈ A'.final := by
    intro k
    have hs := hstay k
    change (ρ'.configs ⟨k.val + 1, by omega⟩).loc.val - off ∈ A.finalLocs ↔
      (ρ'.configs ⟨k.val + 1, by omega⟩).loc.val ∈ A.finalLocs ++ A.finalLocs.map (· + A.numLocs)
    rw [List.mem_append, List.mem_map]
    cases hc2 : copy2
    · have hoff0 : off = 0 := by simp [off, hc2]
      simp only [hoff0, Nat.sub_zero]
      constructor
      · exact Or.inl
      · rintro (hl | ⟨l', hl', heq⟩)
        · exact hl
        · exfalso; omega
    · have hoffL : off = A.numLocs := by simp [off, hc2]
      simp only [hoffL]
      constructor
      · intro hl; right; exact ⟨_, hl, by omega⟩
      · rintro (hl | ⟨l', hl', heq⟩)
        · exfalso; have := hfin_wf _ hl; omega
        · have : (ρ'.configs ⟨k.val + 1, by omega⟩).loc.val - A.numLocs = l' := by omega
          exact this ▸ hl'
  let ρ : Run (A.toTA h) :=
    { len := len'
      configs := projCfg
      delays := fun j ↦ ρ'.delays ⟨j.val + 1, by omega⟩
      edges := projE
      init_eq := by
        apply Config.ext
        · apply Fin.ext
          dsimp [projCfg, projLoc, TimedAutomaton.initConfig_def, ConcreteTA.toTA_init]
          change (ρ'.configs i0.succ).loc.val - off = A.initLoc
          rw [hcfg1_loc]; omega
        · funext c
          exact hcfg1_val c
      final_last := by
        rw [show (projCfg (Fin.last len')).loc = projLoc (Fin.last len') from rfl, hfinal_proj]
        have hidx : (⟨(Fin.last len').val + 1, by omega⟩ : Fin (ρ'.len + 1)) = Fin.last ρ'.len :=
          Fin.ext (by simp [Fin.last, hlen_eq])
        rw [hidx]
        exact ρ'.final_last
      nonfinal_init := fun j ↦ by
        rw [show (projCfg j.castSucc).loc = projLoc j.castSucc from rfl, hfinal_proj]
        exact ρ'.nonfinal_init ⟨j.val + 1, by omega⟩
      steps := fun j ↦ by
        let idx : Fin ρ'.len := ⟨j.val + 1, by omega⟩
        rcases ρ'.steps idx with ⟨cm'', hdelm, hdiscm⟩
        obtain ⟨he_mem, hsrc, hdst, _, hgrd, hrst⟩ := hprojE_spec j
        let cm''_proj : Config (A.toTA h) :=
          ⟨projLoc j.castSucc, fun c ↦ cm''.val c.castSucc, by
            have hinv' := cm''.inv
            rw [hdelm.1] at hinv'
            dsimp only [A', ConcreteTA.toTA_def] at hinv' ⊢
            change satisfies cm''.val (toConstraint (A.numClocks + 1)
              ((weakToFullTARaw A).invariants.getD (ρ'.configs ⟨j.val + 1, by omega⟩).loc.val []))
              at hinv'
            have hp := hproj_inv j.castSucc
            simp only [Fin.val_castSucc] at hp
            rw [hp] at hinv'
            exact (satisfies_toConstraint_cast (hinv_clks _)).mp hinv'⟩
        refine ⟨cm''_proj, ?_, ?_⟩
        · rw [delayStep_iff]
          refine ⟨rfl, ?_⟩
          funext c
          exact congrFun hdelm.2.1 c.castSucc
        · refine ⟨he_mem, hsrc, hdst, hgrd _ hdiscm.2.2.2.1, ?_, ?_⟩
          · intro c hc
            exact hdiscm.2.2.2.2.1 c.castSucc ((hrst c).mp hc)
          · intro c hc
            exact hdiscm.2.2.2.2.2 c.castSucc (fun h' ↦ hc ((hrst c).mpr h')) }
  refine ⟨copy2, ρ, ?_, ?_, ?_⟩
  · -- Duration equality: sum over `Fin ρ'.len` drops `ρ'.delays 0 = 0`.
    have hsum : ∑ i : Fin ρ'.len, ρ'.delays i =
        ρ'.delays i0 + ∑ j : Fin len', ρ'.delays ⟨j.val + 1, by omega⟩ := by
      let hequiv : Fin ρ'.len ≃ Fin (len' + 1) := finCongr hlen_eq.symm
      have hval : ∀ x : Fin (len' + 1), (hequiv.symm x).val = x.val := fun x ↦ by simp [hequiv]
      rw [← Equiv.sum_comp hequiv.symm, Fin.sum_univ_succ]
      rw [show ρ'.delays (hequiv.symm 0) = ρ'.delays i0 from
        congrArg ρ'.delays (Fin.ext (by simp [hval, i0]))]
      exact congrArg (ρ'.delays i0 + ·)
        (Finset.sum_congr rfl fun j _ ↦ congrArg ρ'.delays (Fin.ext (by simp [hval])))
    simp only [Run.duration_def, ρ, hsum, hdelay0, zero_add]
  · -- Privacy equivalence.
    cases hc2 : copy2
    · have hoff0 : off = 0 := by simp [off, hc2]
      simp only [Bool.false_eq_true, false_or]
      constructor
      · rintro ⟨k, hk⟩
        by_cases hk0 : k.val = 0
        · exfalso
          have hkz : k = 0 := Fin.ext hk0
          rw [hkz, ρ'.init_eq, TimedAutomaton.initConfig_def, ConcreteTA.toTA_priv] at hk
          dsimp only at hk
          rw [ConcreteTA.toTA_init] at hk
          simp only [weakToFullTARaw, List.mem_append, List.mem_singleton] at hk
          change 2 * A.numLocs ∈ A.privLocs ∨ 2 * A.numLocs = A.numLocs + A.initLoc at hk
          rcases hk with hk | hk
          · have := hpriv_wf _ hk; omega
          · omega
        · let j : Fin (len' + 1) := ⟨k.val - 1, by omega⟩
          have hk_eq : (⟨j.val + 1, by omega⟩ : Fin (ρ'.len + 1)) = k :=
            Fin.ext (by dsimp [j]; omega)
          have hstayj := hstay j
          refine ⟨j, ?_⟩
          change (ρ'.configs ⟨j.val + 1, by omega⟩).loc.val - off ∈ A.privLocs
          rw [hoff0, Nat.sub_zero, congrArg (fun x ↦ (ρ'.configs x).loc.val) hk_eq]
          rw [ConcreteTA.toTA_priv] at hk
          simp only [weakToFullTARaw, List.mem_append, List.mem_singleton] at hk
          rcases hk with hk | hk
          · exact hk
          · exfalso; rw [hk_eq] at hstayj; omega
      · rintro ⟨j, hj⟩
        have hjlt : j.val < len' + 1 := j.isLt
        refine ⟨⟨j.val + 1, by omega⟩, ?_⟩
        rw [ConcreteTA.toTA_priv] at hj
        simp only [ρ, projCfg, projLoc, hoff0, Nat.sub_zero, Set.mem_ofPred_eq] at hj
        rw [ConcreteTA.toTA_priv]
        simp only [weakToFullTARaw, List.mem_append, List.mem_singleton]
        exact Or.inl hj
    · simp only [true_or, iff_true]
      refine ⟨i0.succ, ?_⟩
      rw [ConcreteTA.toTA_priv]
      simp only [weakToFullTARaw, List.mem_append, List.mem_singleton]
      right
      rw [hcfg1_loc]
      simp [off, hc2, Nat.add_comm]
  · -- Strategy compatibility.
    intro σ ⟨ν, hν⟩
    refine ⟨ν, fun j ↦ ?_⟩
    have hjlt : j.val < len' := j.isLt
    have hact : (ρ.edges j).action = (ρ'.edges ⟨j.val + 1, by omega⟩).action :=
      (hprojE_spec j).2.2.2.1
    have htime : ρ.transitionTime j = ρ'.transitionTime ⟨j.val + 1, by omega⟩ := by
      simp only [Run.transitionTime_def]
      let hequiv : Fin ρ'.len ≃ Fin (len' + 1) := finCongr hlen_eq.symm
      have hval : ∀ x : Fin (len' + 1), (hequiv.symm x).val = x.val := fun x ↦ by simp [hequiv]
      rw [← Equiv.sum_comp hequiv.symm, Fin.sum_univ_succ]
      have h0le : (hequiv.symm 0).val ≤ j.val + 1 := by rw [hval]; exact Nat.zero_le _
      simp only [h0le, ↓reduceIte]
      have hd0 : ρ'.delays (hequiv.symm 0) = 0 := by
        have : hequiv.symm 0 = i0 := Fin.ext (by simp [hval, i0])
        rw [this]; exact hdelay0
      rw [hd0, zero_add]
      apply Finset.sum_congr rfl
      intro k _
      have hklt : k.val < len' := k.isLt
      have hiff : k.val ≤ j.val ↔ (hequiv.symm k.succ).val ≤ j.val + 1 := by
        rw [hval]; simp only [Fin.val_succ]; omega
      have hdel_eq : ρ'.delays ⟨k.val + 1, by omega⟩ = ρ'.delays (hequiv.symm k.succ) :=
        congrArg ρ'.delays (Fin.ext (by simp [hval]))
      simp only [ρ, hiff, hdel_eq]
    rw [hact, htime]
    exact hν ⟨j.val + 1, by omega⟩

theorem weakToFullTARaw_durations_under {A : ConcreteTA} (h : A.WellFormed)
    (σ : SequentialStrategy (Fin A.numActions)) :
    pubDurationsUnder ((weakToFullTARaw A).toTA (weakToFullTARaw_wellFormed h)) σ =
      pubDurationsUnder (A.toTA h) σ ∧
    privDurationsUnder ((weakToFullTARaw A).toTA (weakToFullTARaw_wellFormed h)) σ =
      privDurationsUnder (A.toTA h) σ ∪ pubDurationsUnder (A.toTA h) σ := by
  constructor
  · ext d
    constructor
    · rintro ⟨ρ', hcomp', hnotpriv', rfl⟩
      obtain ⟨copy2, ρ, hdur, hpriv, hcomp⟩ := project_run_weakToFull h ρ'
      have hc2 : copy2 = false := by
        cases h : copy2
        · rfl
        · exfalso; exact hnotpriv' (hpriv.mpr (Or.inl h))
      exact ⟨ρ, hcomp σ hcomp', fun hp ↦ hnotpriv' (hpriv.mpr (Or.inr hp)), hdur⟩
    · rintro ⟨ρ, hcomp, hnotpriv, rfl⟩
      obtain ⟨ρ', hdur, hpriv, hcomp'⟩ := lift_run_weakToFull h false ρ
      refine ⟨ρ', hcomp' σ hcomp, ?_, hdur⟩
      rw [hpriv]; simp [hnotpriv]
  · ext d
    constructor
    · rintro ⟨ρ', hcomp', _, rfl⟩
      obtain ⟨_, ρ, hdur, _, hcomp⟩ := project_run_weakToFull h ρ'
      by_cases hp : ρ.isPrivate
      · exact Or.inl ⟨ρ, hcomp σ hcomp', hp, hdur⟩
      · exact Or.inr ⟨ρ, hcomp σ hcomp', hp, hdur⟩
    · rintro (⟨ρ, hcomp, _, rfl⟩ | ⟨ρ, hcomp, _, rfl⟩)
      · obtain ⟨ρ', hdur, hpriv, hcomp'⟩ := lift_run_weakToFull h true ρ
        exact ⟨ρ', hcomp' σ hcomp, hpriv.mpr (Or.inl rfl), hdur⟩
      · obtain ⟨ρ', hdur, hpriv, hcomp'⟩ := lift_run_weakToFull h true ρ
        exact ⟨ρ', hcomp' σ hcomp, hpriv.mpr (Or.inl rfl), hdur⟩

theorem weakToFullTARaw_durations {A : ConcreteTA} (h : A.WellFormed) :
    pubDurations ((weakToFullTARaw A).toTA (weakToFullTARaw_wellFormed h)) =
      pubDurations (A.toTA h) ∧
    privDurations ((weakToFullTARaw A).toTA (weakToFullTARaw_wellFormed h)) =
      privDurations (A.toTA h) ∪ pubDurations (A.toTA h) := by
  constructor
  · ext d
    constructor
    · rintro ⟨ρ', hnotpriv', rfl⟩
      obtain ⟨_, ρ, hdur, hpriv, _⟩ := project_run_weakToFull h ρ'
      exact ⟨ρ, fun hp ↦ hnotpriv' (hpriv.mpr (Or.inr hp)), hdur⟩
    · rintro ⟨ρ, hnotpriv, rfl⟩
      obtain ⟨ρ', hdur, hpriv, _⟩ := lift_run_weakToFull h false ρ
      refine ⟨ρ', ?_, hdur⟩
      rw [hpriv]; simp [hnotpriv]
  · ext d
    constructor
    · rintro ⟨ρ', _, rfl⟩
      obtain ⟨_, ρ, hdur, _, _⟩ := project_run_weakToFull h ρ'
      by_cases hp : ρ.isPrivate
      · exact Or.inl ⟨ρ, hp, hdur⟩
      · exact Or.inr ⟨ρ, hp, hdur⟩
    · rintro (⟨ρ, _, rfl⟩ | ⟨ρ, _, rfl⟩)
      · obtain ⟨ρ', hdur, hpriv, _⟩ := lift_run_weakToFull h true ρ
        exact ⟨ρ', hpriv.mpr (Or.inl rfl), hdur⟩
      · obtain ⟨ρ', hdur, hpriv, _⟩ := lift_run_weakToFull h true ρ
        exact ⟨ρ', hpriv.mpr (Or.inl rfl), hdur⟩

/-- Correctness of `weakToFullTA` for controlled ET-opacity. -/
theorem mem_controlledFull_weakToFullTA_iff (A : ConcreteTA) :
    weakToFullTA A ∈ ControlledFullETOpacity ↔ A ∈ ControlledWeakETOpacity := by
  by_cases hw : A.WellFormed
  · have heq : weakToFullTA A = weakToFullTARaw A := by
      have hwB : A.wellFormedBool = true := hw
      simp only [weakToFullTA, hwB, ↓reduceIte]
    rw [heq]
    constructor
    · rintro ⟨_, σ, hfull⟩
      refine ⟨hw, σ, ?_⟩
      obtain ⟨hpub, hpriv⟩ := weakToFullTARaw_durations_under hw σ
      dsimp only [FullyETOpaqueUnder_def] at hfull
      rw [hpriv, hpub] at hfull
      exact Set.union_eq_right.mp hfull
    · rintro ⟨_, σ, hweak⟩
      refine ⟨weakToFullTARaw_wellFormed hw, σ, ?_⟩
      obtain ⟨hpub, hpriv⟩ := weakToFullTARaw_durations_under hw σ
      change privDurationsUnder ((weakToFullTARaw A).toTA _) σ =
        pubDurationsUnder ((weakToFullTARaw A).toTA _) σ
      rw [hpriv, hpub]
      exact Set.union_eq_right.mpr hweak
  · constructor
    · rintro ⟨hw', _⟩
      exact (hw ((weakToFullTA_wellFormed_iff A).mp hw')).elim
    · rintro ⟨hw', _⟩
      exact (hw hw').elim

/-- Correctness of `weakToFullTA` for uncontrolled ET-opacity. -/
theorem mem_full_weakToFullTA_iff (A : ConcreteTA) :
    weakToFullTA A ∈ FullETOpacityTA ↔ A ∈ WeakETOpacityTA := by
  by_cases hw : A.WellFormed
  · have heq : weakToFullTA A = weakToFullTARaw A := by
      have hwB : A.wellFormedBool = true := hw
      simp only [weakToFullTA, hwB, ↓reduceIte]
    rw [heq]
    constructor
    · rintro ⟨_, hfull⟩
      refine ⟨hw, ?_⟩
      obtain ⟨hpub, hpriv⟩ := weakToFullTARaw_durations hw
      dsimp only [FullyETOpaque_def] at hfull
      rw [hpriv, hpub] at hfull
      exact Set.union_eq_right.mp hfull
    · rintro ⟨_, hweak⟩
      refine ⟨weakToFullTARaw_wellFormed hw, ?_⟩
      obtain ⟨hpub, hpriv⟩ := weakToFullTARaw_durations hw
      dsimp only [FullyETOpaque_def]
      rw [hpriv, hpub]
      exact Set.union_eq_right.mpr hweak
  · constructor
    · rintro ⟨hw', _⟩
      exact (hw ((weakToFullTA_wellFormed_iff A).mp hw')).elim
    · rintro ⟨hw', _⟩
      exact (hw hw').elim

/-- `weakToFullTA` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_weakToFullTA :
    ComputableInPolyTime weakToFullTA encConcreteTA encConcreteTA := by
  have hshift : ComputableInPolyTime (fun p : ℕ × ConcreteEdge ↦ shiftConcreteEdge p.1 p.2)
      (encPair encUnary encConcreteEdge) encConcreteEdge := by
    unfold shiftConcreteEdge; fun_prop
  have hraw : ComputableInPolyTime weakToFullTARaw encConcreteTA encConcreteTA := by
    unfold weakToFullTARaw
    have hfin : ComputableInPolyTime (fun A : ConcreteTA ↦ A.finalLocs.map (· + A.numLocs))
        encConcreteTA encUnaryList :=
      ComputableInPolyTime.mapWith (encP := encUnary)
        (par := ConcreteTA.numLocs) (list := ConcreteTA.finalLocs)
        (f := fun p : ℕ × ℕ ↦ p.2 + p.1) (by fun_prop) (by fun_prop) (by fun_prop)
    have hedges : ComputableInPolyTime
        (fun A : ConcreteTA ↦ A.edges.map (shiftConcreteEdge A.numLocs))
        encConcreteTA encConcreteEdgeList :=
      ComputableInPolyTime.mapWith (encP := encUnary)
        (par := ConcreteTA.numLocs) (list := ConcreteTA.edges)
        (f := fun p : ℕ × ConcreteEdge ↦ shiftConcreteEdge p.1 p.2)
        hshift (by fun_prop) (by fun_prop)
    fun_prop
  unfold weakToFullTA
  fun_prop

/-- Proposition 1 (weak → full, controlled): `ControlledWeakETOpacity` reduces in polynomial time
to `ControlledFullETOpacity`. -/
theorem polyTimeReducible_controlledWeak_controlledFull :
    PolyTimeReducible encConcreteTA encConcreteTA
      ControlledWeakETOpacity ControlledFullETOpacity :=
  ⟨weakToFullTA, computableInPolyTime_weakToFullTA,
    fun A ↦ (mem_controlledFull_weakToFullTA_iff A).symm⟩

/-- Weak-to-full polynomial-time reduction in the uncontrolled setting (`ET-opacity.tex:1198`). -/
theorem polyTimeReducible_weak_full :
    PolyTimeReducible encConcreteTA encConcreteTA WeakETOpacityTA FullETOpacityTA :=
  ⟨weakToFullTA, computableInPolyTime_weakToFullTA,
    fun A ↦ (mem_full_weakToFullTA_iff A).symm⟩

/-! ### Part 2: Time-slicing algebra and strategy rescaling -/

/-- The time-slicing map `f(t) = ⌊t⌋ + t + 1 = 2⌊t⌋ + 1 + frac(t)` (`ET-opacity.tex:1244-1246`),
mapping `[n, n + 1)` bijectively onto `[2n + 1, 2n + 2)`. -/
@[expose] noncomputable def timeSlice (t : ℝ≥0) : ℝ≥0 :=
  (Nat.floor t : ℝ≥0) + t + 1

/-- Inverse of `timeSlice` on odd-floor intervals `[2n + 1, 2n + 2)`. -/
@[expose] noncomputable def timeUnslice (t' : ℝ≥0) : ℝ≥0 :=
  (((Nat.floor t' - 1) / 2 : ℕ) : ℝ≥0) + (t' - (Nat.floor t' : ℝ≥0))

theorem timeSlice_eq_of_lt_one (n : ℕ) {α : ℝ≥0} (hα : α < 1) :
    timeSlice ((n : ℝ≥0) + α) = ((2 * n + 1 : ℕ) : ℝ≥0) + α := by
  have hfl : Nat.floor ((n : ℝ≥0) + α) = n := by
    rw [Nat.floor_eq_iff zero_le]
    exact ⟨le_self_add, add_lt_add_of_le_of_lt (le_refl (n : ℝ≥0)) hα⟩
  unfold timeSlice
  rw [hfl]
  push_cast
  ring

theorem floor_timeSlice (t : ℝ≥0) : Nat.floor (timeSlice t) = 2 * Nat.floor t + 1 := by
  have hle : (Nat.floor t : ℝ≥0) ≤ t := Nat.floor_le zero_le
  have hlt : t < (Nat.floor t : ℝ≥0) + 1 := Nat.lt_floor_add_one t
  let α : ℝ≥0 := t - (Nat.floor t : ℝ≥0)
  have ht : t = (Nat.floor t : ℝ≥0) + α := (add_tsub_cancel_of_le hle).symm
  have hα : α < 1 := by
    rw [tsub_lt_iff_left hle]
    simpa [add_comm] using hlt
  have heq : timeSlice t = ((2 * Nat.floor t + 1 : ℕ) : ℝ≥0) + α := by
    conv_lhs => rw [ht]
    exact timeSlice_eq_of_lt_one (Nat.floor t) hα
  rw [heq, Nat.floor_eq_iff zero_le]
  exact ⟨le_self_add, add_lt_add_of_le_of_lt (le_refl _) hα⟩

theorem timeUnslice_timeSlice (t : ℝ≥0) : timeUnslice (timeSlice t) = t := by
  have hle : (Nat.floor t : ℝ≥0) ≤ t := Nat.floor_le zero_le
  have hlt : t < (Nat.floor t : ℝ≥0) + 1 := Nat.lt_floor_add_one t
  let α : ℝ≥0 := t - (Nat.floor t : ℝ≥0)
  have ht : t = (Nat.floor t : ℝ≥0) + α := (add_tsub_cancel_of_le hle).symm
  have hα : α < 1 := by
    rw [tsub_lt_iff_left hle]
    simpa [add_comm] using hlt
  unfold timeUnslice
  rw [floor_timeSlice t]
  have hdiv : (2 * Nat.floor t + 1 - 1) / 2 = Nat.floor t := by omega
  rw [hdiv]
  have hts : timeSlice t = ((2 * Nat.floor t + 1 : ℕ) : ℝ≥0) + α := by
    conv_lhs => rw [ht]
    exact timeSlice_eq_of_lt_one (Nat.floor t) hα
  have hsub : timeSlice t - ((2 * Nat.floor t + 1 : ℕ) : ℝ≥0) = α := by
    rw [hts]
    exact add_tsub_cancel_left ((2 * Nat.floor t + 1 : ℕ) : ℝ≥0) α
  rw [hsub, ← ht]

theorem timeSlice_timeUnslice {t' : ℝ≥0} (hodd : Nat.floor t' % 2 = 1) :
    timeSlice (timeUnslice t') = t' := by
  have hle : (Nat.floor t' : ℝ≥0) ≤ t' := Nat.floor_le zero_le
  have hlt : t' < (Nat.floor t' : ℝ≥0) + 1 := Nat.lt_floor_add_one t'
  let α : ℝ≥0 := t' - (Nat.floor t' : ℝ≥0)
  have hα : α < 1 := by
    rw [tsub_lt_iff_left hle]
    simpa [add_comm] using hlt
  unfold timeUnslice
  rw [timeSlice_eq_of_lt_one _ hα]
  have h2 : 2 * ((Nat.floor t' - 1) / 2) + 1 = Nat.floor t' := by omega
  rw [h2]
  exact add_tsub_cancel_of_le hle

theorem timeSlice_strictMono : StrictMono timeSlice := by
  intro a b hab
  unfold timeSlice
  have hfl : (Nat.floor a : ℝ≥0) ≤ (Nat.floor b : ℝ≥0) := by
    exact_mod_cast Nat.floor_mono hab.le
  exact add_lt_add_of_lt_of_le (add_lt_add_of_le_of_lt hfl hab) le_rfl

theorem timeSlice_injective : Function.Injective timeSlice :=
  timeSlice_strictMono.injective

theorem timeSlice_ne_add_one (t₁ t₂ : ℝ≥0) : timeSlice t₁ ≠ timeSlice t₂ + 1 := by
  intro heq
  have hfl := congrArg Nat.floor heq
  rw [floor_timeSlice t₁] at hfl
  have hfl2 : Nat.floor (timeSlice t₂ + 1) = Nat.floor (timeSlice t₂) + 1 := by
    rw [Nat.floor_add_one zero_le]
  rw [hfl2, floor_timeSlice t₂] at hfl
  omega

/-- Key exactness theorem for time-slicing: for all `t₁ ≤ t₂`, every comparison operator `op`, and
every `d : ℕ`, `timeSlice t₂ - timeSlice t₁ op (2 * d)` holds iff `t₂ - t₁ op d`. -/
theorem timeSlice_eval_sub_iff (op : CompOp) (d : ℕ) {t₁ t₂ : ℝ≥0} (h : t₁ ≤ t₂) :
    op.eval (timeSlice t₂ - timeSlice t₁) (2 * d) ↔ op.eval (t₂ - t₁) d := by
  have h12 : timeSlice t₁ ≤ timeSlice t₂ := timeSlice_strictMono.monotone h
  let n₁ := Nat.floor t₁
  let n₂ := Nat.floor t₂
  have hn : n₁ ≤ n₂ := Nat.floor_mono h
  have hle1 : (n₁ : ℝ≥0) ≤ t₁ := Nat.floor_le zero_le
  have hle2 : (n₂ : ℝ≥0) ≤ t₂ := Nat.floor_le zero_le
  have hlt1 : t₁ < (n₁ : ℝ≥0) + 1 := Nat.lt_floor_add_one t₁
  have hlt2 : t₂ < (n₂ : ℝ≥0) + 1 := Nat.lt_floor_add_one t₂
  let α₁ : ℝ := (t₁ : ℝ) - (n₁ : ℝ)
  let α₂ : ℝ := (t₂ : ℝ) - (n₂ : ℝ)
  have hα₁0 : 0 ≤ α₁ := sub_nonneg.mpr (by exact_mod_cast hle1)
  have hα₁1 : α₁ < 1 := by
    have : (t₁ : ℝ) < (n₁ : ℝ) + 1 := by exact_mod_cast hlt1
    linarith
  have hα₂0 : 0 ≤ α₂ := sub_nonneg.mpr (by exact_mod_cast hle2)
  have hα₂1 : α₂ < 1 := by
    have : (t₂ : ℝ) < (n₂ : ℝ) + 1 := by exact_mod_cast hlt2
    linarith
  let k : ℕ := n₂ - n₁
  have hk_real : (n₂ : ℝ) - (n₁ : ℝ) = (k : ℝ) := by
    have : (n₂ : ℝ) = (n₁ : ℝ) + (k : ℝ) := by exact_mod_cast (Nat.add_sub_of_le hn).symm
    linarith
  have hdiff_orig : ((t₂ - t₁ : ℝ≥0) : ℝ) = (k : ℝ) + (α₂ - α₁) := by
    rw [NNReal.coe_sub h]
    dsimp only [α₁, α₂]
    linarith
  have hdiff_slice : ((timeSlice t₂ - timeSlice t₁ : ℝ≥0) : ℝ) = 2 * (k : ℝ) + (α₂ - α₁) := by
    rw [NNReal.coe_sub h12]
    simp only [timeSlice, NNReal.coe_add, NNReal.coe_natCast, NNReal.coe_one]
    dsimp only [α₁, α₂]
    linarith
  have hd_cast : (((2 * d : ℕ) : ℝ≥0) : ℝ) = 2 * (d : ℝ) := by push_cast; ring
  cases op with
  | lt =>
    simp only [CompOp.eval_def, ← NNReal.coe_lt_coe, hdiff_slice, hdiff_orig, hd_cast,
      NNReal.coe_natCast]
    rcases lt_trichotomy k d with hlt | rfl | hgt
    · have h1 : (k : ℝ) + 1 ≤ (d : ℝ) := by exact_mod_cast hlt
      constructor <;> intro _ <;> linarith
    · constructor <;> intro _ <;> linarith
    · have h1 : (d : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hgt
      constructor <;> intro _ <;> linarith
  | le =>
    simp only [CompOp.eval_def, ← NNReal.coe_le_coe, hdiff_slice, hdiff_orig, hd_cast,
      NNReal.coe_natCast]
    rcases lt_trichotomy k d with hlt | rfl | hgt
    · have h1 : (k : ℝ) + 1 ≤ (d : ℝ) := by exact_mod_cast hlt
      constructor <;> intro _ <;> linarith
    · constructor <;> intro _ <;> linarith
    · have h1 : (d : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hgt
      constructor <;> intro _ <;> linarith
  | eq =>
    simp only [CompOp.eval_def, ← NNReal.coe_inj, hdiff_slice, hdiff_orig, hd_cast,
      NNReal.coe_natCast]
    rcases lt_trichotomy k d with hlt | rfl | hgt
    · have h1 : (k : ℝ) + 1 ≤ (d : ℝ) := by exact_mod_cast hlt
      constructor <;> intro _ <;> linarith
    · constructor <;> intro _ <;> linarith
    · have h1 : (d : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hgt
      constructor <;> intro _ <;> linarith
  | ge =>
    simp only [CompOp.eval_def, ← NNReal.coe_le_coe, hdiff_slice, hdiff_orig, hd_cast,
      NNReal.coe_natCast]
    rcases lt_trichotomy k d with hlt | rfl | hgt
    · have h1 : (k : ℝ) + 1 ≤ (d : ℝ) := by exact_mod_cast hlt
      constructor <;> intro _ <;> linarith
    · constructor <;> intro _ <;> linarith
    · have h1 : (d : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hgt
      constructor <;> intro _ <;> linarith
  | gt =>
    simp only [CompOp.eval_def, ← NNReal.coe_lt_coe, hdiff_slice, hdiff_orig, hd_cast,
      NNReal.coe_natCast]
    rcases lt_trichotomy k d with hlt | rfl | hgt
    · have h1 : (k : ℝ) + 1 ≤ (d : ℝ) := by exact_mod_cast hlt
      constructor <;> intro _ <;> linarith
    · constructor <;> intro _ <;> linarith
    · have h1 : (d : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hgt
      constructor <;> intro _ <;> linarith

/-- Rescale a sequential strategy `σ` onto odd intervals `[2n + 1, 2n + 2)`. -/
@[expose] def rescaleStrategy {Act : Type*} (σ : SequentialStrategy Act) :
    SequentialStrategy Act where
  atNat m := if m % 2 = 1 then σ.atNat ((m - 1) / 2) else ∅
  atOpen m := if m % 2 = 1 then σ.atOpen ((m - 1) / 2) else [∅]
  atOpen_nonempty m := by
    split_ifs
    · exact σ.atOpen_nonempty _
    · simp

/-- Extract the underlying strategy on `[n, n + 1)` from a strategy on odd intervals
`[2n + 1, 2n + 2)`. -/
@[expose] def unscaleStrategy {Act : Type*} (σ' : SequentialStrategy Act) :
    SequentialStrategy Act where
  atNat n := σ'.atNat (2 * n + 1)
  atOpen n := σ'.atOpen (2 * n + 1)
  atOpen_nonempty n := σ'.atOpen_nonempty (2 * n + 1)

theorem unscaleStrategy_rescaleStrategy {Act : Type*} (σ : SequentialStrategy Act) :
    unscaleStrategy (rescaleStrategy σ) = σ := by
  cases σ
  simp only [unscaleStrategy, rescaleStrategy]
  congr 1 <;> funext n <;> simp [show (2 * n + 1) % 2 = 1 by omega]

theorem timeSlice_def (t : ℝ≥0) : timeSlice t = (Nat.floor t : ℝ≥0) + t + 1 := rfl

theorem timeUnslice_def (t' : ℝ≥0) :
    timeUnslice t' = (((Nat.floor t' - 1) / 2 : ℕ) : ℝ≥0) + (t' - (Nat.floor t' : ℝ≥0)) := rfl

theorem unscaleStrategy_def {Act : Type*} (σ' : SequentialStrategy Act) :
    unscaleStrategy σ' =
      { atNat := fun n ↦ σ'.atNat (2 * n + 1)
        atOpen := fun n ↦ σ'.atOpen (2 * n + 1)
        atOpen_nonempty := fun n ↦ σ'.atOpen_nonempty (2 * n + 1) } := rfl

end Papers.arxiv_2610_15478
