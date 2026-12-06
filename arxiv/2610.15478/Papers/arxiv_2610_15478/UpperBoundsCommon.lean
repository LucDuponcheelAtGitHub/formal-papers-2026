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

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
public import Papers.arxiv_2610_15478.RegionBisim
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryOrder
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Eq
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Max
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeLoops
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Flat Polynomial-Time Region-Graph Infrastructure for Upper Bounds

This module provides the shared encoding-size bounds and flat unary-list mirrors of the
region-graph operators from `RegionGraph.lean` and `RegionBisim.lean`, certified via
`Turing.MultiTapeTM.ComputableInPolyTime`:

1. **Exponential size bounds**: for every `A : ConcreteTA` with encoding length
   `m := (encConcreteTA A).length`, we prove `A.maxConst < 2 ^ m`,
   `2 ^ A.numActions ≤ 2 ^ padExp m`, and `stateCount A ≤ 2 ^ padExp m`, where
   `padExp m := 3 * (m + 1) ^ 2`.
2. **Unary-capped parameter bundle (`FlatParams`)**: given `(A, padLen)` with `padLen` in unary,
   `mkFlatParams A padLen` computes capped unary copies of `A.maxConst`, `(C + 2) ^ (C + 1)`,
   `regionCount`, `stateCount A`, and `2 ^ A.numActions` in polynomial time via
   `ComputableInPolyTime.binary_min_unary'`, matching exact values whenever
   `padLen ≥ 2 ^ padExp (encConcreteTA A).length`.
3. **Flat region-graph operators**: polynomial-time computable mirrors of `discreteEdge`,
   `enterOpen`, `openDelayEdge`, `advancePos`, `leaveOpen`, `closeDiscrete`, `closeOpen`,
   `hasPrivFinal`, `hasPubFinal`, and `isOpaqueSet` acting on flat `List Bool` bitvectors of
   length `P.S`, together with exact pointwise correspondence to `RegionGraph.lean`.
-/

open Turing.MultiTapeTM

public section

namespace Papers.arxiv_2610_15478

/-! ### Part 1: Encoding-size bounds and polynomial-time binary counters -/

/-- Exponent function `padExp m = 3 * (m + 1) ^ 2` bounding `log₂ (stateCount A)`,
`log₂ (2 ^ A.numActions)`, and `log₂ (A.maxConst)` in terms of `m = (encConcreteTA A).length`. -/
@[expose] def padExp (m : ℕ) : ℕ :=
  3 * (m + 1) ^ 2

@[fun_prop]
theorem computableInPolyTime_padExp : ComputableInPolyTime padExp encUnary encUnary := by
  unfold padExp
  fun_prop

theorem le_padExp (m : ℕ) : m ≤ padExp m := by
  dsimp only [padExp]; nlinarith

private lemma encList_elem_length_le {α : Type} (enc : α ↪ List Bool) {l : List α} {x : α}
    (hx : x ∈ l) : (enc x).length ≤ (encList enc l).length := by
  induction l with
  | nil => cases hx
  | cons a t ih =>
    simp only [encList_cons, List.length_append, length_frame]
    rcases List.mem_cons.mp hx with rfl | hmem
    · omega
    · have := ih hmem; omega

private lemma foldl_max_lt {α : Type*} (f : α → ℕ) (l : List α) {init B : ℕ}
    (hinit : init < B) (hl : ∀ x ∈ l, f x < B) :
    l.foldl (fun acc x ↦ max acc (f x)) init < B := by
  induction l generalizing init with
  | nil => exact hinit
  | cons a t ih =>
    exact ih (max_lt hinit (hl a (List.mem_cons_self ..)))
      (fun x hx ↦ hl x (List.mem_cons_of_mem _ hx))

private lemma length_encConcreteTA (A : ConcreteTA) :
    (encConcreteTA A).length =
      (encPair encUnary (encPair encUnary (encPair encUnary (encPair encUnary
        (encPair encUnaryList (encPair encUnaryList
          (encPair encConcreteInvList encConcreteEdgeList))))))
        (A.numActions, A.numLocs, A.numClocks, A.initLoc, A.privLocs, A.finalLocs,
          A.invariants, A.edges)).length := rfl

theorem numActions_le_encLength (A : ConcreteTA) : A.numActions ≤ (encConcreteTA A).length := by
  rw [length_encConcreteTA]; simp only [length_encPair, encUnary_apply, List.length_replicate];
    omega

theorem numLocs_le_encLength (A : ConcreteTA) : A.numLocs ≤ (encConcreteTA A).length := by
  rw [length_encConcreteTA]; simp only [length_encPair, encUnary_apply, List.length_replicate];
    omega

theorem numClocks_le_encLength (A : ConcreteTA) : A.numClocks ≤ (encConcreteTA A).length := by
  rw [length_encConcreteTA]; simp only [length_encPair, encUnary_apply, List.length_replicate];
    omega

private lemma nat_lt_two_pow_length_encNat (n : ℕ) : n < 2 ^ (encNat n).length := by
  have hlen : (encNat n).length = n.size := by
    simp only [encNat_apply, Nat.size_eq_bits_len]
  rw [hlen]
  exact Nat.lt_size_self n

private lemma atom_bound_lt_encAtom (a : ConcreteAtom) :
    a.bound < 2 ^ (encConcreteAtom a).length := by
  have h : (encConcreteAtom a).length =
      (encPair encUnary (encPair encCompOp encNat) (a.clock, a.op, a.bound)).length := rfl
  have hle : (encNat a.bound).length ≤ (encConcreteAtom a).length := by
    rw [h]; simp only [length_encPair]; omega
  exact lt_of_lt_of_le (nat_lt_two_pow_length_encNat a.bound)
    (Nat.pow_le_pow_right (by norm_num) hle)

theorem maxConst_lt_two_pow_encLength (A : ConcreteTA) :
    A.maxConst < 2 ^ (encConcreteTA A).length := by
  have hpos : 0 < 2 ^ (encConcreteTA A).length := Nat.pos_of_ne_zero (by positivity)
  have hinv_le : (encConcreteInvList A.invariants).length ≤ (encConcreteTA A).length := by
    rw [length_encConcreteTA]; simp only [length_encPair]; omega
  have hedge_le : (encConcreteEdgeList A.edges).length ≤ (encConcreteTA A).length := by
    rw [length_encConcreteTA]; simp only [length_encPair]; omega
  simp only [ConcreteTA.maxConst_def]
  refine max_lt ?_ ?_
  · refine foldl_max_lt atomsMaxConst A.invariants hpos fun inv hinv ↦ ?_
    refine foldl_max_lt ConcreteAtom.bound inv hpos fun a ha ↦ ?_
    have h1 : (encConcreteAtom a).length ≤ (encConcreteAtomList inv).length :=
      encList_elem_length_le encConcreteAtom ha
    have h2 : (encConcreteAtomList inv).length ≤ (encConcreteInvList A.invariants).length :=
      encList_elem_length_le encConcreteAtomList hinv
    exact lt_of_lt_of_le (atom_bound_lt_encAtom a)
      (Nat.pow_le_pow_right (by norm_num) (le_trans (le_trans h1 h2) hinv_le))
  · refine foldl_max_lt (fun e ↦ atomsMaxConst e.guard) A.edges hpos fun e he ↦ ?_
    refine foldl_max_lt ConcreteAtom.bound e.guard hpos fun a ha ↦ ?_
    have h1 : (encConcreteAtom a).length ≤ (encConcreteAtomList e.guard).length :=
      encList_elem_length_le encConcreteAtom ha
    have h2 : (encConcreteAtomList e.guard).length ≤ (encConcreteEdge e).length := by
      have h : (encConcreteEdge e).length =
          (encPair encUnary (encPair encConcreteAtomList
            (encPair encUnaryOption (encPair encUnaryList encUnary)))
            (e.src, e.guard, e.action, e.reset, e.dst)).length := rfl
      rw [h]; simp only [length_encPair]; omega
    have h3 : (encConcreteEdge e).length ≤ (encConcreteEdgeList A.edges).length :=
      encList_elem_length_le encConcreteEdge he
    exact lt_of_lt_of_le (atom_bound_lt_encAtom a)
      (Nat.pow_le_pow_right (by norm_num) (le_trans (le_trans (le_trans h1 h2) h3) hedge_le))

theorem stateCount_le_two_pow_padExp (A : ConcreteTA) :
    stateCount A ≤ 2 ^ padExp (encConcreteTA A).length := by
  set m := (encConcreteTA A).length
  have hL : A.numLocs ≤ m := numLocs_le_encLength A
  have hC : A.numClocks ≤ m := numClocks_le_encLength A
  have hK : A.maxConst < 2 ^ m := maxConst_lt_two_pow_encLength A
  have hK2 : A.maxConst + 2 ≤ 2 ^ (m + 1) := by
    have h1 : 1 ≤ 2 ^ m := Nat.one_le_two_pow
    rw [pow_succ']; omega
  have hC2 : A.numClocks + 2 ≤ 2 ^ (m + 1) := by
    have : m < 2 ^ m := Nat.lt_two_pow_self
    have h1 : 1 ≤ 2 ^ m := Nat.one_le_two_pow
    rw [pow_succ']; omega
  have h2L : 2 * A.numLocs ≤ 2 ^ (m + 1) := by
    have : m < 2 ^ m := Nat.lt_two_pow_self
    rw [pow_succ']; omega
  have hp1 : (A.maxConst + 2) ^ A.numClocks ≤ 2 ^ ((m + 1) * m) := by
    calc (A.maxConst + 2) ^ A.numClocks
        ≤ (2 ^ (m + 1)) ^ A.numClocks := Nat.pow_le_pow_left hK2 _
      _ = 2 ^ ((m + 1) * A.numClocks) := (pow_mul ..).symm
      _ ≤ 2 ^ ((m + 1) * m) := Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_left _ hC)
  have hp2 : (A.numClocks + 2) ^ (A.numClocks + 1) ≤ 2 ^ ((m + 1) * (m + 1)) := by
    calc (A.numClocks + 2) ^ (A.numClocks + 1)
        ≤ (2 ^ (m + 1)) ^ (A.numClocks + 1) := Nat.pow_le_pow_left hC2 _
      _ = 2 ^ ((m + 1) * (A.numClocks + 1)) := (pow_mul ..).symm
      _ ≤ 2 ^ ((m + 1) * (m + 1)) :=
          Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_left _ (Nat.succ_le_succ hC))
  have hexp : (m + 1) + ((m + 1) * m + (m + 1) * (m + 1)) ≤ padExp m := by
    dsimp only [padExp]; nlinarith
  calc stateCount A
      = 2 * A.numLocs * ((A.maxConst + 2) ^ A.numClocks *
          (A.numClocks + 2) ^ (A.numClocks + 1)) := rfl
    _ ≤ 2 ^ (m + 1) * (2 ^ ((m + 1) * m) * 2 ^ ((m + 1) * (m + 1))) :=
        Nat.mul_le_mul h2L (Nat.mul_le_mul hp1 hp2)
    _ = 2 ^ ((m + 1) + ((m + 1) * m + (m + 1) * (m + 1))) := by rw [← pow_add, ← pow_add]
    _ ≤ 2 ^ padExp m := Nat.pow_le_pow_right (by norm_num) hexp

theorem two_pow_numActions_le_two_pow_padExp (A : ConcreteTA) :
    2 ^ A.numActions ≤ 2 ^ padExp (encConcreteTA A).length :=
  Nat.pow_le_pow_right (by norm_num) (le_trans (numActions_le_encLength A) (le_padExp _))

/-! ### Polynomial-time computability of `maxConst`, `regionCount`, `stateCount` in binary -/

private lemma binary_max_polyTime :
    ComputableInPolyTime (fun p : ℕ × ℕ ↦ max p.1 p.2) (encPair encNat encNat) encNat := by
  have h : (fun p : ℕ × ℕ ↦ max p.1 p.2) = fun p ↦ if decide (p.1 ≤ p.2) then p.2 else p.1 := by
    funext ⟨a, b⟩
    by_cases hab : a ≤ b
    · simp [hab]
    · simp [hab, max_eq_left (le_of_not_ge hab)]
  rw [h]; fun_prop

private lemma binary_foldl_max_polyTime {α : Type} {encA : α ↪ List Bool}
    {f : α → ℕ} (hf : ComputableInPolyTime f encA encNat) :
    ComputableInPolyTime (fun l : List α ↦ l.foldl (fun acc x ↦ max acc (f x)) 0)
      (encList encA) encNat := by
  have hstep : ComputableInPolyTime (fun p : ℕ × α ↦ max p.1 (f p.2))
      (encPair encNat encA) encNat :=
    binary_max_polyTime.comp ((ComputableInPolyTime.fst encNat encA).prod
      (hf.comp (ComputableInPolyTime.snd encNat encA)))
  obtain ⟨c, d, hcd⟩ := hf.polyBounded_length.exists_le
  refine ComputableInPolyTime.foldl' (encA := encA) (encB := encNat) (encL := encList encA)
    (list := id) (init := fun _ ↦ 0) (step := fun acc x ↦ max acc (f x))
    (ComputableInPolyTime.id') (ComputableInPolyTime.const 0) hstep
    (B := fun l ↦ c * ((encList encA l).length + 1) ^ d + 1)
    (by
      refine ⟨fun n ↦ c * (n + 1) ^ d + 1, by fun_prop, fun _ ↦ le_rfl⟩)
    (fun l i _ ↦ ?_)
  have hlen : ∀ (xs : List α), (∀ x ∈ xs, x ∈ l) →
      (encNat (xs.foldl (fun acc x ↦ max acc (f x)) 0)).length ≤
        c * ((encList encA l).length + 1) ^ d + 1 := by
    intro xs hxs
    have hstep_le : ∀ (ys : List α) (init : ℕ),
        (encNat init).length ≤ c * ((encList encA l).length + 1) ^ d + 1 →
        (∀ x ∈ ys, x ∈ l) →
        (encNat (ys.foldl (fun acc x ↦ max acc (f x)) init)).length ≤
          c * ((encList encA l).length + 1) ^ d + 1 := by
      intro ys
      induction ys with
      | nil => intro init h _; exact h
      | cons a t ih =>
        intro init hinit hmem
        refine ih _ ?_ (fun x hx ↦ hmem x (List.mem_cons_of_mem _ hx))
        dsimp only
        by_cases hle : init ≤ f a
        · rw [max_eq_right hle]
          have hfa := hcd a
          have ha_le : (encA a).length ≤ (encList encA l).length :=
            encList_elem_length_le encA (hmem a (List.mem_cons_self ..))
          have hpow : ((encA a).length + 1) ^ d ≤ ((encList encA l).length + 1) ^ d :=
            Nat.pow_le_pow_left (Nat.succ_le_succ ha_le) d
          exact le_trans hfa (le_trans (Nat.mul_le_mul_left c hpow) (Nat.le_add_right _ 1))
        · rw [max_eq_left (le_of_not_ge hle)]; exact hinit
    exact hstep_le xs 0 (by simp) hxs
  exact hlen (l.take i) (fun x hx ↦ List.mem_of_mem_take hx)

@[fun_prop]
theorem computableInPolyTime_atomsMaxConst :
    ComputableInPolyTime atomsMaxConst encConcreteAtomList encNat :=
  binary_foldl_max_polyTime (by fun_prop)

@[fun_prop]
theorem computableInPolyTime_maxConst :
    ComputableInPolyTime ConcreteTA.maxConst encConcreteTA encNat := by
  have h1 : ComputableInPolyTime
      (fun A : ConcreteTA ↦ A.invariants.foldl (fun acc inv ↦ max acc (atomsMaxConst inv)) 0)
      encConcreteTA encNat :=
    (binary_foldl_max_polyTime computableInPolyTime_atomsMaxConst).comp (by fun_prop)
  have h2 : ComputableInPolyTime
      (fun A : ConcreteTA ↦ A.edges.foldl (fun acc e ↦ max acc (atomsMaxConst e.guard)) 0)
      encConcreteTA encNat :=
    (binary_foldl_max_polyTime (computableInPolyTime_atomsMaxConst.comp (by fun_prop))).comp
      (by fun_prop)
  exact binary_max_polyTime.comp (h1.prod h2)

/-- Polynomial-time conversion from `encUnary` to `encNat` (iterating binary `+ 1`). -/
@[fun_prop]
theorem computableInPolyTime_unaryToBinary :
    ComputableInPolyTime (id : ℕ → ℕ) encUnary encNat := by
  have hstep : ComputableInPolyTime (fun x : ℕ ↦ x + 1) encNat encNat := by
    exact ComputableInPolyTime.binary_add' ComputableInPolyTime.id'
      (ComputableInPolyTime.const 1)
  have hiter_eq : ∀ k : ℕ, (fun x : ℕ ↦ x + 1)^[k] 0 = k := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply', ih]
  have hiter := ComputableInPolyTime.iterate (encIn := encUnary) (encState := encNat)
    (count := id) (init := fun _ ↦ 0) (step := fun x ↦ x + 1)
    ComputableInPolyTime.id' (ComputableInPolyTime.const 0) hstep
    (bound := fun n ↦ n + 1)
    ⟨fun n ↦ n + 1, by fun_prop, fun n ↦ by simp⟩
    (fun n i hi ↦ by
      rw [hiter_eq i, encNat_apply, Nat.size_eq_bits_len]
      have hsz : i.size ≤ i := Nat.size_le_self i
      dsimp only [id] at hi
      omega)
  refine hiter.of_enc_eq fun n ↦ ?_
  dsimp only [id]
  rw [hiter_eq n]

@[fun_prop]
theorem computableInPolyTime_fracMod :
    ComputableInPolyTime (fun A : ConcreteTA ↦ (A.numClocks + 2) ^ (A.numClocks + 1))
      encConcreteTA encNat := by
  have hbase : ComputableInPolyTime (fun A : ConcreteTA ↦ A.numClocks + 2) encConcreteTA encNat :=
    computableInPolyTime_unaryToBinary.comp (by fun_prop)
  exact ComputableInPolyTime.binary_pow' hbase (by fun_prop)

@[fun_prop]
theorem computableInPolyTime_regionCount :
    ComputableInPolyTime (fun A : ConcreteTA ↦ regionCount A.maxConst A.numClocks)
      encConcreteTA encNat := by
  simp only [regionCount_def]
  have hK2 : ComputableInPolyTime (fun A : ConcreteTA ↦ A.maxConst + 2) encConcreteTA encNat :=
    ComputableInPolyTime.binary_add' computableInPolyTime_maxConst (ComputableInPolyTime.const 2)
  have hp1 : ComputableInPolyTime (fun A : ConcreteTA ↦ (A.maxConst + 2) ^ A.numClocks)
      encConcreteTA encNat :=
    ComputableInPolyTime.binary_pow' hK2 (by fun_prop)
  exact ComputableInPolyTime.binary_mul' hp1 computableInPolyTime_fracMod

@[fun_prop]
theorem computableInPolyTime_stateCount :
    ComputableInPolyTime stateCount encConcreteTA encNat := by
  change ComputableInPolyTime (fun A : ConcreteTA ↦ stateCount A) encConcreteTA encNat
  simp only [stateCount_def]
  have h2L : ComputableInPolyTime (fun A : ConcreteTA ↦ 2 * A.numLocs) encConcreteTA encNat :=
    computableInPolyTime_unaryToBinary.comp (by fun_prop)
  exact ComputableInPolyTime.binary_mul' h2L computableInPolyTime_regionCount

@[fun_prop]
theorem computableInPolyTime_twoPowActions :
    ComputableInPolyTime (fun A : ConcreteTA ↦ 2 ^ A.numActions) encConcreteTA encNat :=
  ComputableInPolyTime.binary_pow' (ComputableInPolyTime.const 2) (by fun_prop)

/-! ### Part 2: Unary-capped parameter bundle `FlatParams` -/

/-- Bundle carrying a `ConcreteTA` together with unary-capped copies of its exponential region-graph
parameters (`maxConst`, `(C + 2) ^ (C + 1)`, `regionCount`, `stateCount`, `2 ^ numActions`). -/
structure FlatParams where
  /-- Underlying concrete timed automaton. -/
  ta : ConcreteTA
  /-- Unary-capped `ta.maxConst`. -/
  K : ℕ
  /-- Unary-capped `(ta.numClocks + 2) ^ (ta.numClocks + 1)`. -/
  F : ℕ
  /-- Unary-capped `regionCount ta.maxConst ta.numClocks`. -/
  R : ℕ
  /-- Unary-capped `stateCount ta`. -/
  S : ℕ
  /-- Unary-capped `2 ^ ta.numActions`. -/
  M : ℕ
  deriving DecidableEq

/-- Bitstring encoding of `FlatParams`: `ta` via `encConcreteTA`, all five size bounds in unary. -/
enc_structure encFlatParams : FlatParams where
  ta : encConcreteTA,
  K : encUnary,
  F : encUnary,
  R : encUnary,
  S : encUnary,
  M : encUnary

/-- Construct `FlatParams` by capping every exponential parameter of `A` at `padLen` (in unary). -/
@[expose] def mkFlatParams (A : ConcreteTA) (padLen : ℕ) : FlatParams :=
  { ta := A
    K := min padLen A.maxConst
    F := min padLen ((A.numClocks + 2) ^ (A.numClocks + 1))
    R := min padLen (regionCount A.maxConst A.numClocks)
    S := min padLen (stateCount A)
    M := min padLen (2 ^ A.numActions) }

@[fun_prop]
theorem computableInPolyTime_mkFlatParams :
    ComputableInPolyTime (fun p : ConcreteTA × ℕ ↦ mkFlatParams p.1 p.2)
      (encPair encConcreteTA encUnary) encFlatParams := by
  unfold mkFlatParams
  have hA : ComputableInPolyTime (Prod.fst : ConcreteTA × ℕ → ConcreteTA)
      (encPair encConcreteTA encUnary) encConcreteTA := ComputableInPolyTime.fst ..
  have hP : ComputableInPolyTime (Prod.snd : ConcreteTA × ℕ → ℕ)
      (encPair encConcreteTA encUnary) encUnary := ComputableInPolyTime.snd ..
  have hK := ComputableInPolyTime.binary_min_unary' hP (computableInPolyTime_maxConst.comp hA)
  have hF := ComputableInPolyTime.binary_min_unary' hP (computableInPolyTime_fracMod.comp hA)
  have hR := ComputableInPolyTime.binary_min_unary' hP (computableInPolyTime_regionCount.comp hA)
  have hS := ComputableInPolyTime.binary_min_unary' hP (computableInPolyTime_stateCount.comp hA)
  have hM := ComputableInPolyTime.binary_min_unary' hP (computableInPolyTime_twoPowActions.comp hA)
  fun_prop

/-- Exactness predicate: `P` is well-formed and all five unary caps match their true values. -/
@[expose] def FlatParams.Exact (P : FlatParams) : Prop :=
  P.ta.WellFormed ∧
  P.K = P.ta.maxConst ∧
  P.F = (P.ta.numClocks + 2) ^ (P.ta.numClocks + 1) ∧
  P.R = regionCount P.ta.maxConst P.ta.numClocks ∧
  P.S = stateCount P.ta ∧
  P.M = 2 ^ P.ta.numActions

theorem mkFlatParams_exact {A : ConcreteTA} (hw : A.WellFormed) {padLen : ℕ}
    (hpad : 2 ^ padExp (encConcreteTA A).length ≤ padLen) :
    (mkFlatParams A padLen).Exact := by
  have hL : 0 < A.numLocs := numLocs_pos_of_wellFormed hw
  have hS_le : stateCount A ≤ padLen := le_trans (stateCount_le_two_pow_padExp A) hpad
  have hR_le : regionCount A.maxConst A.numClocks ≤ stateCount A := by
    dsimp only [stateCount_def]
    exact Nat.le_mul_of_pos_left _ (by omega)
  have hF_le : (A.numClocks + 2) ^ (A.numClocks + 1) ≤ regionCount A.maxConst A.numClocks := by
    dsimp only [regionCount_def]
    exact Nat.le_mul_of_pos_left _ (Nat.pow_pos (by omega))
  have hK_le : A.maxConst ≤ padLen :=
    le_trans (le_trans (maxConst_lt_two_pow_encLength A).le
      (Nat.pow_le_pow_right (by norm_num) (le_padExp _))) hpad
  have hM_le : 2 ^ A.numActions ≤ padLen := le_trans (two_pow_numActions_le_two_pow_padExp A) hpad
  refine ⟨hw, Nat.min_eq_right hK_le, Nat.min_eq_right (le_trans (le_trans hF_le hR_le) hS_le),
    Nat.min_eq_right (le_trans hR_le hS_le), Nat.min_eq_right hS_le, Nat.min_eq_right hM_le⟩

/-! ### Part 3: Flat radix decoding/encoding and region operations -/

/-- Radix-decode a natural `x` into a list of `n` digits in base `B` (most-significant first,
matching `decodeFinFun B hB`). -/
@[expose] def flatDecodeFin (B n x : ℕ) : List ℕ :=
  ((fun st : ℕ × List ℕ ↦ (st.1 / B, (st.1 % B) :: st.2))^[n] (x, [])).2

/-- Radix-encode a list of digits in base `B` (matching `encodeFinFun B`). -/
@[expose] def flatEncodeFin (B : ℕ) (xs : List ℕ) : ℕ :=
  xs.foldl (fun acc d ↦ acc * B + d) 0

private lemma flatDecodeFin_step_eq (B : ℕ) :
    ∀ (n x : ℕ) (acc : List ℕ),
      ((fun st : ℕ × List ℕ ↦ (st.1 / B, (st.1 % B) :: st.2))^[n] (x, acc)).2 =
        flatDecodeFin B n x ++ acc := by
  intro n
  induction n with
  | zero => intro x acc; simp [flatDecodeFin]
  | succ n ih =>
    intro x acc
    rw [Function.iterate_succ_apply, flatDecodeFin, Function.iterate_succ_apply]
    dsimp only
    rw [ih (x / B) ((x % B) :: acc), ih (x / B) [x % B], List.append_assoc, List.singleton_append]

private lemma flatDecodeFin_succ (B n x : ℕ) :
    flatDecodeFin B (n + 1) x = flatDecodeFin B n (x / B) ++ [x % B] := by
  rw [flatDecodeFin, Function.iterate_succ_apply]
  exact flatDecodeFin_step_eq B n (x / B) [x % B]

theorem flatDecodeFin_length (B n x : ℕ) : (flatDecodeFin B n x).length = n := by
  induction n generalizing x with
  | zero => simp [flatDecodeFin]
  | succ n ih => rw [flatDecodeFin_succ, List.length_append, ih]; simp

theorem flatDecodeFin_getD (B : ℕ) (hB : 0 < B) :
    ∀ {n : ℕ} (x : Fin (B ^ n)) (i : Fin n),
      (flatDecodeFin B n x.val).getD i.val 0 = (decodeFinFun B hB x i).val
  | 0, _, i => i.elim0
  | n + 1, x, i => by
    rw [flatDecodeFin_succ]
    let q : Fin (B ^ n) := ⟨x.val / B, by
      rw [Nat.div_lt_iff_lt_mul hB, ← Nat.pow_succ]; exact x.isLt⟩
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · dsimp only [decodeFinFun_zero, decodeFinFun_succ]
      rw [Fin.snoc_last]
      have hlen : (flatDecodeFin B n (x.val / B)).length = n := flatDecodeFin_length B n (x.val / B)
      simp only [Fin.val_last, List.getD_eq_getElem?_getD,
        List.getElem?_append_right (le_of_eq hlen), hlen, Nat.sub_self, List.getElem?_cons_zero,
        Option.getD_some]
    · dsimp only [decodeFinFun_zero, decodeFinFun_succ]
      rw [Fin.snoc_castSucc]
      have hlen : (flatDecodeFin B n (x.val / B)).length = n := flatDecodeFin_length B n (x.val / B)
      have hlt : j.val < (flatDecodeFin B n (x.val / B)).length := by omega
      have hget : (flatDecodeFin B n (x.val / B) ++ [x.val % B]).getD j.val 0 =
          (flatDecodeFin B n (x.val / B)).getD j.val 0 := by
        simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hlt]
      simp only [Fin.val_castSucc]
      rw [hget]
      exact flatDecodeFin_getD B hB q j

theorem flatEncodeFin_eq_encodeFinFun (B : ℕ) :
    ∀ {n : ℕ} (f : Fin n → Fin B) (xs : List ℕ),
      xs.length = n → (∀ i : Fin n, xs.getD i.val 0 = (f i).val) →
      flatEncodeFin B xs = (encodeFinFun B f).val
  | 0, _, xs, hlen, _ => by
    cases xs with
    | nil => rfl
    | cons _ _ => simp at hlen
  | n + 1, f, xs, hlen, hget => by
    have hne : xs ≠ [] := by intro h; subst h; simp at hlen
    rcases List.eq_nil_or_concat xs with rfl | ⟨ys, last, rfl⟩
    · exact (hne rfl).elim
    rw [List.concat_eq_append] at hlen hget ⊢
    have hylen : ys.length = n := by simp at hlen; omega
    have hyget : ∀ i : Fin n, ys.getD i.val 0 = (f i.castSucc).val := by
      intro i
      have h1 := hget i.castSucc
      have hlt : i.val < ys.length := by omega
      simpa [List.getD_eq_getElem?_getD, List.getElem?_append_left hlt] using h1
    have hlast : last = (f (Fin.last n)).val := by
      have h1 := hget (Fin.last n)
      simpa [List.getD_eq_getElem?_getD, List.getElem?_append_right (le_of_eq hylen), hylen]
        using h1
    simp only [flatEncodeFin, List.foldl_append, List.foldl_cons, List.foldl_nil,
      encodeFinFun_succ_val]
    rw [← flatEncodeFin, flatEncodeFin_eq_encodeFinFun B (fun i ↦ f i.castSucc) ys hylen hyget,
      hlast]

/-- Flat unary list representation of `normalizeRank`. -/
@[expose] def flatNormalizeRank (raw : List ℕ) : List ℕ :=
  raw.map fun x ↦
    if decide (x = 0) then 0
    else 1 + (raw.filter fun y ↦ decide (0 < y) && decide (y < x)).length

theorem flatNormalizeRank_spec {C : ℕ} (f : Fin (C + 1) → ℕ) (raw : List ℕ)
    (hlen : raw.length = C + 1) (hget : ∀ i : Fin (C + 1), raw.getD i.val 0 = f i) :
    (flatNormalizeRank raw).length = C + 1 ∧
    ∀ i : Fin (C + 1), (flatNormalizeRank raw).getD i.val 0 = (normalizeRank f i).val := by
  refine ⟨by simp [flatNormalizeRank, hlen], fun i ↦ ?_⟩
  have hi_lt : i.val < raw.length := by omega
  have hraw_i : raw[i.val]'hi_lt = f i := by
    have := hget i
    simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi_lt] using this
  have hget_map : (flatNormalizeRank raw).getD i.val 0 =
      if decide (f i = 0) then 0
      else 1 + (raw.filter fun y ↦ decide (0 < y) && decide (y < f i)).length := by
    simp [flatNormalizeRank, List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_eq_getElem hi_lt, hraw_i]
  rw [hget_map, normalizeRank_val]
  by_cases h0 : f i = 0
  · simp [h0]
  · simp only [h0, decide_false, Bool.false_eq_true, ↓reduceIte]
    congr 1
    have hraw_eq : raw = (List.finRange (C + 1)).map f := by
      refine List.ext_getElem (by simp [hlen]) fun k hk1 hk2 ↦ ?_
      have hk_lt : k < C + 1 := by omega
      have := hget ⟨k, hk_lt⟩
      simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk1, Option.getD_some] at this
      simp [this]
    rw [hraw_eq, List.filter_map, List.length_map]
    have hcard : ∀ (p : Fin (C + 1) → Bool),
        ((List.finRange (C + 1)).filter p).length =
          (Finset.univ.filter fun j : Fin (C + 1) ↦ p j = true).card := by
      intro p
      rw [← List.toFinset_card_of_nodup ((List.nodup_finRange (C + 1)).filter p)]
      congr 1; ext j
      simp
    have hcomp : ((fun y ↦ decide (0 < y) && decide (y < f i)) ∘ f) =
        (fun j ↦ decide (0 < f j) && decide (f j < f i)) := rfl
    rw [hcomp, hcard]
    simp [Bool.and_eq_true]

/-- Flat mirror of `regionReset` on `(ip, fr)` lists. -/
@[expose] def flatRegionReset (C : ℕ) (ip fr res : List ℕ) : List ℕ × List ℕ :=
  let ip' := (List.range C).map fun c ↦ if res.contains c then 0 else ip.getD c 0
  let raw := (List.range (C + 1)).map fun i ↦
    if decide (i < C) then (if res.contains i then 0 else fr.getD i 0) else fr.getD i 0
  (ip', flatNormalizeRank raw)

/-- Flat mirror of `RegionCode.hasActiveZero`. -/
@[expose] def flatHasActiveZero (K C : ℕ) (ip fr : List ℕ) : Bool :=
  (List.range (C + 1)).any fun i ↦
    if decide (i < C) then decide (ip.getD i 0 ≤ K) && decide (fr.getD i 0 = 0)
    else decide (fr.getD i 0 = 0)

/-- Flat mirror of `RegionCode.maxFracRank`. -/
@[expose] def flatMaxFracRank (fr : List ℕ) : ℕ :=
  fr.foldl max 0

/-- Flat mirror of `timeSucc` on `(ip, fr)` lists. -/
@[expose] def flatTimeSucc (K C : ℕ) (ip fr : List ℕ) : List ℕ × List ℕ :=
  if flatHasActiveZero K C ip fr then
    let ip' := (List.range C).map fun c ↦
      if decide (ip.getD c 0 = K) then K + 1 else ip.getD c 0
    let raw := (List.range (C + 1)).map fun i ↦
      if decide (i < C) then
        if decide (K ≤ ip.getD i 0) then 0
        else if decide (fr.getD i 0 = 0) then 1
        else fr.getD i 0 + 1
      else
        if decide (fr.getD i 0 = 0) then 1 else fr.getD i 0 + 1
    (ip', flatNormalizeRank raw)
  else
    let M := flatMaxFracRank fr
    let ip' := (List.range C).map fun c ↦
      if decide (ip.getD c 0 < K) && decide (fr.getD c 0 = M) then ip.getD c 0 + 1
      else ip.getD c 0
    let raw := (List.range (C + 1)).map fun i ↦
      if decide (fr.getD i 0 = M) then 0 else fr.getD i 0
    (ip', flatNormalizeRank raw)

/-- Flat mirror of `tick`. -/
@[expose] def flatTick (K C : ℕ) (ip fr : List ℕ) : Bool :=
  (!flatHasActiveZero K C ip fr) && decide (fr.getD C 0 = flatMaxFracRank fr)

/-- Flat mirror of `regionAtomSat` for a `ConcreteAtom` (comparing unary `i` via `encNat` against
binary `a.bound`). -/
@[expose] def flatRegionAtomSat (K : ℕ) (ip fr : List ℕ) (a : ConcreteAtom) : Bool :=
  let i := ip.getD a.clock 0
  let f := fr.getD a.clock 0
  if decide (K < i) then
    match a.op with
    | .lt | .le | .eq => false
    | .ge | .gt => true
  else
    match a.op with
    | .lt => decide (i < a.bound)
    | .le => decide (i < a.bound) || (decide (i = a.bound) && decide (f = 0))
    | .eq => decide (i = a.bound) && decide (f = 0)
    | .ge => decide (a.bound ≤ i)
    | .gt => decide (a.bound < i) || (decide (a.bound = i) && decide (0 < f))

/-- Flat mirror of `regionConstraintSat` on a `List ConcreteAtom`. -/
@[expose] def flatRegionSat (K C : ℕ) (ip fr : List ℕ) (cs : List ConcreteAtom) : Bool :=
  cs.all fun a ↦ if decide (a.clock < C) then flatRegionAtomSat K ip fr a else true

/-- Decode a state index `idx < P.S` into `(sp, loc, ip, fr)`. -/
@[expose] def flatDecodeState (P : FlatParams) (idx : ℕ) : Bool × ℕ × List ℕ × List ℕ :=
  let L := P.ta.numLocs
  let sp := decide (idx / (L * P.R) ≠ 0)
  let rem := idx % (L * P.R)
  let loc := rem / P.R
  let r := rem % P.R
  let a := r / P.F
  let b := r % P.F
  (sp, loc, flatDecodeFin (P.K + 2) P.ta.numClocks a,
    flatDecodeFin (P.ta.numClocks + 2) (P.ta.numClocks + 1) b)

/-- Encode `(sp, loc, ip, fr)` back to a state index `< P.S`. -/
@[expose] def flatEncodeState (P : FlatParams) (sp : Bool) (loc : ℕ) (ip fr : List ℕ) : ℕ :=
  let a := flatEncodeFin (P.K + 2) ip
  let b := flatEncodeFin (P.ta.numClocks + 2) fr
  let r := a * P.F + b
  ((if sp then 1 else 0) * P.ta.numLocs + loc) * P.R + r

/-! ### Exact correspondence of flat region primitives with `Regions.lean` -/

/-- Relation stating that `(ip, fr)` faithfully encodes `r : RegionCode K C`. -/
@[expose] def FlatRegMatches {K C : ℕ} (r : RegionCode K C) (ip fr : List ℕ) : Prop :=
  ip.length = C ∧ fr.length = C + 1 ∧
  (∀ c : Fin C, ip.getD c.val 0 = (r.intPart c).val) ∧
  (∀ i : Fin (C + 1), fr.getD i.val 0 = (r.fracRank i).val)

theorem flatDecodeState_matches {P : FlatParams} (hP : P.Exact) (u : RegionState P.ta) :
    let d := flatDecodeState P (encodeState P.ta u).val
    d.1 = u.sp ∧ d.2.1 = u.loc.val ∧ FlatRegMatches u.reg d.2.2.1 d.2.2.2 := by
  obtain ⟨hw, hK, hF, hR, _, _⟩ := hP
  have hL := numLocs_pos_of_wellFormed hw
  have hR_pos : 0 < regionCount P.ta.maxConst P.ta.numClocks := regionCount_pos _ _
  have hF_pos : 0 < (P.ta.numClocks + 2) ^ (P.ta.numClocks + 1) := Nat.pow_pos (by omega)
  have hdec := decodeState_encodeState hL u
  dsimp only [flatDecodeState]
  rw [hK, hF, hR]
  have hidx_eq :
      (encodeState P.ta u).val / (P.ta.numLocs * regionCount P.ta.maxConst P.ta.numClocks) =
      if u.sp then 1 else 0 := by
    have hsp := congrArg RegionState.sp hdec
    dsimp only [decodeState_def] at hsp
    have hdiv_eq :
        (encodeState P.ta u).val / regionCount P.ta.maxConst P.ta.numClocks / P.ta.numLocs =
        (encodeState P.ta u).val / (P.ta.numLocs * regionCount P.ta.maxConst P.ta.numClocks) := by
      rw [Nat.div_div_eq_div_mul, Nat.mul_comm]
    have hne_iff : ((encodeState P.ta u).val /
        (P.ta.numLocs * regionCount P.ta.maxConst P.ta.numClocks) = 1) ↔ u.sp = true := by
      rw [← hdiv_eq]
      exact iff_of_eq (by simpa only [decide_eq_true_eq] using congrArg (· = true) hsp)
    have hlt2 : (encodeState P.ta u).val /
        (P.ta.numLocs * regionCount P.ta.maxConst P.ta.numClocks) < 2 := by
      rw [Nat.div_lt_iff_lt_mul (Nat.mul_pos hL hR_pos)]
      have := (encodeState P.ta u).isLt
      dsimp only [stateCount_def] at this; linarith
    cases hu : u.sp with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      have h0 : (encodeState P.ta u).val /
          (P.ta.numLocs * regionCount P.ta.maxConst P.ta.numClocks) ≠ 1 :=
        fun h ↦ by have := hne_iff.mp h; rw [hu] at this; cases this
      have hge0 := Nat.zero_le ((encodeState P.ta u).val /
          (P.ta.numLocs * regionCount P.ta.maxConst P.ta.numClocks))
      omega
    | true =>
      simp only [↓reduceIte]
      exact hne_iff.mpr hu
  have hloc_eq :
      ((encodeState P.ta u).val % (P.ta.numLocs * regionCount P.ta.maxConst P.ta.numClocks)) /
      regionCount P.ta.maxConst P.ta.numClocks = u.loc.val := by
    have := congrArg (fun s ↦ s.loc.val) hdec
    dsimp only [decodeState_def] at this
    have hdiv :
        ((encodeState P.ta u).val / regionCount P.ta.maxConst P.ta.numClocks) % P.ta.numLocs =
        ((encodeState P.ta u).val % (P.ta.numLocs * regionCount P.ta.maxConst P.ta.numClocks)) /
          regionCount P.ta.maxConst P.ta.numClocks := by
      rw [Nat.mod_mul_left_div_self]
    rw [← hdiv]; exact this
  have hr_eq :
      ((encodeState P.ta u).val % (P.ta.numLocs * regionCount P.ta.maxConst P.ta.numClocks)) %
      regionCount P.ta.maxConst P.ta.numClocks = (encodeRegion u.reg).val := by
    have hreg := congrArg RegionState.reg hdec
    dsimp only [decodeState_def] at hreg
    have hmod :
        ((encodeState P.ta u).val % (P.ta.numLocs * regionCount P.ta.maxConst P.ta.numClocks)) %
        regionCount P.ta.maxConst P.ta.numClocks =
        (encodeState P.ta u).val % regionCount P.ta.maxConst P.ta.numClocks :=
      Nat.mod_mod_of_dvd _ (dvd_mul_left _ _)
    rw [hmod]
    have h1 := congrArg (fun x ↦ (encodeRegion x).val) hreg
    rw [encodeRegion_decodeRegion] at h1
    exact h1
  refine ⟨?_, hloc_eq, flatDecodeFin_length .., flatDecodeFin_length .., ?_, ?_⟩
  · rw [hidx_eq]; cases u.sp <;> rfl
  · intro c
    rw [hr_eq]
    have hdecR := congrArg (fun x : RegionCode P.ta.maxConst P.ta.numClocks ↦ (x.intPart c).val)
      (decodeRegion_encodeRegion u.reg)
    dsimp only [decodeRegion_def] at hdecR
    rw [← hdecR]
    exact flatDecodeFin_getD (P.ta.maxConst + 2) (by omega)
      ⟨(encodeRegion u.reg).val / (P.ta.numClocks + 2) ^ (P.ta.numClocks + 1),
        by rw [Nat.div_lt_iff_lt_mul hF_pos]; exact (encodeRegion u.reg).isLt⟩ c
  · intro i
    rw [hr_eq]
    have hdecR := congrArg (fun x : RegionCode P.ta.maxConst P.ta.numClocks ↦ (x.fracRank i).val)
      (decodeRegion_encodeRegion u.reg)
    dsimp only [decodeRegion_def] at hdecR
    rw [← hdecR]
    exact flatDecodeFin_getD (P.ta.numClocks + 2) (by omega)
      ⟨(encodeRegion u.reg).val % (P.ta.numClocks + 2) ^ (P.ta.numClocks + 1),
        Nat.mod_lt _ hF_pos⟩ i

private lemma getD_map_range {α : Type*} (n : ℕ) (f : ℕ → α) (d : α) {i : ℕ} (hi : i < n) :
    ((List.range n).map f).getD i d = f i := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi]

theorem flatEncodeState_eq {P : FlatParams} (hP : P.Exact) (u : RegionState P.ta)
    {ip fr : List ℕ} (hm : FlatRegMatches u.reg ip fr) :
    flatEncodeState P u.sp u.loc.val ip fr = (encodeState P.ta u).val := by
  obtain ⟨_, hK, hF, hR, _, _⟩ := hP
  dsimp only [flatEncodeState, encodeState_val]
  rw [hK, hF, hR,
    flatEncodeFin_eq_encodeFinFun (P.ta.maxConst + 2) u.reg.intPart ip hm.1 hm.2.2.1,
    flatEncodeFin_eq_encodeFinFun (P.ta.numClocks + 2) u.reg.fracRank fr hm.2.1 hm.2.2.2]
  rfl

theorem flatHasActiveZero_eq {K C : ℕ} {r : RegionCode K C} {ip fr : List ℕ}
    (hm : FlatRegMatches r ip fr) :
    flatHasActiveZero K C ip fr = r.hasActiveZero := by
  apply Bool.eq_iff_iff.mpr
  simp only [flatHasActiveZero, RegionCode.hasActiveZero_def, List.any_eq_true, List.mem_range,
    List.mem_finRange, true_and]
  constructor
  · rintro ⟨i, hi, h⟩
    refine ⟨⟨i, hi⟩, ?_⟩
    dsimp only [RegionCode.isActiveZero_def]
    by_cases hc : i < C
    · simp only [hc, decide_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at h
      simp only [hc, ↓reduceDIte, decide_eq_true_eq]
      rw [← hm.2.2.1 ⟨i, hc⟩, ← hm.2.2.2 ⟨i, hi⟩]; exact h
    · simp only [hc, decide_false, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at h
      simp only [hc, ↓reduceDIte, decide_eq_true_eq]
      rw [← hm.2.2.2 ⟨i, hi⟩]; exact h
  · rintro ⟨i, h⟩
    refine ⟨i.val, i.isLt, ?_⟩
    dsimp only [RegionCode.isActiveZero_def] at h
    by_cases hc : i.val < C
    · simp only [hc, ↓reduceDIte, decide_eq_true_eq] at h
      simp only [hc, decide_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq]
      rw [hm.2.2.1 ⟨i.val, hc⟩, hm.2.2.2 i]; exact h
    · simp only [hc, ↓reduceDIte, decide_eq_true_eq] at h
      simp only [hc, decide_false, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq]
      rw [hm.2.2.2 i]; exact h

theorem flatMaxFracRank_eq {K C : ℕ} {r : RegionCode K C} {ip fr : List ℕ}
    (hm : FlatRegMatches r ip fr) :
    flatMaxFracRank fr = r.maxFracRank := by
  have hfr : fr = (List.finRange (C + 1)).map (fun i ↦ (r.fracRank i).val) := by
    refine List.ext_getElem (by simp [hm.2.1]) fun k hk1 hk2 ↦ ?_
    have hk : k < C + 1 := by rw [hm.2.1] at hk1; exact hk1
    have := hm.2.2.2 ⟨k, hk⟩
    simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk1, Option.getD_some] at this
    simp [this]
  simp only [flatMaxFracRank, RegionCode.maxFracRank_def, hfr, List.foldl_map]

theorem flatTick_eq {K C : ℕ} {r : RegionCode K C} {ip fr : List ℕ}
    (hm : FlatRegMatches r ip fr) :
    flatTick K C ip fr = tick r := by
  simp only [flatTick, tick_def, flatHasActiveZero_eq hm, flatMaxFracRank_eq hm]
  have hlast := hm.2.2.2 (Fin.last C)
  simp only [Fin.val_last] at hlast
  rw [hlast]

theorem flatRegionReset_matches {K C : ℕ} {r : RegionCode K C} {ip fr : List ℕ}
    (hm : FlatRegMatches r ip fr) (res : List ℕ) :
    let out := flatRegionReset C ip fr res
    FlatRegMatches (regionReset r (fun c ↦ res.contains c.val)) out.1 out.2 := by
  let rawFn : Fin (C + 1) → ℕ := fun i ↦
    if h : i.val < C then (if res.contains i.val then 0 else (r.fracRank i).val)
    else (r.fracRank i).val
  let rawList := (List.range (C + 1)).map fun i ↦
    if decide (i < C) then (if res.contains i then 0 else fr.getD i 0) else fr.getD i 0
  have hraw : rawList.length = C + 1 ∧ ∀ i : Fin (C + 1), rawList.getD i.val 0 = rawFn i := by
    refine ⟨by simp [rawList], fun i ↦ ?_⟩
    dsimp only [rawList, rawFn]
    rw [getD_map_range (C + 1) _ 0 i.isLt]
    by_cases h : i.val < C
    · simp only [h, decide_true, ↓reduceIte, ↓reduceDIte, hm.2.2.2 i]
    · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte, ↓reduceDIte, hm.2.2.2 i]
  have hnorm := flatNormalizeRank_spec rawFn rawList hraw.1 hraw.2
  refine ⟨by simp [flatRegionReset], hnorm.1, fun c ↦ ?_, hnorm.2⟩
  dsimp only [flatRegionReset, regionReset_def]
  rw [getD_map_range C _ 0 c.isLt, hm.2.2.1 c]
  split_ifs <;> rfl

theorem flatTimeSucc_matches {K C : ℕ} {r : RegionCode K C} {ip fr : List ℕ}
    (hm : FlatRegMatches r ip fr) :
    let out := flatTimeSucc K C ip fr
    FlatRegMatches (timeSucc r) out.1 out.2 := by
  dsimp only [flatTimeSucc, timeSucc_def]
  rw [flatHasActiveZero_eq hm]
  split_ifs with haz
  · let rawFn : Fin (C + 1) → ℕ := fun i ↦
      if h : i.val < C then
        if K ≤ (r.intPart ⟨i.val, h⟩).val then 0
        else if (r.fracRank i).val = 0 then 1
        else (r.fracRank i).val + 1
      else
        if (r.fracRank i).val = 0 then 1 else (r.fracRank i).val + 1
    let rawList := (List.range (C + 1)).map fun i ↦
      if decide (i < C) then
        if decide (K ≤ ip.getD i 0) then 0
        else if decide (fr.getD i 0 = 0) then 1
        else fr.getD i 0 + 1
      else
        if decide (fr.getD i 0 = 0) then 1 else fr.getD i 0 + 1
    have hraw : rawList.length = C + 1 ∧ ∀ i : Fin (C + 1), rawList.getD i.val 0 = rawFn i := by
      refine ⟨by simp [rawList], fun i ↦ ?_⟩
      dsimp only [rawList, rawFn]
      rw [getD_map_range (C + 1) _ 0 i.isLt]
      by_cases h : i.val < C
      · simp only [h, decide_true, ↓reduceIte, ↓reduceDIte, hm.2.2.1 ⟨i.val, h⟩, hm.2.2.2 i,
          decide_eq_true_eq]
      · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte, ↓reduceDIte, hm.2.2.2 i,
          decide_eq_true_eq]
    have hnorm := flatNormalizeRank_spec rawFn rawList hraw.1 hraw.2
    refine ⟨by simp, hnorm.1, fun c ↦ ?_, hnorm.2⟩
    rw [getD_map_range C _ 0 c.isLt, hm.2.2.1 c]
    by_cases h : (r.intPart c).val = K
    · simp [h]
    · simp [h]
  · let M := r.maxFracRank
    have hM : flatMaxFracRank fr = M := flatMaxFracRank_eq hm
    let rawFn : Fin (C + 1) → ℕ := fun i ↦ if (r.fracRank i).val = M then 0 else (r.fracRank i).val
    let rawList := (List.range (C + 1)).map fun i ↦
      if decide (fr.getD i 0 = flatMaxFracRank fr) then 0 else fr.getD i 0
    have hraw : rawList.length = C + 1 ∧ ∀ i : Fin (C + 1), rawList.getD i.val 0 = rawFn i := by
      refine ⟨by simp [rawList], fun i ↦ ?_⟩
      dsimp only [rawList, rawFn]
      rw [getD_map_range (C + 1) _ 0 i.isLt, hM, hm.2.2.2 i]
      simp only [decide_eq_true_eq]
    have hnorm := flatNormalizeRank_spec rawFn rawList hraw.1 hraw.2
    refine ⟨by simp, hnorm.1, fun c ↦ ?_, hnorm.2⟩
    have hfr : fr.getD c.val 0 = (r.fracRank c.castSucc).val := hm.2.2.2 c.castSucc
    rw [getD_map_range C _ 0 c.isLt, hM, hm.2.2.1 c, hfr]
    by_cases hc : (r.intPart c).val < K ∧ (r.fracRank c.castSucc).val = M
    · simp [hc, M]
    · simp [hc, M]

theorem flatRegionSat_eq {K C : ℕ} {r : RegionCode K C} {ip fr : List ℕ}
    (hm : FlatRegMatches r ip fr) (cs : List ConcreteAtom) :
    flatRegionSat K C ip fr cs = regionConstraintSat K r (toConstraint C cs) := by
  have hatom : ∀ (c : Fin C) (op : CompOp) (b : ℕ),
      flatRegionAtomSat K ip fr ⟨c.val, op, b⟩ = regionAtomSat K r c op b := by
    intro c op b
    have hfr : fr.getD c.val 0 = (r.fracRank c.castSucc).val := hm.2.2.2 c.castSucc
    dsimp only [flatRegionAtomSat, regionAtomSat_def]
    rw [hm.2.2.1 c, hfr]
    by_cases hK : K < (r.intPart c).val
    · cases op <;> simp [hK]
    · cases op <;> simp [hK]
  apply Bool.eq_iff_iff.mpr
  simp only [flatRegionSat, regionConstraintSat_def, List.all_eq_true, mem_toConstraint_iff]
  constructor
  · rintro h a ⟨ca, hca, hclk, hop, hbd⟩
    have hca' := h ca hca
    have hlt : ca.clock < C := hclk ▸ a.clock.isLt
    simp only [hlt, decide_true, ↓reduceIte] at hca'
    have hca_eq : ca = ⟨a.clock.val, a.op, a.bound⟩ := by
      cases ca; simp only [ConcreteAtom.mk.injEq]; exact ⟨hclk, hop, hbd⟩
    rw [hca_eq, hatom] at hca'
    exact hca'
  · intro h ca hca
    by_cases hlt : ca.clock < C
    · simp only [hlt, decide_true, ↓reduceIte]
      have ha := h ⟨⟨ca.clock, hlt⟩, ca.op, ca.bound⟩ ⟨ca, hca, rfl, rfl, rfl⟩
      have hca_eq : ca = ⟨(⟨ca.clock, hlt⟩ : Fin C).val, ca.op, ca.bound⟩ := by cases ca; rfl
      rw [hca_eq, hatom]
      exact ha
    · simp [hlt]

/-! ### Part 4: Flat region-graph edges and set operators -/

/-- Flat mirror of `discreteEdge` using an action bitvector `B : List Bool` (`B.getD a false`). -/
@[expose] def flatDiscreteEdge (P : FlatParams) (B : List Bool) (uIdx vIdx : ℕ) : Bool :=
  let u := flatDecodeState P uIdx
  let v := flatDecodeState P vIdx
  (!P.ta.finalLocs.contains u.2.1) &&
  P.ta.edges.any fun ce ↦
    decide (ce.src = u.2.1) &&
    decide (ce.dst = v.2.1) &&
    (match ce.action with | none => true | some a => B.getD a false) &&
    flatRegionSat P.K P.ta.numClocks u.2.2.1 u.2.2.2 ce.guard &&
    (let res := flatRegionReset P.ta.numClocks u.2.2.1 u.2.2.2 ce.reset
     decide (vIdx = flatEncodeState P (u.1 || P.ta.privLocs.contains v.2.1) v.2.1 res.1 res.2)) &&
    flatRegionSat P.K P.ta.numClocks v.2.2.1 v.2.2.2 (P.ta.invariants.getD v.2.1 [])

/-- Flat mirror of `enterOpenEdge`. -/
@[expose] def flatEnterOpenEdge (P : FlatParams) (uIdx vIdx : ℕ) : Bool :=
  let u := flatDecodeState P uIdx
  let v := flatDecodeState P vIdx
  (!P.ta.finalLocs.contains u.2.1) &&
  decide (u.2.2.2.getD P.ta.numClocks 0 = 0) &&
  (let nxt := flatTimeSucc P.K P.ta.numClocks u.2.2.1 u.2.2.2
   decide (vIdx = flatEncodeState P u.1 u.2.1 nxt.1 nxt.2)) &&
  flatRegionSat P.K P.ta.numClocks v.2.2.1 v.2.2.2 (P.ta.invariants.getD v.2.1 [])

/-- Flat mirror of `openDelayEdge`. -/
@[expose] def flatOpenDelayEdge (P : FlatParams) (uIdx vIdx : ℕ) : Bool :=
  let u := flatDecodeState P uIdx
  let v := flatDecodeState P vIdx
  (!P.ta.finalLocs.contains u.2.1) &&
  (!decide (u.2.2.2.getD P.ta.numClocks 0 = 0)) &&
  (!flatTick P.K P.ta.numClocks u.2.2.1 u.2.2.2) &&
  (let nxt := flatTimeSucc P.K P.ta.numClocks u.2.2.1 u.2.2.2
   decide (vIdx = flatEncodeState P u.1 u.2.1 nxt.1 nxt.2)) &&
  flatRegionSat P.K P.ta.numClocks v.2.2.1 v.2.2.2 (P.ta.invariants.getD v.2.1 [])

/-- Flat mirror of `advancePosEdge`. -/
@[expose] def flatAdvancePosEdge (P : FlatParams) (uIdx vIdx : ℕ) : Bool :=
  let u := flatDecodeState P uIdx
  let v := flatDecodeState P vIdx
  (!P.ta.finalLocs.contains u.2.1) &&
  (!decide (u.2.2.2.getD P.ta.numClocks 0 = 0)) &&
  if flatHasActiveZero P.K P.ta.numClocks u.2.2.1 u.2.2.2 then
    (let nxt := flatTimeSucc P.K P.ta.numClocks u.2.2.1 u.2.2.2
     decide (vIdx = flatEncodeState P u.1 u.2.1 nxt.1 nxt.2)) &&
    flatRegionSat P.K P.ta.numClocks v.2.2.1 v.2.2.2 (P.ta.invariants.getD v.2.1 [])
  else
    decide (vIdx = uIdx)

/-- Flat mirror of `leaveOpenEdge`. -/
@[expose] def flatLeaveOpenEdge (P : FlatParams) (uIdx vIdx : ℕ) : Bool :=
  let u := flatDecodeState P uIdx
  let v := flatDecodeState P vIdx
  (!P.ta.finalLocs.contains u.2.1) &&
  (!decide (u.2.2.2.getD P.ta.numClocks 0 = 0)) &&
  flatTick P.K P.ta.numClocks u.2.2.1 u.2.2.2 &&
  (let nxt := flatTimeSucc P.K P.ta.numClocks u.2.2.1 u.2.2.2
   decide (vIdx = flatEncodeState P u.1 u.2.1 nxt.1 nxt.2)) &&
  flatRegionSat P.K P.ta.numClocks v.2.2.1 v.2.2.2 (P.ta.invariants.getD v.2.1 [])

/-- Flat one-step discrete closure on a bitvector `S : List Bool` of length `P.S`. -/
@[expose] def flatDiscreteStep (P : FlatParams) (B S : List Bool) : List Bool :=
  (List.range P.S).map fun v ↦
    S.getD v false || (List.range P.S).any fun u ↦ S.getD u false && flatDiscreteEdge P B u v

/-- Flat reflexive-transitive discrete closure (`P.S` iterations). -/
@[expose] def flatCloseDiscrete (P : FlatParams) (B S : List Bool) : List Bool :=
  (flatDiscreteStep P B)^[P.S] S

/-- Flat image under `enterOpenEdge`. -/
@[expose] def flatEnterOpen (P : FlatParams) (S : List Bool) : List Bool :=
  (List.range P.S).map fun v ↦
    (List.range P.S).any fun u ↦ S.getD u false && flatEnterOpenEdge P u v

/-- Flat one-step open-interval closure. -/
@[expose] def flatOpenStep (P : FlatParams) (B S : List Bool) : List Bool :=
  (List.range P.S).map fun v ↦
    S.getD v false ||
      (List.range P.S).any fun u ↦
        S.getD u false && (flatDiscreteEdge P B u v || flatOpenDelayEdge P u v)

/-- Flat full open-interval closure (`P.S` iterations). -/
@[expose] def flatCloseOpen (P : FlatParams) (B S : List Bool) : List Bool :=
  (flatOpenStep P B)^[P.S] S

/-- Flat image under `advancePosEdge`. -/
@[expose] def flatAdvancePos (P : FlatParams) (S : List Bool) : List Bool :=
  (List.range P.S).map fun v ↦
    (List.range P.S).any fun u ↦ S.getD u false && flatAdvancePosEdge P u v

/-- Flat image under `leaveOpenEdge`. -/
@[expose] def flatLeaveOpen (P : FlatParams) (S : List Bool) : List Bool :=
  (List.range P.S).map fun v ↦
    (List.range P.S).any fun u ↦ S.getD u false && flatLeaveOpenEdge P u v

/-- Flat mirror of `hasPrivFinal`. -/
@[expose] def flatHasPrivFinal (P : FlatParams) (S : List Bool) : Bool :=
  (List.range P.S).any fun u ↦
    let d := flatDecodeState P u
    S.getD u false && d.1 && P.ta.finalLocs.contains d.2.1

/-- Flat mirror of `hasPubFinal`. -/
@[expose] def flatHasPubFinal (P : FlatParams) (S : List Bool) : Bool :=
  (List.range P.S).any fun u ↦
    let d := flatDecodeState P u
    S.getD u false && (!d.1) && P.ta.finalLocs.contains d.2.1

/-- Flat mirror of `isOpaqueSet`. -/
@[expose] def flatIsOpaqueSet (P : FlatParams) (S : List Bool) : Bool :=
  (!flatHasPrivFinal P S) || flatHasPubFinal P S

/-- Initial region-state index `encodeState A (initRegionState A hw)`. -/
@[expose] def flatInitIdx (P : FlatParams) : ℕ :=
  ((if P.ta.privLocs.contains P.ta.initLoc then 1 else 0) * P.ta.numLocs + P.ta.initLoc) * P.R

/-- Initial singleton bitvector `{flatInitIdx P}` of length `P.S`. -/
@[expose] def flatInitVec (P : FlatParams) : List Bool :=
  (List.range P.S).map fun i ↦ decide (i = flatInitIdx P)

/-! ### Exact correspondence of flat edge and set operators with `RegionGraph.lean` -/

/-- Bitvector `S : List Bool` faithfully encodes `Sfn : RegionState A → Bool`. -/
@[expose] def FlatVecMatches {A : ConcreteTA} (Sfn : RegionState A → Bool) (S : List Bool) : Prop :=
  S.length = stateCount A ∧ ∀ u : RegionState A, S.getD (encodeState A u).val false = Sfn u

/-- Helper: equality of encoded states iff equality of components. -/
private lemma encodeState_eq_iff {A : ConcreteTA} (hL : 0 < A.numLocs)
    (v w : RegionState A) :
    (encodeState A v).val = (encodeState A w).val ↔
      v.sp = w.sp ∧ v.loc = w.loc ∧ v.reg = w.reg := by
  constructor
  · intro heq
    have h1 : v = w := by
      have := congrArg (decodeState A hL) (Fin.ext heq)
      rwa [decodeState_encodeState hL, decodeState_encodeState hL] at this
    exact ⟨congrArg RegionState.sp h1, congrArg RegionState.loc h1, congrArg RegionState.reg h1⟩
  · rintro ⟨h1, h2, h3⟩; rw [RegionState.ext h1 h2 h3]

theorem flatDiscreteEdge_eq {P : FlatParams} (hP : P.Exact) (B : List Bool)
    (u v : RegionState P.ta) :
    flatDiscreteEdge P B (encodeState P.ta u).val (encodeState P.ta v).val =
      discreteEdge P.ta (fun a ↦ B.getD a false) u v := by
  have hu := flatDecodeState_matches hP u
  have hv := flatDecodeState_matches hP v
  have hL := numLocs_pos_of_wellFormed hP.1
  apply Bool.eq_iff_iff.mpr
  simp only [flatDiscreteEdge, discreteEdge_def, hu.1, hu.2.1, hv.2.1, Bool.and_eq_true,
    List.any_eq_true]
  refine and_congr_right fun _ ↦ exists_congr fun ce ↦ and_congr_right fun _ ↦ ?_
  have hact : (match ce.action with | none => true | some a => B.getD a false) =
      actionAllowed (fun a ↦ B.getD a false) ce.action := by cases ce.action <;> rfl
  have hgrd := flatRegionSat_eq hu.2.2 ce.guard
  have hinv := flatRegionSat_eq hv.2.2 (P.ta.invariants.getD v.loc.val [])
  have hres_m := flatRegionReset_matches hu.2.2 ce.reset
  have henc_eq : flatEncodeState P (u.sp || P.ta.privLocs.contains v.loc.val) v.loc.val
      (flatRegionReset P.ta.numClocks (flatDecodeState P (encodeState P.ta u).val).2.2.1
        (flatDecodeState P (encodeState P.ta u).val).2.2.2 ce.reset).1
      (flatRegionReset P.ta.numClocks (flatDecodeState P (encodeState P.ta u).val).2.2.1
        (flatDecodeState P (encodeState P.ta u).val).2.2.2 ce.reset).2 =
      (encodeState P.ta ⟨u.sp || P.ta.privLocs.contains v.loc.val, v.loc,
        regionReset u.reg (fun c ↦ ce.reset.contains c.val)⟩).val :=
    flatEncodeState_eq hP ⟨u.sp || P.ta.privLocs.contains v.loc.val, v.loc,
      regionReset u.reg (fun c ↦ ce.reset.contains c.val)⟩ hres_m
  rw [hP.2.1, hact, hgrd, hinv, henc_eq]
  have hfin_iff : (encodeState P.ta v).val =
      (encodeState P.ta ⟨u.sp || P.ta.privLocs.contains v.loc.val, v.loc,
        regionReset u.reg (fun c ↦ ce.reset.contains c.val)⟩).val ↔
      v.reg = regionReset u.reg (fun c ↦ ce.reset.contains c.val) ∧
      v.sp = (u.sp || P.ta.privLocs.contains v.loc.val) := by
    constructor
    · intro heq
      have hv_eq : v = ⟨u.sp || P.ta.privLocs.contains v.loc.val, v.loc,
          regionReset u.reg (fun c ↦ ce.reset.contains c.val)⟩ := by
        have := congrArg (decodeState P.ta hL) (Fin.ext heq)
        rwa [decodeState_encodeState hL, decodeState_encodeState hL] at this
      exact ⟨congrArg RegionState.reg hv_eq, congrArg RegionState.sp hv_eq⟩
    · rintro ⟨hreg, hsp⟩
      have hv_eq : v = ⟨u.sp || P.ta.privLocs.contains v.loc.val, v.loc,
          regionReset u.reg (fun c ↦ ce.reset.contains c.val)⟩ :=
        RegionState.ext hsp rfl hreg
      rw [hv_eq]
  simp only [decide_eq_true_eq, hfin_iff]
  tauto

private lemma flatEncodeState_timeSucc_eq {P : FlatParams} (hP : P.Exact) (u : RegionState P.ta) :
    let d := flatDecodeState P (encodeState P.ta u).val
    flatEncodeState P u.sp u.loc.val
      (flatTimeSucc P.ta.maxConst P.ta.numClocks d.2.2.1 d.2.2.2).1
      (flatTimeSucc P.ta.maxConst P.ta.numClocks d.2.2.1 d.2.2.2).2 =
      (encodeState P.ta ⟨u.sp, u.loc, timeSucc u.reg⟩).val :=
  flatEncodeState_eq hP ⟨u.sp, u.loc, timeSucc u.reg⟩
    (flatTimeSucc_matches (K := P.ta.maxConst) (flatDecodeState_matches hP u).2.2)

theorem flatEnterOpenEdge_eq {P : FlatParams} (hP : P.Exact) (u v : RegionState P.ta) :
    flatEnterOpenEdge P (encodeState P.ta u).val (encodeState P.ta v).val =
      enterOpenEdge P.ta u v := by
  have hu := flatDecodeState_matches hP u
  have hv := flatDecodeState_matches hP v
  have hL := numLocs_pos_of_wellFormed hP.1
  apply Bool.eq_iff_iff.mpr
  simp only [flatEnterOpenEdge, enterOpenEdge_def, hu.1, hu.2.1, hv.2.1, Bool.and_eq_true,
    decide_eq_true_eq]
  have hlast : (flatDecodeState P (encodeState P.ta u).val).2.2.2.getD P.ta.numClocks 0 =
      (u.reg.fracRank (Fin.last P.ta.numClocks)).val := by
    simpa [Fin.val_last] using hu.2.2.2.2.2 (Fin.last P.ta.numClocks)
  have henc_eq := flatEncodeState_timeSucc_eq hP u
  have hinv := flatRegionSat_eq hv.2.2 (P.ta.invariants.getD v.loc.val [])
  rw [hP.2.1, hlast, henc_eq, hinv, encodeState_eq_iff hL v ⟨u.sp, u.loc, timeSucc u.reg⟩]
  simp only [RegionCode.isInt_def, decide_eq_true_eq]; tauto

theorem flatOpenDelayEdge_eq {P : FlatParams} (hP : P.Exact) (u v : RegionState P.ta) :
    flatOpenDelayEdge P (encodeState P.ta u).val (encodeState P.ta v).val =
      openDelayEdge P.ta u v := by
  have hu := flatDecodeState_matches hP u
  have hv := flatDecodeState_matches hP v
  have hL := numLocs_pos_of_wellFormed hP.1
  apply Bool.eq_iff_iff.mpr
  simp only [flatOpenDelayEdge, openDelayEdge_def, hu.1, hu.2.1, hv.2.1, Bool.and_eq_true,
    Bool.not_eq_true', decide_eq_true_eq]
  have hlast : (flatDecodeState P (encodeState P.ta u).val).2.2.2.getD P.ta.numClocks 0 =
      (u.reg.fracRank (Fin.last P.ta.numClocks)).val := by
    simpa [Fin.val_last] using hu.2.2.2.2.2 (Fin.last P.ta.numClocks)
  have htk := flatTick_eq hu.2.2
  have henc_eq := flatEncodeState_timeSucc_eq hP u
  have hinv := flatRegionSat_eq hv.2.2 (P.ta.invariants.getD v.loc.val [])
  rw [hP.2.1, hlast, htk, henc_eq, hinv, encodeState_eq_iff hL v ⟨u.sp, u.loc, timeSucc u.reg⟩]
  simp only [RegionCode.isInt_def]; tauto

theorem flatAdvancePosEdge_eq {P : FlatParams} (hP : P.Exact) (u v : RegionState P.ta) :
    flatAdvancePosEdge P (encodeState P.ta u).val (encodeState P.ta v).val =
      advancePosEdge P.ta u v := by
  have hu := flatDecodeState_matches hP u
  have hv := flatDecodeState_matches hP v
  have hL := numLocs_pos_of_wellFormed hP.1
  apply Bool.eq_iff_iff.mpr
  simp only [flatAdvancePosEdge, advancePosEdge_def, hu.1, hu.2.1, hv.2.1]
  have hlast : (flatDecodeState P (encodeState P.ta u).val).2.2.2.getD P.ta.numClocks 0 =
      (u.reg.fracRank (Fin.last P.ta.numClocks)).val := by
    simpa [Fin.val_last] using hu.2.2.2.2.2 (Fin.last P.ta.numClocks)
  have haz := flatHasActiveZero_eq hu.2.2
  rw [hP.2.1, hlast, haz]
  split_ifs with h
  · have henc_eq := flatEncodeState_timeSucc_eq hP u
    have hinv := flatRegionSat_eq hv.2.2 (P.ta.invariants.getD v.loc.val [])
    rw [henc_eq, hinv]
    simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq,
      encodeState_eq_iff hL v ⟨u.sp, u.loc, timeSucc u.reg⟩, RegionCode.isInt_def]
    tauto
  · simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq,
      encodeState_eq_iff hL v u, RegionCode.isInt_def]
    tauto

theorem flatLeaveOpenEdge_eq {P : FlatParams} (hP : P.Exact) (u v : RegionState P.ta) :
    flatLeaveOpenEdge P (encodeState P.ta u).val (encodeState P.ta v).val =
      leaveOpenEdge P.ta u v := by
  have hu := flatDecodeState_matches hP u
  have hv := flatDecodeState_matches hP v
  have hL := numLocs_pos_of_wellFormed hP.1
  apply Bool.eq_iff_iff.mpr
  simp only [flatLeaveOpenEdge, leaveOpenEdge_def, hu.1, hu.2.1, hv.2.1, Bool.and_eq_true,
    Bool.not_eq_true', decide_eq_true_eq]
  have hlast : (flatDecodeState P (encodeState P.ta u).val).2.2.2.getD P.ta.numClocks 0 =
      (u.reg.fracRank (Fin.last P.ta.numClocks)).val := by
    simpa [Fin.val_last] using hu.2.2.2.2.2 (Fin.last P.ta.numClocks)
  have htk := flatTick_eq hu.2.2
  have henc_eq := flatEncodeState_timeSucc_eq hP u
  have hinv := flatRegionSat_eq hv.2.2 (P.ta.invariants.getD v.loc.val [])
  rw [hP.2.1, hlast, htk, henc_eq, hinv, encodeState_eq_iff hL v ⟨u.sp, u.loc, timeSucc u.reg⟩]
  simp only [RegionCode.isInt_def]; tauto

private lemma any_range_stateCount_iff {A : ConcreteTA} (hL : 0 < A.numLocs)
    (f : ℕ → Bool) (g : RegionState A → Bool)
    (hfg : ∀ u : RegionState A, f (encodeState A u).val = g u) :
    (List.range (stateCount A)).any f = (allStates A hL).any g := by
  apply Bool.eq_iff_iff.mpr
  simp only [List.any_eq_true, List.mem_range]
  constructor
  · rintro ⟨i, hi, hfi⟩
    refine ⟨decodeState A hL ⟨i, hi⟩, mem_allStates hL _, ?_⟩
    rw [← hfg, encodeState_decodeState hL]; exact hfi
  · rintro ⟨u, _, hgu⟩
    exact ⟨(encodeState A u).val, (encodeState A u).isLt, by rw [hfg]; exact hgu⟩

theorem flatDiscreteStep_matches {P : FlatParams} (hP : P.Exact) (B : List Bool)
    {Sfn : RegionState P.ta → Bool} {S : List Bool} (hS : FlatVecMatches Sfn S) :
    FlatVecMatches (discreteStep P.ta (numLocs_pos_of_wellFormed hP.1) (fun a ↦ B.getD a false) Sfn)
      (flatDiscreteStep P B S) := by
  have hL := numLocs_pos_of_wellFormed hP.1
  refine ⟨by simp [flatDiscreteStep, hP.2.2.2.2.1], fun v ↦ ?_⟩
  dsimp only [flatDiscreteStep, discreteStep_def]
  simp only [hP.2.2.2.2.1]
  rw [getD_map_range (stateCount P.ta) _ false (encodeState P.ta v).isLt, hS.2 v]
  congr 1
  exact any_range_stateCount_iff hL _ _ fun u ↦ by rw [hS.2 u, flatDiscreteEdge_eq hP B u v]

theorem flatCloseDiscrete_matches {P : FlatParams} (hP : P.Exact) (B : List Bool)
    {Sfn : RegionState P.ta → Bool} {S : List Bool} (hS : FlatVecMatches Sfn S) :
    FlatVecMatches
      (closeDiscrete P.ta (numLocs_pos_of_wellFormed hP.1) (fun a ↦ B.getD a false) Sfn)
      (flatCloseDiscrete P B S) := by
  dsimp only [flatCloseDiscrete, closeDiscrete_def]
  have hiter : ∀ k,
      FlatVecMatches ((discreteStep P.ta (numLocs_pos_of_wellFormed hP.1)
        (fun a ↦ B.getD a false))^[k] Sfn) ((flatDiscreteStep P B)^[k] S) := by
    intro k
    induction k with
    | zero => exact hS
    | succ k ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      exact flatDiscreteStep_matches hP B ih
  simpa only [hP.2.2.2.2.1] using hiter (stateCount P.ta)

theorem flatEnterOpen_matches {P : FlatParams} (hP : P.Exact)
    {Sfn : RegionState P.ta → Bool} {S : List Bool} (hS : FlatVecMatches Sfn S) :
    FlatVecMatches (enterOpen P.ta (numLocs_pos_of_wellFormed hP.1) Sfn) (flatEnterOpen P S) := by
  have hL := numLocs_pos_of_wellFormed hP.1
  refine ⟨by simp [flatEnterOpen, hP.2.2.2.2.1], fun v ↦ ?_⟩
  dsimp only [flatEnterOpen, enterOpen_def]
  simp only [hP.2.2.2.2.1]
  rw [getD_map_range (stateCount P.ta) _ false (encodeState P.ta v).isLt]
  exact any_range_stateCount_iff hL _ _ fun u ↦ by rw [hS.2 u, flatEnterOpenEdge_eq hP u v]

theorem flatOpenStep_matches {P : FlatParams} (hP : P.Exact) (B : List Bool)
    {Sfn : RegionState P.ta → Bool} {S : List Bool} (hS : FlatVecMatches Sfn S) :
    FlatVecMatches (openStep P.ta (numLocs_pos_of_wellFormed hP.1) (fun a ↦ B.getD a false) Sfn)
      (flatOpenStep P B S) := by
  have hL := numLocs_pos_of_wellFormed hP.1
  refine ⟨by simp [flatOpenStep, hP.2.2.2.2.1], fun v ↦ ?_⟩
  dsimp only [flatOpenStep, openStep_def]
  simp only [hP.2.2.2.2.1]
  rw [getD_map_range (stateCount P.ta) _ false (encodeState P.ta v).isLt, hS.2 v]
  congr 1
  exact any_range_stateCount_iff hL _ _ fun u ↦ by
    rw [hS.2 u, flatDiscreteEdge_eq hP B u v, flatOpenDelayEdge_eq hP u v]

theorem flatCloseOpen_matches {P : FlatParams} (hP : P.Exact) (B : List Bool)
    {Sfn : RegionState P.ta → Bool} {S : List Bool} (hS : FlatVecMatches Sfn S) :
    FlatVecMatches (closeOpen P.ta (numLocs_pos_of_wellFormed hP.1) (fun a ↦ B.getD a false) Sfn)
      (flatCloseOpen P B S) := by
  dsimp only [flatCloseOpen, closeOpen_def]
  have hiter : ∀ k,
      FlatVecMatches ((openStep P.ta (numLocs_pos_of_wellFormed hP.1)
        (fun a ↦ B.getD a false))^[k] Sfn) ((flatOpenStep P B)^[k] S) := by
    intro k
    induction k with
    | zero => exact hS
    | succ k ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      exact flatOpenStep_matches hP B ih
  simpa only [hP.2.2.2.2.1] using hiter (stateCount P.ta)

theorem flatAdvancePos_matches {P : FlatParams} (hP : P.Exact)
    {Sfn : RegionState P.ta → Bool} {S : List Bool} (hS : FlatVecMatches Sfn S) :
    FlatVecMatches (advancePos P.ta (numLocs_pos_of_wellFormed hP.1) Sfn) (flatAdvancePos P S) := by
  have hL := numLocs_pos_of_wellFormed hP.1
  refine ⟨by simp [flatAdvancePos, hP.2.2.2.2.1], fun v ↦ ?_⟩
  dsimp only [flatAdvancePos, advancePos_def]
  simp only [hP.2.2.2.2.1]
  rw [getD_map_range (stateCount P.ta) _ false (encodeState P.ta v).isLt]
  exact any_range_stateCount_iff hL _ _ fun u ↦ by rw [hS.2 u, flatAdvancePosEdge_eq hP u v]

theorem flatLeaveOpen_matches {P : FlatParams} (hP : P.Exact)
    {Sfn : RegionState P.ta → Bool} {S : List Bool} (hS : FlatVecMatches Sfn S) :
    FlatVecMatches (leaveOpen P.ta (numLocs_pos_of_wellFormed hP.1) Sfn) (flatLeaveOpen P S) := by
  have hL := numLocs_pos_of_wellFormed hP.1
  refine ⟨by simp [flatLeaveOpen, hP.2.2.2.2.1], fun v ↦ ?_⟩
  dsimp only [flatLeaveOpen, leaveOpen_def]
  simp only [hP.2.2.2.2.1]
  rw [getD_map_range (stateCount P.ta) _ false (encodeState P.ta v).isLt]
  exact any_range_stateCount_iff hL _ _ fun u ↦ by rw [hS.2 u, flatLeaveOpenEdge_eq hP u v]

theorem flatHasPrivFinal_eq {P : FlatParams} (hP : P.Exact)
    {Sfn : RegionState P.ta → Bool} {S : List Bool} (hS : FlatVecMatches Sfn S) :
    flatHasPrivFinal P S = hasPrivFinal P.ta (numLocs_pos_of_wellFormed hP.1) Sfn := by
  have hL := numLocs_pos_of_wellFormed hP.1
  simp only [flatHasPrivFinal, hP.2.2.2.2.1, hasPrivFinal_def]
  exact any_range_stateCount_iff hL _ _ fun u ↦ by
    have hu := flatDecodeState_matches hP u
    rw [hS.2 u, hu.1, hu.2.1]

theorem flatHasPubFinal_eq {P : FlatParams} (hP : P.Exact)
    {Sfn : RegionState P.ta → Bool} {S : List Bool} (hS : FlatVecMatches Sfn S) :
    flatHasPubFinal P S = hasPubFinal P.ta (numLocs_pos_of_wellFormed hP.1) Sfn := by
  have hL := numLocs_pos_of_wellFormed hP.1
  simp only [flatHasPubFinal, hP.2.2.2.2.1, hasPubFinal_def]
  exact any_range_stateCount_iff hL _ _ fun u ↦ by
    have hu := flatDecodeState_matches hP u
    rw [hS.2 u, hu.1, hu.2.1]

theorem flatIsOpaqueSet_eq {P : FlatParams} (hP : P.Exact)
    {Sfn : RegionState P.ta → Bool} {S : List Bool} (hS : FlatVecMatches Sfn S) :
    flatIsOpaqueSet P S = isOpaqueSet P.ta (numLocs_pos_of_wellFormed hP.1) Sfn := by
  simp only [flatIsOpaqueSet, isOpaqueSet_def, flatHasPrivFinal_eq hP hS, flatHasPubFinal_eq hP hS]

theorem flatInitIdx_eq {P : FlatParams} (hP : P.Exact) :
    flatInitIdx P = (encodeState P.ta (initRegionState P.ta hP.1)).val := by
  have hzero_enc : (encodeRegion (regionZero P.ta.maxConst P.ta.numClocks)).val = 0 := by
    have hfun0 : ∀ (B n : ℕ) (hB : 0 < B),
        (encodeFinFun B (fun _ : Fin n ↦ (⟨0, hB⟩ : Fin B))).val = 0 := by
      intro B n hB
      induction n with
      | zero => rfl
      | succ k ih => dsimp only [encodeFinFun_zero_val, encodeFinFun_succ_val]; rw [ih]; simp
    dsimp only [encodeRegion_val, regionZero_def]
    rw [hfun0 (P.ta.maxConst + 2) P.ta.numClocks (by omega),
      hfun0 (P.ta.numClocks + 2) (P.ta.numClocks + 1) (by omega)]
    simp
  simp only [flatInitIdx, encodeState_val, initRegionState_def, ConcreteTA.toTA_def, hP.2.2.2.1,
    hzero_enc, add_zero]

theorem flatInitVec_matches {P : FlatParams} (hP : P.Exact) :
    FlatVecMatches (initSet P.ta hP.1) (flatInitVec P) := by
  have hL := numLocs_pos_of_wellFormed hP.1
  refine ⟨by simp [flatInitVec, hP.2.2.2.2.1], fun u ↦ ?_⟩
  simp only [flatInitVec, hP.2.2.2.2.1, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_range (encodeState P.ta u).isLt, Option.map_some, Option.getD_some,
    flatInitIdx_eq hP, initSet_def]
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]
  constructor
  · intro heq
    have := congrArg (decodeState P.ta hL) (Fin.ext heq)
    rwa [decodeState_encodeState hL, decodeState_encodeState hL] at this
  · intro heq; rw [heq]

/-! ### Public characterization lemmas for cross-module rewriting -/

theorem padExp_def (m : ℕ) : padExp m = 3 * (m + 1) ^ 2 := rfl

theorem flatEncodeFin_def (B : ℕ) (xs : List ℕ) :
    flatEncodeFin B xs = xs.foldl (fun acc d ↦ acc * B + d) 0 := rfl

theorem flatNormalizeRank_def (raw : List ℕ) :
    flatNormalizeRank raw = raw.map fun x ↦ if decide (x = 0) then 0
      else 1 + (raw.filter fun y ↦ decide (0 < y) && decide (y < x)).length := rfl

theorem flatRegionReset_def (C : ℕ) (ip fr res : List ℕ) :
    flatRegionReset C ip fr res =
      ((List.range C).map (fun c ↦ if res.contains c then 0 else ip.getD c 0),
       flatNormalizeRank ((List.range (C + 1)).map fun i ↦
         if decide (i < C) then (if res.contains i then 0 else fr.getD i 0) else fr.getD i 0)) :=
  rfl

theorem flatHasActiveZero_def (K C : ℕ) (ip fr : List ℕ) :
    flatHasActiveZero K C ip fr =
      (List.range (C + 1)).any (fun i ↦
        if decide (i < C) then decide (ip.getD i 0 ≤ K) && decide (fr.getD i 0 = 0)
        else decide (fr.getD i 0 = 0)) := rfl

theorem flatTick_def (K C : ℕ) (ip fr : List ℕ) :
    flatTick K C ip fr =
      ((!flatHasActiveZero K C ip fr) && decide (fr.getD C 0 = flatMaxFracRank fr)) := rfl

theorem flatRegionAtomSat_def (K : ℕ) (ip fr : List ℕ) (a : ConcreteAtom) :
    flatRegionAtomSat K ip fr a =
      (let i := ip.getD a.clock 0; let f := fr.getD a.clock 0
       if decide (K < i) then match a.op with | .lt | .le | .eq => false | .ge | .gt => true
       else match a.op with
         | .lt => decide (i < a.bound)
         | .le => decide (i < a.bound) || (decide (i = a.bound) && decide (f = 0))
         | .eq => decide (i = a.bound) && decide (f = 0)
         | .ge => decide (a.bound ≤ i)
         | .gt => decide (a.bound < i) || (decide (a.bound = i) && decide (0 < f))) := rfl

theorem flatRegionSat_def (K C : ℕ) (ip fr : List ℕ) (cs : List ConcreteAtom) :
    flatRegionSat K C ip fr cs =
      cs.all (fun a ↦ if decide (a.clock < C) then flatRegionAtomSat K ip fr a else true) := rfl

theorem flatDecodeState_def (P : FlatParams) (idx : ℕ) :
    flatDecodeState P idx =
      (let L := P.ta.numLocs; let rem := idx % (L * P.R); let r := rem % P.R
       (decide (idx / (L * P.R) ≠ 0), rem / P.R,
        flatDecodeFin (P.K + 2) P.ta.numClocks (r / P.F),
        flatDecodeFin (P.ta.numClocks + 2) (P.ta.numClocks + 1) (r % P.F))) := rfl

theorem flatEncodeState_def (P : FlatParams) (sp : Bool) (loc : ℕ) (ip fr : List ℕ) :
    flatEncodeState P sp loc ip fr =
      ((if sp then 1 else 0) * P.ta.numLocs + loc) * P.R +
        (flatEncodeFin (P.K + 2) ip * P.F + flatEncodeFin (P.ta.numClocks + 2) fr) := rfl

theorem flatDiscreteEdge_def (P : FlatParams) (B : List Bool) (uIdx vIdx : ℕ) :
    flatDiscreteEdge P B uIdx vIdx =
      (let u := flatDecodeState P uIdx; let v := flatDecodeState P vIdx
       (!P.ta.finalLocs.contains u.2.1) && P.ta.edges.any fun ce ↦
         decide (ce.src = u.2.1) && decide (ce.dst = v.2.1) &&
         (match ce.action with | none => true | some a => B.getD a false) &&
         flatRegionSat P.K P.ta.numClocks u.2.2.1 u.2.2.2 ce.guard &&
         (let res := flatRegionReset P.ta.numClocks u.2.2.1 u.2.2.2 ce.reset
          decide (vIdx = flatEncodeState P (u.1 || P.ta.privLocs.contains v.2.1) v.2.1
            res.1 res.2)) &&
         flatRegionSat P.K P.ta.numClocks v.2.2.1 v.2.2.2 (P.ta.invariants.getD v.2.1 [])) := rfl

theorem flatEnterOpenEdge_def (P : FlatParams) (uIdx vIdx : ℕ) :
    flatEnterOpenEdge P uIdx vIdx =
      (let u := flatDecodeState P uIdx; let v := flatDecodeState P vIdx
       (!P.ta.finalLocs.contains u.2.1) && decide (u.2.2.2.getD P.ta.numClocks 0 = 0) &&
       (let nxt := flatTimeSucc P.K P.ta.numClocks u.2.2.1 u.2.2.2
        decide (vIdx = flatEncodeState P u.1 u.2.1 nxt.1 nxt.2)) &&
       flatRegionSat P.K P.ta.numClocks v.2.2.1 v.2.2.2 (P.ta.invariants.getD v.2.1 [])) := rfl

theorem flatOpenDelayEdge_def (P : FlatParams) (uIdx vIdx : ℕ) :
    flatOpenDelayEdge P uIdx vIdx =
      (let u := flatDecodeState P uIdx; let v := flatDecodeState P vIdx
       (!P.ta.finalLocs.contains u.2.1) && (!decide (u.2.2.2.getD P.ta.numClocks 0 = 0)) &&
       (!flatTick P.K P.ta.numClocks u.2.2.1 u.2.2.2) &&
       (let nxt := flatTimeSucc P.K P.ta.numClocks u.2.2.1 u.2.2.2
        decide (vIdx = flatEncodeState P u.1 u.2.1 nxt.1 nxt.2)) &&
       flatRegionSat P.K P.ta.numClocks v.2.2.1 v.2.2.2 (P.ta.invariants.getD v.2.1 [])) := rfl

theorem flatAdvancePosEdge_def (P : FlatParams) (uIdx vIdx : ℕ) :
    flatAdvancePosEdge P uIdx vIdx =
      (let u := flatDecodeState P uIdx; let v := flatDecodeState P vIdx
       (!P.ta.finalLocs.contains u.2.1) && (!decide (u.2.2.2.getD P.ta.numClocks 0 = 0)) &&
       if flatHasActiveZero P.K P.ta.numClocks u.2.2.1 u.2.2.2 then
         (let nxt := flatTimeSucc P.K P.ta.numClocks u.2.2.1 u.2.2.2
          decide (vIdx = flatEncodeState P u.1 u.2.1 nxt.1 nxt.2)) &&
         flatRegionSat P.K P.ta.numClocks v.2.2.1 v.2.2.2 (P.ta.invariants.getD v.2.1 [])
       else decide (vIdx = uIdx)) := rfl

theorem flatLeaveOpenEdge_def (P : FlatParams) (uIdx vIdx : ℕ) :
    flatLeaveOpenEdge P uIdx vIdx =
      (let u := flatDecodeState P uIdx; let v := flatDecodeState P vIdx
       (!P.ta.finalLocs.contains u.2.1) && (!decide (u.2.2.2.getD P.ta.numClocks 0 = 0)) &&
       flatTick P.K P.ta.numClocks u.2.2.1 u.2.2.2 &&
       (let nxt := flatTimeSucc P.K P.ta.numClocks u.2.2.1 u.2.2.2
        decide (vIdx = flatEncodeState P u.1 u.2.1 nxt.1 nxt.2)) &&
       flatRegionSat P.K P.ta.numClocks v.2.2.1 v.2.2.2 (P.ta.invariants.getD v.2.1 [])) := rfl

theorem flatDiscreteStep_def (P : FlatParams) (B S : List Bool) :
    flatDiscreteStep P B S = (List.range P.S).map fun v ↦
      S.getD v false || (List.range P.S).any fun u ↦ S.getD u false && flatDiscreteEdge P B u v :=
  rfl

theorem flatCloseDiscrete_def (P : FlatParams) (B S : List Bool) :
    flatCloseDiscrete P B S = (flatDiscreteStep P B)^[P.S] S := rfl

theorem flatEnterOpen_def (P : FlatParams) (S : List Bool) :
    flatEnterOpen P S = (List.range P.S).map fun v ↦
      (List.range P.S).any fun u ↦ S.getD u false && flatEnterOpenEdge P u v := rfl

theorem flatOpenStep_def (P : FlatParams) (B S : List Bool) :
    flatOpenStep P B S = (List.range P.S).map fun v ↦ S.getD v false ||
      (List.range P.S).any fun u ↦ S.getD u false &&
        (flatDiscreteEdge P B u v || flatOpenDelayEdge P u v) := rfl

theorem flatCloseOpen_def (P : FlatParams) (B S : List Bool) :
    flatCloseOpen P B S = (flatOpenStep P B)^[P.S] S := rfl

theorem flatAdvancePos_def (P : FlatParams) (S : List Bool) :
    flatAdvancePos P S = (List.range P.S).map fun v ↦
      (List.range P.S).any fun u ↦ S.getD u false && flatAdvancePosEdge P u v := rfl

theorem flatLeaveOpen_def (P : FlatParams) (S : List Bool) :
    flatLeaveOpen P S = (List.range P.S).map fun v ↦
      (List.range P.S).any fun u ↦ S.getD u false && flatLeaveOpenEdge P u v := rfl

theorem flatHasPrivFinal_def (P : FlatParams) (S : List Bool) :
    flatHasPrivFinal P S = (List.range P.S).any fun u ↦
      let d := flatDecodeState P u; S.getD u false && d.1 && P.ta.finalLocs.contains d.2.1 := rfl

theorem flatHasPubFinal_def (P : FlatParams) (S : List Bool) :
    flatHasPubFinal P S = (List.range P.S).any fun u ↦
      let d := flatDecodeState P u; S.getD u false && (!d.1) && P.ta.finalLocs.contains d.2.1 :=
  rfl

theorem flatIsOpaqueSet_def (P : FlatParams) (S : List Bool) :
    flatIsOpaqueSet P S = ((!flatHasPrivFinal P S) || flatHasPubFinal P S) := rfl

theorem flatInitIdx_def (P : FlatParams) :
    flatInitIdx P =
      ((if P.ta.privLocs.contains P.ta.initLoc then 1 else 0) * P.ta.numLocs + P.ta.initLoc) *
        P.R := rfl

theorem flatInitVec_def (P : FlatParams) :
    flatInitVec P = (List.range P.S).map fun i ↦ decide (i = flatInitIdx P) := rfl

end Papers.arxiv_2610_15478
