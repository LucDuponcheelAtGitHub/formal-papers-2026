module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antonio Lauerbach, Konstanty
   Junosza-Szaniawski, Marie Diana Sieper, Alexander Wolff, "The Parameterized Complexity of
   Coloring Mixed Graphs", arXiv:2604.15274, https://arxiv.org/abs/2604.15274. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO
public import Papers.arxiv_2604_15274.ComplexityDefs

import CslibFrontier.Computability.Machines.Turing.MultiTape.Combinators.ZipTransducer
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.FunPropLists
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.BinaryAddition
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.BinaryComparison
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.OCountedIteration
import CslibFrontier.Tactic.EncLen
import Mathlib.Data.List.GetD
import Mathlib.Data.Nat.Bits
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Streaming Bitvector Primitives for Treewidth Dynamic Programming (`arXiv:2604.15274`)

This module builds the encoded tree-decomposition carrier `MixedTreeDecompInstance` (coupled to
`PaperLib`'s `SimpleGraph.IsTreeDecompositionOfWidthLe`) and the linear-time streaming bitvector
primitives (`bvAnd`, `bvOrPad`, `bvFilterMask`, `bvAnyTrue`, `bvRepeat`, `bvSliceAt`,
`bvForgetAt`, `bvMoveToEndAt`, `bvReorderToTarget`) needed for the exact `O^*(k^{\mathrm{tw}})`
dynamic program of **Theorem 15** (`\label{thm:tw-algo-coloring}`, `paper.tex:753–766`), under
standard Lean axioms.

## Main definitions

* `Papers.«arxiv-2604.15274».MixedTreeDecompInstance`, `encMixedTreeDecompInstance`,
  `MixedTreeDecompInstance.treeGraph`, `MixedTreeDecompInstance.bagSet`,
  `MixedTreeDecompInstance.IsValidTreeDecomp`, `MixedTreeDecompInstance.canonBag`,
  `MixedTreeDecompInstance.bagWidth`: encoded tree decompositions and canonical width.
* `Papers.«arxiv-2604.15274».bvAnd`, `bvOrPad`, `bvFilterMask`, `bvAnyTrue`, `bvRepeat`,
  `bvSliceAt`, `bvForgetAt`, `bvMoveToEndAt`: streaming bitvector DP primitives.

## Main results

* `Papers.«arxiv-2604.15274».MixedTreeDecompInstance.bagWidth_le_of_isValidTreeDecomp`:
  valid width-`w` decompositions satisfy `x.bagWidth ≤ w`.
* `Papers.«arxiv-2604.15274».computableInO_bvAnd`, `computableInO_bvOrPad`,
  `computableInO_bvFilterMask`, `computableInO_bvRepeat`, `computableInO_bvSliceAt`,
  `computableInO_bvForgetAt`, `computableInO_bvMoveToEndAt`: linear-in-table-size `ComputableInO`
  certificates for all bitvector DP operations.
-/

public section

namespace Papers.arxiv_2604_15274

open Cslib.Complexity PaperLib Turing.MultiTapeTM

/-! ### 1. Encoded Tree Decomposition Carrier -/

/-- An encoded mixed-graph `k`-coloring instance accompanied by a tree decomposition whose nodes
are indexed by `Fin bags.length`, with undirected tree edges `treeEdges` and vertex bags `bags`. -/
@[ext]
structure MixedTreeDecompInstance where
  /-- The underlying encoded mixed graph. -/
  graph : MixedGraphInstance
  /-- Target number of colors `k`. -/
  k : ℕ
  /-- Undirected edges of the decomposition tree on `0, ..., bags.length - 1`. -/
  treeEdges : List (ℕ × ℕ)
  /-- List of bags; `bags.length` is the number of tree nodes. -/
  bags : List (List ℕ)
  deriving DecidableEq, Repr, Inhabited

/-- Canonical binary encoding of `MixedTreeDecompInstance`. -/
enc_structure encMixedTreeDecompInstance : MixedTreeDecompInstance where
  graph : encMixedGraphInstance,
  k : encNat,
  treeEdges : (encList (encPair encNat encNat)),
  bags : (encList (encList encNat))

attribute [scoped fun_prop] encMixedTreeDecompInstance_graph_polyTime
  encMixedTreeDecompInstance_k_polyTime encMixedTreeDecompInstance_treeEdges_polyTime
  encMixedTreeDecompInstance_bags_polyTime encMixedTreeDecompInstance_mk_polyTime

namespace MixedTreeDecompInstance

/-- Simple graph on `Fin x.bags.length` defined by `x.treeEdges`. -/
@[expose] def treeGraph (x : MixedTreeDecompInstance) : SimpleGraph (Fin x.bags.length) :=
  SimpleGraph.fromRel fun i j ↦ (i.1, j.1) ∈ x.treeEdges

theorem treeGraph_adj_iff (x : MixedTreeDecompInstance) (i j : Fin x.bags.length) :
    x.treeGraph.Adj i j ↔ i ≠ j ∧ ((i.1, j.1) ∈ x.treeEdges ∨ (j.1, i.1) ∈ x.treeEdges) := by
  simp [treeGraph, SimpleGraph.fromRel_adj]

/-- Bag at tree node `t` as a subset of declared vertices `{v // v ∈ x.graph.vertices}`. -/
@[expose] def bagSet (x : MixedTreeDecompInstance) (t : Fin x.bags.length) :
    Set {v // v ∈ x.graph.vertices} :=
  {v | v.1 ∈ x.bags.getD t.1 []}

@[simp]
theorem mem_bagSet_iff (x : MixedTreeDecompInstance) (t : Fin x.bags.length)
    (v : {w // w ∈ x.graph.vertices}) :
    v ∈ x.bagSet t ↔ v.1 ∈ x.bags.getD t.1 [] := Iff.rfl

/-- Validity predicate coupling `MixedTreeDecompInstance` to `PaperLib`'s canonical
`SimpleGraph.IsTreeDecompositionOfWidthLe`. -/
@[expose] def IsValidTreeDecomp (x : MixedTreeDecompInstance) (w : ℕ) : Prop :=
  x.graph.toMixedGraph.underlyingGraph.IsTreeDecompositionOfWidthLe x.treeGraph x.bagSet w

/-- Canonical deduplicated list of declared vertices in bag `t`. -/
@[expose] def canonBag (x : MixedTreeDecompInstance) (t : ℕ) : List ℕ :=
  ((x.bags.getD t []).filter fun v ↦ decide (v ∈ x.graph.vertices)).dedup

theorem canonBag_eq_nil_of_le (x : MixedTreeDecompInstance) {t : ℕ}
    (ht : x.bags.length ≤ t) : x.canonBag t = [] := by
  unfold canonBag
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none ht]
  rfl

/-- Maximum canonical bag size minus one (with `0` when all bags are empty). -/
@[expose] def bagWidth (x : MixedTreeDecompInstance) : ℕ :=
  ((List.range x.bags.length).map fun t ↦ (x.canonBag t).length).foldl max 0 - 1

theorem mem_canonBag_iff (x : MixedTreeDecompInstance) (t v : ℕ) :
    v ∈ x.canonBag t ↔ v ∈ x.bags.getD t [] ∧ v ∈ x.graph.vertices := by
  simp [canonBag]

theorem canonBag_nodup (x : MixedTreeDecompInstance) (t : ℕ) : (x.canonBag t).Nodup :=
  List.nodup_dedup _

theorem length_bags_le_enc (x : MixedTreeDecompInstance) :
    x.bags.length ≤ (encMixedTreeDecompInstance x).length := by
  calc x.bags.length
      ≤ (encList (encList encNat) x.bags).length := length_le_length_encList _ _
    _ ≤ (encMixedTreeDecompInstance x).length := by enc_len [encMixedTreeDecompInstance_apply]

theorem length_vertices_le_enc (x : MixedTreeDecompInstance) :
    x.graph.vertices.length ≤ (encMixedTreeDecompInstance x).length := by
  calc x.graph.vertices.length
      ≤ (encMixedGraphInstance x.graph).length := x.graph.length_vertices_le_enc
    _ ≤ (encMixedTreeDecompInstance x).length := by enc_len [encMixedTreeDecompInstance_apply]

private theorem foldl_max_ge (l : List ℕ) (a : ℕ) :
    a ≤ l.foldl max a ∧ ∀ m ∈ l, m ≤ l.foldl max a := by
  induction l generalizing a with
  | nil => exact ⟨le_rfl, fun _ h ↦ nomatch h⟩
  | cons x xs ih =>
    obtain ⟨h1, h2⟩ := ih (max a x)
    refine ⟨(le_max_left a x).trans h1, fun m hm ↦ ?_⟩
    rcases List.mem_cons.mp hm with rfl | hxs
    · exact (le_max_right a m).trans h1
    · exact h2 m hxs

private theorem foldl_max_le (l : List ℕ) (a b : ℕ) (ha : a ≤ b) (hl : ∀ m ∈ l, m ≤ b) :
    l.foldl max a ≤ b := by
  induction l generalizing a with
  | nil => exact ha
  | cons x xs ih =>
    exact ih (max a x) (max_le ha (hl x List.mem_cons_self))
      fun m hm ↦ hl m (List.mem_cons_of_mem x hm)

theorem canonBag_length_le_bagWidth_add_one (x : MixedTreeDecompInstance)
    {t : ℕ} (ht : t < x.bags.length) :
    (x.canonBag t).length ≤ x.bagWidth + 1 := by
  have hmem : (x.canonBag t).length ∈
      (List.range x.bags.length).map fun i ↦ (x.canonBag i).length :=
    List.mem_map.mpr ⟨t, List.mem_range.mpr ht, rfl⟩
  have hle := (foldl_max_ge _ 0).2 _ hmem
  unfold bagWidth
  omega

theorem canonBag_length_eq_ncard (x : MixedTreeDecompInstance) (t : Fin x.bags.length) :
    (x.canonBag t.1).length = (x.bagSet t).ncard := by
  classical
  have hfin : (x.bagSet t).Finite := Set.toFinite _
  rw [Set.ncard_eq_toFinset_card _ hfin]
  have hcard_eq : (x.canonBag t.1).toFinset.card = hfin.toFinset.card := by
    refine Finset.card_bij (fun v hv ↦ ⟨v, ((x.mem_canonBag_iff t.1 v).mp
        (List.mem_toFinset.mp hv)).2⟩) ?_ ?_ ?_
    · intro v hv
      rw [Set.Finite.mem_toFinset]
      exact ((x.mem_canonBag_iff t.1 v).mp (List.mem_toFinset.mp hv)).1
    · intro _ _ _ _ h; exact congrArg Subtype.val h
    · intro ⟨v, hvG⟩ hvB
      rw [Set.Finite.mem_toFinset] at hvB
      exact ⟨v, List.mem_toFinset.mpr ((x.mem_canonBag_iff t.1 v).mpr ⟨hvB, hvG⟩), rfl⟩
  rw [← hcard_eq, List.toFinset_card_of_nodup (x.canonBag_nodup t.1)]

theorem bagWidth_le_of_isValidTreeDecomp (x : MixedTreeDecompInstance) {w : ℕ}
    (h : x.IsValidTreeDecomp w) : x.bagWidth ≤ w := by
  unfold bagWidth
  have hmax :
      ((List.range x.bags.length).map fun t ↦ (x.canonBag t).length).foldl max 0 ≤ w + 1 := by
    refine foldl_max_le _ 0 (w + 1) (Nat.zero_le _) ?_
    intro m hm
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hm
    rw [x.canonBag_length_eq_ncard ⟨t, List.mem_range.mp ht⟩]
    exact (h.2 ⟨t, List.mem_range.mp ht⟩).2
  omega

end MixedTreeDecompInstance

/-! ### 2. Three One-State `ZipTransducer` Bitvector Primitives -/

private def zipAndTr : ZipTransducer Unit where
  q₀ := ()
  step _
    | (some a, some b) => ((), [a && b])
    | _ => ((), [])
  final _ := []
  length_step_le _ x := by rcases x with ⟨_ | _, _ | _⟩ <;> simp
  length_final_le _ := by simp

private def zipOrPadTr : ZipTransducer Unit where
  q₀ := ()
  step _
    | (some a, some b) => ((), [a || b])
    | (some a, none) => ((), [a])
    | (none, some b) => ((), [b])
    | (none, none) => ((), [])
  final _ := []
  length_step_le _ x := by rcases x with ⟨_ | _, _ | _⟩ <;> simp
  length_final_le _ := by simp

private def filterMaskTr : ZipTransducer Unit where
  q₀ := ()
  step _
    | (some a, some true) => ((), [a])
    | _ => ((), [])
  final _ := []
  length_step_le _ x := by rcases x with ⟨_ | _, _ | _ | _⟩ <;> simp
  length_final_le _ := by simp

/-- Bitwise AND of two bitvectors of equal length (truncating to shorter if unequal). -/
def bvAnd (u v : List Bool) : List Bool := zipAndTr.run () u v

/-- Bitwise OR of two bitvectors, padding the shorter one with `false`. -/
def bvOrPad (u v : List Bool) : List Bool := zipOrPadTr.run () u v

/-- Keeps the bits of `u` at positions where the mask `m` is `true`. -/
def bvFilterMask (u m : List Bool) : List Bool := filterMaskTr.run () u m

/-- Returns `true` iff bitvector `u` contains at least one `true` entry. -/
def bvAnyTrue (u : List Bool) : Bool := !(bvFilterMask u u).isEmpty

theorem bvAnd_nil_left (v : List Bool) : bvAnd [] v = [] := by
  cases v with
  | nil => unfold bvAnd; rw [ZipTransducer.run_nil_nil]; rfl
  | cons _ v =>
    unfold bvAnd; rw [ZipTransducer.run_nil_cons]; exact bvAnd_nil_left v

theorem bvAnd_nil_right (u : List Bool) : bvAnd u [] = [] := by
  cases u with
  | nil => unfold bvAnd; rw [ZipTransducer.run_nil_nil]; rfl
  | cons _ u =>
    unfold bvAnd; rw [ZipTransducer.run_cons_nil]; exact bvAnd_nil_right u

theorem bvAnd_cons (a b : Bool) (u v : List Bool) :
    bvAnd (a :: u) (b :: v) = (a && b) :: bvAnd u v := by
  unfold bvAnd; rw [ZipTransducer.run_cons_cons]; rfl

theorem bvAnd_eq_zipWith (u v : List Bool) : bvAnd u v = List.zipWith (· && ·) u v := by
  induction u generalizing v with
  | nil => simp [bvAnd_nil_left]
  | cons a u ih =>
    cases v with
    | nil => simp [bvAnd_nil_right]
    | cons b v => simp [bvAnd_cons, ih v]

theorem bvAnd_length (u v : List Bool) : (bvAnd u v).length = min u.length v.length := by
  rw [bvAnd_eq_zipWith, List.length_zipWith]

theorem bvAnd_getElem {u v : List Bool} {i : ℕ} (hi : i < (bvAnd u v).length) :
    (bvAnd u v)[i] =
      (u[i]'(by rw [bvAnd_length] at hi; omega) &&
       v[i]'(by rw [bvAnd_length] at hi; omega)) := by
  simp [bvAnd_eq_zipWith]

theorem bvOrPad_nil_left (v : List Bool) : bvOrPad [] v = v := by
  induction v with
  | nil => unfold bvOrPad; rw [ZipTransducer.run_nil_nil]; rfl
  | cons b _ ih => unfold bvOrPad; rw [ZipTransducer.run_nil_cons]; exact congrArg (b :: ·) ih

theorem bvOrPad_nil_right (u : List Bool) : bvOrPad u [] = u := by
  induction u with
  | nil => unfold bvOrPad; rw [ZipTransducer.run_nil_nil]; rfl
  | cons a _ ih => unfold bvOrPad; rw [ZipTransducer.run_cons_nil]; exact congrArg (a :: ·) ih

theorem bvOrPad_cons (a b : Bool) (u v : List Bool) :
    bvOrPad (a :: u) (b :: v) = (a || b) :: bvOrPad u v := by
  unfold bvOrPad; rw [ZipTransducer.run_cons_cons]; rfl

theorem bvOrPad_length (u v : List Bool) : (bvOrPad u v).length = max u.length v.length := by
  induction u generalizing v with
  | nil => simp [bvOrPad_nil_left]
  | cons a u ih =>
    cases v with
    | nil => simp [bvOrPad_nil_right]
    | cons b v => simp [bvOrPad_cons, ih v, Nat.succ_max_succ]

theorem bvOrPad_getElem {u v : List Bool} (hlen : u.length = v.length) {i : ℕ}
    (hi : i < u.length) :
    (bvOrPad u v)[i]'(by rw [bvOrPad_length, ← hlen, max_self]; exact hi) =
      (u[i] || v[i]'(hlen ▸ hi)) := by
  induction u generalizing v i with
  | nil => simp at hi
  | cons a u ih =>
    cases v with
    | nil => simp at hlen
    | cons b v =>
      cases i with
      | zero => simp [bvOrPad_cons]
      | succ i =>
        have hlen' : u.length = v.length := Nat.succ.inj hlen
        have hi' : i < u.length := Nat.lt_of_succ_lt_succ hi
        have hih := ih hlen' hi'
        simp only [bvOrPad_cons, List.getElem_cons_succ]
        exact hih

theorem bvFilterMask_nil_left (m : List Bool) : bvFilterMask [] m = [] := by
  induction m with
  | nil => unfold bvFilterMask; rw [ZipTransducer.run_nil_nil]; rfl
  | cons _ _ ih => unfold bvFilterMask; rw [ZipTransducer.run_nil_cons]; exact ih

theorem bvFilterMask_nil_right (u : List Bool) : bvFilterMask u [] = [] := by
  induction u with
  | nil => unfold bvFilterMask; rw [ZipTransducer.run_nil_nil]; rfl
  | cons _ _ ih => unfold bvFilterMask; rw [ZipTransducer.run_cons_nil]; exact ih

theorem bvFilterMask_cons_true (a : Bool) (u m : List Bool) :
    bvFilterMask (a :: u) (true :: m) = a :: bvFilterMask u m := by
  unfold bvFilterMask; rw [ZipTransducer.run_cons_cons]; rfl

theorem bvFilterMask_cons_false (a : Bool) (u m : List Bool) :
    bvFilterMask (a :: u) (false :: m) = bvFilterMask u m := by
  unfold bvFilterMask; rw [ZipTransducer.run_cons_cons]; rfl

theorem bvFilterMask_append {u₁ u₂ m₁ m₂ : List Bool} (h : u₁.length = m₁.length) :
    bvFilterMask (u₁ ++ u₂) (m₁ ++ m₂) = bvFilterMask u₁ m₁ ++ bvFilterMask u₂ m₂ := by
  induction u₁ generalizing m₁ with
  | nil =>
    cases m₁ with
    | nil => simp [bvFilterMask_nil_left]
    | cons _ _ => simp at h
  | cons a u₁ ih =>
    cases m₁ with
    | nil => simp at h
    | cons b m₁ =>
      cases b
      · simp [bvFilterMask_cons_false, ih (Nat.succ.inj h)]
      · simp [bvFilterMask_cons_true, ih (Nat.succ.inj h)]

theorem bvFilterMask_replicate_false {u : List Bool} {n : ℕ} (h : u.length = n) :
    bvFilterMask u (List.replicate n false) = [] := by
  induction u generalizing n with
  | nil => subst h; exact bvFilterMask_nil_left []
  | cons a u ih =>
    cases n with | zero => simp at h | succ n =>
      rw [List.replicate_succ, bvFilterMask_cons_false]; exact ih (Nat.succ.inj h)

theorem bvFilterMask_replicate_true {u : List Bool} {n : ℕ} (h : u.length = n) :
    bvFilterMask u (List.replicate n true) = u := by
  induction u generalizing n with
  | nil => subst h; exact bvFilterMask_nil_left []
  | cons a u ih =>
    cases n with | zero => simp at h | succ n =>
      rw [List.replicate_succ, bvFilterMask_cons_true]
      exact congrArg (a :: ·) (ih (Nat.succ.inj h))

theorem bvFilterMask_length_le (u m : List Bool) : (bvFilterMask u m).length ≤ u.length := by
  induction u generalizing m with
  | nil => simp [bvFilterMask_nil_left]
  | cons a u ih =>
    cases m with
    | nil => simp [bvFilterMask_nil_right]
    | cons b m =>
      cases b
      · simp only [bvFilterMask_cons_false, List.length_cons]; exact (ih m).trans (Nat.le_succ _)
      · simp only [bvFilterMask_cons_true, List.length_cons]; exact Nat.succ_le_succ (ih m)

theorem bvAnyTrue_eq_true_iff (u : List Bool) :
    bvAnyTrue u = true ↔ ∃ i, ∃ hi : i < u.length, u[i] = true := by
  have hmem : ∀ v : List Bool, (bvFilterMask v v).isEmpty = false ↔ ∃ b ∈ v, b = true := by
    intro v
    induction v with
    | nil => simp [bvFilterMask_nil_left]
    | cons a v ih =>
      cases a
      · simp [bvFilterMask_cons_false, ih]
      · simp [bvFilterMask_cons_true]
  unfold bvAnyTrue
  rw [Bool.not_eq_true', hmem u]
  constructor
  · rintro ⟨_, hb, rfl⟩
    obtain ⟨i, hi, heq⟩ := List.getElem_of_mem hb
    exact ⟨i, hi, heq⟩
  · rintro ⟨i, hi, heq⟩
    exact ⟨true, heq ▸ List.getElem_mem hi, rfl⟩

theorem computableInO_bvAnd :
    ComputableInO (fun p : List Bool × List Bool ↦ bvAnd p.1 p.2)
      (encPair encBits encBits) encBits
      (fun p ↦ p.1.length + p.2.length) (fun p ↦ p.1.length + p.2.length) := by
  have h := (zipAndTr.computableInDegree (enc₁ := encBits) (enc₂ := encBits) (encOut := encBits)
    (f := fun p ↦ bvAnd p.1 p.2) fun _ ↦ rfl).inO_one
  refine h.mono 3 (fun p ↦ ?_) (fun p ↦ ?_) <;>
    · simp only [length_encPair, encBits_apply]; omega

theorem computableInO_bvOrPad :
    ComputableInO (fun p : List Bool × List Bool ↦ bvOrPad p.1 p.2)
      (encPair encBits encBits) encBits
      (fun p ↦ p.1.length + p.2.length) (fun p ↦ p.1.length + p.2.length) := by
  have h := (zipOrPadTr.computableInDegree (enc₁ := encBits) (enc₂ := encBits) (encOut := encBits)
    (f := fun p ↦ bvOrPad p.1 p.2) fun _ ↦ rfl).inO_one
  refine h.mono 3 (fun p ↦ ?_) (fun p ↦ ?_) <;>
    · simp only [length_encPair, encBits_apply]; omega

theorem computableInO_bvFilterMask :
    ComputableInO (fun p : List Bool × List Bool ↦ bvFilterMask p.1 p.2)
      (encPair encBits encBits) encBits
      (fun p ↦ p.1.length + p.2.length) (fun p ↦ p.1.length + p.2.length) := by
  have h := (filterMaskTr.computableInDegree (enc₁ := encBits) (enc₂ := encBits)
    (encOut := encBits) (f := fun p ↦ bvFilterMask p.1 p.2) fun _ ↦ rfl).inO_one
  refine h.mono 3 (fun p ↦ ?_) (fun p ↦ ?_) <;>
    · simp only [length_encPair, encBits_apply]; omega

theorem computableInO_bvAnyTrue :
    ComputableInO bvAnyTrue encBits encBool List.length List.length := by
  have hself : ComputableInO (fun u : List Bool ↦ bvFilterMask u u) encBits encBits
      List.length List.length := by
    have hdup : ComputableInO (fun u : List Bool ↦ (u, u)) encBits (encPair encBits encBits)
        (fun u ↦ u.length + u.length) (fun u ↦ u.length + u.length) :=
      (ComputableInO.of_eq (f := id) fun _ ↦ rfl).prod
        (ComputableInO.of_eq (f := id) fun _ ↦ rfl)
    exact (computableInO_bvFilterMask.comp hdup).mono 4 (fun _ ↦ by dsimp only; omega)
      (fun _ ↦ by dsimp only; omega)
  have hisEmpty : ComputableInO (fun w : List Bool ↦ !w.isEmpty) encBits encBool
      List.length List.length := by
    have h0 := (ComputableInDegree.of_isEmpty (encIn := encBits)
      (f := fun w : List Bool ↦ w.isEmpty) fun w ↦ by cases w <;> simp [encBits_apply]).inO_one
    exact ComputableInO.not' h0
  exact (hisEmpty.comp_linear hself).of_enc_eq fun _ ↦ rfl

/-! ### 3. Linear-Time Binary Halving/Parity, Unary-Exponent Power, and `bvRepeat` -/

private def natDiv2Tr : ZipTransducer Bool where
  q₀ := true
  step q
    | (some a, _) => if q then (false, []) else (false, [a])
    | (none, _) => (false, [])
  final _ := []
  length_step_le q x := by rcases x with ⟨_ | _, _⟩ <;> cases q <;> simp
  length_final_le _ := by simp

private def natMod2Tr : ZipTransducer Bool where
  q₀ := true
  step q
    | (some a, _) => if q then (false, [a]) else (false, [])
    | (none, _) => (q, [])
  final q := if q then [false] else []
  length_step_le q x := by rcases x with ⟨_ | a, _⟩ <;> cases q <;> simp
  length_final_le q := by cases q <;> simp

private theorem natDiv2Tr_run_false (u v : List Bool) : natDiv2Tr.run false u v = u := by
  induction u generalizing v with
  | nil =>
    induction v with
    | nil => rw [ZipTransducer.run_nil_nil]; rfl
    | cons b v ihv =>
      rw [ZipTransducer.run_nil_cons]; simp only [natDiv2Tr, List.nil_append]; exact ihv
  | cons a u ih =>
    cases v with
    | nil =>
      rw [ZipTransducer.run_cons_nil]; simp only [natDiv2Tr, Bool.false_eq_true, ↓reduceIte,
        List.singleton_append]
      exact congrArg (a :: ·) (ih [])
    | cons b v =>
      rw [ZipTransducer.run_cons_cons]; simp only [natDiv2Tr, Bool.false_eq_true, ↓reduceIte,
        List.singleton_append]
      exact congrArg (a :: ·) (ih v)

private theorem natDiv2Tr_run_true (u v : List Bool) : natDiv2Tr.run true u v = u.tail := by
  cases u with
  | nil =>
    cases v with
    | nil => rw [ZipTransducer.run_nil_nil]; rfl
    | cons b v =>
      rw [ZipTransducer.run_nil_cons]; simp only [natDiv2Tr, List.nil_append]
      exact natDiv2Tr_run_false [] v
  | cons a u =>
    cases v with
    | nil =>
      rw [ZipTransducer.run_cons_nil]; simp only [natDiv2Tr, ↓reduceIte, List.nil_append]
      exact natDiv2Tr_run_false u []
    | cons b v =>
      rw [ZipTransducer.run_cons_cons]; simp only [natDiv2Tr, ↓reduceIte, List.nil_append]
      exact natDiv2Tr_run_false u v

private theorem natMod2Tr_run_false (u v : List Bool) : natMod2Tr.run false u v = [] := by
  induction u generalizing v with
  | nil =>
    induction v with
    | nil => rw [ZipTransducer.run_nil_nil]; rfl
    | cons b v ihv =>
      rw [ZipTransducer.run_nil_cons]
      change [] ++ natMod2Tr.run false [] v = []
      exact ihv
  | cons a u ih =>
    cases v with
    | nil =>
      rw [ZipTransducer.run_cons_nil]
      change [] ++ natMod2Tr.run false u [] = []
      exact ih []
    | cons b v =>
      rw [ZipTransducer.run_cons_cons]
      change [] ++ natMod2Tr.run false u v = []
      exact ih v

private theorem natMod2Tr_run_true_nil (v : List Bool) :
    natMod2Tr.run true [] v = [false] := by
  induction v with
  | nil => rw [ZipTransducer.run_nil_nil]; rfl
  | cons b v ih =>
    rw [ZipTransducer.run_nil_cons]
    change [] ++ natMod2Tr.run true [] v = [false]
    exact ih

private theorem natMod2Tr_run_true_any (u v : List Bool) :
    natMod2Tr.run true u v = encBool (u.headD false) := by
  cases u with
  | nil => exact natMod2Tr_run_true_nil v
  | cons a u =>
    cases v with
    | nil =>
      rw [ZipTransducer.run_cons_nil]
      change [a] ++ natMod2Tr.run false u [] = [a]
      rw [natMod2Tr_run_false, List.append_nil]
    | cons b v =>
      rw [ZipTransducer.run_cons_cons]
      change [a] ++ natMod2Tr.run false u v = [a]
      rw [natMod2Tr_run_false, List.append_nil]

private theorem encNat_div2 (n : ℕ) : encNat (n / 2) = (encNat n).tail := by
  simp only [encNat_apply, ← Nat.div2_val, Nat.div2_bits_eq_tail]

private theorem nat_bits_cons_bodd {n : ℕ} (hn : n ≠ 0) :
    n.bits = n.bodd :: (n / 2).bits := by
  have h1 : Nat.bit n.bodd n.div2 = n := Nat.bit_bodd_div2 n
  conv_lhs => rw [← h1]
  rw [Nat.bits_append_bit n.div2 n.bodd (fun hdiv ↦ by
    cases hb : n.bodd with
    | true => rfl
    | false =>
      rw [hb, hdiv] at h1
      exact (hn h1.symm).elim), Nat.div2_val]

private theorem encNat_headD (n : ℕ) : (encNat n).headD false = decide (n % 2 = 1) := by
  simp only [encNat_apply]
  cases n with
  | zero => simp
  | succ m =>
    rw [nat_bits_cons_bodd (Nat.succ_ne_zero m), List.headD_cons]
    have hmod := Nat.bodd_add_div2 (m + 1)
    rw [Nat.div2_val] at hmod
    cases h : (m + 1).bodd
    · rw [h] at hmod
      simp only [Bool.false_eq, decide_eq_false_iff_not]
      change 0 + 2 * ((m + 1) / 2) = m + 1 at hmod
      omega
    · rw [h] at hmod
      simp only [Bool.true_eq, decide_eq_true_eq]
      change 1 + 2 * ((m + 1) / 2) = m + 1 at hmod
      omega

theorem computableInO_natDiv2 :
    ComputableInO (fun n : ℕ ↦ n / 2) encNat encNat
      (fun n ↦ (encNat n).length) (fun n ↦ (encNat n).length) := by
  have htr := (natDiv2Tr.computableInDegree (enc₁ := encNat) (enc₂ := encBits) (encOut := encNat)
    (f := fun p : ℕ × List Bool ↦ p.1 / 2) fun ⟨n, v⟩ ↦ by
      change encNat (n / 2) = natDiv2Tr.run true (encNat n) (encBits v)
      rw [natDiv2Tr_run_true, encNat_div2]).inO_one
  have hpair : ComputableInO (fun n : ℕ ↦ (n, ([] : List Bool))) encNat
      (encPair encNat encBits) (fun n ↦ (encNat n).length) (fun n ↦ (encNat n).length) := by
    have h1 := ComputableInO.of_eq (f := id) (encIn := encNat) (encMid := encNat) fun _ ↦ rfl
    have h2 := ComputableInO.const (encIn := encNat) (encMid := encBits) ([] : List Bool)
    exact (h1.prod h2).mono 2 (fun _ ↦ by omega) (fun _ ↦ by omega)
  exact (htr.comp_linear hpair).of_enc_eq fun _ ↦ rfl

theorem computableInO_natMod2 :
    ComputableInO (fun n : ℕ ↦ decide (n % 2 = 1)) encNat encBool
      (fun n ↦ (encNat n).length) (fun n ↦ (encNat n).length) := by
  have htr := (natMod2Tr.computableInDegree (enc₁ := encNat) (enc₂ := encBits) (encOut := encBool)
    (f := fun p : ℕ × List Bool ↦ decide (p.1 % 2 = 1)) fun ⟨n, v⟩ ↦ by
      change encBool (decide (n % 2 = 1)) = natMod2Tr.run true (encNat n) (encBits v)
      rw [natMod2Tr_run_true_any, encNat_headD]).inO_one
  have hpair : ComputableInO (fun n : ℕ ↦ (n, ([] : List Bool))) encNat
      (encPair encNat encBits) (fun n ↦ (encNat n).length) (fun n ↦ (encNat n).length) := by
    have h1 := ComputableInO.of_eq (f := id) (encIn := encNat) (encMid := encNat) fun _ ↦ rfl
    have h2 := ComputableInO.const (encIn := encNat) (encMid := encBits) ([] : List Bool)
    exact (h1.prod h2).mono 2 (fun _ ↦ by omega) (fun _ ↦ by omega)
  exact (htr.comp_linear hpair).of_enc_eq fun _ ↦ rfl

/-- Binary-doubling step used to compute `bvRepeat u m`. -/
private def bvRepeatStep (s : ℕ × List Bool × List Bool) : ℕ × List Bool × List Bool :=
  (s.1 / 2, s.2.1 ++ s.2.1, if decide (s.1 % 2 = 1) then s.2.2 ++ s.2.1 else s.2.2)

/-- Concatenates `m` copies of bitvector `u` via binary doubling in `O((m·|u| + |u|)·log(m+2))`
time and `O(m·|u| + |u|)` space. -/
def bvRepeat (u : List Bool) (m : ℕ) : List Bool :=
  (bvRepeatStep^[(encNat m).length] (m, u, [])).2.2

private theorem replicate_double_flatten (m : ℕ) (u : List Bool) :
    (List.replicate m (u ++ u)).flatten = (List.replicate (2 * m) u).flatten := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [List.replicate_succ, List.flatten_cons, ih, show 2 * (m + 1) = 2 + 2 * m by omega,
      List.replicate_add, List.flatten_append]
    simp [List.append_assoc]

private theorem bvRepeatStep_iter_spec (t : ℕ) :
    ∀ (q : ℕ) (u acc : List Bool),
      bvRepeatStep^[t] (q, u, acc) =
        (q / 2 ^ t, (List.replicate (2 ^ t) u).flatten,
         acc ++ (List.replicate (q % 2 ^ t) u).flatten) := by
  induction t with
  | zero =>
    intro q u acc
    simp [Nat.mod_one]
  | succ t ih =>
    intro q u acc
    rw [Function.iterate_succ_apply, ih]
    unfold bvRepeatStep
    have hdiv : q / 2 / 2 ^ t = q / 2 ^ (t + 1) := by
      rw [Nat.div_div_eq_div_mul, pow_succ']
    have hcur : (List.replicate (2 ^ t) (u ++ u)).flatten =
        (List.replicate (2 ^ (t + 1)) u).flatten := by
      rw [replicate_double_flatten, ← pow_succ']
    have hmod_eq : q % 2 ^ (t + 1) = q % 2 + 2 * ((q / 2) % 2 ^ t) := by
      have h1 : q = 2 * (q / 2) + q % 2 := by omega
      have h2 : (q / 2) = 2 ^ t * (q / 2 / 2 ^ t) + (q / 2) % 2 ^ t :=
        (Nat.div_add_mod (q / 2) (2 ^ t)).symm
      have hlt : q % 2 + 2 * ((q / 2) % 2 ^ t) < 2 ^ (t + 1) := by
        have hm := Nat.mod_lt (q / 2) (Nat.two_pow_pos t)
        rw [pow_succ']
        omega
      have hq : q = 2 ^ (t + 1) * (q / 2 / 2 ^ t) + (q % 2 + 2 * ((q / 2) % 2 ^ t)) := by
        rw [pow_succ', mul_assoc]
        omega
      conv_lhs => rw [hq]
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]
    have hrep2 : (List.replicate ((q / 2) % 2 ^ t) (u ++ u)).flatten =
        (List.replicate (2 * ((q / 2) % 2 ^ t)) u).flatten :=
      replicate_double_flatten _ _
    refine Prod.ext hdiv (Prod.ext hcur ?_)
    dsimp only
    rw [hrep2, hmod_eq]
    split_ifs with hodd
    · rw [decide_eq_true_eq] at hodd
      rw [hodd, List.replicate_add, List.flatten_append, List.replicate_one, List.flatten_singleton,
        List.append_assoc]
    · rw [decide_eq_true_eq] at hodd
      have heven : q % 2 = 0 := by omega
      rw [heven, zero_add]

private theorem lt_two_pow_length_encNat (m : ℕ) : m < 2 ^ (encNat m).length := by
  simp only [encNat_apply]
  induction m using Nat.binaryRec with
  | zero => simp
  | bit b n ih =>
    by_cases h0 : Nat.bit b n = 0
    · rw [h0]; simp
    · rw [Nat.bits_append_bit n b (fun hn ↦ by
        subst hn; cases b <;> simp_all [Nat.bit])]
      simp only [List.length_cons, pow_succ']
      cases b <;> simp only [Nat.bit, Bool.cond_false, Bool.cond_true] at h0 ⊢ <;> omega

theorem bvRepeat_eq_replicate_flatten (u : List Bool) (m : ℕ) :
    bvRepeat u m = (List.replicate m u).flatten := by
  unfold bvRepeat
  rw [bvRepeatStep_iter_spec, List.nil_append, Nat.mod_eq_of_lt (lt_two_pow_length_encNat m)]

theorem bvRepeat_length (u : List Bool) (m : ℕ) :
    (bvRepeat u m).length = m * u.length := by
  rw [bvRepeat_eq_replicate_flatten, List.length_flatten, List.map_replicate, List.sum_replicate,
    smul_eq_mul]

theorem bvRepeat_getElem {u : List Bool} {m i : ℕ} (hi : i < (bvRepeat u m).length) :
    (bvRepeat u m)[i] =
      u[i % u.length]'(Nat.mod_lt i (by
        rw [bvRepeat_length] at hi
        exact Nat.pos_of_ne_zero fun h ↦ by simp [h] at hi)) := by
  rw [bvRepeat_length] at hi
  have hu_pos : 0 < u.length := Nat.pos_of_ne_zero fun h ↦ by simp [h] at hi
  have hrep : ∀ t (j : ℕ) (hj : j < ((List.replicate t u).flatten).length),
      ((List.replicate t u).flatten)[j] = u[j % u.length]'(Nat.mod_lt j hu_pos) := by
    intro t
    induction t with
    | zero => intro j hj; simp at hj
    | succ t iht =>
      intro j hj
      simp only [List.replicate_succ, List.flatten_cons] at hj ⊢
      by_cases hjlt : j < u.length
      · rw [List.getElem_append_left hjlt]
        congr 1
        exact (Nat.mod_eq_of_lt hjlt).symm
      · rw [List.getElem_append_right (Nat.le_of_not_lt hjlt)]
        rw [iht (j - u.length) (by simp only [List.length_append] at hj; omega)]
        congr 1
        exact (Nat.mod_eq_sub_mod (Nat.le_of_not_lt hjlt)).symm
  have heq := bvRepeat_eq_replicate_flatten u m
  have hi' : i < ((List.replicate m u).flatten).length := by rw [← heq, bvRepeat_length]; exact hi
  simpa only [heq] using hrep m i hi'

theorem bvRepeat_zero (u : List Bool) : bvRepeat u 0 = [] := by
  rw [bvRepeat_eq_replicate_flatten]; rfl

theorem bvRepeat_succ (u : List Bool) (m : ℕ) : bvRepeat u (m + 1) = u ++ bvRepeat u m := by
  rw [bvRepeat_eq_replicate_flatten, bvRepeat_eq_replicate_flatten, List.replicate_succ,
    List.flatten_cons]

theorem bvRepeat_add (u : List Bool) (a b : ℕ) :
    bvRepeat u (a + b) = bvRepeat u a ++ bvRepeat u b := by
  rw [bvRepeat_eq_replicate_flatten, bvRepeat_eq_replicate_flatten, bvRepeat_eq_replicate_flatten,
    List.replicate_add, List.flatten_append]

private theorem length_encNat_le_self (n : ℕ) : (encNat n).length ≤ n := by
  induction n using Nat.binaryRec with
  | zero => simp [encNat_apply]
  | bit b k ih =>
    by_cases h0 : Nat.bit b k = 0
    · rw [h0]; simp [encNat_apply]
    · simp only [encNat_apply] at ih ⊢
      rw [Nat.bits_append_bit k b (fun hk ↦ by subst hk; cases b <;> simp_all [Nat.bit])]
      simp only [List.length_cons]
      cases b <;> simp only [Nat.bit, Bool.cond_false, Bool.cond_true] at h0 ⊢ <;> omega

private theorem length_encNat_bits_length_le (m : ℕ) :
    (encNat (encNat m).length).length ≤ (encNat m).length :=
  length_encNat_le_self (encNat m).length

theorem computableInO_bvRepeat :
    ∃ d : ℕ, ComputableInO (fun p : List Bool × ℕ ↦ bvRepeat p.1 p.2)
      (encPair encBits encNat) encBits
      (fun p ↦ (p.2 * p.1.length + p.1.length + 1) * ((encNat p.2).length + 1) ^ d)
      (fun p ↦ (p.2 * p.1.length + p.1.length + 1) * ((encNat p.2).length + 1) ^ d) := by
  let encS : (ℕ × List Bool × List Bool) ↪ List Bool :=
    encPair encNat (encPair encBits encBits)
  have hstep : ComputableInO bvRepeatStep encS encS
      (fun s ↦ (encNat s.1).length + s.2.1.length + s.2.2.length)
      (fun s ↦ (encNat s.1).length + s.2.1.length + s.2.2.length) := by
    have hq := ComputableInO.fst encNat (encPair encBits encBits)
    have hpair := ComputableInO.snd encNat (encPair encBits encBits)
    have hcur := hpair.fst'
    have hacc := hpair.snd'
    have hdiv := computableInO_natDiv2.comp_linear hq
    have hmod := computableInO_natMod2.comp_linear hq
    have hcur2 := ComputableInO.bitsAppend' hcur hcur
    have hacc1 := ComputableInO.bitsAppend' hacc hcur
    have haccNext := hmod.ite hacc1 hacc
    have hall := hdiv.prod (hcur2.prod haccNext)
    refine (hall.of_enc_eq fun _ ↦ rfl).mono 16 (fun s ↦ ?_) (fun s ↦ ?_) <;>
      · simp only [length_encPair, encBits_apply]
        split_ifs <;> omega
  have hlen_poly : ComputableInPolyTime (fun n : ℕ ↦ (encNat n).length) encNat encNat := by
    have hu : ComputableInPolyTime (fun n : ℕ ↦ (encNat n).length) encNat encUnary :=
      (ComputableInO.bitsLengthUnary' (ComputableInO.of_eq (f := fun n : ℕ ↦ encNat n)
        (encIn := encNat) (encMid := encBits) fun _ ↦ rfl)).computableInPolyTime
        (.of_forall_le 1 1 fun _ ↦ by simp) (.of_forall_le 1 1 fun _ ↦ by simp)
    exact ComputableInPolyTime.unary_to_binary.comp hu
  obtain ⟨Tl, Sl, hTl, hSl, hlen_nat⟩ := hlen_poly.exists_computableInO
  obtain ⟨cl1, dl1, hcl1⟩ := hTl.exists_le
  obtain ⟨cl2, dl2, hcl2⟩ := hSl.exists_le
  set d₀ := max dl1 dl2 + 2
  have hlen : ComputableInO (fun p : List Bool × ℕ ↦ (encNat p.2).length)
      (encPair encBits encNat) encNat
      (fun p ↦ p.1.length + ((encNat p.2).length + 1) ^ d₀)
      (fun p ↦ p.1.length + ((encNat p.2).length + 1) ^ d₀) := by
    have hsnd := ComputableInO.snd encBits encNat
    have hcomp := hlen_nat.comp hsnd
    have haux : ∀ (c d : ℕ) (p : List Bool × ℕ), d ≤ d₀ →
        c ≤ cl1 + cl2 → (encPair encBits encNat p).length + c * ((encNat p.2).length + 1) ^ d ≤
        (cl1 + cl2 + 4) * (p.1.length + ((encNat p.2).length + 1) ^ d₀ + 1) := by
      intro c d p hd hc
      have hpow : ((encNat p.2).length + 1) ^ d ≤ ((encNat p.2).length + 1) ^ d₀ :=
        Nat.pow_le_pow_right (Nat.succ_pos _) hd
      have hlenp : (encPair encBits encNat p).length =
          2 * p.1.length + 1 + (encNat p.2).length := by simp
      have hlin : (encNat p.2).length ≤ ((encNat p.2).length + 1) ^ d₀ :=
        (Nat.le_succ _).trans (Nat.le_self_pow (by omega) _)
      rw [hlenp]; nlinarith
    exact hcomp.mono (cl1 + cl2 + 4)
      (fun p ↦ (Nat.add_le_add_left (hcl1 p.2) _).trans (haux cl1 dl1 p (by omega) (by omega)))
      (fun p ↦ (Nat.add_le_add_left (hcl2 p.2) _).trans (haux cl2 dl2 p (by omega) (by omega)))
  have hinit : ComputableInO (fun p : List Bool × ℕ ↦ (p.2, p.1, ([] : List Bool)))
      (encPair encBits encNat) encS
      (fun p ↦ p.1.length + (encNat p.2).length)
      (fun p ↦ p.1.length + (encNat p.2).length) := by
    have h1 := ComputableInO.snd encBits encNat
    have h2 := ComputableInO.fst encBits encNat
    have h3 := ComputableInO.const (encIn := encPair encBits encNat) (encMid := encBits) []
    refine ((h1.prod (h2.prod h3)).mono 8 (fun p ↦ ?_) (fun p ↦ ?_)) <;>
      · simp only [length_encPair, encBits_apply]; omega
  have htwo_le : ∀ m k, k ≤ (encNat m).length → 2 ^ k ≤ 2 * m + 1 := by
    intro m k hk
    by_cases hm0 : m = 0
    · subst hm0
      have h0 : (encNat 0).length = 0 := rfl
      have hk0 : k = 0 := by omega
      subst hk0; omega
    · have hm_ge : 2 ^ ((encNat m).length - 1) ≤ m := by
        have hbits : ∀ n : ℕ, n ≠ 0 → 2 ^ ((encNat n).length - 1) ≤ n := by
          intro n
          induction n using Nat.binaryRec with
          | zero => intro h; exact (h rfl).elim
          | bit b q ih =>
            intro hne
            simp only [encNat_apply] at ih ⊢
            rw [Nat.bits_append_bit q b (fun hq ↦ by subst hq; cases b <;> simp_all [Nat.bit])]
            simp only [List.length_cons, Nat.add_sub_cancel]
            by_cases hq0 : q = 0
            · subst hq0; cases b <;> simp_all [Nat.bit]
            · have ihq := ih hq0
              have hpos : 0 < q.bits.length := by
                have := lt_two_pow_length_encNat q
                simp only [encNat_apply] at this
                by_contra h0; push Not at h0
                have h0' : q.bits.length = 0 := by omega
                rw [h0'] at this; omega
              have hpow : 2 ^ q.bits.length = 2 * 2 ^ (q.bits.length - 1) := by
                rw [← pow_succ', Nat.sub_add_cancel hpos]
              rw [hpow]
              cases b <;> simp only [Nat.bit, Bool.cond_false, Bool.cond_true] <;> omega
        exact hbits m hm0
      have hpow_le : 2 ^ k ≤ 2 ^ (encNat m).length := Nat.pow_le_pow_right (by omega) hk
      have hpos : 0 < (encNat m).length := by
        have := lt_two_pow_length_encNat m
        by_contra h0; push Not at h0
        have h0' : (encNat m).length = 0 := by omega
        rw [h0'] at this; omega
      have h2eq : 2 ^ (encNat m).length = 2 * 2 ^ ((encNat m).length - 1) := by
        rw [← pow_succ', Nat.sub_add_cancel hpos]
      omega
  have hstate_len : ∀ (p : List Bool × ℕ) (k : ℕ), k ≤ (encNat p.2).length →
      (encNat (bvRepeatStep^[k] (p.2, p.1, [])).1).length +
        (bvRepeatStep^[k] (p.2, p.1, [])).2.1.length +
        (bvRepeatStep^[k] (p.2, p.1, [])).2.2.length ≤
        (encNat p.2).length + (3 * p.2 + 1) * p.1.length := by
    intro ⟨u, m⟩ k hk
    rw [bvRepeatStep_iter_spec, List.nil_append]
    have hq_le : (encNat (m / 2 ^ k)).length ≤ (encNat m).length :=
      length_encNat_mono (Nat.div_le_self m (2 ^ k))
    have hcur_len : ((List.replicate (2 ^ k) u).flatten).length = 2 ^ k * u.length := by
      simp [List.length_flatten, List.map_replicate, List.sum_replicate]
    have hacc_len : ((List.replicate (m % 2 ^ k) u).flatten).length = (m % 2 ^ k) * u.length := by
      simp [List.length_flatten, List.map_replicate, List.sum_replicate]
    have h2k := htwo_le m k hk
    have hmod_le : m % 2 ^ k ≤ m := Nat.mod_le m (2 ^ k)
    rw [hcur_len, hacc_len]
    have hmul1 : 2 ^ k * u.length ≤ (2 * m + 1) * u.length := Nat.mul_le_mul_right _ h2k
    have hmul2 : (m % 2 ^ k) * u.length ≤ m * u.length := Nat.mul_le_mul_right _ hmod_le
    nlinarith
  have hit := ComputableInO.iterate
    (encIn := encPair encBits encNat) (encB := encS)
    hlen hinit hstep
    (R := fun p ↦ (encNat p.2).length + (3 * p.2 + 1) * p.1.length)
    (Q := fun p ↦ (encNat p.2).length + (3 * p.2 + 1) * p.1.length)
    (B := fun p ↦ 4 * ((encNat p.2).length + (3 * p.2 + 1) * p.1.length) + 4)
    (fun p k hk ↦ hstate_len p k hk)
    (fun p k hk ↦ hstate_len p k hk)
    (fun p k hk ↦ by
      have h := hstate_len p k hk
      simp only [encS, length_encPair, encBits_apply]
      omega)
  have hout := hit.snd'.snd'
  refine ⟨d₀ + 1, (hout.of_enc_eq fun _ ↦ rfl).mono 64 (fun p ↦ ?_) (fun p ↦ ?_)⟩
  · have hln := length_encNat_bits_length_le p.2
    have hpow0 : ((encNat p.2).length + 1) ^ d₀ ≤ ((encNat p.2).length + 1) ^ (d₀ + 1) :=
      Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.le_succ d₀)
    have hpow2 : ((encNat p.2).length + 1) ^ 2 ≤ ((encNat p.2).length + 1) ^ d₀ :=
      Nat.pow_le_pow_right (Nat.succ_pos _) (by omega)
    have hpow1 : (encNat p.2).length + 1 ≤ ((encNat p.2).length + 1) ^ d₀ :=
      Nat.le_self_pow (by omega) _
    have hsq : ((encNat (encNat p.2).length).length + 1) ^ 2 ≤ ((encNat p.2).length + 1) ^ 2 :=
      Nat.pow_le_pow_left (by omega) 2
    set M := p.2 * p.1.length + p.1.length + 1
    set L := (encNat p.2).length + 1
    have hstep1 : L * L ^ d₀ = L ^ (d₀ + 1) := by ring
    have hB_le : (encNat p.2).length + (3 * p.2 + 1) * p.1.length +
        (4 * ((encNat p.2).length + (3 * p.2 + 1) * p.1.length) + 4) +
        ((encNat (encNat p.2).length).length + 1) ^ 2 ≤ 20 * M + 8 * L ^ d₀ := by
      have : (3 * p.2 + 1) * p.1.length ≤ 3 * M := by dsimp only [M]; nlinarith
      omega
    have hprod : L * (20 * M + 8 * L ^ d₀) ≤ 28 * M * L ^ (d₀ + 1) := by
      have hL1 : 1 ≤ L ^ d₀ := Nat.one_le_pow _ _ (Nat.succ_pos _)
      have hM1 : 1 ≤ M := by dsimp only [M]; omega
      have h1 : L * (20 * M) ≤ 20 * M * L ^ (d₀ + 1) := by rw [← hstep1]; nlinarith
      have h2 : L * (8 * L ^ d₀) ≤ 8 * M * L ^ (d₀ + 1) := by
        calc L * (8 * L ^ d₀) = 8 * (L * L ^ d₀) := by ring
          _ = 8 * L ^ (d₀ + 1) := by rw [hstep1]
          _ ≤ 8 * (M * L ^ (d₀ + 1)) := Nat.mul_le_mul_left 8 (Nat.le_mul_of_pos_left _ hM1)
          _ = 8 * M * L ^ (d₀ + 1) := by ring
      nlinarith
    have hML : L ^ (d₀ + 1) ≤ M * L ^ (d₀ + 1) :=
      Nat.le_mul_of_pos_left _ (by dsimp only [M]; omega)
    have hM_le : M ≤ M * L ^ (d₀ + 1) :=
      Nat.le_mul_of_pos_right _ (Nat.one_le_pow _ _ (Nat.succ_pos _))
    have hiter_le : L * ((encNat p.2).length + (3 * p.2 + 1) * p.1.length +
        (4 * ((encNat p.2).length + (3 * p.2 + 1) * p.1.length) + 4) +
        ((encNat (encNat p.2).length).length + 1) ^ 2) ≤ 28 * M * L ^ (d₀ + 1) :=
      (Nat.mul_le_mul_left L hB_le).trans hprod
    have hpref : p.1.length + L ^ d₀ + (p.1.length + (encNat p.2).length) ≤
        4 * (M * L ^ (d₀ + 1)) := by
      have hp1 : p.1.length ≤ M := by dsimp only [M]; omega
      have hL_le : (encNat p.2).length ≤ L ^ (d₀ + 1) := by omega
      nlinarith
    nlinarith
  · have hln := length_encNat_bits_length_le p.2
    have hpow0 : ((encNat p.2).length + 1) ^ d₀ ≤ ((encNat p.2).length + 1) ^ (d₀ + 1) :=
      Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.le_succ d₀)
    have hpow1 : (encNat p.2).length + 1 ≤ ((encNat p.2).length + 1) ^ (d₀ + 1) :=
      Nat.le_self_pow (by omega) _
    set M := p.2 * p.1.length + p.1.length + 1
    set L := (encNat p.2).length + 1
    have hML : L ^ (d₀ + 1) ≤ M * L ^ (d₀ + 1) :=
      Nat.le_mul_of_pos_left _ (by dsimp only [M]; omega)
    have hM_le : M ≤ M * L ^ (d₀ + 1) :=
      Nat.le_mul_of_pos_right _ (Nat.one_le_pow _ _ (Nat.succ_pos _))
    have hp1 : p.1.length ≤ M := by dsimp only [M]; omega
    have hL_le : (encNat p.2).length ≤ L ^ (d₀ + 1) := by omega
    have h3M : (3 * p.2 + 1) * p.1.length ≤ 3 * M := by dsimp only [M]; nlinarith
    nlinarith

/-- Binary-valued exponentiation `k ^ e` with unary exponent `e` (computable in polynomial time). -/
theorem computableInPolyTime_natPowUnary :
    ComputableInPolyTime (fun p : ℕ × ℕ ↦ p.1 ^ p.2) (encPair encNat encUnary) encNat := by
  have hstep : ComputableInO (fun s : ℕ × ℕ ↦ (s.1, s.2 * s.1))
      (encPair encNat encNat) (encPair encNat encNat)
      (fun s ↦ ((encPair encNat encNat s).length + 1) ^ 3)
      (fun s ↦ (encPair encNat encNat s).length + 1) := by
    have h1 := ComputableInO.fst encNat encNat
    have h2 := ComputableInO.snd encNat encNat
    have hmul := ComputableInO.natMul.comp (h2.prod h1)
    refine (h1.prod hmul).mono 32 (fun s ↦ ?_) (fun s ↦ ?_)
    · simp only [length_encPair]
      set a := (encNat s.1).length
      set b := (encNat s.2).length
      have h1' : (2 * b + 1 + a + 1) ^ 3 ≤ (2 * (2 * a + 1 + b + 1)) ^ 3 :=
        Nat.pow_le_pow_left (by omega) 3
      have h2' : 2 * a + 1 + b ≤ (2 * a + 1 + b + 1) ^ 3 :=
        (Nat.le_succ _).trans (Nat.le_self_pow (by omega) _)
      rw [Nat.mul_pow] at h1'
      nlinarith
    · simp only [length_encPair]; omega
  have hiter_eq : ∀ (k e : ℕ), (fun s : ℕ × ℕ ↦ (s.1, s.2 * s.1))^[e] (k, 1) = (k, k ^ e) := by
    intro k e
    induction e with
    | zero => simp
    | succ e ih =>
      rw [Function.iterate_succ_apply', ih]
      simp [pow_succ]
  have hlen_pow : ∀ k e : ℕ, (encNat (k ^ e)).length ≤ e * ((encNat k).length + 1) + 1 := by
    intro k e
    have hbits_le : ∀ L n, n < 2 ^ L → (encNat n).length ≤ L := by
      intro L
      induction L with
      | zero => intro n h; have hn0 : n = 0 := (by omega); subst hn0; simp [encNat_apply]
      | succ L ih =>
        intro n h
        by_cases hn0 : n = 0
        · subst hn0; simp [encNat_apply]
        · have hdiv : n / 2 < 2 ^ L := by rw [pow_succ'] at h; omega
          have h1 := ih (n / 2) hdiv
          have h2 : (encNat n).length = (encNat (n / 2)).length + 1 := by
            simp only [encNat_apply, nat_bits_cons_bodd hn0, List.length_cons]
          omega
    by_cases he0 : e = 0
    · subst he0; simp [encNat_apply]
    · exact (hbits_le (e * (encNat k).length) (k ^ e) (by
        rw [mul_comm e _, pow_mul]
        exact Nat.pow_lt_pow_left (lt_two_pow_length_encNat k) he0)).trans (by nlinarith)
  have hbin_e : ComputableInPolyTime (fun p : ℕ × ℕ ↦ p.2) (encPair encNat encUnary) encNat :=
    ComputableInPolyTime.unary_to_binary.comp (ComputableInPolyTime.snd encNat encUnary)
  obtain ⟨Te, Se, hTe, hSe, hne⟩ := hbin_e.exists_computableInO
  have hinit : ComputableInO (fun p : ℕ × ℕ ↦ (p.1, 1))
      (encPair encNat encUnary) (encPair encNat encNat)
      (fun p ↦ (encPair encNat encUnary p).length)
      (fun p ↦ (encPair encNat encUnary p).length) := by
    have h1 := ComputableInO.fst encNat encUnary
    have h2 := ComputableInO.const (encIn := encPair encNat encUnary) (encMid := encNat) 1
    exact (h1.prod h2).mono 2 (fun _ ↦ by omega) (fun _ ↦ by omega)
  let B : ℕ × ℕ → ℕ := fun p ↦ 2 * (encNat p.1).length + p.2 * ((encNat p.1).length + 1) + 4
  have hst_bd : ∀ (p : ℕ × ℕ) (j : ℕ), j ≤ p.2 →
      (encPair encNat encNat ((fun s : ℕ × ℕ ↦ (s.1, s.2 * s.1))^[j] (p.1, 1))).length ≤ B p := by
    intro p j hj
    rw [hiter_eq]
    have hl := hlen_pow p.1 j
    simp only [length_encPair, B]
    have : j * ((encNat p.1).length + 1) ≤ p.2 * ((encNat p.1).length + 1) :=
      Nat.mul_le_mul_right _ hj
    omega
  have hit := ComputableInO.iterate
    (encIn := encPair encNat encUnary) (encB := encPair encNat encNat)
    hne hinit hstep
    (R := fun p ↦ (B p + 1) ^ 3) (Q := fun p ↦ B p + 1) (B := B)
    (fun p j hj ↦ Nat.pow_le_pow_left (Nat.succ_le_succ (hst_bd p j hj)) 3)
    (fun p j hj ↦ Nat.succ_le_succ (hst_bd p j hj))
    hst_bd
  have hout : ComputableInO (fun p : ℕ × ℕ ↦ p.1 ^ p.2) (encPair encNat encUnary) encNat _ _ :=
    (hit.snd').of_enc_eq fun p ↦ by simp only [hiter_eq]
  obtain ⟨ce1, de1, hce1⟩ := hTe.exists_le
  obtain ⟨ce2, de2, hce2⟩ := hSe.exists_le
  refine hout.computableInPolyTime ?_ ?_
  · refine PolyBounded.of_forall_le (ce1 + 200) (de1 + 9) fun p ↦ ?_
    set L := (encPair encNat encUnary p).length
    have hp1 : (encNat p.1).length ≤ L := by simp only [L, length_encPair]; omega
    have hp2 : p.2 ≤ L := by
      simp only [L, length_encPair, encUnary_apply, List.length_replicate]; omega
    have hB_le : B p ≤ 4 * (L + 1) ^ 2 := by dsimp only [B]; nlinarith
    have hB3 : (B p + 1) ^ 3 ≤ 125 * (L + 1) ^ 6 := by
      have h5 : B p + 1 ≤ 5 * (L + 1) ^ 2 := by nlinarith
      calc (B p + 1) ^ 3 ≤ (5 * (L + 1) ^ 2) ^ 3 := Nat.pow_le_pow_left h5 3
        _ = 125 * (L + 1) ^ 6 := by ring
    have hTe_le : Te p ≤ ce1 * (L + 1) ^ (de1 + 9) :=
      (hce1 p).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.succ_pos _) (by omega)))
    have hlog_le : (encNat p.2).length ≤ L := (length_encNat_le_self p.2).trans hp2
    have hL7 : (L + 1) ^ 7 ≤ (L + 1) ^ (de1 + 9) :=
      Nat.pow_le_pow_right (Nat.succ_pos _) (by omega)
    have hL1 : L + 1 ≤ (L + 1) ^ 6 := Nat.le_self_pow (by omega) _
    have hL2 : (L + 1) ^ 2 ≤ (L + 1) ^ 6 := Nat.pow_le_pow_right (Nat.succ_pos _) (by omega)
    have hsq : ((encNat p.2).length + 1) ^ 2 ≤ (L + 1) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    have hinner : (B p + 1) ^ 3 + B p + ((encNat p.2).length + 1) ^ 2 ≤ 130 * (L + 1) ^ 6 := by
      nlinarith
    have hprod : (p.2 + 1) * ((B p + 1) ^ 3 + B p + ((encNat p.2).length + 1) ^ 2) ≤
        130 * (L + 1) ^ 7 := by
      calc (p.2 + 1) * ((B p + 1) ^ 3 + B p + ((encNat p.2).length + 1) ^ 2)
          ≤ (L + 1) * (130 * (L + 1) ^ 6) := Nat.mul_le_mul (by omega) hinner
        _ = 130 * (L + 1) ^ 7 := by ring
    nlinarith
  · refine PolyBounded.of_forall_le (ce2 + 20) (de2 + 3) fun p ↦ ?_
    set L := (encPair encNat encUnary p).length
    have hp1 : (encNat p.1).length ≤ L := by simp only [L, length_encPair]; omega
    have hp2 : p.2 ≤ L := by
      simp only [L, length_encPair, encUnary_apply, List.length_replicate]; omega
    have hB_le : B p ≤ 4 * (L + 1) ^ 2 := by dsimp only [B]; nlinarith
    have hSe_le : Se p ≤ ce2 * (L + 1) ^ (de2 + 3) :=
      (hce2 p).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.succ_pos _) (by omega)))
    have hlog_le : (encNat p.2).length ≤ L := (length_encNat_le_self p.2).trans hp2
    have hL2 : (L + 1) ^ 2 ≤ (L + 1) ^ (de2 + 3) :=
      Nat.pow_le_pow_right (Nat.succ_pos _) (by omega)
    have hL1 : L + 1 ≤ (L + 1) ^ 2 := Nat.le_self_pow (by omega) _
    nlinarith

/-! ### 4. Mixed-Radix Indexing and Streaming Slice / Forget / MoveToEnd -/

/-- The `p`-th base-`k` digit of natural number `idx`. -/
@[expose] def baseKDigit (k p idx : ℕ) : ℕ := (idx / k ^ p) % k

theorem baseKDigit_eq (k p idx : ℕ) : baseKDigit k p idx = (idx / k ^ p) % k := rfl

/-- Inserts base-`k` digit `r` at position `p` into index `j`. -/
@[expose] def insertBaseKDigit (k p r j : ℕ) : ℕ :=
  j % k ^ p + r * k ^ p + (j / k ^ p) * k ^ (p + 1)

/-- Removes base-`k` digit at position `p` from index `idx`. -/
@[expose] def removeBaseKDigit (k p idx : ℕ) : ℕ :=
  idx % k ^ p + (idx / k ^ (p + 1)) * k ^ p

theorem baseKDigit_lt {k p idx : ℕ} (hk : 0 < k) : baseKDigit k p idx < k :=
  Nat.mod_lt _ hk

theorem insertBaseKDigit_lt {k len p r j : ℕ} (hp : p < len) (hr : r < k)
    (hj : j < k ^ (len - 1)) : insertBaseKDigit k p r j < k ^ len := by
  unfold insertBaseKDigit
  have hk : 0 < k := Nat.pos_of_ne_zero (by omega)
  have hkp : 0 < k ^ p := Nat.pow_pos hk
  have hdiv : j / k ^ p < k ^ (len - 1 - p) := by
    rw [Nat.div_lt_iff_lt_mul hkp, ← pow_add, Nat.sub_add_cancel (by omega)]
    exact hj
  have hmod : j % k ^ p < k ^ p := Nat.mod_lt j hkp
  have h1 : j % k ^ p + r * k ^ p < k ^ (p + 1) := by
    rw [pow_succ']
    have : (r + 1) * k ^ p ≤ k * k ^ p := Nat.mul_le_mul_right _ hr
    nlinarith
  have h2 : (j / k ^ p + 1) * k ^ (p + 1) ≤ k ^ len := by
    calc (j / k ^ p + 1) * k ^ (p + 1)
        ≤ k ^ (len - 1 - p) * k ^ (p + 1) := Nat.mul_le_mul_right _ hdiv
      _ = k ^ ((len - 1 - p) + (p + 1)) := (pow_add k _ _).symm
      _ = k ^ len := by congr 1; omega
  nlinarith

theorem removeBaseKDigit_lt {k len p idx : ℕ} (hp : p < len) (hidx : idx < k ^ len) :
    removeBaseKDigit k p idx < k ^ (len - 1) := by
  unfold removeBaseKDigit
  have hk : 0 < k := by
    by_contra h0; push Not at h0
    have hk0 : k = 0 := by omega
    subst hk0; rw [zero_pow (by omega)] at hidx; omega
  have hkp : 0 < k ^ p := Nat.pow_pos hk
  have hkp1 : 0 < k ^ (p + 1) := Nat.pow_pos hk
  have hdiv : idx / k ^ (p + 1) < k ^ (len - 1 - p) := by
    rw [Nat.div_lt_iff_lt_mul hkp1, ← pow_add, show len - 1 - p + (p + 1) = len by omega]
    exact hidx
  have hmod : idx % k ^ p < k ^ p := Nat.mod_lt idx hkp
  calc idx % k ^ p + idx / k ^ (p + 1) * k ^ p
      < k ^ p + idx / k ^ (p + 1) * k ^ p := Nat.add_lt_add_right hmod _
    _ = (idx / k ^ (p + 1) + 1) * k ^ p := by ring
    _ ≤ k ^ (len - 1 - p) * k ^ p := Nat.mul_le_mul_right _ hdiv
    _ = k ^ (len - 1) := by rw [← pow_add, Nat.sub_add_cancel (by omega)]

theorem insertBaseKDigit_removeBaseKDigit {k p idx : ℕ} (hk : 0 < k) :
    insertBaseKDigit k p (baseKDigit k p idx) (removeBaseKDigit k p idx) = idx := by
  unfold insertBaseKDigit baseKDigit removeBaseKDigit
  have hkp : 0 < k ^ p := Nat.pow_pos hk
  have hmod : (idx % k ^ p + idx / k ^ (p + 1) * k ^ p) % k ^ p = idx % k ^ p := by
    rw [Nat.add_mul_mod_self_right, Nat.mod_mod]
  have hdiv : (idx % k ^ p + idx / k ^ (p + 1) * k ^ p) / k ^ p = idx / k ^ (p + 1) := by
    rw [Nat.add_mul_div_right _ _ hkp, Nat.div_eq_of_lt (Nat.mod_lt idx hkp), zero_add]
  rw [hmod, hdiv]
  have h1 : idx / k ^ p = (idx / k ^ (p + 1)) * k + (idx / k ^ p) % k := by
    have hdiv2 : idx / k ^ p / k = idx / k ^ (p + 1) := by
      rw [Nat.div_div_eq_div_mul, pow_succ]
    have := Nat.div_add_mod (idx / k ^ p) k
    rw [hdiv2] at this
    linarith
  have h2 := Nat.div_add_mod idx (k ^ p)
  calc idx % k ^ p + (idx / k ^ p) % k * k ^ p + idx / k ^ (p + 1) * k ^ (p + 1)
      = idx % k ^ p + ((idx / k ^ (p + 1)) * k + (idx / k ^ p) % k) * k ^ p := by
        rw [pow_succ']; ring
    _ = idx % k ^ p + (idx / k ^ p) * k ^ p := by rw [← h1]
    _ = idx := by linarith

theorem baseKDigit_insert_eq {k p r j : ℕ} (hr : r < k) :
    baseKDigit k p (insertBaseKDigit k p r j) = r := by
  unfold baseKDigit insertBaseKDigit
  have hk : 0 < k := Nat.pos_of_ne_zero (by omega)
  have hkp : 0 < k ^ p := Nat.pow_pos hk
  have h1 : j % k ^ p + r * k ^ p + j / k ^ p * k ^ (p + 1) =
      j % k ^ p + (r + j / k ^ p * k) * k ^ p := by rw [pow_succ']; ring
  rw [h1, Nat.add_mul_div_right _ _ hkp, Nat.div_eq_of_lt (Nat.mod_lt j hkp), zero_add,
    Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr]

theorem baseKDigit_insert_lt {k p r j q : ℕ} (hk : 0 < k) (hq : q < p) :
    baseKDigit k q (insertBaseKDigit k p r j) = baseKDigit k q j := by
  unfold baseKDigit insertBaseKDigit
  have hkq : 0 < k ^ q := Nat.pow_pos hk
  have h1 : k ^ (p - q - 1) * k * k ^ q = k ^ p := by
    rw [← pow_succ, ← pow_add]; congr 1; omega
  have h2 : k ^ (p - q) * k * k ^ q = k ^ (p + 1) := by
    rw [← pow_succ, ← pow_add]; congr 1; omega
  have hdiv : (j % k ^ p + r * k ^ p + j / k ^ p * k ^ (p + 1)) / k ^ q =
      (j % k ^ p) / k ^ q + (r * k ^ (p - q - 1) + j / k ^ p * k ^ (p - q)) * k := by
    have hmul : r * k ^ p + j / k ^ p * k ^ (p + 1) =
        ((r * k ^ (p - q - 1) + j / k ^ p * k ^ (p - q)) * k) * k ^ q := by
      calc r * k ^ p + j / k ^ p * k ^ (p + 1)
          = r * (k ^ (p - q - 1) * k * k ^ q) + j / k ^ p * (k ^ (p - q) * k * k ^ q) := by
            rw [h1, h2]
        _ = ((r * k ^ (p - q - 1) + j / k ^ p * k ^ (p - q)) * k) * k ^ q := by ring
    rw [Nat.add_assoc, hmul, Nat.add_mul_div_right _ _ hkq]
  rw [hdiv, Nat.add_mul_mod_self_right]
  have hj : j = j % k ^ p + (j / k ^ p * k ^ (p - q - 1) * k) * k ^ q := by
    have hdm := Nat.div_add_mod j (k ^ p)
    calc j = j % k ^ p + j / k ^ p * k ^ p := by linarith
      _ = j % k ^ p + j / k ^ p * (k ^ (p - q - 1) * k * k ^ q) := by rw [h1]
      _ = j % k ^ p + (j / k ^ p * k ^ (p - q - 1) * k) * k ^ q := by ring
  conv_rhs => rw [hj]
  rw [Nat.add_mul_div_right _ _ hkq, Nat.add_mul_mod_self_right]

theorem baseKDigit_insert_gt {k p r j q : ℕ} (hr : r < k) (hq : p < q) :
    baseKDigit k q (insertBaseKDigit k p r j) = baseKDigit k (q - 1) j := by
  unfold baseKDigit insertBaseKDigit
  have hk : 0 < k := Nat.pos_of_ne_zero (by omega)
  have hkp : 0 < k ^ p := Nat.pow_pos hk
  have hkp1 : 0 < k ^ (p + 1) := Nat.pow_pos hk
  have hlt : j % k ^ p + r * k ^ p < k ^ (p + 1) := by
    have hmod := Nat.mod_lt j hkp
    rw [pow_succ']
    have : (r + 1) * k ^ p ≤ k * k ^ p := Nat.mul_le_mul_right _ hr
    nlinarith
  have hdiv1 : (j % k ^ p + r * k ^ p + j / k ^ p * k ^ (p + 1)) / k ^ (p + 1) = j / k ^ p := by
    rw [Nat.add_mul_div_right _ _ hkp1, Nat.div_eq_of_lt hlt, zero_add]
  have hkq : k ^ q = k ^ (p + 1) * k ^ (q - (p + 1)) := by
    rw [← pow_add]; congr 1; omega
  have hkq1 : k ^ (q - 1) = k ^ p * k ^ (q - (p + 1)) := by
    rw [← pow_add]; congr 1; omega
  rw [hkq, ← Nat.div_div_eq_div_mul, hdiv1, Nat.div_div_eq_div_mul, ← hkq1]

/-- Extracts the slice of a `k ^ len`-length bitvector `tab` where base-`k` digit `p` equals `r`. -/
@[expose] def bvSliceAt (k len p r : ℕ) (tab : List Bool) : List Bool :=
  let block := k ^ p
  let reps := k ^ (len - 1 - p)
  let onePeriod :=
    bvRepeat [false] (r * block) ++ bvRepeat [true] block ++ bvRepeat [false] ((k - 1 - r) * block)
  let mask := bvRepeat onePeriod reps
  bvFilterMask tab mask

theorem bvSliceAt_eq (k len p r : ℕ) (tab : List Bool) :
    bvSliceAt k len p r tab =
      bvFilterMask tab
        (bvRepeat
          (bvRepeat [false] (r * k ^ p) ++ bvRepeat [true] (k ^ p) ++
            bvRepeat [false] ((k - 1 - r) * k ^ p))
          (k ^ (len - 1 - p))) := rfl

private theorem insertBaseKDigit_lt_reps {k p r reps j : ℕ} (hr : r < k)
    (hj : j < reps * k ^ p) :
    insertBaseKDigit k p r j < reps * (k * k ^ p) := by
  unfold insertBaseKDigit
  have hk : 0 < k := by omega
  have hkp : 0 < k ^ p := Nat.pow_pos hk
  have hmod : j % k ^ p < k ^ p := Nat.mod_lt j hkp
  have hdiv : j / k ^ p < reps := (Nat.div_lt_iff_lt_mul hkp).mpr hj
  have h1 : j % k ^ p + r * k ^ p < k * k ^ p := by
    have : (r + 1) * k ^ p ≤ k * k ^ p := Nat.mul_le_mul_right _ hr
    nlinarith
  have h2 : (j / k ^ p + 1) * (k * k ^ p) ≤ reps * (k * k ^ p) :=
    Nat.mul_le_mul_right _ hdiv
  calc j % k ^ p + r * k ^ p + j / k ^ p * k ^ (p + 1)
      = (j % k ^ p + r * k ^ p) + j / k ^ p * (k * k ^ p) := by rw [pow_succ']
    _ < k * k ^ p + j / k ^ p * (k * k ^ p) := Nat.add_lt_add_right h1 _
    _ = (j / k ^ p + 1) * (k * k ^ p) := by ring
    _ ≤ reps * (k * k ^ p) := h2

private theorem bvFilterMask_periodic_slice (k p r : ℕ) (hr : r < k) :
    ∀ (reps : ℕ) (tab : List Bool) (hlen : tab.length = reps * (k * k ^ p)),
      let onePeriod :=
        bvRepeat [false] (r * k ^ p) ++ bvRepeat [true] (k ^ p) ++
          bvRepeat [false] ((k - 1 - r) * k ^ p)
      ∃ hlen_out : (bvFilterMask tab (bvRepeat onePeriod reps)).length = reps * k ^ p,
        ∀ (j : ℕ) (hj : j < reps * k ^ p),
          (bvFilterMask tab (bvRepeat onePeriod reps))[j]'(hlen_out ▸ hj) =
            tab[insertBaseKDigit k p r j]'(hlen ▸ insertBaseKDigit_lt_reps hr hj) := by
  intro reps
  induction reps with
  | zero =>
    intro tab hlen
    refine ⟨by simp [bvRepeat_zero, bvFilterMask_nil_right], fun j hj ↦ by omega⟩
  | succ reps ih =>
    intro tab hlen
    dsimp only
    set block := k ^ p
    set onePeriod := bvRepeat [false] (r * block) ++ bvRepeat [true] block ++
      bvRepeat [false] ((k - 1 - r) * block)
    have hP_len : onePeriod.length = k * block := by
      simp only [onePeriod, List.length_append, bvRepeat_length, List.length_singleton, mul_one]
      have : r + 1 + (k - 1 - r) = k := by omega
      nlinarith
    have hsplit : tab = tab.take (k * block) ++ tab.drop (k * block) :=
      (List.take_append_drop _ _).symm
    have hlen1 : (tab.take (k * block)).length = k * block := by
      rw [List.length_take]; exact Nat.min_eq_left (by rw [hlen, Nat.add_mul, one_mul]; omega)
    have hlen2 : (tab.drop (k * block)).length = reps * (k * block) := by
      rw [List.length_drop, hlen, Nat.add_mul, one_mul]; omega
    have hfilt_eq : bvFilterMask tab (bvRepeat onePeriod (reps + 1)) =
        bvFilterMask (tab.take (k * block)) onePeriod ++
          bvFilterMask (tab.drop (k * block)) (bvRepeat onePeriod reps) := by
      conv_lhs => rw [hsplit, bvRepeat_succ]
      exact bvFilterMask_append (hlen1.trans hP_len.symm)
    have hfirst : bvFilterMask (tab.take (k * block)) onePeriod =
        (tab.drop (r * block)).take block := by
      set u := tab.take (k * block)
      have hu_len : u.length = r * block + block + (k - 1 - r) * block := by
        rw [hlen1]; have hsum : r + 1 + (k - 1 - r) = k := by omega
        calc k * block = (r + 1 + (k - 1 - r)) * block := by rw [hsum]
          _ = r * block + block + (k - 1 - r) * block := by ring
      have hu1 : u = u.take (r * block) ++ u.drop (r * block) := (List.take_append_drop _ _).symm
      have hu2 : u.drop (r * block) =
          (u.drop (r * block)).take block ++ (u.drop (r * block)).drop block :=
        (List.take_append_drop _ _).symm
      have hl1 : (u.take (r * block)).length = r * block := by
        rw [List.length_take]; exact Nat.min_eq_left (by omega)
      have hl2 : ((u.drop (r * block)).take block).length = block := by
        rw [List.length_take, List.length_drop]; exact Nat.min_eq_left (by omega)
      have hl3 : ((u.drop (r * block)).drop block).length = (k - 1 - r) * block := by
        rw [List.length_drop, List.length_drop]; omega
      have hrep_f : ∀ n, bvRepeat [false] n = List.replicate n false := fun n ↦ by
        induction n with
        | zero => simp [bvRepeat_zero]
        | succ n ihn => rw [bvRepeat_succ, List.replicate_succ, ihn]; rfl
      have hrep_t : ∀ n, bvRepeat [true] n = List.replicate n true := fun n ↦ by
        induction n with
        | zero => simp [bvRepeat_zero]
        | succ n ihn => rw [bvRepeat_succ, List.replicate_succ, ihn]; rfl
      have hmask : onePeriod = List.replicate (r * block) false ++
          (List.replicate block true ++ List.replicate ((k - 1 - r) * block) false) := by
        simp only [onePeriod, hrep_f, hrep_t, List.append_assoc]
      rw [hmask, hu1, bvFilterMask_append (by rw [hl1, List.length_replicate]),
        bvFilterMask_replicate_false hl1, List.nil_append,
        hu2, bvFilterMask_append (by rw [hl2, List.length_replicate]),
        bvFilterMask_replicate_true hl2, bvFilterMask_replicate_false hl3, List.append_nil]
      refine List.ext_getElem (by
        rw [List.length_take, List.length_drop, List.length_take, List.length_take,
          List.length_drop, hlen, Nat.add_mul, one_mul]
        have : r * block + block ≤ k * block := by have : r + 1 ≤ k := hr; nlinarith
        omega) fun i hi1 hi2 ↦ by
        rw [List.getElem_take, List.getElem_drop, List.getElem_take, List.getElem_take,
          List.getElem_drop]
    have hfirst_len : (bvFilterMask (tab.take (k * block)) onePeriod).length = block := by
      rw [hfirst, List.length_take, List.length_drop, hlen, Nat.add_mul, one_mul]
      have : r * block + block ≤ k * block := by have : r + 1 ≤ k := hr; nlinarith
      omega
    obtain ⟨ih_len, ih_get⟩ := ih (tab.drop (k * block)) hlen2
    have hlen_tot : (bvFilterMask tab (bvRepeat onePeriod (reps + 1))).length =
        (reps + 1) * block := by
      rw [hfilt_eq, List.length_append, hfirst_len, ih_len]; ring
    refine ⟨hlen_tot, fun j hj ↦ ?_⟩
    simp only [hfilt_eq]
    by_cases hjlt : j < block
    · rw [List.getElem_append_left (by rw [hfirst_len]; exact hjlt)]
      simp only [hfirst, List.getElem_take, List.getElem_drop]
      congr 1
      unfold insertBaseKDigit
      rw [Nat.mod_eq_of_lt hjlt, Nat.div_eq_of_lt hjlt]
      ring
    · rw [List.getElem_append_right (by rw [hfirst_len]; omega)]
      simp only [hfirst_len]
      have hj' : j - block < reps * block := by
        change j < (reps + 1) * block at hj
        rw [Nat.add_mul, one_mul] at hj
        omega
      rw [ih_get (j - block) hj', List.getElem_drop]
      congr 1
      unfold insertBaseKDigit
      have hk : 0 < k := by omega
      have hblock_pos : 0 < block := Nat.pow_pos hk
      have hge : block ≤ j := Nat.le_of_not_lt hjlt
      have hmod_sub : (j - block) % block = j % block := (Nat.mod_eq_sub_mod hge).symm
      have hdiv_sub : (j - block) / block + 1 = j / block := by
        have h := Nat.div_eq_sub_div hblock_pos hge; omega
      calc k * block + ((j - block) % block + r * block + (j - block) / block * k ^ (p + 1))
          = j % block + r * block + ((j - block) / block + 1) * (k * block) := by
            rw [hmod_sub, pow_succ']; ring
        _ = j % block + r * block + j / block * k ^ (p + 1) := by rw [hdiv_sub, pow_succ']

theorem bvSliceAt_length {k len p r : ℕ} (hp : p < len) (hr : r < k) {tab : List Bool}
    (hlen : tab.length = k ^ len) :
    (bvSliceAt k len p r tab).length = k ^ (len - 1) := by
  have hmul : k ^ (len - 1 - p) * (k * k ^ p) = k ^ len := by
    rw [← pow_succ', ← pow_add]; congr 1; omega
  have hmul2 : k ^ (len - 1 - p) * k ^ p = k ^ (len - 1) := by
    rw [← pow_add, Nat.sub_add_cancel (by omega)]
  obtain ⟨h1, _⟩ := bvFilterMask_periodic_slice k p r hr (k ^ (len - 1 - p)) tab
    (hlen.trans hmul.symm)
  exact h1.trans hmul2

theorem bvSliceAt_getElem {k len p r : ℕ} (hp : p < len) (hr : r < k) {tab : List Bool}
    (hlen : tab.length = k ^ len) {j : ℕ} (hj : j < k ^ (len - 1)) :
    (bvSliceAt k len p r tab)[j]'(bvSliceAt_length hp hr hlen ▸ hj) =
      tab[insertBaseKDigit k p r j]'(hlen ▸ insertBaseKDigit_lt hp hr hj) := by
  have hmul : k ^ (len - 1 - p) * (k * k ^ p) = k ^ len := by
    rw [← pow_succ', ← pow_add]; congr 1; omega
  have hmul2 : k ^ (len - 1 - p) * k ^ p = k ^ (len - 1) := by
    rw [← pow_add, Nat.sub_add_cancel (by omega)]
  obtain ⟨_, h2⟩ := bvFilterMask_periodic_slice k p r hr (k ^ (len - 1 - p)) tab
    (hlen.trans hmul.symm)
  exact h2 j (hmul2.symm ▸ hj)

/-- Forgets (existentially projects out) coordinate `p` from a `k ^ len`-length bitvector. -/
@[expose] def bvForgetAt (k len p : ℕ) (tab : List Bool) : List Bool :=
  (List.range k).foldl (fun acc r ↦ bvOrPad acc (bvSliceAt k len p r tab)) []

/-- Moves coordinate `p` to the most-significant coordinate `len - 1` of a `k ^ len` bitvector. -/
@[expose] def bvMoveToEndAt (k len p : ℕ) (tab : List Bool) : List Bool :=
  (List.range k).foldl (fun acc r ↦ acc ++ bvSliceAt k len p r tab) []

private theorem bvForgetAt_pref {k len p : ℕ} (hp : p < len) {tab : List Bool}
    (hlen : tab.length = k ^ len) :
    ∀ (m : ℕ) (hm : m ≤ k), 0 < m →
      let res := (List.range m).foldl (fun acc r ↦ bvOrPad acc (bvSliceAt k len p r tab)) []
      ∃ hres : res.length = k ^ (len - 1),
        ∀ (j : ℕ) (hj : j < k ^ (len - 1)),
          res[j]'(hres ▸ hj) = true ↔
            ∃ (r : ℕ) (hr : r < m),
              tab[insertBaseKDigit k p r j]'(hlen ▸ insertBaseKDigit_lt hp (lt_of_lt_of_le hr hm)
                hj) = true := by
  intro m hm hpos
  induction m with
  | zero => omega
  | succ m ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    have hsl_len := bvSliceAt_length hp (by omega : m < k) hlen
    cases m with
    | zero =>
      simp only [List.range_zero, List.foldl_nil, bvOrPad_nil_left]
      refine ⟨hsl_len, fun j hj ↦ ?_⟩
      rw [bvSliceAt_getElem hp (by omega : 0 < k) hlen hj]
      exact ⟨fun h ↦ ⟨0, Nat.zero_lt_one, h⟩, fun ⟨r, hr, h⟩ ↦ by
        have hr0 : r = 0 := by omega
        subst hr0; exact h⟩
    | succ m' =>
      obtain ⟨ih_len, ih_get⟩ := ih (by omega) (Nat.succ_pos m')
      set prev := (List.range (m' + 1)).foldl
        (fun acc r ↦ bvOrPad acc (bvSliceAt k len p r tab)) []
      have hlen_or : (bvOrPad prev (bvSliceAt k len p (m' + 1) tab)).length = k ^ (len - 1) := by
        rw [bvOrPad_length, ih_len, hsl_len, max_self]
      refine ⟨hlen_or, fun j hj ↦ ?_⟩
      have hget := bvOrPad_getElem (ih_len.trans hsl_len.symm) (ih_len.symm ▸ hj)
      rw [hget, Bool.or_eq_true, ih_get j hj, bvSliceAt_getElem hp (by omega : m' + 1 < k) hlen hj]
      constructor
      · rintro (⟨r, hr, h⟩ | h)
        · exact ⟨r, Nat.lt_succ_of_lt hr, h⟩
        · exact ⟨m' + 1, Nat.lt_succ_self _, h⟩
      · rintro ⟨r, hr, h⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hr with hlt | rfl
        · exact Or.inl ⟨r, hlt, h⟩
        · exact Or.inr h

theorem bvForgetAt_length {k len p : ℕ} (hk : 0 < k) (hp : p < len) {tab : List Bool}
    (hlen : tab.length = k ^ len) :
    (bvForgetAt k len p tab).length = k ^ (len - 1) :=
  (bvForgetAt_pref hp hlen k le_rfl hk).1

theorem bvForgetAt_getElem {k len p : ℕ} (hk : 0 < k) (hp : p < len) {tab : List Bool}
    (hlen : tab.length = k ^ len) {j : ℕ} (hj : j < k ^ (len - 1)) :
    (bvForgetAt k len p tab)[j]'(bvForgetAt_length hk hp hlen ▸ hj) = true ↔
      ∃ (r : ℕ) (hr : r < k),
        tab[insertBaseKDigit k p r j]'(hlen ▸ insertBaseKDigit_lt hp hr hj) = true :=
  (bvForgetAt_pref hp hlen k le_rfl hk).2 j hj

private theorem bvMoveToEndAt_pref {k len p : ℕ} (hk : 0 < k) (hp : p < len) {tab : List Bool}
    (hlen : tab.length = k ^ len) :
    ∀ (m : ℕ) (hm : m ≤ k),
      let res := (List.range m).foldl (fun acc r ↦ acc ++ bvSliceAt k len p r tab) []
      ∃ hres : res.length = m * k ^ (len - 1),
        ∀ (idx' : ℕ) (hidx' : idx' < m * k ^ (len - 1)),
          res[idx']'(hres ▸ hidx') =
            tab[insertBaseKDigit k p (idx' / k ^ (len - 1)) (idx' % k ^ (len - 1))]'(
              hlen ▸ insertBaseKDigit_lt hp
                (lt_of_lt_of_le ((Nat.div_lt_iff_lt_mul (Nat.pow_pos hk)).mpr hidx') hm)
                (Nat.mod_lt idx' (Nat.pow_pos hk))) := by
  intro m hm
  induction m with
  | zero =>
    exact ⟨by simp, fun idx' hidx' ↦ by omega⟩
  | succ m ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    obtain ⟨ih_len, ih_get⟩ := ih (by omega)
    have hsl_len := bvSliceAt_length hp (by omega : m < k) hlen
    set prev := (List.range m).foldl (fun acc r ↦ acc ++ bvSliceAt k len p r tab) []
    have hlen_tot : (prev ++ bvSliceAt k len p m tab).length = (m + 1) * k ^ (len - 1) := by
      rw [List.length_append, ih_len, hsl_len]; ring
    refine ⟨hlen_tot, fun idx' hidx' ↦ ?_⟩
    by_cases hlt : idx' < m * k ^ (len - 1)
    · rw [List.getElem_append_left (by rw [ih_len]; exact hlt)]
      exact ih_get idx' hlt
    · rw [List.getElem_append_right (by rw [ih_len]; omega)]
      simp only [ih_len]
      have hsub : idx' - m * k ^ (len - 1) < k ^ (len - 1) := by
        rw [Nat.add_mul, one_mul] at hidx'; omega
      rw [bvSliceAt_getElem hp (by omega : m < k) hlen hsub]
      congr 1
      have hdiv : idx' / k ^ (len - 1) = m := by
        have hge : m * k ^ (len - 1) ≤ idx' := Nat.le_of_not_lt hlt
        have h1 := (Nat.div_lt_iff_lt_mul (Nat.pow_pos hk)).mpr hidx'
        have h2 := (Nat.le_div_iff_mul_le (Nat.pow_pos hk)).mpr hge
        omega
      have hmod : idx' % k ^ (len - 1) = idx' - m * k ^ (len - 1) := by
        have h := Nat.div_add_mod idx' (k ^ (len - 1))
        rw [hdiv, mul_comm] at h
        omega
      rw [hdiv, hmod]

theorem bvMoveToEndAt_length {k len p : ℕ} (hk : 0 < k) (hp : p < len) {tab : List Bool}
    (hlen : tab.length = k ^ len) :
    (bvMoveToEndAt k len p tab).length = k ^ len := by
  have hkk : k * k ^ (len - 1) = k ^ len := by rw [← pow_succ', Nat.sub_add_cancel (by omega)]
  exact (bvMoveToEndAt_pref hk hp hlen k le_rfl).1.trans hkk

theorem bvMoveToEndAt_getElem {k len p : ℕ} (hk : 0 < k) (hp : p < len) {tab : List Bool}
    (hlen : tab.length = k ^ len) {idx' : ℕ} (hidx' : idx' < k ^ len) :
    (bvMoveToEndAt k len p tab)[idx']'(bvMoveToEndAt_length hk hp hlen ▸ hidx') =
      tab[insertBaseKDigit k p (idx' / k ^ (len - 1)) (idx' % k ^ (len - 1))]'(
        hlen ▸ insertBaseKDigit_lt hp
          ((Nat.div_lt_iff_lt_mul (Nat.pow_pos hk)).mpr (by
            rw [← pow_succ', Nat.sub_add_cancel (by omega)]; exact hidx'))
          (Nat.mod_lt idx' (Nat.pow_pos hk))) := by
  have hkk : k * k ^ (len - 1) = k ^ len := by rw [← pow_succ', Nat.sub_add_cancel (by omega)]
  exact (bvMoveToEndAt_pref hk hp hlen k le_rfl).2 idx' (hkk.symm ▸ hidx')

end Papers.arxiv_2604_15274
