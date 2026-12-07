module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kevin Pratt, "Breaking the $2^n$ barrier
   for graph $k$-coloring", arXiv:2607.27159, https://arxiv.org/abs/2607.27159. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO
public import Papers.arxiv_2607_27159.BlockSolverComplexity

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.CounterProgram.Unary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.Words
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Fold
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Iteration
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.NatLength
import Mathlib.Data.List.GetD
import Mathlib.Data.List.Perm.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Polynomial-time graph primitives for Zamir's bounded-degree list-coloring algorithm

This module defines well-formed `k`-list-coloring inputs (`KListColorInput`), masked degrees
(`degInMask`), induced sub-instances (`induceAdjGraph`, `induceListColor`), greedy independent
sets (`greedyIS`), greedy distance-2 independent sets (`greedyDist2IS`), and block-layout
permutations (`buildBlockPerm`), together with their combinatorial guarantees and polynomial-time
multi-tape Turing-machine certificates.

## Main definitions

* `Papers.arxiv_2607_27159.KListColorInput`: `n`-vertex `k`-list-coloring instance with exact
  length-`n` list of length-`k` color availability bitvectors.
* `Papers.arxiv_2607_27159.adjBit`, `Papers.arxiv_2607_27159.degInMask`: bounds-checked
  adjacency and masked vertex degree.
* `Papers.arxiv_2607_27159.induceAdjGraph`, `Papers.arxiv_2607_27159.induceListColor`:
  induced subgraphs and vertex permutations on `ListColorInstance`.
* `Papers.arxiv_2607_27159.greedyIS`, `Papers.arxiv_2607_27159.greedyDist2IS`: greedy
  independent set and greedy distance-2 independent set routines.
* `Papers.arxiv_2607_27159.buildBlockPerm`: permutation placing closed-neighborhood blocks at
  the front of the vertex list for `blockListColorDecide`.

## Main results

* `Papers.arxiv_2607_27159.greedyIS_spec`: independence and cardinality lower bound
  `bitWeight (cand.take G.n) ≤ (Δ + 1) * bitWeight (greedyIS G cand)`.
* `Papers.arxiv_2607_27159.greedyDist2IS_spec`: distance-2 independence and cardinality lower
  bound `bitWeight (cand.take G.n) ≤ ((Δ + 1) * D + 1) * bitWeight (greedyDist2IS G cand)`.
* `Papers.arxiv_2607_27159.buildBlockPerm_validBlockLayout`: exact `ValidBlockLayout`
  certificate for Type-2 leaves in `Theorem thm:zamir`.
-/

public section

namespace Papers.arxiv_2607_27159

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime

/-! ### Well-formed `k`-list-coloring inputs -/

/-- A well-formed `k`-list-coloring input on an `n`-vertex adjacency-matrix graph: `lists` has
length `G.n` and each vertex availability bitvector has exact length `k`. -/
@[ext]
structure KListColorInput (k : ℕ) where
  /-- Underlying adjacency-matrix graph. -/
  G : AdjGraph
  /-- Per-vertex length-`k` color availability bitvectors. -/
  lists : List (List Bool)
  /-- One availability list per vertex. -/
  lists_length : lists.length = G.n
  /-- Every vertex list has width `k`. -/
  lists_width : ∀ l ∈ lists, l.length = k

/-- Forget the well-formedness proofs to obtain a `ListColorInstance`. -/
def KListColorInput.toListColorInstance {k : ℕ} (x : KListColorInput k) : ListColorInstance :=
  ⟨x.G, x.lists⟩

/-- Graph projection of `KListColorInput.toListColorInstance`. -/
@[simp] theorem KListColorInput.toListColorInstance_G {k : ℕ} (x : KListColorInput k) :
    x.toListColorInstance.G = x.G := by rfl

/-- Color-list projection of `KListColorInput.toListColorInstance`. -/
@[simp] theorem KListColorInput.toListColorInstance_lists {k : ℕ} (x : KListColorInput k) :
    x.toListColorInstance.lists = x.lists := by rfl

/-- Canonical encoding of `KListColorInput k`, agreeing with `encListColorInstance`. -/
def encKListColorInput (k : ℕ) : KListColorInput k ↪ List Bool where
  toFun x := encListColorInstance x.toListColorInstance
  inj' x y h := by
    have h1 := encListColorInstance.injective h
    cases x; cases y
    dsimp only [KListColorInput.toListColorInstance] at h1
    cases h1; rfl

/-- Explicit encoding equality for `encKListColorInput`. -/
theorem encKListColorInput_apply {k : ℕ} (x : KListColorInput k) :
    encKListColorInput k x = encListColorInstance x.toListColorInstance := by rfl

/-- Bit-length of `encListColorInstance` when `lists.length ≤ G.n` and widths are `≤ k`. -/
theorem length_encListColorInstance_le_of_wf {k : ℕ} {inst : ListColorInstance}
    (hl : inst.lists.length ≤ inst.G.n) (hw : ∀ l ∈ inst.lists, l.length ≤ k) :
    (encListColorInstance inst).length ≤
      2 * inst.G.n ^ 2 + (2 * k + 5) * inst.G.n + 11 := by
  rw [encListColorInstance_apply, length_encPair]
  have hG := AdjGraph.length_encAdjGraph_le inst.G
  have hL := length_encList_le encBits inst.lists (b := k) fun l hlm => by
    rw [encBits_apply]; exact hw l hlm
  have hmul : inst.lists.length * (2 * k + 1) ≤ inst.G.n * (2 * k + 1) :=
    Nat.mul_le_mul_right _ hl
  nlinarith

/-- Polynomial bit-length bound for `encKListColorInput k x`. -/
theorem length_encKListColorInput_le {k : ℕ} (x : KListColorInput k) :
    (encKListColorInput k x).length ≤
      2 * x.G.n ^ 2 + (2 * k + 5) * x.G.n + 11 := by
  rw [encKListColorInput_apply]
  exact length_encListColorInstance_le_of_wf x.lists_length.le fun l hl => (x.lists_width l hl).le

/-! ### Bounds-checked adjacency, bit updates, and masked degrees -/

/-- Bounds-checked adjacency bit between vertices `u` and `v` in `G`. -/
def adjBit (G : AdjGraph) (u v : ℕ) : Bool :=
  decide (u < G.n) && decide (v < G.n) && G.adj.getD (u * G.n + v) false

/-- Exact unfolding of `adjBit`. -/
theorem adjBit_eq (G : AdjGraph) (u v : ℕ) :
    adjBit G u v =
      (decide (u < G.n) && decide (v < G.n) && G.adj.getD (u * G.n + v) false) := by rfl

/-- `adjBit` is unconditionally irreflexive. -/
theorem adjBit_irrefl (G : AdjGraph) (u : ℕ) : adjBit G u u = false := by
  rw [adjBit_eq]
  by_cases h : u < G.n
  · rw [G.adj_irrefl u h]; simp [h]
  · simp [h]

/-- `adjBit` is unconditionally symmetric. -/
theorem adjBit_symm (G : AdjGraph) (u v : ℕ) : adjBit G u v = adjBit G v u := by
  rw [adjBit_eq, adjBit_eq]
  by_cases hu : u < G.n <;> by_cases hv : v < G.n
  · rw [G.adj_symm u hu v hv]; simp [hu, hv]
  · simp [hu, hv]
  · simp [hu, hv]
  · simp [hu, hv]

/-- `adjBit G u v = true` iff `u, v < G.n` and they are adjacent in `G.toSimpleGraph`. -/
theorem adjBit_eq_true_iff (G : AdjGraph) (u v : ℕ) :
    adjBit G u v = true ↔
      ∃ (hu : u < G.n) (hv : v < G.n), G.toSimpleGraph.Adj ⟨u, hu⟩ ⟨v, hv⟩ := by
  rw [adjBit_eq]
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨hu, hv⟩, hadj⟩
    exact ⟨hu, hv, (AdjGraph.toSimpleGraph_adj_iff G ⟨u, hu⟩ ⟨v, hv⟩).mpr hadj⟩
  · rintro ⟨hu, hv, hadj⟩
    exact ⟨⟨hu, hv⟩, (AdjGraph.toSimpleGraph_adj_iff G ⟨u, hu⟩ ⟨v, hv⟩).mp hadj⟩

/-- `adjBit` is polynomial-time computable. -/
theorem computableInPolyTime_adjBit :
    ComputableInPolyTime (fun p : AdjGraph × (ℕ × ℕ) => adjBit p.1 p.2.1 p.2.2)
      (encPair AdjGraph.encAdjGraph (encPair encUnary encUnary)) encBool := by
  let enc := encPair AdjGraph.encAdjGraph (encPair encUnary encUnary)
  have hG : ComputableInPolyTime (fun p : AdjGraph × (ℕ × ℕ) => p.1) enc AdjGraph.encAdjGraph :=
    fst _ _
  have hu : ComputableInPolyTime (fun p : AdjGraph × (ℕ × ℕ) => p.2.1) enc encUnary :=
    (fst encUnary encUnary).comp (snd _ _)
  have hv : ComputableInPolyTime (fun p : AdjGraph × (ℕ × ℕ) => p.2.2) enc encUnary :=
    (snd encUnary encUnary).comp (snd _ _)
  have hn := computableInPolyTime_adjGraph_n_unary.comp hG
  have hadj := computableInPolyTime_adjGraph_adj.comp hG
  have hlt1 := unary_lt' hu hn
  have hlt2 := unary_lt' hv hn
  have hbit := bitsGetDWithInput hadj (unary_add' (unary_mul.comp (hu.prod hn)) hv) false
  exact (bool_and' (bool_and' hlt1 hlt2) hbit).of_enc_eq fun p => by rw [adjBit_eq]; rfl

/-- Set bit `idx` of a bitvector `bs` to `val` (leaving all other positions unchanged). -/
def setBit (bs : List Bool) (idx : ℕ) (val : Bool) : List Bool :=
  (List.range bs.length).map fun i => if decide (i = idx) then val else bs.getD i false

/-- Length of `setBit bs idx val` equals `bs.length`. -/
theorem length_setBit (bs : List Bool) (idx : ℕ) (val : Bool) :
    (setBit bs idx val).length = bs.length := by
  simp [setBit]

/-- Lookup in `setBit bs idx val` at position `i < bs.length`. -/
theorem getD_setBit {bs : List Bool} {idx i : ℕ} {val : Bool} (hi : i < bs.length) :
    (setBit bs idx val).getD i false = if i = idx then val else bs.getD i false := by
  rw [setBit, List.getD_eq_getElem _ _ (by simp [hi]), List.getElem_map, List.getElem_range]
  by_cases h : i = idx <;> simp [h]

/-- `setBit` is polynomial-time computable. -/
theorem computableInPolyTime_setBit :
    ComputableInPolyTime (fun p : List Bool × (ℕ × Bool) => setBit p.1 p.2.1 p.2.2)
      (encPair encBits (encPair encUnary encBool)) encBits := by
  let enc := encPair encBits (encPair encUnary encBool)
  have hbs : ComputableInPolyTime (fun p : List Bool × (ℕ × Bool) => p.1) enc encBits := fst _ _
  have hidx : ComputableInPolyTime (fun p : List Bool × (ℕ × Bool) => p.2.1) enc encUnary :=
    (fst encUnary encBool).comp (snd _ _)
  have hval : ComputableInPolyTime (fun p : List Bool × (ℕ × Bool) => p.2.2) enc encBool :=
    (snd encUnary encBool).comp (snd _ _)
  have hlen := ComputableInLogSpace.bitsLength.computableInPolyTime.comp hbs
  have hbody : ComputableInPolyTime
      (fun q : (List Bool × (ℕ × Bool)) × ℕ =>
        if decide (q.2 = q.1.2.1) then q.1.2.2 else q.1.1.getD q.2 false)
      (encPair enc encUnary) encBool :=
    (unary_beq (snd enc encUnary) (hidx.comp (fst enc encUnary))).ite
      (hval.comp (fst enc encUnary))
      (bitsGetDWithInput (hbs.comp (fst enc encUnary)) (snd enc encUnary) false)
  exact (mapToBitsWithInput (unary_range' hlen) hbody).of_enc_eq fun p => by
    dsimp only [setBit]; rfl

/-- Number of neighbors of vertex `u` in `G` whose indicator bit in `mask` is `true`. -/
def degInMask (G : AdjGraph) (mask : List Bool) (u : ℕ) : ℕ :=
  bitWeight ((List.range G.n).map fun v => mask.getD v false && adjBit G u v)

/-- Exact unfolding of `degInMask`. -/
theorem degInMask_eq (G : AdjGraph) (mask : List Bool) (u : ℕ) :
    degInMask G mask u =
      bitWeight ((List.range G.n).map fun v => mask.getD v false && adjBit G u v) := by rfl

/-- `degInMask G mask u` equals the Finset cardinality of masked neighbors of `u`. -/
theorem degInMask_eq_card (G : AdjGraph) (mask : List Bool) {u : ℕ} (hu : u < G.n) :
    degInMask G mask u =
      (Finset.univ.filter fun v : Fin G.n =>
        mask.getD v.val false = true ∧ G.toSimpleGraph.Adj ⟨u, hu⟩ v).card := by
  let bs := (List.range G.n).map fun v => mask.getD v false && adjBit G u v
  have hlen : bs.length = G.n := by simp [bs]
  rw [degInMask_eq, bitWeight_eq_card_setOfBits hlen]
  congr 1; ext v
  rw [mem_setOfBits_iff]
  simp only [bs, Finset.mem_filter, Finset.mem_univ, true_and]
  rw [List.getD_eq_getElem _ _ (by simp [v.isLt]), List.getElem_map, List.getElem_range]
  simp only [Bool.and_eq_true, adjBit_eq_true_iff]
  constructor
  · rintro ⟨hm, _, _, hadj⟩; exact ⟨hm, hadj⟩
  · rintro ⟨hm, hadj⟩; exact ⟨hm, hu, v.isLt, hadj⟩

/-- On the all-true mask, `degInMask` equals the Mathlib simple-graph degree. -/
theorem degInMask_all_eq_degree (G : AdjGraph) {u : ℕ} (hu : u < G.n) :
    degInMask G (List.replicate G.n true) u = G.toSimpleGraph.degree ⟨u, hu⟩ := by
  rw [degInMask_eq_card G _ hu, SimpleGraph.degree, SimpleGraph.neighborFinset_def]
  congr 1; ext v
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_toFinset,
    SimpleGraph.mem_neighborSet]
  rw [List.getD_eq_getElem _ _ (by simp [v.isLt]), List.getElem_replicate]
  simp

/-- Monotonicity of `degInMask` with respect to the vertex mask. -/
theorem degInMask_mono {G : AdjGraph} {m1 m2 : List Bool} {u : ℕ}
    (hsub : ∀ v < G.n, m1.getD v false = true → m2.getD v false = true) :
    degInMask G m1 u ≤ degInMask G m2 u := by
  by_cases hu : u < G.n
  · rw [degInMask_eq_card G m1 hu, degInMask_eq_card G m2 hu]
    exact Finset.card_le_card fun v hv => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
      exact ⟨hsub v.val v.isLt hv.1, hv.2⟩
  · have hz : ∀ m, degInMask G m u = 0 := fun m => by
      rw [degInMask_eq]
      have hmap : ((List.range G.n).map fun v => m.getD v false && adjBit G u v) =
          List.replicate G.n false := by
        refine List.eq_replicate_iff.mpr ⟨by simp, fun b hb => ?_⟩
        rcases List.mem_map.mp hb with ⟨v, _, rfl⟩
        simp [adjBit_eq, hu]
      rw [hmap]
      induction G.n with
      | zero => exact bitWeight_nil
      | succ n ih => simp [List.replicate_succ, bitWeight_cons, ih]
    rw [hz m1, hz m2]

/-- `degInMask` is polynomial-time computable in unary. -/
theorem computableInPolyTime_degInMask :
    ComputableInPolyTime (fun p : (AdjGraph × List Bool) × ℕ => degInMask p.1.1 p.1.2 p.2)
      (encPair (encPair AdjGraph.encAdjGraph encBits) encUnary) encUnary := by
  let enc := encPair (encPair AdjGraph.encAdjGraph encBits) encUnary
  have hG : ComputableInPolyTime (fun p : (AdjGraph × List Bool) × ℕ => p.1.1)
      enc AdjGraph.encAdjGraph := (fst _ _).comp (fst _ _)
  have hm : ComputableInPolyTime (fun p : (AdjGraph × List Bool) × ℕ => p.1.2)
      enc encBits := (snd _ _).comp (fst _ _)
  have hu : ComputableInPolyTime (fun p : (AdjGraph × List Bool) × ℕ => p.2)
      enc encUnary := snd _ _
  have hn := computableInPolyTime_adjGraph_n_unary.comp hG
  have hcell : ComputableInPolyTime
      (fun q : ((AdjGraph × List Bool) × ℕ) × ℕ =>
        q.1.1.2.getD q.2 false && adjBit q.1.1.1 q.1.2 q.2)
      (encPair enc encUnary) encBool :=
    bool_and'
      (bitsGetDWithInput (hm.comp (fst enc encUnary)) (snd enc encUnary) false)
      (computableInPolyTime_adjBit.comp
        ((hG.comp (fst enc encUnary)).prod ((hu.comp (fst enc encUnary)).prod (snd enc encUnary))))
  exact (computableInPolyTime_bitWeight.comp
    (mapToBitsWithInput (unary_range' hn) hcell)).of_enc_eq fun p => by
      dsimp only [Function.comp_apply]; rw [degInMask_eq]

/-- `bitWeight` of a length-`n` prefix of a bitvector equals the Finset cardinality of set bits. -/
theorem bitWeight_take_eq_card (n : ℕ) (mask : List Bool) :
    bitWeight (mask.take n) =
      (Finset.univ.filter fun u : Fin n => mask.getD u.val false = true).card := by
  let bs := (List.range n).map fun u => mask.getD u false
  have hlen : bs.length = n := by simp [bs]
  have hcount : bitWeight (mask.take n) = bitWeight bs := by
    have haux : ∀ (m : ℕ) (l : List Bool),
        bitWeight (l.take m) = bitWeight ((List.range m).map fun u => l.getD u false) := by
      intro m
      induction m with
      | zero => intro l; simp [bitWeight_nil]
      | succ m ih =>
        intro l
        cases l with
        | nil =>
          simp only [List.take_nil, bitWeight_nil]
          have hrep : ((List.range (m + 1)).map fun u => ([] : List Bool).getD u false) =
              List.replicate (m + 1) false :=
            List.eq_replicate_iff.mpr ⟨by simp, fun b hb => by
              rcases List.mem_map.mp hb with ⟨u, _, rfl⟩; simp⟩
          rw [hrep]
          have h0 : ∀ t, bitWeight (List.replicate t false) = 0 := fun t => by
            induction t with
            | zero => exact bitWeight_nil
            | succ t iht => simp [List.replicate_succ, bitWeight_cons, iht]
          rw [h0]
        | cons b l =>
          rw [List.take_succ_cons, bitWeight_cons, List.range_succ_eq_map, List.map_cons,
            List.getD_cons_zero, bitWeight_cons, List.map_map]
          have hfn : ((fun u => (b :: l).getD u false) ∘ Nat.succ) = fun u => l.getD u false := by
            funext u; simp
          rw [hfn, ih l]
    exact haux n mask
  rw [hcount, bitWeight_eq_card_setOfBits hlen]
  congr 1; ext u
  rw [mem_setOfBits_iff]
  simp only [bs, Finset.mem_filter, Finset.mem_univ, true_and]
  rw [List.getD_eq_getElem _ _ (by simp [u.isLt]), List.getElem_map, List.getElem_range]

/-! ### Induced subgraphs and vertex permutations (`induceListColor`) -/

private theorem getD_flatMap_list_matrix {α β : Type*} (vs : List α) (f : α → α → β) (d : β)
    {i j : ℕ} (hi : i < vs.length) (hj : j < vs.length) :
    (vs.flatMap fun u => vs.map fun v => f u v).getD (i * vs.length + j) d = f vs[i] vs[j] := by
  have haux : ∀ (xs : List α) (k : ℕ) (hk : k < xs.length),
      (xs.flatMap fun u => vs.map fun v => f u v).getD (k * vs.length + j) d = f xs[k] vs[j] := by
    intro xs
    induction xs with
    | nil => intro k hk; simp at hk
    | cons a xs ih =>
      intro k hk
      rw [List.flatMap_cons]
      cases k with
      | zero =>
        rw [Nat.zero_mul, zero_add,
          List.getD_eq_getElem _ _ (by simp; omega),
          List.getElem_append_left (by simp [hj]),
          List.getElem_map]
        rfl
      | succ k =>
        have hlen1 : (vs.map fun v => f a v).length = vs.length := by simp
        have hlen2 : (xs.flatMap fun u => vs.map fun v => f u v).length =
            xs.length * vs.length := by
          simp [List.length_flatMap, List.sum_replicate]
        have hlt : (k + 1) * vs.length + j < vs.length + xs.length * vs.length := by
          have hk' : k < xs.length := by simpa using hk
          have : (k + 1) * vs.length ≤ xs.length * vs.length :=
            Nat.mul_le_mul_right vs.length hk'
          nlinarith
        rw [List.getD_eq_getElem _ _ (by rw [List.length_append, hlen1, hlen2]; exact hlt),
          List.getElem_append_right (by rw [hlen1]; nlinarith)]
        have hsub : (k + 1) * vs.length + j - (vs.map fun v => f a v).length =
            k * vs.length + j := by rw [hlen1]; ring_nf; omega
        rw [← List.getD_eq_getElem _ d (by rw [hlen2, hsub]; nlinarith), hsub]
        exact ih k (by simpa using hk)
  exact haux vs i hi

/-- Induced adjacency-matrix graph on the vertex list `vs` (using `adjBit` so symmetry and
irreflexivity hold unconditionally). -/
def induceAdjGraph (G : AdjGraph) (vs : List ℕ) : AdjGraph where
  n := vs.length
  adj := vs.flatMap fun u => vs.map fun v => adjBit G u v
  adj_length := by simp [List.length_flatMap, List.sum_replicate]
  adj_irrefl := fun i hi => by
    rw [getD_flatMap_list_matrix vs (adjBit G) false hi hi]
    exact adjBit_irrefl G vs[i]
  adj_symm := fun i hi j hj => by
    rw [getD_flatMap_list_matrix vs (adjBit G) false hi hj,
      getD_flatMap_list_matrix vs (adjBit G) false hj hi]
    exact adjBit_symm G vs[i] vs[j]

/-- Vertex count of `induceAdjGraph G vs`. -/
@[simp] theorem induceAdjGraph_n (G : AdjGraph) (vs : List ℕ) :
    (induceAdjGraph G vs).n = vs.length := by rfl

/-- Adjacency matrix of `induceAdjGraph G vs`. -/
theorem induceAdjGraph_adj (G : AdjGraph) (vs : List ℕ) :
    (induceAdjGraph G vs).adj = vs.flatMap fun u => vs.map fun v => adjBit G u v := by rfl

/-- Adjacency characterization of `induceAdjGraph G vs`. -/
theorem induceAdjGraph_adj_iff (G : AdjGraph) (vs : List ℕ) (i j : Fin (induceAdjGraph G vs).n) :
    (induceAdjGraph G vs).toSimpleGraph.Adj i j ↔
      adjBit G (vs.getD i.val 0) (vs.getD j.val 0) = true := by
  have hi : i.val < vs.length := induceAdjGraph_n G vs ▸ i.isLt
  have hj : j.val < vs.length := induceAdjGraph_n G vs ▸ j.isLt
  rw [AdjGraph.toSimpleGraph_adj_iff]
  change (induceAdjGraph G vs).adj.getD (i.val * vs.length + j.val) false = true ↔ _
  rw [induceAdjGraph_adj, getD_flatMap_list_matrix vs (adjBit G) false hi hj,
    List.getD_eq_getElem _ 0 hi, List.getD_eq_getElem _ 0 hj]

/-- Induced `ListColorInstance` on vertex list `vs`. -/
def induceListColor (inst : ListColorInstance) (vs : List ℕ) : ListColorInstance where
  G := induceAdjGraph inst.G vs
  lists := vs.map fun u => inst.lists.getD u []

/-- Graph field of `induceListColor`. -/
@[simp] theorem induceListColor_G (inst : ListColorInstance) (vs : List ℕ) :
    (induceListColor inst vs).G = induceAdjGraph inst.G vs := by rfl

/-- Lists field of `induceListColor`. -/
@[simp] theorem induceListColor_lists (inst : ListColorInstance) (vs : List ℕ) :
    (induceListColor inst vs).lists = vs.map fun u => inst.lists.getD u [] := by rfl

/-- Adjacency characterization of `induceListColor inst vs`. -/
theorem induceListColor_adj_iff (inst : ListColorInstance) (vs : List ℕ)
    (i j : Fin (induceListColor inst vs).G.n) :
    (induceListColor inst vs).G.toSimpleGraph.Adj i j ↔
      adjBit inst.G (vs.getD i.val 0) (vs.getD j.val 0) = true :=
  induceAdjGraph_adj_iff inst.G vs i j

/-- `induceListColor` is polynomial-time computable. -/
theorem computableInPolyTime_induceListColor :
    ComputableInPolyTime (fun p : ListColorInstance × List ℕ => induceListColor p.1 p.2)
      (encPair encListColorInstance (encList encUnary)) encListColorInstance := by
  let enc := encPair encListColorInstance (encList encUnary)
  have hinst : ComputableInPolyTime (fun p : ListColorInstance × List ℕ => p.1)
      enc encListColorInstance := fst _ _
  have hvs : ComputableInPolyTime (fun p : ListColorInstance × List ℕ => p.2)
      enc (encList encUnary) := snd _ _
  have hG := computableInPolyTime_listColor_G.comp hinst
  have hL := computableInPolyTime_listColor_lists.comp hinst
  have hn_u := (ComputableInLogSpace.listLength (encOut := encUnary)).computableInPolyTime.comp hvs
  have hn_b := unary_to_binary.comp hn_u
  have hrow : ComputableInPolyTime
      (fun q : (ListColorInstance × List ℕ) × ℕ =>
        q.1.2.map fun v => adjBit q.1.1.G q.2 v)
      (encPair enc encUnary) encBits :=
    mapToBitsWithInput (hvs.comp (fst enc encUnary))
      (computableInPolyTime_adjBit.comp
        ((hG.comp ((fst enc encUnary).comp (fst _ _))).prod
          (((snd enc encUnary).comp (fst _ _)).prod (snd _ _))))
  have hadj := flatMapToBitsWithInput (f := fun (p : ListColorInstance × List ℕ) (u : ℕ) =>
      p.2.map fun v => adjBit p.1.G u v) hvs hrow
  have hG_new : ComputableInPolyTime
      (fun p : ListColorInstance × List ℕ => induceAdjGraph p.1.G p.2)
      enc AdjGraph.encAdjGraph :=
    (hn_b.prod hadj).of_enc_eq fun p => by
      rw [AdjGraph.encAdjGraph_apply, induceAdjGraph_n, induceAdjGraph_adj]; rfl
  have hL_new : ComputableInPolyTime
      (fun p : ListColorInstance × List ℕ => p.2.map fun u => p.1.lists.getD u [])
      enc (encList encBits) :=
    mapWithInput hvs (listGetDWithInput (hL.comp (fst enc encUnary)) (snd enc encUnary) [])
  exact (hG_new.prod hL_new).of_enc_eq fun p => by
    rw [encListColorInstance_apply, induceListColor_G, induceListColor_lists]

/-- Cross-module characterization of `HasListColoringAdj`. -/
theorem hasListColoringAdj_iff {k : ℕ} {inst : ListColorInstance} :
    HasListColoringAdj k inst ↔
      HasListColoring inst.G.toSimpleGraph (colorListOf k inst) := by
  have hlay : ValidBlockLayout k 1 inst 0 := validBlockLayout_iff.mpr
    ⟨by simp, fun _ h => absurd h (Nat.not_lt_zero _),
      fun _ h => absurd h (Nat.not_lt_zero _), fun _ h => absurd h (Nat.not_lt_zero _)⟩
  rw [hasListColoringAdj_iff_exists_blockCover (by decide) hlay, hasListColoring_iff]
  constructor
  · rintro ⟨I, hI, hcov⟩
    classical
    have hex : ∀ u : Fin inst.G.n, ∃ c : Fin k, u ∈ I c := fun u => by
      have hu : u ∈ Finset.univ.biUnion I := hcov ▸ Finset.mem_univ u
      rcases Finset.mem_biUnion.mp hu with ⟨c, _, huc⟩
      exact ⟨c, huc⟩
    refine ⟨SimpleGraph.Coloring.mk (fun u => Classical.choose (hex u)) ?_, fun u => ?_⟩
    · intro u v hadj heq
      have hspec := mem_blockFamily_iff.mp (Fintype.mem_piFinset.mp hI (Classical.choose (hex u)))
      exact hspec.2.1 u (Classical.choose_spec (hex u)) v
        (heq ▸ Classical.choose_spec (hex v)) hadj
    · have hspec := mem_blockFamily_iff.mp (Fintype.mem_piFinset.mp hI (Classical.choose (hex u)))
      exact hspec.1 u (Classical.choose_spec (hex u))
  · rintro ⟨col, hcol⟩
    refine ⟨fun c => Finset.univ.filter fun u => col u = c,
      Fintype.mem_piFinset.mpr fun c => mem_blockFamily_iff.mpr ⟨?_, ?_, fun _ h =>
        absurd h (Nat.not_lt_zero _)⟩, ?_⟩
    · intro u hu; have hc := (Finset.mem_filter.mp hu).2; rw [← hc]; exact hcol u
    · intro u hu v hv hadj
      exact col.valid hadj ((Finset.mem_filter.mp hu).2.trans (Finset.mem_filter.mp hv).2.symm)
    · ext u; simp only [Finset.mem_biUnion, Finset.mem_univ, Finset.mem_filter, true_and, iff_true]
      exact ⟨col u, rfl⟩

/-- Permuting the vertices of a `ListColorInstance` preserves `HasListColoringAdj k`. -/
theorem hasListColoringAdj_induce_of_perm {k : ℕ} {inst : ListColorInstance} {vs : List ℕ}
    (hperm : vs.Perm (List.range inst.G.n)) :
    HasListColoringAdj k (induceListColor inst vs) ↔ HasListColoringAdj k inst := by
  have hlen : vs.length = inst.G.n := by simpa using hperm.length_eq
  have hnd : vs.Nodup := hperm.nodup_iff.mpr List.nodup_range
  have hlt : ∀ (i : Fin (induceListColor inst vs).G.n), vs.getD i.val 0 < inst.G.n := fun i => by
    have hi : i.val < vs.length := by simpa [induceListColor_G, induceAdjGraph_n] using i.isLt
    rw [List.getD_eq_getElem _ 0 hi]
    exact List.mem_range.mp (hperm.subset (List.getElem_mem hi))
  have hbij : Function.Bijective
      (fun i : Fin (induceListColor inst vs).G.n =>
        (⟨vs.getD i.val 0, hlt i⟩ : Fin inst.G.n)) := by
    refine ⟨fun i j hij => ?_, fun u => ?_⟩
    · have hi : i.val < vs.length := by simpa [induceListColor_G, induceAdjGraph_n] using i.isLt
      have hj : j.val < vs.length := by simpa [induceListColor_G, induceAdjGraph_n] using j.isLt
      have hval : vs[i.val]'hi = vs[j.val]'hj := by
        have h1 := congrArg Fin.val hij
        dsimp only at h1
        rwa [List.getD_eq_getElem _ 0 hi, List.getD_eq_getElem _ 0 hj] at h1
      have hfin : (⟨i.val, hi⟩ : Fin vs.length) = ⟨j.val, hj⟩ :=
        List.nodup_iff_injective_getElem.mp hnd hval
      exact Fin.ext (congrArg Fin.val hfin)
    · have hmem : u.val ∈ vs := hperm.symm.subset (List.mem_range.mpr u.isLt)
      rcases List.mem_iff_getElem.mp hmem with ⟨i, hi, heq⟩
      have hi' : i < (induceListColor inst vs).G.n := by
        simpa [induceListColor_G, induceAdjGraph_n] using hi
      refine ⟨⟨i, hi'⟩, Fin.ext ?_⟩
      change vs.getD i 0 = u.val
      rw [List.getD_eq_getElem _ 0 hi]; exact heq
  let e : Fin (induceListColor inst vs).G.n ≃ Fin inst.G.n := Equiv.ofBijective _ hbij
  rw [hasListColoringAdj_iff, hasListColoringAdj_iff, hasListColoring_iff, hasListColoring_iff]
  constructor
  · rintro ⟨col, hcol⟩
    refine ⟨SimpleGraph.Coloring.mk (fun u => col (e.symm u)) ?_, fun u => ?_⟩
    · intro u v hadj heq
      have hadj' : (induceListColor inst vs).G.toSimpleGraph.Adj (e.symm u) (e.symm v) := by
        rw [induceListColor_adj_iff, adjBit_eq_true_iff]
        have hu : (⟨vs.getD (e.symm u).val 0, hlt (e.symm u)⟩ : Fin inst.G.n) = u :=
          e.apply_symm_apply u
        have hv : (⟨vs.getD (e.symm v).val 0, hlt (e.symm v)⟩ : Fin inst.G.n) = v :=
          e.apply_symm_apply v
        exact ⟨hlt _, hlt _, by rwa [hu, hv]⟩
      exact col.valid hadj' heq
    · have hc := hcol (e.symm u)
      rw [mem_colorListOf_iff] at hc ⊢
      have hi : (e.symm u).val < vs.length := by
        simpa [induceListColor_G, induceAdjGraph_n] using (e.symm u).isLt
      rw [induceListColor_lists,
        List.getD_eq_getElem (vs.map fun u => inst.lists.getD u []) [] (by simp [hi]),
        List.getElem_map, ← List.getD_eq_getElem _ 0 hi] at hc
      have hu : vs.getD (e.symm u).val 0 = u.val := congrArg Fin.val (e.apply_symm_apply u)
      rwa [hu] at hc
  · rintro ⟨col, hcol⟩
    refine ⟨SimpleGraph.Coloring.mk (fun i => col (e i)) ?_, fun i => ?_⟩
    · intro i j hadj heq
      rw [induceListColor_adj_iff, adjBit_eq_true_iff] at hadj
      rcases hadj with ⟨_, _, hadj'⟩
      exact col.valid hadj' heq
    · have hc := hcol (e i)
      rw [mem_colorListOf_iff] at hc ⊢
      have hi : i.val < vs.length := by simpa [induceListColor_G, induceAdjGraph_n] using i.isLt
      rw [induceListColor_lists,
        List.getD_eq_getElem (vs.map fun u => inst.lists.getD u []) [] (by simp [hi]),
        List.getElem_map, ← List.getD_eq_getElem _ 0 hi]
      exact hc

/-- Removing degree-0 vertices preserves list-colorability iff every removed vertex has a
nonempty color list. -/
theorem hasListColoringAdj_iff_remove_degZero {k : ℕ} (inst : ListColorInstance) :
    let Z := (List.range inst.G.n).filter fun u => decide (degInMask inst.G
      (List.replicate inst.G.n true) u = 0)
    let U := (List.range inst.G.n).filter fun u => decide (0 < degInMask inst.G
      (List.replicate inst.G.n true) u)
    HasListColoringAdj k inst ↔
      (∀ u ∈ Z, ∃ c < k, (inst.lists.getD u []).getD c false = true) ∧
      HasListColoringAdj k (induceListColor inst U) := by
  intro Z U
  rw [hasListColoringAdj_iff, hasListColoringAdj_iff, hasListColoring_iff, hasListColoring_iff]
  constructor
  · rintro ⟨col, hcol⟩
    refine ⟨fun u hu => ?_, ?_⟩
    · have hlt : u < inst.G.n := List.mem_range.mp (List.mem_filter.mp hu).1
      have hc := mem_colorListOf_iff.mp (hcol ⟨u, hlt⟩)
      exact ⟨(col ⟨u, hlt⟩).val, (col ⟨u, hlt⟩).isLt, hc⟩
    · have hU_lt : ∀ i : Fin (induceListColor inst U).G.n, U.getD i.val 0 < inst.G.n := fun i => by
        have hi : i.val < U.length := by simpa [induceListColor_G, induceAdjGraph_n] using i.isLt
        rw [List.getD_eq_getElem _ 0 hi]
        exact List.mem_range.mp (List.mem_filter.mp (List.getElem_mem hi)).1
      refine ⟨SimpleGraph.Coloring.mk (fun i => col ⟨U.getD i.val 0, hU_lt i⟩) ?_, fun i => ?_⟩
      · intro i j hadj heq
        rw [induceListColor_adj_iff, adjBit_eq_true_iff] at hadj
        rcases hadj with ⟨_, _, hadj'⟩
        exact col.valid hadj' heq
      · have hc := mem_colorListOf_iff.mp (hcol ⟨U.getD i.val 0, hU_lt i⟩)
        have hi : i.val < U.length := by simpa [induceListColor_G, induceAdjGraph_n] using i.isLt
        rw [mem_colorListOf_iff, induceListColor_lists,
          List.getD_eq_getElem (U.map fun u => inst.lists.getD u []) [] (by simp [hi]),
          List.getElem_map, ← List.getD_eq_getElem _ 0 hi]
        exact hc
  · rintro ⟨hZ, colU, hcolU⟩
    classical
    have hU_nd : U.Nodup := List.nodup_range.filter _
    have hex : ∀ u : Fin inst.G.n, ∃ c : Fin k,
        c ∈ colorListOf k inst u ∧
        (∀ (i : Fin (induceListColor inst U).G.n), U.getD i.val 0 = u.val → c = colU i) := by
      intro u
      by_cases hdeg : degInMask inst.G (List.replicate inst.G.n true) u.val = 0
      · have huZ : u.val ∈ Z :=
          List.mem_filter.mpr ⟨List.mem_range.mpr u.isLt, decide_eq_true hdeg⟩
        obtain ⟨c, hc_lt, hc_ok⟩ := hZ u.val huZ
        refine ⟨⟨c, hc_lt⟩, mem_colorListOf_iff.mpr hc_ok, fun i hi => ?_⟩
        have hilt : i.val < U.length := by simpa [induceListColor_G, induceAdjGraph_n] using i.isLt
        rw [List.getD_eq_getElem _ 0 hilt] at hi
        have hpos := (List.mem_filter.mp (hi ▸ List.getElem_mem hilt)).2
        simp [hdeg] at hpos
      · have hpos : 0 < degInMask inst.G (List.replicate inst.G.n true) u.val := by omega
        have huU : u.val ∈ U :=
          List.mem_filter.mpr ⟨List.mem_range.mpr u.isLt, decide_eq_true hpos⟩
        rcases List.mem_iff_getElem.mp huU with ⟨idx, hidx, heq⟩
        have hidx' : idx < (induceListColor inst U).G.n := by
          simpa [induceListColor_G, induceAdjGraph_n] using hidx
        refine ⟨colU ⟨idx, hidx'⟩, ?_, fun i hi => ?_⟩
        · have hc := mem_colorListOf_iff.mp (hcolU ⟨idx, hidx'⟩)
          rw [induceListColor_lists,
            List.getD_eq_getElem (U.map fun u => inst.lists.getD u []) [] (by simp [hidx]),
            List.getElem_map, heq] at hc
          exact mem_colorListOf_iff.mpr hc
        · have hilt : i.val < U.length := by
            simpa [induceListColor_G, induceAdjGraph_n] using i.isLt
          rw [List.getD_eq_getElem _ 0 hilt] at hi
          have hfin : (⟨i.val, hilt⟩ : Fin U.length) = ⟨idx, hidx⟩ :=
            List.nodup_iff_injective_getElem.mp hU_nd (hi.trans heq.symm)
          congr 1; exact Fin.ext (congrArg Fin.val hfin).symm
    let colFun : Fin inst.G.n → Fin k := fun u => Classical.choose (hex u)
    have hspec : ∀ u, colFun u ∈ colorListOf k inst u ∧
        ∀ (i : Fin (induceListColor inst U).G.n), U.getD i.val 0 = u.val → colFun u = colU i :=
      fun u => Classical.choose_spec (hex u)
    refine ⟨SimpleGraph.Coloring.mk colFun ?_, fun u => (hspec u).1⟩
    intro u v hadj heq
    have hdu : 0 < degInMask inst.G (List.replicate inst.G.n true) u.val := by
      rw [degInMask_all_eq_degree inst.G u.isLt, SimpleGraph.degree, SimpleGraph.neighborFinset_def]
      exact Finset.card_pos.mpr ⟨v, by simpa [SimpleGraph.mem_neighborSet] using hadj⟩
    have hdv : 0 < degInMask inst.G (List.replicate inst.G.n true) v.val := by
      rw [degInMask_all_eq_degree inst.G v.isLt, SimpleGraph.degree, SimpleGraph.neighborFinset_def]
      exact Finset.card_pos.mpr ⟨u, by simpa [SimpleGraph.mem_neighborSet] using hadj.symm⟩
    have huU : u.val ∈ U := List.mem_filter.mpr ⟨List.mem_range.mpr u.isLt, decide_eq_true hdu⟩
    have hvU : v.val ∈ U := List.mem_filter.mpr ⟨List.mem_range.mpr v.isLt, decide_eq_true hdv⟩
    rcases List.mem_iff_getElem.mp huU with ⟨iu, hiu, hequ⟩
    rcases List.mem_iff_getElem.mp hvU with ⟨iv, hiv, heqv⟩
    have hiu' : iu < (induceListColor inst U).G.n := by
      simpa [induceListColor_G, induceAdjGraph_n] using hiu
    have hiv' : iv < (induceListColor inst U).G.n := by
      simpa [induceListColor_G, induceAdjGraph_n] using hiv
    have hcu := (hspec u).2 ⟨iu, hiu'⟩ (by rw [List.getD_eq_getElem _ 0 hiu]; exact hequ)
    have hcv := (hspec v).2 ⟨iv, hiv'⟩ (by rw [List.getD_eq_getElem _ 0 hiv]; exact heqv)
    have hadjU : (induceListColor inst U).G.toSimpleGraph.Adj ⟨iu, hiu'⟩ ⟨iv, hiv'⟩ := by
      rw [induceListColor_adj_iff, adjBit_eq_true_iff,
        List.getD_eq_getElem _ 0 hiu, List.getD_eq_getElem _ 0 hiv]
      refine ⟨hequ ▸ u.isLt, heqv ▸ v.isLt, ?_⟩
      convert hadj using 1 <;> exact Fin.ext (by assumption)
    exact colU.valid hadjU (hcu.symm.trans (heq.trans hcv))

/-! ### Greedy independent set (`greedyIS`) and distance-2 independent set (`greedyDist2IS`) -/

private def greedyISStep (G : AdjGraph) (cand : List Bool) (acc : List Bool) (u : ℕ) : List Bool :=
  if cand.getD u false && !(List.range G.n).any (fun v => acc.getD v false && adjBit G u v) then
    setBit acc u true
  else acc

/-- Greedy maximal independent set inside the candidate vertex mask `cand`. -/
def greedyIS (G : AdjGraph) (cand : List Bool) : List Bool :=
  (List.range G.n).foldl (greedyISStep G cand) (List.replicate G.n false)

/-- Length, subset, independence, and cardinality guarantee of `greedyIS`. -/
theorem greedyIS_spec (G : AdjGraph) (cand : List Bool) :
    let I := greedyIS G cand
    I.length = G.n ∧
    (∀ u < G.n, I.getD u false = true → cand.getD u false = true) ∧
    (∀ u < G.n, ∀ v < G.n, I.getD u false = true → I.getD v false = true →
      adjBit G u v = false) ∧
    (∀ u < G.n, cand.getD u false = true →
      I.getD u false = true ∨ ∃ v < G.n, I.getD v false = true ∧ adjBit G u v = true) := by
  have hinv : ∀ (t : ℕ) (ht : t ≤ G.n),
      let acc := (List.range t).foldl (greedyISStep G cand) (List.replicate G.n false)
      acc.length = G.n ∧
      (∀ u < G.n, acc.getD u false = true → u < t ∧ cand.getD u false = true) ∧
      (∀ u < G.n, ∀ v < G.n, acc.getD u false = true → acc.getD v false = true →
        adjBit G u v = false) ∧
      (∀ u < t, cand.getD u false = true →
        acc.getD u false = true ∨ ∃ v < G.n, acc.getD v false = true ∧ adjBit G u v = true) := by
    intro t ht
    induction t with
    | zero =>
      refine ⟨by simp, fun u hu h => ?_, fun u hu _ _ h => ?_,
        fun _ h => absurd h (Nat.not_lt_zero _)⟩
      · rw [List.range_zero, List.foldl_nil, List.getD_eq_getElem _ _ (by simp [hu]),
          List.getElem_replicate] at h
        exact absurd h (by decide)
      · rw [List.range_zero, List.foldl_nil, List.getD_eq_getElem _ _ (by simp [hu]),
          List.getElem_replicate] at h
        exact absurd h (by decide)
    | succ t ih =>
      obtain ⟨hlen, hsub, hind, hcov⟩ := ih (by omega)
      set acc := (List.range t).foldl (greedyISStep G cand) (List.replicate G.n false)
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      dsimp only [greedyISStep]
      split_ifs with hadd
      · simp only [Bool.and_eq_true, Bool.not_eq_true', List.any_eq_false, List.mem_range,
          Bool.and_eq_true, not_and] at hadd
        obtain ⟨hct, hno_adj⟩ := hadd
        have hget : ∀ u < G.n, (setBit acc t true).getD u false =
            if u = t then true else acc.getD u false := fun u hu => getD_setBit (hlen.symm ▸ hu)
        refine ⟨by rw [length_setBit, hlen], fun u hu h => ?_, fun u hu v hv h1 h2 => ?_,
          fun u hu hcu => ?_⟩
        · rw [hget u hu] at h; split_ifs at h with hut
          · subst hut; exact ⟨Nat.lt_succ_self _, hct⟩
          · obtain ⟨h1, h2⟩ := hsub u hu h; exact ⟨by omega, h2⟩
        · rw [hget u hu] at h1; rw [hget v hv] at h2
          split_ifs at h1 with hut <;> split_ifs at h2 with hvt
          · rw [hut, hvt]; exact adjBit_irrefl G t
          · rw [hut]
            cases h : adjBit G t v
            · rfl
            · exact absurd h (hno_adj v hv h2)
          · rw [hvt, adjBit_symm]
            cases h : adjBit G t u
            · rfl
            · exact absurd h (hno_adj u hu h1)
          · exact hind u hu v hv h1 h2
        · by_cases hut : u = t
          · subst hut; left; rw [hget u (by omega)]; simp
          · rcases hcov u (by omega) hcu with h1 | ⟨v, hv, hv1, hadj⟩
            · left; rw [hget u (by omega)]; simp only [hut, ↓reduceIte]; exact h1
            · right; refine ⟨v, hv, ?_, hadj⟩
              rw [hget v hv]; split_ifs
              · rfl
              · exact hv1
      · refine ⟨hlen, fun u hu h => ?_, hind, fun u hu hcu => ?_⟩
        · obtain ⟨h1, h2⟩ := hsub u hu h; exact ⟨by omega, h2⟩
        · by_cases hut : u = t
          · subst hut
            rw [hcu] at hadd
            simp only [Bool.true_and, Bool.not_eq_true', List.any_eq_false,
              List.mem_range, not_forall, Classical.not_not] at hadd
            rcases hadd with ⟨v, hv, hv1⟩
            simp only [Bool.and_eq_true] at hv1
            right; exact ⟨v, hv, hv1.1, hv1.2⟩
          · exact hcov u (by omega) hcu
  obtain ⟨hlen, hsub, hind, hcov⟩ := hinv G.n le_rfl
  exact ⟨hlen, fun u hu h => (hsub u hu h).2, hind, hcov⟩

/-- Degree-bounded cardinality lower bound for `greedyIS`: if every candidate vertex has degree at
most `Δ`, then `bitWeight (cand.take G.n) ≤ (Δ + 1) * bitWeight (greedyIS G cand)`. -/
theorem greedyIS_card_bound {G : AdjGraph} {cand : List Bool} {Δ : ℕ}
    (hdeg : ∀ u < G.n, cand.getD u false = true →
      degInMask G (List.replicate G.n true) u ≤ Δ) :
    bitWeight (cand.take G.n) ≤ (Δ + 1) * bitWeight (greedyIS G cand) := by
  obtain ⟨hlen, hsub, _, hcov⟩ := greedyIS_spec G cand
  rw [bitWeight_take_eq_card, bitWeight_eq_card_setOfBits hlen]
  let S : Finset (Fin G.n) := Finset.univ.filter fun u => cand.getD u.val false = true
  let I : Finset (Fin G.n) := setOfBits G.n (greedyIS G cand)
  have hcover : S ⊆ I.biUnion fun v =>
      insert v (G.toSimpleGraph.neighborFinset v) := by
    intro u hu
    have hcu : cand.getD u.val false = true := (Finset.mem_filter.mp hu).2
    rw [Finset.mem_biUnion]
    rcases hcov u.val u.isLt hcu with h1 | ⟨v, hv, hvI, hadj⟩
    · exact ⟨u, mem_setOfBits_iff.mpr h1, Finset.mem_insert_self _ _⟩
    · refine ⟨⟨v, hv⟩, mem_setOfBits_iff.mpr hvI, Finset.mem_insert_of_mem ?_⟩
      rw [SimpleGraph.mem_neighborFinset]
      obtain ⟨_, _, hadj'⟩ := (adjBit_eq_true_iff G u.val v).mp hadj
      exact hadj'.symm
  calc S.card ≤ (I.biUnion fun v => insert v (G.toSimpleGraph.neighborFinset v)).card :=
        Finset.card_le_card hcover
    _ ≤ ∑ v ∈ I, (insert v (G.toSimpleGraph.neighborFinset v)).card := Finset.card_biUnion_le
    _ ≤ ∑ _v ∈ I, (Δ + 1) := by
        refine Finset.sum_le_sum fun v hv => ?_
        have hvI : (greedyIS G cand).getD v.val false = true := mem_setOfBits_iff.mp hv
        have hd := hdeg v.val v.isLt (hsub v.val v.isLt hvI)
        rw [degInMask_all_eq_degree G v.isLt, SimpleGraph.degree, Fin.eta] at hd
        exact (Finset.card_insert_le _ _).trans (by omega)
    _ = (Δ + 1) * I.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]

/-- `greedyIS` is polynomial-time computable. -/
theorem computableInPolyTime_greedyIS :
    ComputableInPolyTime (fun p : AdjGraph × List Bool => greedyIS p.1 p.2)
      (encPair AdjGraph.encAdjGraph encBits) encBits := by
  let encP := encPair AdjGraph.encAdjGraph encBits
  have hG : ComputableInPolyTime (fun p : AdjGraph × List Bool => p.1) encP AdjGraph.encAdjGraph :=
    fst _ _
  have hn := computableInPolyTime_adjGraph_n_unary.comp hG
  have hstep : ComputableInPolyTime
      (fun q : ((AdjGraph × List Bool) × List Bool) × ℕ =>
        greedyISStep q.1.1.1 q.1.1.2 q.1.2 q.2)
      (encPair (encPair encP encBits) encUnary) encBits := by
    let encQ := encPair (encPair encP encBits) encUnary
    have hGq : ComputableInPolyTime (fun q : ((AdjGraph × List Bool) × List Bool) × ℕ => q.1.1.1)
        encQ AdjGraph.encAdjGraph := (fst _ _).comp ((fst _ _).comp (fst _ _))
    have hcand : ComputableInPolyTime (fun q : ((AdjGraph × List Bool) × List Bool) × ℕ => q.1.1.2)
        encQ encBits := (snd _ _).comp ((fst _ _).comp (fst _ _))
    have hacc : ComputableInPolyTime (fun q : ((AdjGraph × List Bool) × List Bool) × ℕ => q.1.2)
        encQ encBits := (snd _ _).comp (fst _ _)
    have hu : ComputableInPolyTime (fun q : ((AdjGraph × List Bool) × List Bool) × ℕ => q.2)
        encQ encUnary := snd _ _
    have hnq := computableInPolyTime_adjGraph_n_unary.comp hGq
    have hhasAdj : ComputableInPolyTime
        (fun q : ((AdjGraph × List Bool) × List Bool) × ℕ =>
          (List.range q.1.1.1.n).any fun v => q.1.2.getD v false && adjBit q.1.1.1 q.2 v)
        encQ encBool :=
      anyWithInput (unary_range' hnq)
        (bool_and'
          (bitsGetDWithInput (hacc.comp (fst encQ encUnary)) (snd encQ encUnary) false)
          (computableInPolyTime_adjBit.comp
            ((hGq.comp (fst encQ encUnary)).prod
              ((hu.comp (fst encQ encUnary)).prod (snd encQ encUnary)))))
    have hcond := bool_and' (bitsGetDWithInput hcand hu false) (bool_not.comp hhasAdj)
    have hset := computableInPolyTime_setBit.comp (hacc.prod (hu.prod (const true)))
    exact (hcond.ite hset hacc).of_enc_eq fun _ => rfl
  have hlen_inv : ∀ (p : AdjGraph × List Bool) (i : ℕ), i ≤ p.1.n →
      (encBits (((List.range p.1.n).take i).foldl (greedyISStep p.1 p.2)
        (List.replicate p.1.n false))).length ≤ (encP p).length := by
    intro p i hi
    rw [encBits_apply]
    have hkeep : ∀ (xs : List ℕ) (acc : List Bool), acc.length = p.1.n →
        (xs.foldl (greedyISStep p.1 p.2) acc).length = p.1.n := by
      intro xs
      induction xs with
      | nil => intro acc h; exact h
      | cons a xs ih =>
        intro acc h
        rw [List.foldl_cons]
        apply ih
        dsimp only [greedyISStep]; split_ifs
        · rw [length_setBit, h]
        · exact h
    rw [hkeep _ _ (List.length_replicate)]
    have := adjGraph_n_le_enc_length p.1
    dsimp only [encP]; rw [length_encPair]; omega
  exact foldlWith id' (unary_range' hn) ((bitsReplicate false).comp hn) hstep
    PolyBounded.self (fun p i hi => hlen_inv p i (by simpa using hi))

/-- Boolean distance-`≤ 2` conflict predicate: `u` and `v` are adjacent or share a common neighbor
in `G`. -/
def dist2Conflict (G : AdjGraph) (u v : ℕ) : Bool :=
  adjBit G u v || (List.range G.n).any fun w => adjBit G u w && adjBit G v w

private def greedyDist2ISStep (G : AdjGraph) (cand : List Bool) (acc : List Bool) (u : ℕ) :
    List Bool :=
  if cand.getD u false && !(List.range G.n).any (fun v => acc.getD v false && dist2Conflict G u v)
  then setBit acc u true
  else acc

/-- Greedy maximal distance-2 independent set inside the candidate vertex mask `cand`. -/
def greedyDist2IS (G : AdjGraph) (cand : List Bool) : List Bool :=
  (List.range G.n).foldl (greedyDist2ISStep G cand) (List.replicate G.n false)

/-- Length, subset, distance-2 independence, and maximality of `greedyDist2IS`. -/
theorem greedyDist2IS_spec (G : AdjGraph) (cand : List Bool) :
    let I := greedyDist2IS G cand
    I.length = G.n ∧
    (∀ u < G.n, I.getD u false = true → cand.getD u false = true) ∧
    (∀ u < G.n, ∀ v < G.n, u ≠ v → I.getD u false = true → I.getD v false = true →
      adjBit G u v = false ∧ ∀ w < G.n, !(adjBit G u w && adjBit G v w) = true) ∧
    (∀ u < G.n, cand.getD u false = true →
      I.getD u false = true ∨
      ∃ v < G.n, I.getD v false = true ∧ dist2Conflict G u v = true) := by
  have hsymm : ∀ u v, dist2Conflict G u v = dist2Conflict G v u := fun u v => by
    simp only [dist2Conflict, adjBit_symm G u v]
    congr 1
    rw [Bool.eq_iff_iff]
    simp only [List.any_eq_true, List.mem_range, Bool.and_eq_true]
    exact ⟨fun ⟨w, hw, h1, h2⟩ => ⟨w, hw, h2, h1⟩, fun ⟨w, hw, h1, h2⟩ => ⟨w, hw, h2, h1⟩⟩
  have hinv : ∀ (t : ℕ) (ht : t ≤ G.n),
      let acc := (List.range t).foldl (greedyDist2ISStep G cand) (List.replicate G.n false)
      acc.length = G.n ∧
      (∀ u < G.n, acc.getD u false = true → u < t ∧ cand.getD u false = true) ∧
      (∀ u < G.n, ∀ v < G.n, u ≠ v → acc.getD u false = true → acc.getD v false = true →
        dist2Conflict G u v = false) ∧
      (∀ u < t, cand.getD u false = true →
        acc.getD u false = true ∨
        ∃ v < G.n, acc.getD v false = true ∧ dist2Conflict G u v = true) := by
    intro t ht
    induction t with
    | zero =>
      refine ⟨by simp, fun u hu h => ?_, fun u hu _ _ _ h => ?_,
        fun _ h => absurd h (Nat.not_lt_zero _)⟩
      · rw [List.range_zero, List.foldl_nil, List.getD_eq_getElem _ _ (by simp [hu]),
          List.getElem_replicate] at h
        exact absurd h (by decide)
      · rw [List.range_zero, List.foldl_nil, List.getD_eq_getElem _ _ (by simp [hu]),
          List.getElem_replicate] at h
        exact absurd h (by decide)
    | succ t ih =>
      obtain ⟨hlen, hsub, hind, hcov⟩ := ih (by omega)
      set acc := (List.range t).foldl (greedyDist2ISStep G cand) (List.replicate G.n false)
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      dsimp only [greedyDist2ISStep]
      split_ifs with hadd
      · simp only [Bool.and_eq_true, Bool.not_eq_true', List.any_eq_false, List.mem_range,
          not_and] at hadd
        obtain ⟨hct, hno⟩ := hadd
        have hget : ∀ u < G.n, (setBit acc t true).getD u false =
            if u = t then true else acc.getD u false := fun u hu => getD_setBit (hlen.symm ▸ hu)
        refine ⟨by rw [length_setBit, hlen], fun u hu h => ?_, fun u hu v hv hne h1 h2 => ?_,
          fun u hu hcu => ?_⟩
        · rw [hget u hu] at h; split_ifs at h with hut
          · subst hut; exact ⟨Nat.lt_succ_self _, hct⟩
          · obtain ⟨h1, h2⟩ := hsub u hu h; exact ⟨by omega, h2⟩
        · rw [hget u hu] at h1; rw [hget v hv] at h2
          split_ifs at h1 with hut <;> split_ifs at h2 with hvt
          · exact absurd (hut.trans hvt.symm) hne
          · rw [hut]
            cases h : dist2Conflict G t v
            · rfl
            · exact absurd h (hno v hv h2)
          · rw [hvt, hsymm]
            cases h : dist2Conflict G t u
            · rfl
            · exact absurd h (hno u hu h1)
          · exact hind u hu v hv hne h1 h2
        · by_cases hut : u = t
          · subst hut; left; rw [hget u (by omega)]; simp
          · rcases hcov u (by omega) hcu with h1 | ⟨v, hv, hv1, hc⟩
            · left; rw [hget u (by omega)]; simp only [hut, ↓reduceIte]; exact h1
            · right; refine ⟨v, hv, ?_, hc⟩
              rw [hget v hv]; split_ifs
              · rfl
              · exact hv1
      · refine ⟨hlen, fun u hu h => ?_, hind, fun u hu hcu => ?_⟩
        · obtain ⟨h1, h2⟩ := hsub u hu h; exact ⟨by omega, h2⟩
        · by_cases hut : u = t
          · subst hut
            rw [hcu] at hadd
            simp only [Bool.true_and, Bool.not_eq_true', List.any_eq_false,
              List.mem_range, not_forall, Classical.not_not] at hadd
            rcases hadd with ⟨v, hv, hv1⟩
            simp only [Bool.and_eq_true] at hv1
            right; exact ⟨v, hv, hv1.1, hv1.2⟩
          · exact hcov u (by omega) hcu
  obtain ⟨hlen, hsub, hind, hcov⟩ := hinv G.n le_rfl
  refine ⟨hlen, fun u hu h => (hsub u hu h).2, fun u hu v hv hne h1 h2 => ?_, hcov⟩
  have hd := hind u hu v hv hne h1 h2
  simp only [dist2Conflict, Bool.or_eq_false_iff, List.any_eq_false, List.mem_range] at hd
  exact ⟨hd.1, fun w hw => by simp [hd.2 w hw]⟩

/-- Cardinality lower bound for `greedyDist2IS` on an independent candidate set `cand` whose
vertices have degree `≤ Δ + 1` and whose external neighbors each have `< D` neighbors in `cand`. -/
theorem greedyDist2IS_card_bound {G : AdjGraph} {cand : List Bool} {Δ D : ℕ}
    (hind_c : ∀ u < G.n, ∀ v < G.n, cand.getD u false = true → cand.getD v false = true →
      adjBit G u v = false)
    (hdeg_c : ∀ v < G.n, cand.getD v false = true →
      degInMask G (List.replicate G.n true) v ≤ Δ + 1)
    (hdeg_ext : ∀ w < G.n, cand.getD w false = false → degInMask G cand w ≤ D) :
    bitWeight (cand.take G.n) ≤ ((Δ + 1) * D + 1) * bitWeight (greedyDist2IS G cand) := by
  obtain ⟨hlen, hsub, _, hcov⟩ := greedyDist2IS_spec G cand
  rw [bitWeight_take_eq_card, bitWeight_eq_card_setOfBits hlen]
  let S : Finset (Fin G.n) := Finset.univ.filter fun u => cand.getD u.val false = true
  let I : Finset (Fin G.n) := setOfBits G.n (greedyDist2IS G cand)
  let ball : Fin G.n → Finset (Fin G.n) := fun v =>
    insert v ((G.toSimpleGraph.neighborFinset v).biUnion fun w =>
      (G.toSimpleGraph.neighborFinset w).filter fun u => cand.getD u.val false = true)
  have hcover : S ⊆ I.biUnion ball := by
    intro u hu
    have hcu : cand.getD u.val false = true := (Finset.mem_filter.mp hu).2
    rw [Finset.mem_biUnion]
    rcases hcov u.val u.isLt hcu with h1 | ⟨v, hv, hvI, hc⟩
    · exact ⟨u, mem_setOfBits_iff.mpr h1, Finset.mem_insert_self _ _⟩
    · refine ⟨⟨v, hv⟩, mem_setOfBits_iff.mpr hvI, ?_⟩
      simp only [dist2Conflict, Bool.or_eq_true, List.any_eq_true, List.mem_range,
        Bool.and_eq_true] at hc
      rcases hc with hadj | ⟨w, hw, huw, hvw⟩
      · have hno := hind_c u.val u.isLt v hv hcu (hsub v hv hvI)
        rw [hno] at hadj; exact absurd hadj (by decide)
      · refine Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨⟨w, hw⟩, ?_, ?_⟩)
        · rw [SimpleGraph.mem_neighborFinset]
          obtain ⟨_, _, hvw'⟩ := (adjBit_eq_true_iff G v w).mp hvw
          exact hvw'
        · rw [Finset.mem_filter, SimpleGraph.mem_neighborFinset]
          obtain ⟨_, _, huw'⟩ := (adjBit_eq_true_iff G u.val w).mp huw
          exact ⟨huw'.symm, hcu⟩
  calc S.card ≤ (I.biUnion ball).card := Finset.card_le_card hcover
    _ ≤ ∑ v ∈ I, (ball v).card := Finset.card_biUnion_le
    _ ≤ ∑ _v ∈ I, ((Δ + 1) * D + 1) := by
        refine Finset.sum_le_sum fun v hv => ?_
        have hvI : (greedyDist2IS G cand).getD v.val false = true := mem_setOfBits_iff.mp hv
        have hvC := hsub v.val v.isLt hvI
        have hdv : (G.toSimpleGraph.neighborFinset v).card ≤ Δ + 1 := by
          have := hdeg_c v.val v.isLt hvC
          rwa [degInMask_all_eq_degree G v.isLt, SimpleGraph.degree, Fin.eta] at this
        have hbi : ((G.toSimpleGraph.neighborFinset v).biUnion fun w =>
            (G.toSimpleGraph.neighborFinset w).filter fun u => cand.getD u.val false = true).card ≤
            (Δ + 1) * D := by
          calc _ ≤ ∑ w ∈ G.toSimpleGraph.neighborFinset v,
                ((G.toSimpleGraph.neighborFinset w).filter fun u => cand.getD u.val false =
                  true).card :=
                Finset.card_biUnion_le
            _ ≤ ∑ _w ∈ G.toSimpleGraph.neighborFinset v, D := by
                refine Finset.sum_le_sum fun w hw => ?_
                have hvw : G.toSimpleGraph.Adj v w :=
                  (SimpleGraph.mem_neighborFinset G.toSimpleGraph v w).mp hw
                have hw_nc : cand.getD w.val false = false := by
                  cases h : cand.getD w.val false
                  · rfl
                  · have hno := hind_c v.val v.isLt w.val w.isLt hvC h
                    have hyes := (adjBit_eq_true_iff G v.val w.val).mpr ⟨v.isLt, w.isLt, hvw⟩
                    rw [hno] at hyes; exact absurd hyes (by decide)
                have hdw := hdeg_ext w.val w.isLt hw_nc
                rw [degInMask_eq_card G cand w.isLt] at hdw
                have heq : (G.toSimpleGraph.neighborFinset w).filter
                    (fun u => cand.getD u.val false = true) =
                    Finset.univ.filter fun u : Fin G.n =>
                      cand.getD u.val false = true ∧ G.toSimpleGraph.Adj w u := by
                  ext u
                  simp [SimpleGraph.mem_neighborFinset, and_comm]
                rwa [heq]
            _ = (G.toSimpleGraph.neighborFinset v).card * D := by rw [Finset.sum_const, smul_eq_mul]
            _ ≤ (Δ + 1) * D := Nat.mul_le_mul_right D hdv
        exact (Finset.card_insert_le _ _).trans (by omega)
    _ = ((Δ + 1) * D + 1) * I.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]

/-- `greedyDist2IS` is polynomial-time computable. -/
theorem computableInPolyTime_greedyDist2IS :
    ComputableInPolyTime (fun p : AdjGraph × List Bool => greedyDist2IS p.1 p.2)
      (encPair AdjGraph.encAdjGraph encBits) encBits := by
  let encP := encPair AdjGraph.encAdjGraph encBits
  have hG : ComputableInPolyTime (fun p : AdjGraph × List Bool => p.1) encP AdjGraph.encAdjGraph :=
    fst _ _
  have hn := computableInPolyTime_adjGraph_n_unary.comp hG
  have hd2 : ComputableInPolyTime
      (fun p : AdjGraph × (ℕ × ℕ) => dist2Conflict p.1 p.2.1 p.2.2)
      (encPair AdjGraph.encAdjGraph (encPair encUnary encUnary)) encBool := by
    let enc := encPair AdjGraph.encAdjGraph (encPair encUnary encUnary)
    have hG' : ComputableInPolyTime (fun p : AdjGraph × (ℕ × ℕ) => p.1) enc AdjGraph.encAdjGraph :=
      fst _ _
    have hu' : ComputableInPolyTime (fun p : AdjGraph × (ℕ × ℕ) => p.2.1) enc encUnary :=
      (fst encUnary encUnary).comp (snd _ _)
    have hv' : ComputableInPolyTime (fun p : AdjGraph × (ℕ × ℕ) => p.2.2) enc encUnary :=
      (snd encUnary encUnary).comp (snd _ _)
    have hcommon : ComputableInPolyTime
        (fun p : AdjGraph × (ℕ × ℕ) =>
          (List.range p.1.n).any fun w => adjBit p.1 p.2.1 w && adjBit p.1 p.2.2 w)
        enc encBool :=
      anyWithInput (test := fun (p : AdjGraph × (ℕ × ℕ)) (w : ℕ) =>
          adjBit p.1 p.2.1 w && adjBit p.1 p.2.2 w)
        (unary_range' (computableInPolyTime_adjGraph_n_unary.comp hG'))
        ((bool_and'
          (computableInPolyTime_adjBit.comp
            ((hG'.comp (fst enc encUnary)).prod
              ((hu'.comp (fst enc encUnary)).prod (snd enc encUnary))))
          (computableInPolyTime_adjBit.comp
            ((hG'.comp (fst enc encUnary)).prod
              ((hv'.comp (fst enc encUnary)).prod (snd enc encUnary))))).of_enc_eq fun _ => rfl)
    exact (bool_or.comp (computableInPolyTime_adjBit.prod hcommon)).of_enc_eq fun p => by
      dsimp only [Function.comp_apply, dist2Conflict]
  have hstep : ComputableInPolyTime
      (fun q : ((AdjGraph × List Bool) × List Bool) × ℕ =>
        greedyDist2ISStep q.1.1.1 q.1.1.2 q.1.2 q.2)
      (encPair (encPair encP encBits) encUnary) encBits := by
    let encQ := encPair (encPair encP encBits) encUnary
    have hGq : ComputableInPolyTime (fun q : ((AdjGraph × List Bool) × List Bool) × ℕ => q.1.1.1)
        encQ AdjGraph.encAdjGraph := (fst _ _).comp ((fst _ _).comp (fst _ _))
    have hcand : ComputableInPolyTime (fun q : ((AdjGraph × List Bool) × List Bool) × ℕ => q.1.1.2)
        encQ encBits := (snd _ _).comp ((fst _ _).comp (fst _ _))
    have hacc : ComputableInPolyTime (fun q : ((AdjGraph × List Bool) × List Bool) × ℕ => q.1.2)
        encQ encBits := (snd _ _).comp (fst _ _)
    have hu : ComputableInPolyTime (fun q : ((AdjGraph × List Bool) × List Bool) × ℕ => q.2)
        encQ encUnary := snd _ _
    have hnq := computableInPolyTime_adjGraph_n_unary.comp hGq
    have hconf : ComputableInPolyTime
        (fun q : ((AdjGraph × List Bool) × List Bool) × ℕ =>
          (List.range q.1.1.1.n).any fun v => q.1.2.getD v false && dist2Conflict q.1.1.1 q.2 v)
        encQ encBool :=
      anyWithInput (unary_range' hnq)
        (bool_and'
          (bitsGetDWithInput (hacc.comp (fst encQ encUnary)) (snd encQ encUnary) false)
          (hd2.comp ((hGq.comp (fst encQ encUnary)).prod
            ((hu.comp (fst encQ encUnary)).prod (snd encQ encUnary)))))
    have hcond := bool_and' (bitsGetDWithInput hcand hu false) (bool_not.comp hconf)
    have hset := computableInPolyTime_setBit.comp (hacc.prod (hu.prod (const true)))
    exact (hcond.ite hset hacc).of_enc_eq fun _ => rfl
  have hlen_inv : ∀ (p : AdjGraph × List Bool) (i : ℕ), i ≤ p.1.n →
      (encBits (((List.range p.1.n).take i).foldl (greedyDist2ISStep p.1 p.2)
        (List.replicate p.1.n false))).length ≤ (encP p).length := by
    intro p i hi
    rw [encBits_apply]
    have hkeep : ∀ (xs : List ℕ) (acc : List Bool), acc.length = p.1.n →
        (xs.foldl (greedyDist2ISStep p.1 p.2) acc).length = p.1.n := by
      intro xs
      induction xs with
      | nil => intro acc h; exact h
      | cons a xs ih =>
        intro acc h
        rw [List.foldl_cons]
        apply ih
        dsimp only [greedyDist2ISStep]; split_ifs
        · rw [length_setBit, h]
        · exact h
    rw [hkeep _ _ (List.length_replicate)]
    have := adjGraph_n_le_enc_length p.1
    dsimp only [encP]; rw [length_encPair]; omega
  exact foldlWith id' (unary_range' hn) ((bitsReplicate false).comp hn) hstep
    PolyBounded.self (fun p i hi => hlen_inv p i (by simpa using hi))

/-! ### Block-layout permutation builder (`buildBlockPerm`) -/

/-- Build a vertex ordering placing each closed neighborhood `v :: N(v)` (`v ∈ iStar`) as a
contiguous front block, followed by all remaining vertices outside `⋃_{v ∈ iStar} N[v]`. -/
def buildBlockPerm (G : AdjGraph) (iStar : List Bool) : List ℕ :=
  let heads := (List.range G.n).filter fun v => iStar.getD v false
  let blocks := heads.flatMap fun v => v :: ((List.range G.n).filter fun w => adjBit G v w)
  let rest := (List.range G.n).filter fun u =>
    !iStar.getD u false && !(List.range G.n).any (fun v => iStar.getD v false && adjBit G v u)
  blocks ++ rest

/-- `buildBlockPerm` is polynomial-time computable. -/
theorem computableInPolyTime_buildBlockPerm :
    ComputableInPolyTime (fun p : AdjGraph × List Bool => buildBlockPerm p.1 p.2)
      (encPair AdjGraph.encAdjGraph encBits) (encList encUnary) := by
  let enc := encPair AdjGraph.encAdjGraph encBits
  have hG : ComputableInPolyTime (fun p : AdjGraph × List Bool => p.1) enc AdjGraph.encAdjGraph :=
    fst _ _
  have hI : ComputableInPolyTime (fun p : AdjGraph × List Bool => p.2) enc encBits := snd _ _
  have hn := computableInPolyTime_adjGraph_n_unary.comp hG
  have hr := unary_range' hn
  have hheads : ComputableInPolyTime
      (fun p : AdjGraph × List Bool => (List.range p.1.n).filter fun v => p.2.getD v false)
      enc (encList encUnary) :=
    filterWithInput hr (bitsGetDWithInput (hI.comp (fst enc encUnary)) (snd enc encUnary) false)
  have hblk : ComputableInPolyTime
      (fun q : (AdjGraph × List Bool) × ℕ =>
        q.2 :: ((List.range q.1.1.n).filter fun w => adjBit q.1.1 q.2 w))
      (encPair enc encUnary) (encList encUnary) :=
    (snd enc encUnary).cons'
      (filterWithInput (hr.comp (fst enc encUnary))
        (computableInPolyTime_adjBit.comp
          ((hG.comp ((fst enc encUnary).comp (fst _ _))).prod
            (((snd enc encUnary).comp (fst _ _)).prod (snd _ _)))))
  have hblocks := flatMapWithInput (f := fun (p : AdjGraph × List Bool) (v : ℕ) =>
      v :: ((List.range p.1.n).filter fun w => adjBit p.1 v w)) hheads hblk
  have hrest : ComputableInPolyTime
      (fun p : AdjGraph × List Bool =>
        (List.range p.1.n).filter fun u =>
          !p.2.getD u false &&
            !(List.range p.1.n).any (fun v => p.2.getD v false && adjBit p.1 v u))
      enc (encList encUnary) :=
    filterWithInput hr
      (bool_and'
        (bool_not.comp (bitsGetDWithInput (hI.comp (fst enc encUnary)) (snd enc encUnary) false))
        (bool_not.comp (anyWithInput (hr.comp (fst enc encUnary))
          (bool_and'
            (bitsGetDWithInput (hI.comp ((fst enc encUnary).comp (fst _ _))) (snd _ _) false)
            (computableInPolyTime_adjBit.comp
              ((hG.comp ((fst enc encUnary).comp (fst _ _))).prod
                ((snd _ _).prod ((snd enc encUnary).comp (fst _ _)))))))))
  exact ((listAppend encUnary).comp (hblocks.prod hrest)).of_enc_eq fun p => by
    dsimp only [Function.comp_apply, buildBlockPerm]

/-- When `iStar` is a distance-2 independent set whose vertices all have degree `d - 1` (`1 ≤ d`)
and every vertex of `inst` has a nonempty color list, `buildBlockPerm inst.G iStar` is a
permutation of `List.range inst.G.n` producing a `ValidBlockLayout k d` with
`m = ((List.range inst.G.n).filter (iStar.getD · false)).length` blocks. -/
theorem buildBlockPerm_validBlockLayout {k d : ℕ} (hd : 1 ≤ d) {inst : ListColorInstance}
    {iStar : List Bool}
    (hdist2 : ∀ u < inst.G.n, ∀ v < inst.G.n, u ≠ v →
      iStar.getD u false = true → iStar.getD v false = true →
      adjBit inst.G u v = false ∧ ∀ w < inst.G.n, !(adjBit inst.G u w && adjBit inst.G v w) = true)
    (hdeg : ∀ v < inst.G.n, iStar.getD v false = true →
      degInMask inst.G (List.replicate inst.G.n true) v = d - 1)
    (hnonempty : ∀ u < inst.G.n, ∃ c < k, (inst.lists.getD u []).getD c false = true) :
    let vs := buildBlockPerm inst.G iStar
    let m := ((List.range inst.G.n).filter fun v => iStar.getD v false).length
    vs.Perm (List.range inst.G.n) ∧
    ValidBlockLayout k d (induceListColor inst vs) m := by
  intro vs m
  set heads := (List.range inst.G.n).filter fun v => iStar.getD v false
  set blkFn : ℕ → List ℕ := fun v => v :: ((List.range inst.G.n).filter fun w => adjBit inst.G v w)
  set blocks := heads.flatMap blkFn
  set rest := (List.range inst.G.n).filter fun u =>
    !iStar.getD u false &&
      !(List.range inst.G.n).any (fun v => iStar.getD v false && adjBit inst.G v u)
  have hheads_nd : heads.Nodup := List.nodup_range.filter _
  have hblk_len : ∀ v ∈ heads, (blkFn v).length = d := by
    intro v hv
    obtain ⟨hv_lt, hvI⟩ := List.mem_filter.mp hv
    rw [List.mem_range] at hv_lt
    have hdv := hdeg v hv_lt hvI
    rw [degInMask_all_eq_degree inst.G hv_lt, SimpleGraph.degree,
      SimpleGraph.neighborFinset_def] at hdv
    have hfilt_len : ((List.range inst.G.n).filter fun w => adjBit inst.G v w).length = d - 1 := by
      have hcard : ((List.range inst.G.n).filter fun w => adjBit inst.G v w).length =
          (Finset.univ.filter fun w : Fin inst.G.n => inst.G.toSimpleGraph.Adj ⟨v,
            hv_lt⟩ w).card := by
        have hbw := bitWeight_eq_card_setOfBits
          (n := inst.G.n) (bs := (List.range inst.G.n).map fun w => adjBit inst.G v w) (by simp)
        have hlen_f : ((List.range inst.G.n).filter fun w => adjBit inst.G v w).length =
            bitWeight ((List.range inst.G.n).map fun w => adjBit inst.G v w) := by
          have : ∀ (l : List ℕ) (p : ℕ → Bool),
              (l.filter p).length = bitWeight (l.map p) := by
            intro l p
            induction l with
            | nil => simp [bitWeight_nil]
            | cons a l ih =>
              rw [List.filter_cons, List.map_cons, bitWeight_cons]
              cases p a
              · simp [ih]
              · simp [ih]; omega
          exact this (List.range inst.G.n) (adjBit inst.G v)
        rw [hlen_f, hbw]
        congr 1; ext w
        rw [mem_setOfBits_iff]
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rw [List.getD_eq_getElem _ _ (by simp [w.isLt]), List.getElem_map, List.getElem_range,
          adjBit_eq_true_iff]
        exact ⟨fun ⟨_, _, h⟩ => h, fun h => ⟨hv_lt, w.isLt, h⟩⟩
      rw [hcard]
      have heq : (Finset.univ.filter fun w : Fin inst.G.n => inst.G.toSimpleGraph.Adj ⟨v,
        hv_lt⟩ w) =
          (inst.G.toSimpleGraph.neighborSet ⟨v, hv_lt⟩).toFinset := by
        ext w; simp [SimpleGraph.mem_neighborSet]
      rw [heq, hdv]
    simp [blkFn, hfilt_len]; omega
  have hblk_nd : ∀ v ∈ heads, (blkFn v).Nodup := by
    intro v hv
    rw [List.nodup_cons]
    refine ⟨fun hmem => ?_, List.nodup_range.filter _⟩
    have hadj := (List.mem_filter.mp hmem).2
    rw [adjBit_irrefl] at hadj; exact absurd hadj (by decide)
  have hblk_disj : ∀ v1 ∈ heads, ∀ v2 ∈ heads, v1 ≠ v2 → ∀ u, u ∈ blkFn v1 → u ∉ blkFn v2 := by
    intro v1 hv1 v2 hv2 hne u hu1 hu2
    obtain ⟨h1lt, h1I⟩ := List.mem_filter.mp hv1
    obtain ⟨h2lt, h2I⟩ := List.mem_filter.mp hv2
    rw [List.mem_range] at h1lt h2lt
    obtain ⟨hno_adj, hno_cn⟩ := hdist2 v1 h1lt v2 h2lt hne h1I h2I
    rcases List.mem_cons.mp hu1 with rfl | hu1' <;> rcases List.mem_cons.mp hu2 with hEq | hu2'
    · exact hne hEq
    · have ha := (List.mem_filter.mp hu2').2
      rw [adjBit_symm, hno_adj] at ha; exact absurd ha (by decide)
    · subst hEq
      have ha := (List.mem_filter.mp hu1').2
      rw [hno_adj] at ha; exact absurd ha (by decide)
    · obtain ⟨hult, ha1⟩ := List.mem_filter.mp hu1'
      have ha2 := (List.mem_filter.mp hu2').2
      have hnc := hno_cn u (List.mem_range.mp hult)
      simp [ha1, ha2] at hnc
  have hblocks_nd : blocks.Nodup := by
    rw [List.nodup_flatMap]
    refine ⟨hblk_nd, ?_⟩
    exact hheads_nd.imp_of_mem fun {a b} ha hb hne u hu1 hu2 =>
      hblk_disj a ha b hb hne u hu1 hu2
  have hmem_blocks : ∀ u, u ∈ blocks ↔
      u < inst.G.n ∧ (iStar.getD u false = true ∨
        ∃ v < inst.G.n, iStar.getD v false = true ∧ adjBit inst.G v u = true) := by
    intro u
    simp only [blocks, List.mem_flatMap, heads, List.mem_filter, List.mem_range, blkFn,
      List.mem_cons]
    constructor
    · rintro ⟨v, ⟨hvlt, hvI⟩, rfl | ⟨hult, hadj⟩⟩
      · exact ⟨hvlt, Or.inl hvI⟩
      · exact ⟨hult, Or.inr ⟨v, hvlt, hvI, hadj⟩⟩
    · rintro ⟨hult, hI | ⟨v, hvlt, hvI, hadj⟩⟩
      · exact ⟨u, ⟨hult, hI⟩, Or.inl rfl⟩
      · exact ⟨v, ⟨hvlt, hvI⟩, Or.inr ⟨hult, hadj⟩⟩
  have hrest_nd : rest.Nodup := List.nodup_range.filter _
  have hdisj_br : ∀ u ∈ blocks, u ∉ rest := by
    intro u hub hur
    have h1 := (hmem_blocks u).mp hub
    have h2 := (List.mem_filter.mp hur).2
    simp only [Bool.and_eq_true, Bool.not_eq_true', List.any_eq_false, List.mem_range] at h2
    rcases h1.2 with hI | ⟨v, hvlt, hvI, hadj⟩
    · rw [hI] at h2; exact absurd h2.1 (by decide)
    · exact h2.2 v hvlt ⟨hvI, hadj⟩
  have hvs_nd : vs.Nodup :=
    List.nodup_append.mpr ⟨hblocks_nd, hrest_nd, fun a ha b hb hab => hdisj_br a ha (hab ▸ hb)⟩
  have hvs_perm : vs.Perm (List.range inst.G.n) := by
    refine (List.perm_ext_iff_of_nodup hvs_nd List.nodup_range).mpr fun u => ?_
    simp only [vs, buildBlockPerm, List.mem_append, List.mem_range]
    constructor
    · rintro (hb | hr)
      · exact ((hmem_blocks u).mp hb).1
      · exact List.mem_range.mp (List.mem_filter.mp hr).1
    · intro hult
      by_cases h : iStar.getD u false = true ∨
          ∃ v < inst.G.n, iStar.getD v false = true ∧ adjBit inst.G v u = true
      · exact Or.inl ((hmem_blocks u).mpr ⟨hult, h⟩)
      · push Not at h
        refine Or.inr (List.mem_filter.mpr ⟨List.mem_range.mpr hult, ?_⟩)
        simp only [Bool.and_eq_true, Bool.not_eq_true', List.any_eq_false, List.mem_range]
        refine ⟨by cases hb : iStar.getD u false <;> simp_all, fun v hv => ?_⟩
        cases hb : iStar.getD v false
        · simp
        · cases ha : adjBit inst.G v u
          · simp
          · exact absurd ha (h.2 v hv hb)
  have hblocks_len : blocks.length = m * d := by
    have hmap : heads.map (fun v => (blkFn v).length) = List.replicate m d :=
      List.eq_replicate_iff.mpr ⟨by rw [List.length_map], fun l hl => by
        rcases List.mem_map.mp hl with ⟨v, hv, rfl⟩; exact hblk_len v hv⟩
    rw [List.length_flatMap, hmap, List.sum_replicate, smul_eq_mul]
  have hget_block : ∀ (j : ℕ) (hj : j < m) (i : ℕ) (hi : i < d),
      vs.getD (j * d + i) 0 = (blkFn (heads[j]'hj)).getD i 0 := by
    intro j hj i hi
    have haux : ∀ (xs : List ℕ) (hxs : ∀ v ∈ xs, (blkFn v).length =
      d) (j' : ℕ) (hj' : j' < xs.length),
        (xs.flatMap blkFn).getD (j' * d + i) 0 = (blkFn (xs[j']'hj')).getD i 0 := by
      intro xs
      induction xs with
      | nil => intro _ j' hj'; simp at hj'
      | cons a xs ih =>
        intro hxs j' hj'
        rw [List.flatMap_cons]
        have ha : (blkFn a).length = d := hxs a List.mem_cons_self
        have hxs_len : (xs.flatMap blkFn).length = xs.length * d := by
          have hm : xs.map (fun v => (blkFn v).length) = List.replicate xs.length d :=
            List.eq_replicate_iff.mpr ⟨by simp, fun l hl => by
              rcases List.mem_map.mp hl with ⟨v, hv, rfl⟩
              exact hxs v (List.mem_cons_of_mem _ hv)⟩
          rw [List.length_flatMap, hm, List.sum_replicate, smul_eq_mul]
        cases j' with
        | zero =>
          rw [Nat.zero_mul, zero_add,
            List.getD_eq_getElem _ 0 (by rw [List.length_append, ha]; omega),
            List.getElem_append_left (by rw [ha]; exact hi),
            ← List.getD_eq_getElem _ 0 (by rw [ha]; exact hi)]
          rfl
        | succ j' =>
          have hj'' : j' < xs.length := by simpa using hj'
          have hlt : (j' + 1) * d + i < d + xs.length * d := by
            have : (j' + 1) * d ≤ xs.length * d := Nat.mul_le_mul_right d hj''
            nlinarith
          rw [List.getD_eq_getElem _ _ (by rw [List.length_append, ha, hxs_len]; exact hlt),
            List.getElem_append_right (by rw [ha]; nlinarith)]
          have hsub : (j' + 1) * d + i - (blkFn a).length = j' * d + i := by rw [ha]; ring_nf; omega
          rw [← List.getD_eq_getElem _ _ (by rw [hxs_len, hsub]; nlinarith), hsub]
          exact ih (fun v hv => hxs v (List.mem_cons_of_mem _ hv)) j' hj''
    have hlt_b : j * d + i < blocks.length := by
      rw [hblocks_len]
      have : (j + 1) * d ≤ m * d := Nat.mul_le_mul_right d hj
      nlinarith
    have hvs_eq : vs = blocks ++ rest := rfl
    rw [hvs_eq, List.getD_eq_getElem _ _ (by rw [List.length_append]; omega),
      List.getElem_append_left hlt_b, ← List.getD_eq_getElem _ _ hlt_b]
    exact haux heads hblk_len j hj
  have hget_head : ∀ (j : ℕ) (hj : j < m), vs.getD (j * d) 0 = heads[j]'hj := by
    intro j hj
    have h := hget_block j hj 0 hd
    simpa [blkFn] using h
  have hvs_len : vs.length = inst.G.n := by simpa using hvs_perm.length_eq
  refine ⟨hvs_perm, validBlockLayout_iff.mpr ⟨?_, ?_, ?_, ?_⟩⟩
  · rw [induceListColor_G, induceAdjGraph_n]
    have h1 : blocks.length ≤ vs.length := by
      change blocks.length ≤ (blocks ++ rest).length; rw [List.length_append]; omega
    omega
  · intro j hj
    have hjlt : j * d < vs.length := by
      have h1 : blocks.length ≤ vs.length := by
        change blocks.length ≤ (blocks ++ rest).length; rw [List.length_append]; omega
      have : (j + 1) * d ≤ m * d := Nat.mul_le_mul_right d hj
      nlinarith
    rw [induceListColor_lists, List.getD_eq_getElem _ _ (by simp [hjlt]), List.getElem_map]
    have hlt_v : vs[j * d] < inst.G.n :=
      List.mem_range.mp (hvs_perm.subset (List.getElem_mem hjlt))
    exact hnonempty vs[j * d] hlt_v
  · intro j1 hj1 j2 hj2 h1 h2 hadj
    rw [induceListColor_adj_iff, hget_head j1 hj1, hget_head j2 hj2] at hadj
    by_cases heq : j1 = j2
    · subst heq; rw [adjBit_irrefl] at hadj; exact absurd hadj (by decide)
    · have hne : heads[j1] ≠ heads[j2] := fun h => by
        have hfin : (⟨j1, hj1⟩ : Fin heads.length) = ⟨j2, hj2⟩ :=
          List.nodup_iff_injective_getElem.mp hheads_nd h
        exact heq (congrArg Fin.val hfin)
      obtain ⟨h1lt, h1I⟩ := List.mem_filter.mp (List.getElem_mem hj1)
      obtain ⟨h2lt, h2I⟩ := List.mem_filter.mp (List.getElem_mem hj2)
      have hno := (hdist2 _ (List.mem_range.mp h1lt) _ (List.mem_range.mp h2lt) hne h1I h2I).1
      rw [hno] at hadj; exact absurd hadj (by decide)
  · intro j hj hjd u hadj
    rw [induceListColor_adj_iff, hget_head j hj] at hadj
    have hu_lt_vs : u.val < vs.length := by simpa [induceListColor_G, induceAdjGraph_n] using u.isLt
    rw [List.getD_eq_getElem _ 0 hu_lt_vs] at hadj
    have hu_lt_n : vs[u.val]'hu_lt_vs < inst.G.n :=
      List.mem_range.mp (hvs_perm.subset (List.getElem_mem hu_lt_vs))
    have hu_in_blk : vs[u.val]'hu_lt_vs ∈ blkFn (heads[j]'hj) :=
      List.mem_cons_of_mem _ (List.mem_filter.mpr ⟨List.mem_range.mpr hu_lt_n, hadj⟩)
    rcases List.mem_iff_getElem.mp hu_in_blk with ⟨i, hi_len, hi_eq⟩
    have hi_d : i < d := by rw [hblk_len _ (List.getElem_mem hj)] at hi_len; exact hi_len
    have hget := hget_block j hj i hi_d
    have hlt_ji : j * d + i < vs.length := by
      have h1 : blocks.length ≤ vs.length := by
        change blocks.length ≤ (blocks ++ rest).length; rw [List.length_append]; omega
      have : (j + 1) * d ≤ m * d := Nat.mul_le_mul_right d hj
      nlinarith
    rw [List.getD_eq_getElem _ 0 hlt_ji, List.getD_eq_getElem _ 0 hi_len, hi_eq] at hget
    have hfin : (⟨j * d + i, hlt_ji⟩ : Fin vs.length) = ⟨u.val, hu_lt_vs⟩ :=
      List.nodup_iff_injective_getElem.mp hvs_nd hget
    have hu_eq : j * d + i = u.val := congrArg Fin.val hfin
    exact ⟨by omega, by nlinarith⟩

end Papers.arxiv_2607_27159
