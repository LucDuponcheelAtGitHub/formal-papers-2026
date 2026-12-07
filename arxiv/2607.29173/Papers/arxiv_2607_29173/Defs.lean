module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zekai Wu, Jiabao Jin, Peng Cheng, Wangze
   Ni, Haoyang Li, Lei Chen, Junjie Yao, Jingkuan Song, Heng Tao Shen, "MERIT: Efficient
   In-Place Deletion for Dynamic Graph-Based Approximate Nearest Neighbor Indexes",
   arXiv:2607.29173, https://arxiv.org/abs/2607.29173. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.Digraph.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Image
public import Mathlib.Logic.Relation

/-!
# Core Definitions for MERIT Dynamic Graph-Based ANNS

This module defines the shared mathematical structures for the formalization of
Zekai Wu et al., *"MERIT: Efficient In-Place Deletion for Dynamic Graph-Based Approximate Nearest
Neighbor Indexes"* (`arXiv:2607.29173`), Sections 2 and 4.

## Main definitions

* `Papers.arxiv_2607_29173.meritVerBits`, `Papers.arxiv_2607_29173.meritIdBits`,
  `Papers.arxiv_2607_29173.meritMaxVersion`: bit-width and wrap-around constants for the 64-bit
  versioned edge layout (Section 4.3, Section 5.2).
* `Papers.arxiv_2607_29173.VersionedEdge`: a stored outgoing adjacency entry `(target, version)`.
* `Papers.arxiv_2607_29173.DynamicGraphIndex`: an asymmetric in-place dynamic proximity graph
  index storing outgoing versioned adjacency lists, a logical invalidation bitmap, a global target
  version table, and maximum out-degree bound `M` (Table 1, Sections 2.1, 4.1, 4.3).
* `Papers.arxiv_2607_29173.DynamicGraphIndex.EdgeValid`,
  `Papers.arxiv_2607_29173.DynamicGraphIndex.validOutNeighbors`,
  `Papers.arxiv_2607_29173.DynamicGraphIndex.toValidDigraph`,
  `Papers.arxiv_2607_29173.DynamicGraphIndex.inNeighbors`: valid-edge predicate, filtered
  neighborhoods, induced valid `Digraph`, and incoming-neighbor sets (Sections 3.1, 4.3).
* `Papers.arxiv_2607_29173.DynamicGraphIndex.markInvalid`,
  `Papers.arxiv_2607_29173.DynamicGraphIndex.bumpVersion`,
  `Papers.arxiv_2607_29173.DynamicGraphIndex.clearOutEdges`,
  `Papers.arxiv_2607_29173.DynamicGraphIndex.compactAdjList`,
  `Papers.arxiv_2607_29173.DynamicGraphIndex.reuseSlot`: atomic index transitions corresponding
  to Algorithm 2 (`MERIT-Delete`) and Section 4.3.
-/

public section

namespace Papers.arxiv_2607_29173

/-! ### Bit-width constants (Section 4.3 & Section 5.2, `main.tex:660-668, 690`) -/

/-- Number of high bits allocated to the target version in MERIT's 64-bit edge word layout
(`main.tex:660`). -/
@[expose] def meritVerBits : ℕ := 16

/-- Number of low bits allocated to the target vertex identifier in MERIT's 64-bit edge word layout
(`main.tex:660`). -/
@[expose] def meritIdBits : ℕ := 48

/-- Deterministic wrap-around threshold `V_max = 2^16 = 65536` for the 16-bit target version counter
(`main.tex:690`). -/
@[expose] def meritMaxVersion : ℕ := 2 ^ meritVerBits

/-- `meritMaxVersion` equals `2 ^ meritVerBits` (`main.tex:690`). -/
theorem meritMaxVersion_eq_pow : meritMaxVersion = 2 ^ meritVerBits := by
  rfl

/-- `meritMaxVersion` equals `65536` (`main.tex:690`). -/
theorem meritMaxVersion_eq : meritMaxVersion = 65536 := by
  decide

/-! ### Versioned outgoing adjacency entries and dynamic graph index -/

/-- A stored versioned outgoing edge entry `(target, version)` carrying the target vertex slot and
the target version captured when the edge was created (Section 4.3, `main.tex:660-670`). -/
@[ext]
structure VersionedEdge (V : Type*) (bVer : ℕ) where
  /-- The destination vertex slot `v` of the directed edge `u -> v`. -/
  target : V
  /-- The target version `ν_e` stamped when the edge was created. -/
  version : BitVec bVer
  deriving DecidableEq

/-- An asymmetric dynamic graph-based ANNS index with versioned outgoing edges, a logical
invalidation bitmap, a global target version table `V`, and maximum out-degree bound `M`
(Table 1, Sections 2.1, 4.1, and 4.3, `main.tex:254-270, 514-544, 656-673`). -/
@[ext]
structure DynamicGraphIndex (V : Type*) (bVer : ℕ) where
  /-- Explicitly stored outgoing adjacency list of each vertex (no reverse-edge index). -/
  outAdj : V → Finset (VersionedEdge V bVer)
  /-- Logical invalidation bitmap (`true` denotes logically invalid / deleted). -/
  invalid : V → Bool
  /-- Global target version table `V[v]`. -/
  version : V → BitVec bVer
  /-- Configured maximum out-degree bound `M`. -/
  maxDeg : ℕ

namespace DynamicGraphIndex

variable {V : Type*} {bVer : ℕ}

/-- Boolean edge-validity test matching `ν_e = V[v] ∧ ¬Invalid(v)` (`main.tex:670`). -/
def isEdgeValid (idx : DynamicGraphIndex V bVer) (e : VersionedEdge V bVer) : Bool :=
  (e.version == idx.version e.target) && !idx.invalid e.target

/-- Propositional validity of a stored versioned edge: its stamped target version matches the
global version table and its target is logically valid (`main.tex:670`). -/
def EdgeValid (idx : DynamicGraphIndex V bVer) (e : VersionedEdge V bVer) : Prop :=
  e.version = idx.version e.target ∧ idx.invalid e.target = false

/-- Characterization of `EdgeValid`. -/
theorem edgeValid_iff (idx : DynamicGraphIndex V bVer) (e : VersionedEdge V bVer) :
    idx.EdgeValid e ↔ e.version = idx.version e.target ∧ idx.invalid e.target = false := by rfl

/-- Boolean `isEdgeValid` reflects propositional `EdgeValid`. -/
theorem isEdgeValid_eq_true_iff (idx : DynamicGraphIndex V bVer) (e : VersionedEdge V bVer) :
    idx.isEdgeValid e = true ↔ idx.EdgeValid e := by
  rw [show idx.isEdgeValid e = ((e.version == idx.version e.target) && !idx.invalid e.target)
      from rfl,
    show idx.EdgeValid e = (e.version = idx.version e.target ∧ idx.invalid e.target = false)
      from rfl]
  simp

/-- Propositional `EdgeValid` implies `isEdgeValid = true`. -/
theorem isEdgeValid_of_edgeValid {idx : DynamicGraphIndex V bVer} {e : VersionedEdge V bVer}
    (h : idx.EdgeValid e) : idx.isEdgeValid e = true :=
  (idx.isEdgeValid_eq_true_iff e).2 h

/-- Negation of `isEdgeValid` corresponds to `¬ EdgeValid`. -/
theorem isEdgeValid_eq_false_iff (idx : DynamicGraphIndex V bVer) (e : VersionedEdge V bVer) :
    idx.isEdgeValid e = false ↔ ¬ idx.EdgeValid e := by
  rw [← Bool.not_eq_true, idx.isEdgeValid_eq_true_iff e]

/-- Every stored adjacency list satisfies the configured maximum out-degree bound `M`
(`main.tex:263, 318, 682`). -/
def DegreeBounded (idx : DynamicGraphIndex V bVer) : Prop :=
  ∀ u : V, (idx.outAdj u).card ≤ idx.maxDeg

/-- Characterization of `DegreeBounded`. -/
theorem degreeBounded_iff (idx : DynamicGraphIndex V bVer) :
    idx.DegreeBounded ↔ ∀ u : V, (idx.outAdj u).card ≤ idx.maxDeg := by rfl

/-- Raw outgoing neighbor set `N(u)` stored in `u`'s adjacency list, before version filtering
(`main.tex:259, 318`). -/
def rawOutNeighbors [DecidableEq V] (idx : DynamicGraphIndex V bVer) (u : V) : Finset V :=
  (idx.outAdj u).image VersionedEdge.target

/-- Membership in `rawOutNeighbors`. -/
theorem mem_rawOutNeighbors_iff [DecidableEq V] (idx : DynamicGraphIndex V bVer) (u v : V) :
    v ∈ idx.rawOutNeighbors u ↔ ∃ e ∈ idx.outAdj u, e.target = v := by
  rw [show idx.rawOutNeighbors u = (idx.outAdj u).image VersionedEdge.target from rfl,
    Finset.mem_image]

/-- Filtered valid outgoing neighbor set of `u`: targets of stored edges passing version and
logical-validity checks (`main.tex:670-672`). -/
def validOutNeighbors [DecidableEq V] (idx : DynamicGraphIndex V bVer) (u : V) : Finset V :=
  ((idx.outAdj u).filter fun e ↦ idx.isEdgeValid e = true).image VersionedEdge.target

/-- Membership in `validOutNeighbors`. -/
theorem mem_validOutNeighbors_iff [DecidableEq V] (idx : DynamicGraphIndex V bVer) (u v : V) :
    v ∈ idx.validOutNeighbors u ↔ ∃ e ∈ idx.outAdj u, idx.EdgeValid e ∧ e.target = v := by
  rw [show idx.validOutNeighbors u =
      ((idx.outAdj u).filter fun e ↦ idx.isEdgeValid e = true).image VersionedEdge.target
      from rfl,
    Finset.mem_image]
  simp [idx.isEdgeValid_eq_true_iff, and_assoc]

/-- Every valid outgoing neighbor is a raw outgoing neighbor. -/
theorem validOutNeighbors_subset_raw [DecidableEq V] (idx : DynamicGraphIndex V bVer) (u : V) :
    idx.validOutNeighbors u ⊆ idx.rawOutNeighbors u := by
  intro v hv
  rw [mem_validOutNeighbors_iff] at hv
  rw [mem_rawOutNeighbors_iff]
  rcases hv with ⟨e, he, _, rfl⟩
  exact ⟨e, he, rfl⟩

/-- Every valid outgoing neighbor is logically valid. -/
theorem invalid_eq_false_of_mem_validOutNeighbors [DecidableEq V]
    {idx : DynamicGraphIndex V bVer} {u v : V} (hv : v ∈ idx.validOutNeighbors u) :
    idx.invalid v = false := by
  rw [mem_validOutNeighbors_iff] at hv
  rcases hv with ⟨e, _, hev, rfl⟩
  exact (idx.edgeValid_iff e).1 hev |>.2

/-- Cardinality of `rawOutNeighbors` is bounded by the stored adjacency list size. -/
theorem card_rawOutNeighbors_le (idx : DynamicGraphIndex V bVer) [DecidableEq V] (u : V) :
    (idx.rawOutNeighbors u).card ≤ (idx.outAdj u).card :=
  Finset.card_image_le (s := idx.outAdj u)

/-- Cardinality of `validOutNeighbors` is bounded by the stored adjacency list size. -/
theorem card_validOutNeighbors_le (idx : DynamicGraphIndex V bVer) [DecidableEq V] (u : V) :
    (idx.validOutNeighbors u).card ≤ (idx.outAdj u).card :=
  (Finset.card_le_card (idx.validOutNeighbors_subset_raw u)).trans (idx.card_rawOutNeighbors_le u)

/-- Induced directed graph of all stored (unfiltered) edges in `idx` (`Mathlib`'s `Digraph V`). -/
def toRawDigraph (idx : DynamicGraphIndex V bVer) : Digraph V where
  Adj u v := ∃ e ∈ idx.outAdj u, e.target = v

/-- Adjacency in `toRawDigraph`. -/
theorem toRawDigraph_adj_iff (idx : DynamicGraphIndex V bVer) (u v : V) :
    idx.toRawDigraph.Adj u v ↔ ∃ e ∈ idx.outAdj u, e.target = v := by rfl

/-- Induced directed graph of currently valid edges in `idx` (`Mathlib`'s `Digraph V`, matching
the filtered graph view in Section 4.3, `main.tex:670-672`). -/
def toValidDigraph (idx : DynamicGraphIndex V bVer) : Digraph V where
  Adj u v := ∃ e ∈ idx.outAdj u, idx.EdgeValid e ∧ e.target = v

/-- Adjacency in `toValidDigraph`. -/
theorem toValidDigraph_adj_iff (idx : DynamicGraphIndex V bVer) (u v : V) :
    idx.toValidDigraph.Adj u v ↔ ∃ e ∈ idx.outAdj u, idx.EdgeValid e ∧ e.target = v := by rfl

/-- Adjacency in `toValidDigraph` agrees with membership in `validOutNeighbors`. -/
theorem toValidDigraph_adj_iff_mem [DecidableEq V] (idx : DynamicGraphIndex V bVer) (u v : V) :
    idx.toValidDigraph.Adj u v ↔ v ∈ idx.validOutNeighbors u :=
  (idx.mem_validOutNeighbors_iff u v).symm

/-- `toValidDigraph` is a subgraph of `toRawDigraph`. -/
theorem toValidDigraph_le_toRawDigraph (idx : DynamicGraphIndex V bVer) :
    idx.toValidDigraph ≤ idx.toRawDigraph := by
  intro u v h
  rw [toValidDigraph_adj_iff] at h
  rw [toRawDigraph_adj_iff]
  rcases h with ⟨e, he, _, htarget⟩
  exact ⟨e, he, htarget⟩

/-- Directed reachability from `u` to `v` in a `Digraph V` via zero or more directed steps. -/
def DigraphReachable (G : Digraph V) (u v : V) : Prop :=
  Relation.ReflTransGen G.Adj u v

/-- Reflexivity of `DigraphReachable`. -/
theorem digraphReachable_refl (G : Digraph V) (u : V) : DigraphReachable G u u :=
  Relation.ReflTransGen.refl

/-- Transitivity of `DigraphReachable`. -/
theorem digraphReachable_trans {G : Digraph V} {u v w : V}
    (h1 : DigraphReachable G u v) (h2 : DigraphReachable G v w) :
    DigraphReachable G u w :=
  h1.trans h2

/-- Single directed edge implies reachability. -/
theorem digraphReachable_of_adj {G : Digraph V} {u v : V} (h : G.Adj u v) :
    DigraphReachable G u v :=
  Relation.ReflTransGen.single h

/-- Characterization of `DigraphReachable` in terms of `Relation.ReflTransGen`. -/
theorem digraphReachable_iff (G : Digraph V) (u v : V) :
    DigraphReachable G u v ↔ Relation.ReflTransGen G.Adj u v := by rfl

/-- Exact incoming-neighbor set `I(v_d) = {u ∈ V | v_d ∈ N(u)}` over a finite vertex type
(`main.tex:430`). -/
def inNeighbors [Fintype V] [DecidableEq V] (idx : DynamicGraphIndex V bVer) (vd : V) : Finset V :=
  Finset.univ.filter fun u ↦ vd ∈ idx.rawOutNeighbors u

/-- Membership in `inNeighbors`. -/
theorem mem_inNeighbors_iff [Fintype V] [DecidableEq V]
    (idx : DynamicGraphIndex V bVer) (vd u : V) :
    u ∈ idx.inNeighbors vd ↔ vd ∈ idx.rawOutNeighbors u := by
  rw [show idx.inNeighbors vd = Finset.univ.filter fun u ↦ vd ∈ idx.rawOutNeighbors u from rfl]
  simp

/-- Live (logically valid) incoming-neighbor set of `vd`. -/
def liveInNeighbors [Fintype V] [DecidableEq V] (idx : DynamicGraphIndex V bVer) (vd : V) :
    Finset V :=
  (idx.inNeighbors vd).filter fun u ↦ idx.invalid u = false

/-- Membership in `liveInNeighbors`. -/
theorem mem_liveInNeighbors_iff [Fintype V] [DecidableEq V]
    (idx : DynamicGraphIndex V bVer) (vd u : V) :
    u ∈ idx.liveInNeighbors vd ↔ vd ∈ idx.rawOutNeighbors u ∧ idx.invalid u = false := by
  rw [show idx.liveInNeighbors vd = (idx.inNeighbors vd).filter fun u ↦ idx.invalid u = false
      from rfl]
  simp [idx.mem_inNeighbors_iff]

/-! ### Atomic index transitions (Algorithm 2 & Section 4.3, `main.tex:525-542, 670-672`) -/

/-- Stamp a fresh versioned edge targeting `v` with the current global version `idx.version v`
(`main.tex:660, 672`). -/
def stampEdge (idx : DynamicGraphIndex V bVer) (v : V) : VersionedEdge V bVer :=
  ⟨v, idx.version v⟩

/-- The target of `stampEdge idx v` is `v`. -/
@[simp] theorem stampEdge_target (idx : DynamicGraphIndex V bVer) (v : V) :
    (idx.stampEdge v).target = v := by rfl

/-- The version of `stampEdge idx v` is `idx.version v`. -/
@[simp] theorem stampEdge_version (idx : DynamicGraphIndex V bVer) (v : V) :
    (idx.stampEdge v).version = idx.version v := by rfl

/-- Stage 1a (Algorithm 2, Line 5): mark vertex `vd` logically invalid (`main.tex:535`). -/
def markInvalid [DecidableEq V] (idx : DynamicGraphIndex V bVer) (vd : V) :
    DynamicGraphIndex V bVer where
  outAdj := idx.outAdj
  invalid u := if u = vd then true else idx.invalid u
  version := idx.version
  maxDeg := idx.maxDeg

/-- Adjacency lists are unchanged by `markInvalid`. -/
@[simp] theorem markInvalid_outAdj [DecidableEq V] (idx : DynamicGraphIndex V bVer) (vd u : V) :
    (idx.markInvalid vd).outAdj u = idx.outAdj u := by rfl

/-- Version table is unchanged by `markInvalid`. -/
@[simp] theorem markInvalid_version [DecidableEq V] (idx : DynamicGraphIndex V bVer) (vd u : V) :
    (idx.markInvalid vd).version u = idx.version u := by rfl

/-- Maximum degree is unchanged by `markInvalid`. -/
@[simp] theorem markInvalid_maxDeg [DecidableEq V] (idx : DynamicGraphIndex V bVer) (vd : V) :
    (idx.markInvalid vd).maxDeg = idx.maxDeg := by rfl

/-- `markInvalid` sets `invalid vd = true`. -/
@[simp] theorem markInvalid_invalid_self [DecidableEq V]
    (idx : DynamicGraphIndex V bVer) (vd : V) :
    (idx.markInvalid vd).invalid vd = true := by
  change (if vd = vd then true else idx.invalid vd) = true
  simp

/-- `markInvalid` leaves `invalid u` unchanged for `u ≠ vd`. -/
theorem markInvalid_invalid_ne [DecidableEq V] (idx : DynamicGraphIndex V bVer)
    {vd u : V} (h : u ≠ vd) :
    (idx.markInvalid vd).invalid u = idx.invalid u := by
  change (if u = vd then true else idx.invalid u) = idx.invalid u
  simp [h]

/-- Stage 1b (Algorithm 2, Line 6): snapshot outgoing neighbors `N(vd)` before removal
(`main.tex:536`). -/
def snapshotOutNeighbors [DecidableEq V] (idx : DynamicGraphIndex V bVer) (vd : V) : Finset V :=
  idx.rawOutNeighbors vd

/-- `snapshotOutNeighbors` returns `rawOutNeighbors`. -/
theorem snapshotOutNeighbors_eq [DecidableEq V] (idx : DynamicGraphIndex V bVer) (vd : V) :
    idx.snapshotOutNeighbors vd = idx.rawOutNeighbors vd := by rfl

/-- Stage 3a (Algorithm 2, Line 8): increment the target version counter `V[vd]` modulo `2^bVer`
(`main.tex:538, 670`). -/
def bumpVersion [DecidableEq V] (idx : DynamicGraphIndex V bVer) (vd : V) :
    DynamicGraphIndex V bVer where
  outAdj := idx.outAdj
  invalid := idx.invalid
  version u := if u = vd then idx.version u + 1 else idx.version u
  maxDeg := idx.maxDeg

/-- Adjacency lists are unchanged by `bumpVersion`. -/
@[simp] theorem bumpVersion_outAdj [DecidableEq V] (idx : DynamicGraphIndex V bVer) (vd u : V) :
    (idx.bumpVersion vd).outAdj u = idx.outAdj u := by rfl

/-- Logical invalidation bitmap is unchanged by `bumpVersion`. -/
@[simp] theorem bumpVersion_invalid [DecidableEq V] (idx : DynamicGraphIndex V bVer) (vd u : V) :
    (idx.bumpVersion vd).invalid u = idx.invalid u := by rfl

/-- Maximum degree is unchanged by `bumpVersion`. -/
@[simp] theorem bumpVersion_maxDeg [DecidableEq V] (idx : DynamicGraphIndex V bVer) (vd : V) :
    (idx.bumpVersion vd).maxDeg = idx.maxDeg := by rfl

/-- `bumpVersion` increments `version vd` by `1` modulo `2^bVer`. -/
@[simp] theorem bumpVersion_version_self [DecidableEq V]
    (idx : DynamicGraphIndex V bVer) (vd : V) :
    (idx.bumpVersion vd).version vd = idx.version vd + 1 := by
  change (if vd = vd then idx.version vd + 1 else idx.version vd) = idx.version vd + 1
  simp

/-- `bumpVersion` leaves `version u` unchanged for `u ≠ vd`. -/
theorem bumpVersion_version_ne [DecidableEq V] (idx : DynamicGraphIndex V bVer)
    {vd u : V} (h : u ≠ vd) :
    (idx.bumpVersion vd).version u = idx.version u := by
  change (if u = vd then idx.version u + 1 else idx.version u) = idx.version u
  simp [h]

/-- Stage 3b (Algorithm 2, Line 9): physically remove all outgoing edges of `vd`
(`main.tex:539`). -/
def clearOutEdges [DecidableEq V] (idx : DynamicGraphIndex V bVer) (vd : V) :
    DynamicGraphIndex V bVer where
  outAdj u := if u = vd then ∅ else idx.outAdj u
  invalid := idx.invalid
  version := idx.version
  maxDeg := idx.maxDeg

/-- `clearOutEdges` empties `vd`'s outgoing adjacency list. -/
@[simp] theorem clearOutEdges_outAdj_self [DecidableEq V]
    (idx : DynamicGraphIndex V bVer) (vd : V) :
    (idx.clearOutEdges vd).outAdj vd = ∅ := by
  change (if vd = vd then (∅ : Finset (VersionedEdge V bVer)) else idx.outAdj vd) = ∅
  simp

/-- `clearOutEdges` leaves `outAdj u` unchanged for `u ≠ vd`. -/
theorem clearOutEdges_outAdj_ne [DecidableEq V] (idx : DynamicGraphIndex V bVer)
    {vd u : V} (h : u ≠ vd) :
    (idx.clearOutEdges vd).outAdj u = idx.outAdj u := by
  change (if u = vd then (∅ : Finset (VersionedEdge V bVer)) else idx.outAdj u) = idx.outAdj u
  simp [h]

/-- `clearOutEdges` leaves `invalid` unchanged. -/
@[simp] theorem clearOutEdges_invalid [DecidableEq V]
    (idx : DynamicGraphIndex V bVer) (vd u : V) :
    (idx.clearOutEdges vd).invalid u = idx.invalid u := by rfl

/-- `clearOutEdges` leaves `version` unchanged. -/
@[simp] theorem clearOutEdges_version [DecidableEq V]
    (idx : DynamicGraphIndex V bVer) (vd u : V) :
    (idx.clearOutEdges vd).version u = idx.version u := by rfl

/-- `clearOutEdges` leaves `maxDeg` unchanged. -/
@[simp] theorem clearOutEdges_maxDeg [DecidableEq V]
    (idx : DynamicGraphIndex V bVer) (vd : V) :
    (idx.clearOutEdges vd).maxDeg = idx.maxDeg := by rfl

/-- Reuse a previously deleted physical vertex slot `v` by clearing `invalid v` while retaining
its bumped version `version v` (Section 4.3, `main.tex:670`). -/
def reuseSlot [DecidableEq V] (idx : DynamicGraphIndex V bVer) (v : V) :
    DynamicGraphIndex V bVer where
  outAdj := idx.outAdj
  invalid u := if u = v then false else idx.invalid u
  version := idx.version
  maxDeg := idx.maxDeg

/-- `reuseSlot` leaves `outAdj` unchanged. -/
@[simp] theorem reuseSlot_outAdj [DecidableEq V] (idx : DynamicGraphIndex V bVer) (v u : V) :
    (idx.reuseSlot v).outAdj u = idx.outAdj u := by rfl

/-- `reuseSlot` leaves `version` unchanged. -/
@[simp] theorem reuseSlot_version [DecidableEq V] (idx : DynamicGraphIndex V bVer) (v u : V) :
    (idx.reuseSlot v).version u = idx.version u := by rfl

/-- `reuseSlot` marks `v` valid again. -/
@[simp] theorem reuseSlot_invalid_self [DecidableEq V] (idx : DynamicGraphIndex V bVer) (v : V) :
    (idx.reuseSlot v).invalid v = false := by
  change (if v = v then false else idx.invalid v) = false
  simp

/-- `reuseSlot` leaves `invalid u` unchanged for `u ≠ v`. -/
theorem reuseSlot_invalid_ne [DecidableEq V] (idx : DynamicGraphIndex V bVer)
    {v u : V} (h : u ≠ v) :
    (idx.reuseSlot v).invalid u = idx.invalid u := by
  change (if u = v then false else idx.invalid u) = idx.invalid u
  simp [h]

/-- Progressive adjacency-list compaction during an update to vertex `u`: retain only currently
valid entries from `u`'s list and add newly stamped valid targets from `added`
(Section 4.3, `main.tex:672`). -/
def compactAdjList [DecidableEq V] (idx : DynamicGraphIndex V bVer) (u : V) (added : Finset V) :
    DynamicGraphIndex V bVer where
  outAdj x :=
    if x = u then
      (idx.outAdj u).filter (fun e ↦ idx.isEdgeValid e = true) ∪
        (added.filter fun v ↦ idx.invalid v = false).image idx.stampEdge
    else
      idx.outAdj x
  invalid := idx.invalid
  version := idx.version
  maxDeg := idx.maxDeg

/-- `compactAdjList` preserves the logical invalidation bitmap. -/
@[simp] theorem compactAdjList_invalid [DecidableEq V]
    (idx : DynamicGraphIndex V bVer) (u : V) (added : Finset V) (x : V) :
    (idx.compactAdjList u added).invalid x = idx.invalid x := by rfl

/-- `compactAdjList` preserves the global version table. -/
@[simp] theorem compactAdjList_version [DecidableEq V]
    (idx : DynamicGraphIndex V bVer) (u : V) (added : Finset V) (x : V) :
    (idx.compactAdjList u added).version x = idx.version x := by rfl

/-- Updated adjacency list of `u` after `compactAdjList`. -/
@[simp] theorem compactAdjList_outAdj_self [DecidableEq V]
    (idx : DynamicGraphIndex V bVer) (u : V) (added : Finset V) :
    (idx.compactAdjList u added).outAdj u =
      (idx.outAdj u).filter (fun e ↦ idx.isEdgeValid e = true) ∪
        (added.filter fun v ↦ idx.invalid v = false).image idx.stampEdge := by
  change (if u = u then
      (idx.outAdj u).filter (fun e ↦ idx.isEdgeValid e = true) ∪
        (added.filter fun v ↦ idx.invalid v = false).image idx.stampEdge
    else idx.outAdj u) = _
  simp

/-- `compactAdjList` leaves other vertices' adjacency lists untouched. -/
theorem compactAdjList_outAdj_ne [DecidableEq V]
    (idx : DynamicGraphIndex V bVer) {u x : V} (added : Finset V) (h : x ≠ u) :
    (idx.compactAdjList u added).outAdj x = idx.outAdj x := by
  change (if x = u then
      (idx.outAdj u).filter (fun e ↦ idx.isEdgeValid e = true) ∪
        (added.filter fun v ↦ idx.invalid v = false).image idx.stampEdge
    else idx.outAdj x) = idx.outAdj x
  simp [h]

/-- `compactAdjList` preserves the `EdgeValid` predicate pointwise. -/
theorem compactAdjList_edgeValid_iff [DecidableEq V]
    (idx : DynamicGraphIndex V bVer) (u : V) (added : Finset V) (e : VersionedEdge V bVer) :
    (idx.compactAdjList u added).EdgeValid e ↔ idx.EdgeValid e := by rfl

end DynamicGraphIndex

end Papers.arxiv_2607_29173
