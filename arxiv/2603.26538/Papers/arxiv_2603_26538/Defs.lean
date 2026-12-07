module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ulrich Vogl, Markus Siegle, "Finding
   Minimal Clusters in st-DAGs", arXiv:2603.26538, https://arxiv.org/abs/2603.26538. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Foundations.Relation.Defs
public import Mathlib.Combinatorics.Digraph.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Sets
public import Mathlib.Data.List.Chain

import Mathlib.Tactic.Push

/-!
# Core Definitions for st-DAGs, Clusters, Syncpoints, and the MSP-DAG

This module formalizes Sections 2 and 3 of Ulrich Vogl and Markus Siegle,
*Finding Minimal Clusters in st-DAGs* (`arXiv:2603.26538`, `main.tex`), on top of Mathlib's
`Digraph` and Cslib's `Relation.Acyclic`.

## Main definitions

* `Papers.arxiv_2603_26538.StDAG`: finite directed acyclic graph with a unique source `s`
  and unique target `t` (Definition 1, `def:DAG`).
* `Papers.arxiv_2603_26538.StDAG.IsEdgePath`, `IsEdgePathBetween`, `IsStPath`,
  `IsRedundantEdge`, `IsNonRedundant`: edge-paths, st-paths, redundant edges, and
  non-redundancy (Definition 2, `def:path`).
* `Papers.arxiv_2603_26538.StDAG.IsInTwins`, `IsOutTwins`: in-twins and out-twins
  (Definition 3, `def:twins`).
* `Papers.arxiv_2603_26538.StDAG.IsSerialPair`, `IsParallelSet`, `IsSeriesParallel`:
  serial/parallel reduction steps and series-parallel reducibility (Definition 4, `def:serpar`).
* `Papers.arxiv_2603_26538.StDAG.Subgraph`, `entrySet`, `exitSet`, `inducedSubgraph`:
  subgraphs, entry/exit vertices, and induced subgraphs (Definition 5, `def:subgraph`).
* `Papers.arxiv_2603_26538.StDAG.IsCluster`, `IsComplexCluster`, `IsMinimalCluster`:
  clusters, complex clusters, and minimal clusters (Definition 6, `def:cluster`).
* `Papers.arxiv_2603_26538.StDAG.IsFSP`, `IsFHSP`, `IsBHSP`, `IsSyncpoint`, `Is11SP`,
  `IsMSP`, `IsSSP`: full syncpoints, half syncpoints, 1-to-1 syncpoints, maximum syncpoints,
  and subsyncpoints (Definitions 7–8, `def:syncpoint`).
* `Papers.arxiv_2603_26538.StDAG.mspPrecedes`, `mspImmPrecedes`, `mspDigraph`:
  precedence, immediate precedence, and the MSP-DAG `G^M` (Definitions 9–10,
  `def:sp_prec`, `def:msp_dag`).
-/

public section

namespace Papers.arxiv_2603_26538

/-- A finite directed acyclic graph with a unique source vertex `s` (no incoming edges)
and a unique target vertex `t` (no outgoing edges) (Definition 1, `def:DAG`). -/
@[ext]
structure StDAG (V : Type*) [Fintype V] where
  /-- The underlying directed graph on vertex type `V`. -/
  digraph : Digraph V
  /-- The unique source vertex. -/
  s : V
  /-- The unique target vertex. -/
  t : V
  /-- Acyclicity: no nonempty directed cycle. -/
  acyclic : Relation.Acyclic digraph.Adj
  /-- `s` is the unique vertex with no incoming edges. -/
  unique_source : ∀ v : V, (∀ u : V, ¬ digraph.Adj u v) ↔ v = s
  /-- `t` is the unique vertex with no outgoing edges. -/
  unique_target : ∀ v : V, (∀ w : V, ¬ digraph.Adj v w) ↔ v = t

namespace StDAG

section EdgeVerts

variable {V : Type*}

/-- Set of start/predecessor vertices `P_X` of an edge set `X` (Definition 7,
`def:syncpoint`). -/
noncomputable def startVerts (X : Finset (V × V)) : Finset V := by
  classical
  exact X.image Prod.fst

/-- Membership in `startVerts`. -/
@[simp]
theorem mem_startVerts (X : Finset (V × V)) (u : V) :
    u ∈ startVerts X ↔ ∃ v : V, (u, v) ∈ X := by
  classical
  simp [startVerts]

/-- Set of end/successor vertices `S_X` of an edge set `X` (Definition 7,
`def:syncpoint`). -/
noncomputable def endVerts (X : Finset (V × V)) : Finset V := by
  classical
  exact X.image Prod.snd

/-- Membership in `endVerts`. -/
@[simp]
theorem mem_endVerts (X : Finset (V × V)) (v : V) :
    v ∈ endVerts X ↔ ∃ u : V, (u, v) ∈ X := by
  classical
  simp [endVerts]

/-- `startVerts` is monotone with respect to subset inclusion. -/
theorem startVerts_mono {X Y : Finset (V × V)} (h : X ⊆ Y) :
    startVerts X ⊆ startVerts Y := by
  intro u hu
  rcases (mem_startVerts X u).1 hu with ⟨v, hv⟩
  exact (mem_startVerts Y u).2 ⟨v, h hv⟩

/-- `endVerts` is monotone with respect to subset inclusion. -/
theorem endVerts_mono {X Y : Finset (V × V)} (h : X ⊆ Y) :
    endVerts X ⊆ endVerts Y := by
  intro v hv
  rcases (mem_endVerts X v).1 hv with ⟨u, hu⟩
  exact (mem_endVerts Y v).2 ⟨u, h hu⟩

/-- The vertex-path corresponding to an edge-path `(e₁, …, eₗ)`:
the sequence `u₁, u₂, …, uₗ, vₗ` (Definition 2, `def:path`). -/
def vertexPathOfEdgePath : List (V × V) → List V
  | [] => []
  | [e] => [e.1, e.2]
  | e :: rest => e.1 :: vertexPathOfEdgePath rest

/-- A directed vertex-path of any length `≥ 0` in a digraph `D`: a nonempty list of vertices
where each consecutive pair is adjacent. -/
structure IsVertexPath (D : Digraph V) (vs : List V) : Prop where
  /-- The vertex list is nonempty. -/
  ne_nil : vs ≠ []
  /-- Consecutive vertices are adjacent in `D`. -/
  isChain : vs.IsChain D.Adj

end EdgeVerts

section Core

variable {V : Type*} [Fintype V]

/-- Adjacency predicate of an st-DAG, delegating directly to `G.digraph.Adj`. -/
abbrev Adj (G : StDAG V) (u v : V) : Prop := G.digraph.Adj u v

/-- Every st-DAG has a nonempty vertex set (witnessed by its source `s`). -/
theorem nonempty_verts (G : StDAG V) : Nonempty V := ⟨G.s⟩

/-- The source vertex `s` has no incoming edges. -/
theorem not_adj_source (G : StDAG V) (u : V) : ¬ G.Adj u G.s :=
  (G.unique_source G.s).2 rfl u

/-- The target vertex `t` has no outgoing edges. -/
theorem not_adj_target (G : StDAG V) (w : V) : ¬ G.Adj G.t w :=
  (G.unique_target G.t).2 rfl w

/-- Every vertex other than `s` has at least one predecessor. -/
theorem exists_pred_of_ne_source (G : StDAG V) {v : V} (hv : v ≠ G.s) :
    ∃ u : V, G.Adj u v := by
  by_contra h
  push Not at h
  exact hv ((G.unique_source v).1 h)

/-- Every vertex other than `t` has at least one successor. -/
theorem exists_succ_of_ne_target (G : StDAG V) {v : V} (hv : v ≠ G.t) :
    ∃ w : V, G.Adj v w := by
  by_contra h
  push Not at h
  exact hv ((G.unique_target v).1 h)

/-- An st-DAG has no self-loops. -/
theorem not_adj_self (G : StDAG V) (v : V) : ¬ G.Adj v v :=
  fun h => G.acyclic.irrefl v (.single h)

/-- Asymmetric adjacency: an st-DAG has no 2-cycles. -/
theorem not_adj_symm (G : StDAG V) {u v : V} (h : G.Adj u v) : ¬ G.Adj v u :=
  fun h' => G.acyclic.irrefl u (.tail (.single h) h')

/-- Set of directed edges `E ⊆ V × V` of an st-DAG. -/
def edgeSet (G : StDAG V) : Set (V × V) :=
  { e | G.Adj e.1 e.2 }

/-- Membership in `edgeSet`. -/
@[simp]
theorem mem_edgeSet (G : StDAG V) (e : V × V) : e ∈ G.edgeSet ↔ G.Adj e.1 e.2 :=
  by rfl

/-- Finite set of directed edges of an st-DAG. -/
noncomputable def edgeFinset (G : StDAG V) : Finset (V × V) := by
  classical
  exact Finset.univ.filter (fun e : V × V ↦ G.Adj e.1 e.2)

/-- Membership in `edgeFinset`. -/
@[simp]
theorem mem_edgeFinset (G : StDAG V) (e : V × V) :
    e ∈ G.edgeFinset ↔ G.Adj e.1 e.2 := by
  classical
  simp [edgeFinset]

/-- Finite set of immediate predecessors of a vertex `v`. -/
noncomputable def predSet (G : StDAG V) (v : V) : Finset V := by
  classical
  exact Finset.univ.filter (fun u : V ↦ G.Adj u v)

/-- Membership in `predSet`. -/
@[simp]
theorem mem_predSet (G : StDAG V) (u v : V) : u ∈ G.predSet v ↔ G.Adj u v := by
  classical
  simp [predSet]

/-- Finite set of immediate successors of a vertex `u`. -/
noncomputable def succSet (G : StDAG V) (u : V) : Finset V := by
  classical
  exact Finset.univ.filter (fun v : V ↦ G.Adj u v)

/-- Membership in `succSet`. -/
@[simp]
theorem mem_succSet (G : StDAG V) (u v : V) : v ∈ G.succSet u ↔ G.Adj u v := by
  classical
  simp [succSet]

/-- `predSet s = ∅`. -/
@[simp]
theorem predSet_source (G : StDAG V) : G.predSet G.s = ∅ := by
  ext u
  simp [G.not_adj_source u]

/-- `succSet t = ∅`. -/
@[simp]
theorem succSet_target (G : StDAG V) : G.succSet G.t = ∅ := by
  ext w
  simp [G.not_adj_target w]

/-- A vertex has empty `predSet` iff it is `s`. -/
theorem predSet_eq_empty_iff (G : StDAG V) (v : V) : G.predSet v = ∅ ↔ v = G.s := by
  rw [Finset.eq_empty_iff_forall_notMem]
  simpa only [mem_predSet] using G.unique_source v

/-- A vertex has empty `succSet` iff it is `t`. -/
theorem succSet_eq_empty_iff (G : StDAG V) (v : V) : G.succSet v = ∅ ↔ v = G.t := by
  rw [Finset.eq_empty_iff_forall_notMem]
  simpa only [mem_succSet] using G.unique_target v

/-- Finite set of edges leaving a vertex set `P`. -/
noncomputable def outEdgesOf (G : StDAG V) (P : Finset V) : Finset (V × V) := by
  classical
  exact G.edgeFinset.filter (fun e ↦ e.1 ∈ P)

/-- Membership in `outEdgesOf`. -/
@[simp]
theorem mem_outEdgesOf (G : StDAG V) (P : Finset V) (e : V × V) :
    e ∈ G.outEdgesOf P ↔ G.Adj e.1 e.2 ∧ e.1 ∈ P := by
  classical
  simp [outEdgesOf]

/-- Finite set of edges entering a vertex set `S`. -/
noncomputable def inEdgesOf (G : StDAG V) (S : Finset V) : Finset (V × V) := by
  classical
  exact G.edgeFinset.filter (fun e ↦ e.2 ∈ S)

/-- Membership in `inEdgesOf`. -/
@[simp]
theorem mem_inEdgesOf (G : StDAG V) (S : Finset V) (e : V × V) :
    e ∈ G.inEdgesOf S ↔ G.Adj e.1 e.2 ∧ e.2 ∈ S := by
  classical
  simp [inEdgesOf]

/-! ### Definition 2: Edge-paths, st-paths, and redundant edges (`def:path`) -/

/-- A nonempty list of edges `(e₁, …, eₗ)` is an edge-path of `G` iff every edge lies in `G`
and consecutive edges share their intermediate vertex (`eᵢ.2 = eᵢ₊₁.1`) (Definition 2,
`def:path`). -/
structure IsEdgePath (G : StDAG V) (p : List (V × V)) : Prop where
  /-- The edge list is nonempty. -/
  ne_nil : p ≠ []
  /-- Every edge in the list is an edge of `G`. -/
  mem_edges : ∀ e ∈ p, G.Adj e.1 e.2
  /-- Consecutive edges meet head-to-tail. -/
  isChain : p.IsChain (fun e₁ e₂ ↦ e₁.2 = e₂.1)

/-- An edge-path from vertex `u` to vertex `v` (length `≥ 1`). -/
structure IsEdgePathBetween (G : StDAG V) (u v : V) (p : List (V × V)) : Prop where
  /-- The edge list is nonempty. -/
  ne_nil : p ≠ []
  /-- Every edge in the list is an edge of `G`. -/
  mem_edges : ∀ e ∈ p, G.Adj e.1 e.2
  /-- Consecutive edges meet head-to-tail. -/
  isChain : p.IsChain (fun e₁ e₂ ↦ e₁.2 = e₂.1)
  /-- The first edge starts at `u`. -/
  head_fst : (p.head ne_nil).1 = u
  /-- The last edge ends at `v`. -/
  getLast_snd : (p.getLast ne_nil).2 = v

/-- An st-path is an edge-path from `G.s` to `G.t` (Definition 2, `def:path`). -/
abbrev IsStPath (G : StDAG V) (p : List (V × V)) : Prop :=
  G.IsEdgePathBetween G.s G.t p

/-- An edge `e = (u, v)` of `G` is redundant iff it is an edge of `G` and there exists an
alternative edge-path from `u` to `v` not containing `e` (Definition 2, `def:path`). -/
structure IsRedundantEdge (G : StDAG V) (e : V × V) : Prop where
  /-- `e` is an edge of `G`. -/
  adj : G.Adj e.1 e.2
  /-- There exists an alternative edge-path between the endpoints of `e` avoiding `e`. -/
  exists_alt : ∃ p : List (V × V), G.IsEdgePathBetween e.1 e.2 p ∧ e ∉ p

/-- Standing assumption of Section 2 (`main.tex:142`): `G` contains no redundant edges. -/
def IsNonRedundant (G : StDAG V) : Prop :=
  ∀ e : V × V, ¬ G.IsRedundantEdge e

/-- Characterization of `IsNonRedundant`. -/
theorem isNonRedundant_iff (G : StDAG V) :
    G.IsNonRedundant ↔ ∀ e : V × V, ¬ G.IsRedundantEdge e :=
  by rfl

/-- Reachability (`ReflTransGen G.Adj`) forward from `u` to `v`. -/
abbrev Reaches (G : StDAG V) (u v : V) : Prop :=
  Relation.ReflTransGen G.Adj u v

/-- Strict reachability (`TransGen G.Adj`) via a path of length `≥ 1`. -/
abbrev StrictReaches (G : StDAG V) (u v : V) : Prop :=
  Relation.TransGen G.Adj u v

/-! ### Definition 3: In-twins and out-twins (`def:twins`) -/

/-- Two or more vertices `S ⊆ V` are in-twins iff they share the exact same set of
predecessors (Definition 3, `def:twins`). -/
structure IsInTwins (G : StDAG V) (S : Finset V) : Prop where
  /-- At least two vertices. -/
  two_le_card : 2 ≤ S.card
  /-- All vertices in `S` have identical predecessor sets. -/
  predSet_eq : ∀ u ∈ S, ∀ v ∈ S, G.predSet u = G.predSet v

/-- Two or more vertices `S ⊆ V` are out-twins iff they share the exact same set of
successors (Definition 3, `def:twins`). -/
structure IsOutTwins (G : StDAG V) (S : Finset V) : Prop where
  /-- At least two vertices. -/
  two_le_card : 2 ≤ S.card
  /-- All vertices in `S` have identical successor sets. -/
  succSet_eq : ∀ u ∈ S, ∀ v ∈ S, G.succSet u = G.succSet v

/-! ### Definition 4: Serial/parallel reductions and series-parallel DAGs (`def:serpar`) -/

/-- A pair `(u, v)` is serially reducible in `G` iff `v` is the unique successor of `u`
and `u` is the unique predecessor of `v` (Definition 4, `def:serpar`). -/
structure IsSerialPair (G : StDAG V) (u v : V) : Prop where
  /-- `v` is the unique successor of `u`. -/
  succ_eq : G.succSet u = {v}
  /-- `u` is the unique predecessor of `v`. -/
  pred_eq : G.predSet v = {u}

/-- A vertex set `K` is parallelly reducible in `G` iff `|K| ≥ 2` and `K` is both a set of
in-twins and a set of out-twins (Definition 4, `def:serpar`). -/
structure IsParallelSet (G : StDAG V) (K : Finset V) : Prop where
  /-- `K` is a set of in-twins. -/
  inTwins : G.IsInTwins K
  /-- `K` is a set of out-twins. -/
  outTwins : G.IsOutTwins K

/-- The digraph obtained by serially merging a serial pair `(u, v)` into `u` (deleting `v`
and redirecting outgoing edges of `v` to leave `u`). -/
def serialReduceDigraph (G : StDAG V) (u v : V) : Digraph { x : V // x ≠ v } where
  Adj a b :=
    (a.1 = u ∧ G.Adj v b.1) ∨ (a.1 ≠ u ∧ G.Adj a.1 b.1)

/-- Adjacency characterization of `serialReduceDigraph`. -/
@[simp]
theorem serialReduceDigraph_adj (G : StDAG V) (u v : V) (a b : { x : V // x ≠ v }) :
    (G.serialReduceDigraph u v).Adj a b ↔
      (a.1 = u ∧ G.Adj v b.1) ∨ (a.1 ≠ u ∧ G.Adj a.1 b.1) :=
  by rfl

/-- The digraph obtained by parallelly collapsing a parallel set `K` to a chosen
representative `r ∈ K` (deleting `K \ {r}`). -/
def parallelReduceDigraph (G : StDAG V) (K : Finset V) (r : V) :
    Digraph { x : V // x ∉ K ∨ x = r } where
  Adj a b := G.Adj a.1 b.1

/-- Adjacency characterization of `parallelReduceDigraph`. -/
@[simp]
theorem parallelReduceDigraph_adj (G : StDAG V) (K : Finset V) (r : V)
    (a b : { x : V // x ∉ K ∨ x = r }) :
    (G.parallelReduceDigraph K r).Adj a b ↔ G.Adj a.1 b.1 :=
  by rfl

/-- Inductive characterization of series-parallel st-DAGs: reducible to a 1-vertex st-DAG
by a finite sequence of serial and parallel reduction steps (Definition 4, `def:serpar`). -/
inductive IsSeriesParallel.{u} : ∀ {W : Type u} [Fintype W], StDAG W → Prop
  | single {W : Type u} [Fintype W] (G : StDAG W) (h : Fintype.card W = 1) :
      IsSeriesParallel G
  | serial {W : Type u} [Fintype W] (G : StDAG W) (u v : W) (huv : G.IsSerialPair u v)
      [Fintype { x : W // x ≠ v }]
      (G' : StDAG { x : W // x ≠ v }) (hG' : G'.digraph = G.serialReduceDigraph u v) :
      IsSeriesParallel G' → IsSeriesParallel G
  | parallel {W : Type u} [Fintype W] (G : StDAG W) (K : Finset W) (r : W)
      (hK : G.IsParallelSet K) (hr : r ∈ K)
      [Fintype { x : W // x ∉ K ∨ x = r }]
      (G' : StDAG { x : W // x ∉ K ∨ x = r }) (hG' : G'.digraph = G.parallelReduceDigraph K r) :
      IsSeriesParallel G' → IsSeriesParallel G

/-! ### Definition 5: Subgraphs, entry/exit vertices, and induced subgraphs (`def:subgraph`) -/

/-- A subgraph `G' = (V', E')` of an st-DAG `G` with no dangling edges
(Definition 5, `def:subgraph`). -/
@[ext]
structure Subgraph (G : StDAG V) where
  /-- Vertex subset `V' ⊆ V`. -/
  verts : Finset V
  /-- Edge subset `E' ⊆ E`. -/
  edges : Finset (V × V)
  /-- Every edge of `G'` is an edge of `G`. -/
  edges_sub : edges ⊆ G.edgeFinset
  /-- No dangling edges: both endpoints lie in `verts`. -/
  no_dangling : ∀ e ∈ edges, e.1 ∈ verts ∧ e.2 ∈ verts

/-- The induced subgraph on a vertex set `V' ⊆ V` (Definition 5, `def:subgraph`). -/
noncomputable def inducedSubgraph (G : StDAG V) (V' : Finset V) : G.Subgraph where
  verts := V'
  edges := by
    classical
    exact G.edgeFinset.filter (fun e ↦ e.1 ∈ V' ∧ e.2 ∈ V')
  edges_sub := by
    classical
    exact Finset.filter_subset _ _
  no_dangling := by
    classical
    intro e he
    exact (Finset.mem_filter.1 he).2

/-- Entry vertices of a vertex set `V'`: vertices in `V'` with a predecessor outside `V'`
or equal to the source `s` (Definition 5, `def:subgraph`). -/
noncomputable def entrySet (G : StDAG V) (V' : Finset V) : Finset V := by
  classical
  exact V'.filter (fun v ↦ (∃ u : V, u ∉ V' ∧ G.Adj u v) ∨ v = G.s)

/-- Membership in `entrySet`. -/
@[simp]
theorem mem_entrySet (G : StDAG V) (V' : Finset V) (v : V) :
    v ∈ G.entrySet V' ↔ v ∈ V' ∧ ((∃ u : V, u ∉ V' ∧ G.Adj u v) ∨ v = G.s) := by
  classical
  simp [entrySet]

/-- Exit vertices of a vertex set `V'`: vertices in `V'` with a successor outside `V'`
or equal to the target `t` (Definition 5, `def:subgraph`). -/
noncomputable def exitSet (G : StDAG V) (V' : Finset V) : Finset V := by
  classical
  exact V'.filter (fun v ↦ (∃ w : V, w ∉ V' ∧ G.Adj v w) ∨ v = G.t)

/-- Membership in `exitSet`. -/
@[simp]
theorem mem_exitSet (G : StDAG V) (V' : Finset V) (v : V) :
    v ∈ G.exitSet V' ↔ v ∈ V' ∧ ((∃ w : V, w ∉ V' ∧ G.Adj v w) ∨ v = G.t) := by
  classical
  simp [exitSet]

/-- Entry vertices are a subset of `V'`. -/
theorem entrySet_subset (G : StDAG V) (V' : Finset V) : G.entrySet V' ⊆ V' := by
  intro v hv
  exact ((G.mem_entrySet V' v).1 hv).1

/-- Exit vertices are a subset of `V'`. -/
theorem exitSet_subset (G : StDAG V) (V' : Finset V) : G.exitSet V' ⊆ V' := by
  intro v hv
  exact ((G.mem_exitSet V' v).1 hv).1

/-! ### Definition 6: Clusters, complex clusters, and minimal clusters (`def:cluster`) -/

/-- A vertex set `V' ⊆ V` (representing its induced subgraph `G[V']`) is a cluster iff its
entry set `A` and exit set `B` satisfy `|A| ≥ 2`, `|B| ≥ 2`, `Disjoint A B`, `A` is a set of
in-twins, and `B` is a set of out-twins (Definition 6, `def:cluster`). -/
structure IsCluster (G : StDAG V) (V' : Finset V) : Prop where
  /-- Entry and exit sets are disjoint. -/
  disjoint_entry_exit : Disjoint (G.entrySet V') (G.exitSet V')
  /-- Entry vertices form a set of in-twins (`|A| ≥ 2`). -/
  entry_inTwins : G.IsInTwins (G.entrySet V')
  /-- Exit vertices form a set of out-twins (`|B| ≥ 2`). -/
  exit_outTwins : G.IsOutTwins (G.exitSet V')

/-- Every cluster has at least 4 vertices (`main.tex:172`). -/
theorem IsCluster.four_le_card {G : StDAG V} {V' : Finset V} (h : G.IsCluster V') :
    4 ≤ V'.card := by
  classical
  have hsub : G.entrySet V' ∪ G.exitSet V' ⊆ V' :=
    Finset.union_subset (G.entrySet_subset V') (G.exitSet_subset V')
  have hcard : (G.entrySet V' ∪ G.exitSet V').card =
      (G.entrySet V').card + (G.exitSet V').card :=
    Finset.card_union_of_disjoint h.disjoint_entry_exit
  have hle : (G.entrySet V' ∪ G.exitSet V').card ≤ V'.card := Finset.card_le_card hsub
  have hA : 2 ≤ (G.entrySet V').card := h.entry_inTwins.two_le_card
  have hB : 2 ≤ (G.exitSet V').card := h.exit_outTwins.two_le_card
  omega

/-- A cluster is a complex cluster iff no serial reduction pair or parallel reduction set
lies inside `V'` (Definition 6, `def:cluster`). -/
structure IsComplexCluster (G : StDAG V) (V' : Finset V) : Prop where
  /-- `V'` is a cluster. -/
  isCluster : G.IsCluster V'
  /-- No serial reduction pair inside `V'`. -/
  no_serial : ∀ u ∈ V', ∀ v ∈ V', ¬ G.IsSerialPair u v
  /-- No parallel reduction set inside `V'`. -/
  no_parallel : ∀ K : Finset V, K ⊆ V' → ¬ G.IsParallelSet K

/-- A cluster is a minimal cluster iff no proper subset of `V'` induces a cluster
(Definition 6, `def:cluster`). -/
structure IsMinimalCluster (G : StDAG V) (V' : Finset V) : Prop where
  /-- `V'` is a cluster. -/
  isCluster : G.IsCluster V'
  /-- No proper subset of `V'` induces a cluster. -/
  minimal : ∀ W : Finset V, W ⊂ V' → ¬ G.IsCluster W

/-- Every 4-vertex cluster is automatically a minimal cluster. -/
theorem IsCluster.isMinimalCluster_of_card_eq_four {G : StDAG V} {V' : Finset V}
    (h : G.IsCluster V') (hcard : V'.card = 4) : G.IsMinimalCluster V' := by
  refine ⟨h, fun W hW hWc ↦ ?_⟩
  have h4 : 4 ≤ W.card := hWc.four_le_card
  have hlt : W.card < V'.card := Finset.card_lt_card hW
  omega

/-! ### Definitions 7 & 8: Syncpoints, FSP, FHSP, BHSP, 11SP, MSP, SSP (`def:syncpoint`) -/

/-- Common base condition of Definition 7: `X` is a nonempty subset of `E` containing all
edges of `G` from `P_X` to `S_X`. -/
structure IsCompleteEdgeBlock (G : StDAG V) (X : Finset (V × V)) : Prop where
  /-- `X` is nonempty. -/
  nonempty : X.Nonempty
  /-- Every edge in `X` belongs to `G`. -/
  subset_edges : X ⊆ G.edgeFinset
  /-- `X` contains all edges from `startVerts X` to `endVerts X`. -/
  complete : ∀ u ∈ startVerts X, ∀ v ∈ endVerts X, G.Adj u v → (u, v) ∈ X

/-- Condition (a) of Definition 7 (`def:syncpoint`): `(|S_X| = 1 ∨ IsInTwins S_X)` and
`P_X` is the common predecessor set of every vertex in `S_X`. -/
structure SyncCondA (G : StDAG V) (X : Finset (V × V)) : Prop where
  /-- `S_X` is a singleton or a set of in-twins. -/
  card_one_or_inTwins : (endVerts X).card = 1 ∨ G.IsInTwins (endVerts X)
  /-- `P_X` is the predecessor set of every vertex in `S_X`. -/
  predSet_eq : ∀ v ∈ endVerts X, G.predSet v = startVerts X

/-- Condition (b) of Definition 7 (`def:syncpoint`): `(|P_X| = 1 ∨ IsOutTwins P_X)` and
`S_X` is the common successor set of every vertex in `P_X`. -/
structure SyncCondB (G : StDAG V) (X : Finset (V × V)) : Prop where
  /-- `P_X` is a singleton or a set of out-twins. -/
  card_one_or_outTwins : (startVerts X).card = 1 ∨ G.IsOutTwins (startVerts X)
  /-- `S_X` is the successor set of every vertex in `P_X`. -/
  succSet_eq : ∀ u ∈ startVerts X, G.succSet u = endVerts X

/-- A Fullsyncpoint (FSP): complete edge block satisfying both (a) and (b)
(Definition 7, `def:syncpoint`). -/
structure IsFSP (G : StDAG V) (X : Finset (V × V)) : Prop where
  /-- Complete edge block condition. -/
  block : G.IsCompleteEdgeBlock X
  /-- Condition (a). -/
  condA : G.SyncCondA X
  /-- Condition (b). -/
  condB : G.SyncCondB X

/-- A Forward-Halfsyncpoint (FHSP): complete edge block satisfying (a), failing (b),
with `|S_X| ≥ 2` (Definition 7, `def:syncpoint`). -/
structure IsFHSP (G : StDAG V) (X : Finset (V × V)) : Prop where
  /-- Complete edge block condition. -/
  block : G.IsCompleteEdgeBlock X
  /-- Condition (a). -/
  condA : G.SyncCondA X
  /-- Condition (b) fails. -/
  not_condB : ¬ G.SyncCondB X
  /-- At least two end vertices. -/
  two_le_endVerts : 2 ≤ (endVerts X).card

/-- A Backward-Halfsyncpoint (BHSP): complete edge block satisfying (b), failing (a),
with `|P_X| ≥ 2` (Definition 7, `def:syncpoint`). -/
structure IsBHSP (G : StDAG V) (X : Finset (V × V)) : Prop where
  /-- Complete edge block condition. -/
  block : G.IsCompleteEdgeBlock X
  /-- Condition (b). -/
  condB : G.SyncCondB X
  /-- Condition (a) fails. -/
  not_condA : ¬ G.SyncCondA X
  /-- At least two start vertices. -/
  two_le_startVerts : 2 ≤ (startVerts X).card

/-- A syncpoint is an FSP, FHSP, or BHSP (Definition 7, `def:syncpoint`). -/
def IsSyncpoint (G : StDAG V) (X : Finset (V × V)) : Prop :=
  G.IsFSP X ∨ G.IsFHSP X ∨ G.IsBHSP X

/-- Characterization of `IsSyncpoint`. -/
theorem isSyncpoint_iff (G : StDAG V) (X : Finset (V × V)) :
    G.IsSyncpoint X ↔ G.IsFSP X ∨ G.IsFHSP X ∨ G.IsBHSP X :=
  by rfl

/-- A 1-to-1 syncpoint (11SP): a syncpoint with `|S_X| = 1` and `|P_X| = 1`
(Definition 8, `main.tex:215-217`). -/
structure Is11SP (G : StDAG V) (X : Finset (V × V)) : Prop where
  /-- `X` is a syncpoint. -/
  isSyncpoint : G.IsSyncpoint X
  /-- `|S_X| = 1`. -/
  card_endVerts : (endVerts X).card = 1
  /-- `|P_X| = 1`. -/
  card_startVerts : (startVerts X).card = 1

/-- A Maximum Syncpoint (MSP): a syncpoint that is not a proper subset of another
syncpoint (Definition 8, `main.tex:215-217`). -/
structure IsMSP (G : StDAG V) (X : Finset (V × V)) : Prop where
  /-- `X` is a syncpoint. -/
  isSyncpoint : G.IsSyncpoint X
  /-- `X` is not properly contained in any syncpoint. -/
  maximal : ∀ Y : Finset (V × V), G.IsSyncpoint Y → ¬ (X ⊂ Y)

/-- A Subsyncpoint (SSP): a syncpoint that is a proper subset of another syncpoint
(Definition 8, `main.tex:215-217`). -/
structure IsSSP (G : StDAG V) (X : Finset (V × V)) : Prop where
  /-- `X` is a syncpoint. -/
  isSyncpoint : G.IsSyncpoint X
  /-- `X` is properly contained in some syncpoint. -/
  exists_supset : ∃ Y : Finset (V × V), G.IsSyncpoint Y ∧ X ⊂ Y

/-- Every syncpoint is either an MSP or an SSP. -/
theorem isSyncpoint_iff_isMSP_or_isSSP (G : StDAG V) (X : Finset (V × V)) :
    G.IsSyncpoint X ↔ G.IsMSP X ∨ G.IsSSP X := by
  constructor
  · intro h
    by_cases hsub : ∃ Y, G.IsSyncpoint Y ∧ X ⊂ Y
    · exact Or.inr ⟨h, hsub⟩
    · push Not at hsub
      exact Or.inl ⟨h, hsub⟩
  · rintro (h | h)
    · exact h.isSyncpoint
    · exact h.isSyncpoint

/-- Every 11SP is an FSP. -/
theorem Is11SP.isFSP {G : StDAG V} {X : Finset (V × V)} (h : G.Is11SP X) : G.IsFSP X := by
  rcases h.isSyncpoint with hf | hfh | hbh
  · exact hf
  · have h2 : 2 ≤ (endVerts X).card := hfh.two_le_endVerts
    have h1 : (endVerts X).card = 1 := h.card_endVerts
    omega
  · have h2 : 2 ≤ (startVerts X).card := hbh.two_le_startVerts
    have h1 : (startVerts X).card = 1 := h.card_startVerts
    omega

/-- Every syncpoint satisfies `IsCompleteEdgeBlock`. -/
theorem IsSyncpoint.block {G : StDAG V} {X : Finset (V × V)} (h : G.IsSyncpoint X) :
    G.IsCompleteEdgeBlock X := by
  rcases h with hF | hFH | hBH
  · exact hF.block
  · exact hFH.block
  · exact hBH.block

/-- Every syncpoint equals the Cartesian product `startVerts X ×ˢ endVerts X`. -/
theorem IsSyncpoint.eq_product {G : StDAG V} {X : Finset (V × V)} (h : G.IsSyncpoint X) :
    X = startVerts X ×ˢ endVerts X := by
  classical
  ext ⟨u, v⟩
  simp only [Finset.mem_product, mem_startVerts, mem_endVerts]
  constructor
  · intro huv
    exact ⟨⟨v, huv⟩, ⟨u, huv⟩⟩
  · rintro ⟨⟨v', huv'⟩, ⟨u', hu'v⟩⟩
    have hu : u ∈ startVerts X := (mem_startVerts X u).2 ⟨v', huv'⟩
    have hv : v ∈ endVerts X := (mem_endVerts X v).2 ⟨u', hu'v⟩
    rcases h with hF | hFH | hBH
    · have hadj : G.Adj u v := by
        rw [← G.mem_predSet, hF.condA.predSet_eq v hv]
        exact hu
      exact hF.block.complete u hu v hv hadj
    · have hadj : G.Adj u v := by
        rw [← G.mem_predSet, hFH.condA.predSet_eq v hv]
        exact hu
      exact hFH.block.complete u hu v hv hadj
    · have hadj : G.Adj u v := by
        rw [← G.mem_succSet, hBH.condB.succSet_eq u hu]
        exact hv
      exact hBH.block.complete u hu v hv hadj

/-- Every pair `(u, v)` with `u ∈ startVerts X` and `v ∈ endVerts X` is an edge of `G`
when `X` is a syncpoint. -/
theorem IsSyncpoint.adj_of_mem {G : StDAG V} {X : Finset (V × V)} (h : G.IsSyncpoint X)
    {u v : V} (hu : u ∈ startVerts X) (hv : v ∈ endVerts X) : G.Adj u v := by
  have hmem : (u, v) ∈ X := by
    rw [h.eq_product]
    exact Finset.mem_product.2 ⟨hu, hv⟩
  exact (G.mem_edgeFinset (u, v)).1 (h.block.subset_edges hmem)

/-- `startVerts X` is nonempty for any syncpoint `X`. -/
theorem IsSyncpoint.startVerts_nonempty {G : StDAG V} {X : Finset (V × V)}
    (h : G.IsSyncpoint X) : (startVerts X).Nonempty := by
  rcases h.block.nonempty with ⟨⟨u, v⟩, huv⟩
  exact ⟨u, (mem_startVerts X u).2 ⟨v, huv⟩⟩

/-- `endVerts X` is nonempty for any syncpoint `X`. -/
theorem IsSyncpoint.endVerts_nonempty {G : StDAG V} {X : Finset (V × V)}
    (h : G.IsSyncpoint X) : (endVerts X).Nonempty := by
  rcases h.block.nonempty with ⟨⟨u, v⟩, huv⟩
  exact ⟨v, (mem_endVerts X v).2 ⟨u, huv⟩⟩

/-! ### Definitions 9 & 10: MSP precedence and the MSP-DAG (`def:sp_prec`, `def:msp_dag`) -/

/-- The finite subtype of Maximum Syncpoints `V^M` of an st-DAG `G`. -/
abbrev MSP (G : StDAG V) : Type _ := { X : Finset (V × V) // G.IsMSP X }

/-- Finite set of all MSPs of `G`. -/
noncomputable def mspFinset (G : StDAG V) : Finset (Finset (V × V)) := by
  classical
  exact G.edgeFinset.powerset.filter (fun X ↦ G.IsMSP X)

/-- Membership in `mspFinset`. -/
@[simp]
theorem mem_mspFinset (G : StDAG V) (X : Finset (V × V)) :
    X ∈ G.mspFinset ↔ G.IsMSP X := by
  classical
  simp only [mspFinset, Finset.mem_filter, Finset.mem_powerset, and_iff_right_iff_imp]
  intro h
  exact h.isSyncpoint.block.subset_edges

/-- Precedence relation `X ⇝ Y` on distinct MSPs (Definition 9, `def:sp_prec`):
either there is an st-path `(e₁, …, eₗ)` with `i < j`, `eᵢ ∈ X`, `eⱼ ∈ Y`, or
`X ∩ Y ≠ ∅` with `X` a BHSP and `Y` an FHSP. -/
def mspPrecedes (G : StDAG V) (X Y : G.MSP) : Prop :=
  X ≠ Y ∧
  ((∃ p : List (V × V), G.IsStPath p ∧
      ∃ (i j : Fin p.length), i < j ∧ p[i] ∈ X.1 ∧ p[j] ∈ Y.1) ∨
   ((∃ e : V × V, e ∈ X.1 ∧ e ∈ Y.1) ∧ G.IsBHSP X.1 ∧ G.IsFHSP Y.1))

/-- Characterization of `mspPrecedes`. -/
theorem mspPrecedes_iff (G : StDAG V) (X Y : G.MSP) :
    G.mspPrecedes X Y ↔
      X ≠ Y ∧
      ((∃ p : List (V × V), G.IsStPath p ∧
          ∃ (i j : Fin p.length), i < j ∧ p[i] ∈ X.1 ∧ p[j] ∈ Y.1) ∨
       ((∃ e : V × V, e ∈ X.1 ∧ e ∈ Y.1) ∧ G.IsBHSP X.1 ∧ G.IsFHSP Y.1)) :=
  by rfl

/-- Immediate precedence relation `X ⇝ⁱ Y` on distinct MSPs (Definition 9, `def:sp_prec`):
`X ⇝ Y` via either an st-path segment with no intermediate edge belonging to any MSP,
or a non-disjoint BHSP/FHSP overlap. -/
def mspImmPrecedes (G : StDAG V) (X Y : G.MSP) : Prop :=
  X ≠ Y ∧
  ((∃ p : List (V × V), G.IsStPath p ∧
      ∃ (i j : Fin p.length), i < j ∧ p[i] ∈ X.1 ∧ p[j] ∈ Y.1 ∧
        ∀ (k : Fin p.length), i < k → k < j → ∀ Z : G.MSP, p[k] ∉ Z.1) ∨
   ((∃ e : V × V, e ∈ X.1 ∧ e ∈ Y.1) ∧ G.IsBHSP X.1 ∧ G.IsFHSP Y.1))

/-- Characterization of `mspImmPrecedes`. -/
theorem mspImmPrecedes_iff (G : StDAG V) (X Y : G.MSP) :
    G.mspImmPrecedes X Y ↔
      X ≠ Y ∧
      ((∃ p : List (V × V), G.IsStPath p ∧
          ∃ (i j : Fin p.length), i < j ∧ p[i] ∈ X.1 ∧ p[j] ∈ Y.1 ∧
            ∀ (k : Fin p.length), i < k → k < j → ∀ Z : G.MSP, p[k] ∉ Z.1) ∨
       ((∃ e : V × V, e ∈ X.1 ∧ e ∈ Y.1) ∧ G.IsBHSP X.1 ∧ G.IsFHSP Y.1)) :=
  by rfl

/-- Immediate precedence implies precedence. -/
theorem mspPrecedes_of_mspImmPrecedes (G : StDAG V) {X Y : G.MSP}
    (h : G.mspImmPrecedes X Y) : G.mspPrecedes X Y := by
  refine ⟨h.1, ?_⟩
  rcases h.2 with ⟨p, hp, i, j, hij, hi, hj, _⟩ | h2
  · exact Or.inl ⟨p, hp, i, j, hij, hi, hj⟩
  · exact Or.inr h2

/-- The Maximum Syncpoint DAG (MSP-DAG) `G^M = (V^M, E^M)` as a `Digraph`
(Definition 10, `def:msp_dag`). -/
def mspDigraph (G : StDAG V) : Digraph G.MSP where
  Adj := G.mspImmPrecedes

/-- Adjacency in `mspDigraph` equals `mspImmPrecedes`. -/
@[simp]
theorem mspDigraph_adj (G : StDAG V) (X Y : G.MSP) :
    G.mspDigraph.Adj X Y ↔ G.mspImmPrecedes X Y :=
  by rfl

/-- Number of MSPs `N = |V^M|` of an st-DAG `G`. -/
noncomputable def mspCount (G : StDAG V) : ℕ :=
  G.mspFinset.card

/-- Equality linking `mspCount` to `mspFinset.card`. -/
theorem mspCount_eq (G : StDAG V) : G.mspCount = G.mspFinset.card := by rfl

/-- Cardinality of `G.MSP` equals `G.mspCount`. -/
theorem card_msp_eq_mspCount (G : StDAG V) [Fintype G.MSP] :
    Fintype.card G.MSP = G.mspCount := by
  classical
  rw [mspCount]
  refine Fintype.card_of_subtype G.mspFinset fun X ↦ G.mem_mspFinset X

/-- Maximum start/end vertex-set size of any MSP
`k := max { max_{X ∈ V^M} |S_X|, max_{Y ∈ V^M} |P_Y| }` (Theorem 1, `thm:complexity`). -/
noncomputable def maxSyncpointWidth (G : StDAG V) : ℕ :=
  max (G.mspFinset.sup (fun X ↦ (endVerts X).card))
      (G.mspFinset.sup (fun Y ↦ (startVerts Y).card))

/-- Every MSP's `endVerts` cardinality is bounded by `maxSyncpointWidth`. -/
theorem card_endVerts_le_maxSyncpointWidth (G : StDAG V) {X : Finset (V × V)}
    (hX : G.IsMSP X) : (endVerts X).card ≤ G.maxSyncpointWidth := by
  have hmem : X ∈ G.mspFinset := (G.mem_mspFinset X).2 hX
  exact le_trans (Finset.le_sup (f := fun Z ↦ (endVerts Z).card) hmem) (le_max_left _ _)

/-- Every MSP's `startVerts` cardinality is bounded by `maxSyncpointWidth`. -/
theorem card_startVerts_le_maxSyncpointWidth (G : StDAG V) {Y : Finset (V × V)}
    (hY : G.IsMSP Y) : (startVerts Y).card ≤ G.maxSyncpointWidth := by
  have hmem : Y ∈ G.mspFinset := (G.mem_mspFinset Y).2 hY
  exact le_trans (Finset.le_sup (f := fun Z ↦ (startVerts Z).card) hmem) (le_max_right _ _)

/-- `maxSyncpointWidth G ≤ |V|`. -/
theorem maxSyncpointWidth_le_card (G : StDAG V) :
    G.maxSyncpointWidth ≤ Fintype.card V := by
  unfold maxSyncpointWidth
  refine max_le (Finset.sup_le fun X _ ↦ ?_) (Finset.sup_le fun Y _ ↦ ?_)
  · exact Finset.card_le_univ (endVerts X)
  · exact Finset.card_le_univ (startVerts Y)

/-- When `G` has no MSPs, `maxSyncpointWidth G = 0`. -/
theorem maxSyncpointWidth_eq_zero_of_isEmpty (G : StDAG V) (h : IsEmpty G.MSP) :
    G.maxSyncpointWidth = 0 := by
  have hemp : G.mspFinset = ∅ := Finset.eq_empty_iff_forall_notMem.2 fun X hX ↦
    h.false ⟨X, (G.mem_mspFinset X).1 hX⟩
  simp [maxSyncpointWidth, hemp]

end Core

end StDAG

end Papers.arxiv_2603_26538
