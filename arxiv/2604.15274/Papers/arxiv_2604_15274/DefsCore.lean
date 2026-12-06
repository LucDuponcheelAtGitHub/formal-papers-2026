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


public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import PaperLib.Combinatorics.StructuralDecomposition.DirectedCliqueWidth

import Mathlib.Data.Finset.Max

/-!
# Core Mixed-Graph Definitions for Coloring Mixed Graphs (`arXiv:2604.15274`)

This module formalizes simple mixed graphs `G = (V, E, A)`, their underlying graphs `U(G)` and
digraph encodings `D(G)`, directed walks/paths, directed acyclicity, inrank/maxrank/layering, and
proper mixed colorings from Section 1 and Section 2 of Antonio Lauerbach, Konstanty
Junosza-Szaniawski, Marie Diana Sieper, and Alexander Wolff, *"The Parameterized Complexity of
Coloring Mixed Graphs"* (`arXiv:2604.15274`), under standard Lean axioms.

## Main definitions

* `Papers.«arxiv-2604.15274».MixedGraph`: simple mixed graphs `G = (V, E, A)` without self-loops
  or parallel edge/arc pairs (`paper.tex:373–374`).
* `Papers.«arxiv-2604.15274».MixedGraph.underlyingGraph`, `edgeSubgraph`, `arcSubgraph`,
  `toDigraph`, `induce`: underlying undirected graph `U(G)`, edge/arc subgraphs `EG(G)` and
  `AG(G)`, corresponding directed graph `D(G)` (`paper.tex:518`), and induced mixed subgraphs.
* `Papers.«arxiv-2604.15274».MixedGraph.DirWalk`, `IsAcyclic`, `inrank`, `maxrank`, `layer`:
  directed walks/paths, directed acyclicity, vertex inrank `λ⁻(v)`, maxrank `Λ(G)`, and canonical
  inrank layering `L_i` (`paper.tex:689–701`).
* `Papers.«arxiv-2604.15274».MixedGraph.ProperColoring`, `Colorable`, `chromaticNumber`: proper
  mixed `k`-colorings (`c u ≠ c v` on edges, `c u < c v` on arcs) and mixed chromatic number
  `χ(G)` (`paper.tex:376, 460`).
-/

public section

namespace Papers.arxiv_2604_15274

open Function PaperLib PaperLib.Digraph

/-! ### 1. Simple Mixed Graphs, Subgraphs, Isomorphisms, and `D(G)` / `U(G)` -/

/-- A simple *mixed graph* `G = (V, E, A)` consists of an undirected simple graph `edgeGraph`
(symmetric, loopless edges `E`) and a loopless directed graph `arcGraph` (`A`) such that no
pair of vertices is joined simultaneously by both an undirected edge and a directed arc
(`paper.tex:373–374`). -/
@[ext]
structure MixedGraph (V : Type*) where
  /-- Undirected edge graph `(V, E)`. -/
  edgeGraph : SimpleGraph V
  /-- Directed arc graph `(V, A)`. -/
  arcGraph : Digraph V
  /-- Directed arcs have no self-loops. -/
  arc_loopless : IsLoopless arcGraph
  /-- No pair of vertices is joined by both an undirected edge and a directed arc. -/
  disjoint_edge_arc : ∀ {u v : V}, edgeGraph.Adj u v → ¬ arcGraph.Adj u v

namespace MixedGraph

variable {V W U : Type*}

/-- Undirected edge relation `{u, v} ∈ E(G)`. -/
@[expose] def Edge (G : MixedGraph V) (u v : V) : Prop :=
  G.edgeGraph.Adj u v

/-- Directed arc relation `(u, v) ∈ A(G)`. -/
@[expose] def Arc (G : MixedGraph V) (u v : V) : Prop :=
  G.arcGraph.Adj u v

theorem edge_iff_edgeGraph_adj (G : MixedGraph V) {u v : V} :
    G.Edge u v ↔ G.edgeGraph.Adj u v := Iff.rfl

theorem arc_iff_arcGraph_adj (G : MixedGraph V) {u v : V} :
    G.Arc u v ↔ G.arcGraph.Adj u v := Iff.rfl

/-- Empty mixed graph (no edges and no arcs). -/
def empty (V : Type*) : MixedGraph V where
  edgeGraph := ⊥
  arcGraph := ⊥
  arc_loopless := isLoopless_bot
  disjoint_edge_arc _ h := h

instance instInhabited (V : Type*) : Inhabited (MixedGraph V) := ⟨empty V⟩

/-- Purely undirected mixed graph obtained from `H : SimpleGraph V`. -/
def ofSimpleGraph (H : SimpleGraph V) : MixedGraph V where
  edgeGraph := H
  arcGraph := ⊥
  arc_loopless := isLoopless_bot
  disjoint_edge_arc _ h := h

@[simp]
theorem ofSimpleGraph_edge (H : SimpleGraph V) (u v : V) :
    (ofSimpleGraph H).Edge u v ↔ H.Adj u v := by rfl

@[simp]
theorem ofSimpleGraph_arc (H : SimpleGraph V) (u v : V) :
    ¬ (ofSimpleGraph H).Arc u v := by intro h; exact h

/-- Symmetry of undirected edges in a mixed graph. -/
theorem Edge.symm {G : MixedGraph V} {u v : V} (h : G.Edge u v) : G.Edge v u :=
  G.edgeGraph.adj_symm h

/-- Distinctness of endpoints of an undirected edge. -/
theorem Edge.ne {G : MixedGraph V} {u v : V} (h : G.Edge u v) : u ≠ v :=
  G.edgeGraph.ne_of_adj h

/-- Irreflexivity of undirected edges. -/
@[simp]
theorem not_edge_self (G : MixedGraph V) (v : V) : ¬ G.Edge v v :=
  G.edgeGraph.loopless.irrefl v

/-- Irreflexivity of directed arcs. -/
@[simp]
theorem not_arc_self (G : MixedGraph V) (v : V) : ¬ G.Arc v v :=
  isLoopless_iff.mp G.arc_loopless v

/-- Distinctness of endpoints of a directed arc. -/
theorem Arc.ne {G : MixedGraph V} {u v : V} (h : G.Arc u v) : u ≠ v :=
  fun huv ↦ G.not_arc_self u (huv ▸ h)

/-- An undirected edge excludes a parallel forward arc. -/
theorem Edge.not_arc {G : MixedGraph V} {u v : V} (h : G.Edge u v) : ¬ G.Arc u v :=
  G.disjoint_edge_arc h

/-- An undirected edge excludes a parallel reverse arc. -/
theorem Edge.not_arc_rev {G : MixedGraph V} {u v : V} (h : G.Edge u v) : ¬ G.Arc v u :=
  G.disjoint_edge_arc h.symm

/-- A directed arc excludes a parallel undirected edge. -/
theorem Arc.not_edge {G : MixedGraph V} {u v : V} (h : G.Arc u v) : ¬ G.Edge u v :=
  fun he ↦ he.not_arc h

/-- Digraph of arcs `(V, A(G))`. -/
def arcDigraph (G : MixedGraph V) : Digraph V :=
  G.arcGraph

theorem isLoopless_arcDigraph (G : MixedGraph V) : IsLoopless G.arcDigraph :=
  G.arc_loopless

/-- Edge-only mixed subgraph `EG(G)` omitting all arcs (`paper.tex:206`). -/
def edgeSubgraph (G : MixedGraph V) : MixedGraph V :=
  ofSimpleGraph G.edgeGraph

/-- Arc-only mixed subgraph `AG(G)` omitting all undirected edges (`paper.tex:207, 513`). -/
def arcSubgraph (G : MixedGraph V) : MixedGraph V where
  edgeGraph := ⊥
  arcGraph := G.arcGraph
  arc_loopless := G.arc_loopless
  disjoint_edge_arc h := False.elim h

@[simp]
theorem arcSubgraph_edge (G : MixedGraph V) (u v : V) : ¬ G.arcSubgraph.Edge u v := by
  intro h; exact h

@[simp]
theorem arcSubgraph_arc (G : MixedGraph V) (u v : V) :
    G.arcSubgraph.Arc u v ↔ G.Arc u v := by rfl

/-- Underlying undirected simple graph `U(G)` obtained by replacing all arcs with undirected edges
(`paper.tex:208, 395`). -/
@[expose] def underlyingGraph (G : MixedGraph V) : SimpleGraph V where
  Adj u v := G.Edge u v ∨ G.Arc u v ∨ G.Arc v u
  symm := ⟨fun _ _ h ↦ by
    rcases h with he | ha | har
    · exact Or.inl he.symm
    · exact Or.inr (Or.inr ha)
    · exact Or.inr (Or.inl har)⟩
  loopless := ⟨fun v h ↦ by
    rcases h with he | ha | har
    · exact G.not_edge_self v he
    · exact G.not_arc_self v ha
    · exact G.not_arc_self v har⟩

/-- Adjacency characterization in `G.underlyingGraph`. -/
theorem underlyingGraph_adj {G : MixedGraph V} {u v : V} :
    G.underlyingGraph.Adj u v ↔ G.Edge u v ∨ G.Arc u v ∨ G.Arc v u := by
  rfl

@[simp]
theorem underlyingGraph_ofSimpleGraph (H : SimpleGraph V) :
    (ofSimpleGraph H).underlyingGraph = H := by
  ext u v
  simp [underlyingGraph_adj]

/-- Corresponding directed graph `D(G)` obtained by replacing each undirected edge `{u, v}` with
two opposite arcs `(u, v)` and `(v, u)` (`paper.tex:518`). -/
@[expose] def toDigraph (G : MixedGraph V) : Digraph V where
  Adj u v := G.Edge u v ∨ G.Arc u v

/-- Adjacency characterization in `G.toDigraph`. -/
theorem toDigraph_adj {G : MixedGraph V} {u v : V} :
    G.toDigraph.Adj u v ↔ G.Edge u v ∨ G.Arc u v := by
  rfl

/-- `G.toDigraph` is loopless for every mixed graph `G`. -/
theorem isLoopless_toDigraph (G : MixedGraph V) : IsLoopless G.toDigraph := by
  rw [isLoopless_iff]
  intro v h
  rcases h with he | ha
  · exact G.not_edge_self v he
  · exact G.not_arc_self v ha

/-- The underlying simple graph of `G.toDigraph` equals `G.underlyingGraph`. -/
@[simp]
theorem underlyingSimpleGraph_toDigraph (G : MixedGraph V) :
    underlyingSimpleGraph G.toDigraph = G.underlyingGraph := by
  ext u v
  rw [underlyingSimpleGraph_adj, underlyingGraph_adj, toDigraph_adj, toDigraph_adj]
  constructor
  · rintro ⟨_, (he | ha) | (he | ha)⟩
    · exact Or.inl he
    · exact Or.inr (Or.inl ha)
    · exact Or.inl he.symm
    · exact Or.inr (Or.inr ha)
  · rintro (he | ha | har)
    · exact ⟨he.ne, Or.inl (Or.inl he)⟩
    · exact ⟨ha.ne, Or.inl (Or.inr ha)⟩
    · exact ⟨har.ne.symm, Or.inr (Or.inr har)⟩

/-- Induced mixed subgraph `G[S]` on a vertex subset `S : Set V`. -/
@[expose] def induce (G : MixedGraph V) (S : Set V) : MixedGraph S where
  edgeGraph := G.edgeGraph.induce S
  arcGraph := { Adj := fun u v ↦ G.Arc u.1 v.1 }
  arc_loopless := isLoopless_iff.mpr fun v ↦ G.not_arc_self v.1
  disjoint_edge_arc h := G.disjoint_edge_arc h

@[simp]
theorem induce_edge (G : MixedGraph V) (S : Set V) (u v : S) :
    (G.induce S).Edge u v ↔ G.Edge u.1 v.1 := by rfl

@[simp]
theorem induce_arc (G : MixedGraph V) (S : Set V) (u v : S) :
    (G.induce S).Arc u v ↔ G.Arc u.1 v.1 := by rfl

@[simp]
theorem induce_underlyingGraph (G : MixedGraph V) (S : Set V) :
    (G.induce S).underlyingGraph = G.underlyingGraph.induce S := by
  ext u v
  rfl

/-- Disjoint union `G₁ ⊕ G₂` of two mixed graphs. -/
def sum (G₁ : MixedGraph V) (G₂ : MixedGraph W) : MixedGraph (V ⊕ W) where
  edgeGraph := G₁.edgeGraph ⊕g G₂.edgeGraph
  arcGraph := sumDigraph G₁.arcGraph G₂.arcGraph
  arc_loopless := isLoopless_iff.mpr fun
    | .inl v => by rw [sumDigraph_adj_inl_inl]; exact G₁.not_arc_self v
    | .inr v => by rw [sumDigraph_adj_inr_inr]; exact G₂.not_arc_self v
  disjoint_edge_arc {a b} h := by
    rcases a with u | u <;> rcases b with v | v
    · rw [sumDigraph_adj_inl_inl]; exact G₁.disjoint_edge_arc (by simpa using h)
    · simp at h
    · simp at h
    · rw [sumDigraph_adj_inr_inr]; exact G₂.disjoint_edge_arc (by simpa using h)

end MixedGraph

/-- Bundled isomorphism between mixed graphs `G₁` and `G₂`. -/
@[ext]
structure MixedGraphIso {V W : Type*} (G₁ : MixedGraph V) (G₂ : MixedGraph W) extends V ≃ W where
  /-- Preservation and reflection of undirected edges. -/
  map_edge_iff : ∀ {x y : V}, G₂.Edge (toEquiv x) (toEquiv y) ↔ G₁.Edge x y
  /-- Preservation and reflection of directed arcs. -/
  map_arc_iff : ∀ {x y : V}, G₂.Arc (toEquiv x) (toEquiv y) ↔ G₁.Arc x y

namespace MixedGraphIso

variable {V W U : Type*}

/-- Identity mixed-graph isomorphism. -/
def refl (G : MixedGraph V) : MixedGraphIso G G where
  toEquiv := Equiv.refl V
  map_edge_iff := Iff.rfl
  map_arc_iff := Iff.rfl

/-- Inverse mixed-graph isomorphism. -/
def symm {G₁ : MixedGraph V} {G₂ : MixedGraph W} (e : MixedGraphIso G₁ G₂) :
    MixedGraphIso G₂ G₁ where
  toEquiv := e.toEquiv.symm
  map_edge_iff {x y} := by
    simpa only [Equiv.apply_symm_apply] using
      (e.map_edge_iff (x := e.toEquiv.symm x) (y := e.toEquiv.symm y)).symm
  map_arc_iff {x y} := by
    simpa only [Equiv.apply_symm_apply] using
      (e.map_arc_iff (x := e.toEquiv.symm x) (y := e.toEquiv.symm y)).symm

/-- Composition of mixed-graph isomorphisms. -/
def trans {G₁ : MixedGraph V} {G₂ : MixedGraph W} {G₃ : MixedGraph U}
    (e₁ : MixedGraphIso G₁ G₂) (e₂ : MixedGraphIso G₂ G₃) : MixedGraphIso G₁ G₃ where
  toEquiv := e₁.toEquiv.trans e₂.toEquiv
  map_edge_iff := e₂.map_edge_iff.trans e₁.map_edge_iff
  map_arc_iff := e₂.map_arc_iff.trans e₁.map_arc_iff

/-- Induced isomorphism on underlying undirected simple graphs. -/
def toUnderlyingIso {G₁ : MixedGraph V} {G₂ : MixedGraph W} (e : MixedGraphIso G₁ G₂) :
    G₁.underlyingGraph ≃g G₂.underlyingGraph where
  toEquiv := e.toEquiv
  map_rel_iff' {x y} := by
    simp only [MixedGraph.underlyingGraph_adj, e.map_edge_iff, e.map_arc_iff]

/-- Induced isomorphism on corresponding directed graphs `D(G)`. -/
def toDigraphIso {G₁ : MixedGraph V} {G₂ : MixedGraph W} (e : MixedGraphIso G₁ G₂) :
    DigraphIso G₁.toDigraph G₂.toDigraph where
  toEquiv := e.toEquiv
  map_adj_iff {x y} := by
    simp only [MixedGraph.toDigraph_adj, e.map_edge_iff, e.map_arc_iff]

end MixedGraphIso

/-! ### 2. Directed Walks, Paths, Acyclicity, Inrank, Maxrank, and Layering -/

namespace MixedGraph

variable {V : Type*}

/-- Directed walks along arcs of a mixed graph `G`. -/
inductive DirWalk (G : MixedGraph V) : V → V → Type _
  | nil {u : V} : DirWalk G u u
  | cons {u v w : V} (h : G.Arc u v) (p : DirWalk G v w) : DirWalk G u w

namespace DirWalk

/-- Number of arcs in a directed walk. -/
@[expose] def length {G : MixedGraph V} : {u v : V} → G.DirWalk u v → ℕ
  | _, _, .nil => 0
  | _, _, .cons _ p => p.length + 1

/-- Ordered list of visited vertices of a directed walk. -/
@[expose] def support {G : MixedGraph V} : {u v : V} → G.DirWalk u v → List V
  | u, _, .nil => [u]
  | u, _, .cons _ p => u :: p.support

/-- Concatenation of directed walks. -/
@[expose] def append {G : MixedGraph V} : {u v w : V} → G.DirWalk u v → G.DirWalk v w →
  G.DirWalk u w
  | _, _, _, .nil, q => q
  | _, _, _, .cons h p, q => .cons h (p.append q)

/-- A directed walk is a *directed path* if it visits no vertex more than once. -/
@[expose] def IsDirPath {G : MixedGraph V} {u v : V} (p : G.DirWalk u v) : Prop :=
  p.support.Nodup

@[simp]
theorem length_nil {G : MixedGraph V} {u : V} : (nil : G.DirWalk u u).length = 0 := by rfl

@[simp]
theorem length_cons {G : MixedGraph V} {u v w : V} (h : G.Arc u v) (p : G.DirWalk v w) :
    (cons h p).length = p.length + 1 := by rfl

@[simp]
theorem support_nil {G : MixedGraph V} {u : V} : (nil : G.DirWalk u u).support = [u] := rfl

@[simp]
theorem support_cons {G : MixedGraph V} {u v w : V} (h : G.Arc u v) (p : G.DirWalk v w) :
    (cons h p).support = u :: p.support := rfl

theorem isDirPath_iff_nodup {G : MixedGraph V} {u v : V} {p : G.DirWalk u v} :
    p.IsDirPath ↔ p.support.Nodup := Iff.rfl

@[simp]
theorem length_append {G : MixedGraph V} {u v w : V} (p : G.DirWalk u v) (q : G.DirWalk v w) :
    (p.append q).length = p.length + q.length := by
  induction p with
  | nil => simp [append]
  | cons h p ih => simp [append, ih]; omega

@[simp]
theorem length_support {G : MixedGraph V} {u v : V} (p : G.DirWalk u v) :
    p.support.length = p.length + 1 := by
  induction p with
  | nil => rfl
  | cons _ p ih => simp [support, ih]

theorem start_mem_support {G : MixedGraph V} {u v : V} (p : G.DirWalk u v) :
    u ∈ p.support := by
  cases p <;> simp [support]

theorem end_mem_support {G : MixedGraph V} {u v : V} (p : G.DirWalk u v) :
    v ∈ p.support := by
  induction p with
  | nil => simp [support]
  | cons _ p ih => exact List.mem_cons_of_mem _ ih

/-- Underlying undirected walk in `G.underlyingGraph` induced by a directed walk. -/
def toUnderlyingWalk {G : MixedGraph V} : {u v : V} → G.DirWalk u v → G.underlyingGraph.Walk u v
  | _, _, .nil => .nil
  | _, _, .cons h p => .cons (underlyingGraph_adj.mpr (Or.inr (Or.inl h))) p.toUnderlyingWalk

@[simp]
theorem support_toUnderlyingWalk {G : MixedGraph V} {u v : V} (p : G.DirWalk u v) :
    p.toUnderlyingWalk.support = p.support := by
  induction p with
  | nil => rfl
  | cons _ p ih =>
      dsimp only [toUnderlyingWalk, support]
      rw [SimpleGraph.Walk.support_cons, ih]

theorem IsDirPath.toUnderlyingIsPath {G : MixedGraph V} {u v : V} {p : G.DirWalk u v}
    (hp : p.IsDirPath) : p.toUnderlyingWalk.IsPath := by
  rw [SimpleGraph.Walk.isPath_def, support_toUnderlyingWalk]
  exact hp

theorem transGen_of_pos_length {G : MixedGraph V} :
    ∀ {u v : V} (p : G.DirWalk u v), 0 < p.length → Relation.TransGen G.Arc u v
  | _, _, .nil, h => (Nat.lt_irrefl 0 h).elim
  | _, _, .cons h .nil, _ => .single h
  | _, _, .cons h (.cons h' p), _ =>
      Relation.TransGen.head h (transGen_of_pos_length (.cons h' p) (Nat.succ_pos _))

theorem exists_pos_dirWalk_of_transGen {G : MixedGraph V} {u v : V}
    (h : Relation.TransGen G.Arc u v) : ∃ p : G.DirWalk u v, 0 < p.length := by
  induction h with
  | single hab => exact ⟨.cons hab .nil, Nat.succ_pos 0⟩
  | tail _ hbc ih =>
      obtain ⟨p, _⟩ := ih
      exact ⟨p.append (.cons hbc .nil), by simp⟩

theorem mem_support_split {G : MixedGraph V} :
    ∀ {u v : V} (p : G.DirWalk u v) {x : V}, x ∈ p.support →
      ∃ (p₁ : G.DirWalk u x) (p₂ : G.DirWalk x v), p.length = p₁.length + p₂.length
  | _, _, .nil, _, hx => by
      simp only [support, List.mem_singleton] at hx
      subst hx
      exact ⟨.nil, .nil, rfl⟩
  | u, _, .cons h p, x, hx => by
      simp only [support, List.mem_cons] at hx
      rcases hx with rfl | hmem
      · exact ⟨.nil, .cons h p, by simp⟩
      · obtain ⟨p₁, p₂, hlen⟩ := mem_support_split p hmem
        exact ⟨.cons h p₁, p₂, by simp [hlen]; omega⟩

end DirWalk

/-- A mixed graph `G` is *acyclic* (without directed cycles, `paper.tex:378`) if no vertex admits
a positive-length closed directed walk. -/
@[expose] def IsAcyclic (G : MixedGraph V) : Prop :=
  ∀ v : V, ∀ p : G.DirWalk v v, p.length = 0

/-- Characterization of `G.IsAcyclic` via irreflexivity of `Relation.TransGen G.Arc`. -/
theorem isAcyclic_iff_irrefl_transGen {G : MixedGraph V} :
    G.IsAcyclic ↔ ∀ v : V, ¬ Relation.TransGen G.Arc v v := by
  refine ⟨fun h v htr ↦ ?_, fun h v p ↦ ?_⟩
  · obtain ⟨p, hp⟩ := DirWalk.exists_pos_dirWalk_of_transGen htr
    exact absurd (h v p) (Nat.ne_of_gt hp)
  · by_contra hne
    exact h v (DirWalk.transGen_of_pos_length p (Nat.pos_of_ne_zero hne))

/-- Purely undirected mixed graphs are acyclic. -/
@[simp]
theorem isAcyclic_ofSimpleGraph (H : SimpleGraph V) : (ofSimpleGraph H).IsAcyclic := by
  intro v p
  cases p with
  | nil => rfl
  | cons h _ => exact h.elim

/-- Acyclicity is hereditary on induced mixed subgraphs. -/
theorem IsAcyclic.induce {G : MixedGraph V} (hG : G.IsAcyclic) (S : Set V) :
    (G.induce S).IsAcyclic := by
  rw [isAcyclic_iff_irrefl_transGen] at hG ⊢
  intro v htr
  have hmap : ∀ {a b : S}, Relation.TransGen (G.induce S).Arc a b →
      Relation.TransGen G.Arc a.1 b.1 := by
    intro a b h
    induction h with
    | single hab => exact .single hab
    | tail _ hbc ih => exact ih.tail hbc
  exact hG v.1 (hmap htr)

/-- An acyclic mixed graph has no opposite arcs `(u, v)` and `(v, u)`. -/
theorem IsAcyclic.not_arc_symm {G : MixedGraph V} (hG : G.IsAcyclic) {u v : V}
    (h : G.Arc u v) : ¬ G.Arc v u :=
  fun hrev ↦ absurd (hG u (.cons h (.cons hrev .nil))) (by simp)

/-- Injectivity of `G ↦ D(G)` (`toDigraph`) on mixed graphs without directed cycles
(`paper.tex:518`): edges are opposite arc pairs and arcs are one-way arcs in `D(G)`. -/
theorem IsAcyclic.edge_iff_toDigraph {G : MixedGraph V} (hG : G.IsAcyclic) {u v : V} :
    G.Edge u v ↔ G.toDigraph.Adj u v ∧ G.toDigraph.Adj v u := by
  simp only [toDigraph_adj]
  refine ⟨fun he ↦ ⟨Or.inl he, Or.inl he.symm⟩, ?_⟩
  rintro ⟨he₁ | ha₁, he₂ | ha₂⟩
  · exact he₁
  · exact (he₁.not_arc_rev ha₂).elim
  · exact he₂.symm
  · exact (hG.not_arc_symm ha₁ ha₂).elim

/-- Recovery of directed arcs of an acyclic mixed graph `G` from `G.toDigraph`
(`paper.tex:1324`). -/
theorem IsAcyclic.arc_iff_toDigraph {G : MixedGraph V} (hG : G.IsAcyclic) {u v : V} :
    G.Arc u v ↔ G.toDigraph.Adj u v ∧ ¬ G.toDigraph.Adj v u := by
  simp only [toDigraph_adj]
  refine ⟨fun ha ↦ ⟨Or.inr ha, ?_⟩, ?_⟩
  · rintro (he | har)
    · exact he.symm.not_arc ha
    · exact hG.not_arc_symm ha har
  · rintro ⟨he | ha, hnot⟩
    · exact (hnot (Or.inl he.symm)).elim
    · exact ha

/-- In an acyclic mixed graph, every directed walk is automatically a simple directed path. -/
theorem IsAcyclic.isDirPath {G : MixedGraph V} (hG : G.IsAcyclic) :
    ∀ {u v : V} (p : G.DirWalk u v), p.IsDirPath
  | _, _, .nil => List.nodup_singleton _
  | u, _, .cons h p => by
      rw [DirWalk.IsDirPath, DirWalk.support, List.nodup_cons]
      refine ⟨fun hmem ↦ ?_, hG.isDirPath p⟩
      obtain ⟨p₁, _, _⟩ := DirWalk.mem_support_split p hmem
      exact absurd (hG u (.cons h p₁)) (by simp)

/-- Every directed path in a finite mixed graph has length strictly less than `Nat.card V`. -/
theorem DirWalk.IsDirPath.length_lt_card [Finite V] {G : MixedGraph V} {u v : V}
    {p : G.DirWalk u v} (hp : p.IsDirPath) : p.length < Nat.card V := by
  let _ : Fintype V := Fintype.ofFinite V
  have hle := hp.length_le_card
  rw [p.length_support, ← Nat.card_eq_fintype_card] at hle
  omega

/-- The *inrank* `λ⁻(v)` of a vertex `v` in `G` (`paper.tex:305, 690`), defined as the maximum
length of a directed path ending at `v`. -/
@[expose] noncomputable def inrank (G : MixedGraph V) (v : V) : ℕ :=
  sSup {ℓ : ℕ | ∃ (u : V) (p : G.DirWalk u v), p.IsDirPath ∧ p.length = ℓ}

/-- The *maxrank* `Λ(G)` of `G` (`paper.tex:303, 689`), defined as the maximum length of a
directed path in `G`. -/
@[expose] noncomputable def maxrank (G : MixedGraph V) : ℕ :=
  sSup {ℓ : ℕ | ∃ (u v : V) (p : G.DirWalk u v), p.IsDirPath ∧ p.length = ℓ}

/-- Layer `L_i = {v ∈ V | λ⁻(v) = i}` of the canonical inrank layering (`paper.tex:700`). -/
@[expose] def layer (G : MixedGraph V) (i : ℕ) : Set V :=
  {v : V | G.inrank v = i}

theorem maxrank_eq_sSup (G : MixedGraph V) :
    G.maxrank = sSup {ℓ : ℕ | ∃ (u v : V) (p : G.DirWalk u v), p.IsDirPath ∧ p.length = ℓ} := rfl

@[simp]
theorem maxrank_of_isEmpty [IsEmpty V] (G : MixedGraph V) : G.maxrank = 0 := by
  rw [maxrank_eq_sSup]
  have hempty :
      {ℓ : ℕ | ∃ (u v : V) (p : G.DirWalk u v), p.IsDirPath ∧ p.length = ℓ} = ∅ := by
    ext ℓ; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists]
    intro u; exact isEmptyElim u
  rw [hempty, csSup_empty]; rfl

@[simp]
theorem mem_layer_iff {G : MixedGraph V} {i : ℕ} {v : V} :
    v ∈ G.layer i ↔ G.inrank v = i := Iff.rfl

theorem bddAbove_inrank_set [Finite V] (G : MixedGraph V) (v : V) :
    BddAbove {ℓ : ℕ | ∃ (u : V) (p : G.DirWalk u v), p.IsDirPath ∧ p.length = ℓ} :=
  ⟨Nat.card V, fun _ ⟨_, _, hp, hlen⟩ ↦ hlen ▸ hp.length_lt_card.le⟩

theorem bddAbove_maxrank_set [Finite V] (G : MixedGraph V) :
    BddAbove {ℓ : ℕ | ∃ (u v : V) (p : G.DirWalk u v), p.IsDirPath ∧ p.length = ℓ} :=
  ⟨Nat.card V, fun _ ⟨_, _, _, hp, hlen⟩ ↦ hlen ▸ hp.length_lt_card.le⟩

/-- Every directed path ending at `v` has length at most `G.inrank v`. -/
theorem DirWalk.IsDirPath.length_le_inrank [Finite V] {G : MixedGraph V} {u v : V}
    {p : G.DirWalk u v} (hp : p.IsDirPath) : p.length ≤ G.inrank v :=
  le_csSup (G.bddAbove_inrank_set v) ⟨u, p, hp, rfl⟩

/-- Attainment of `G.inrank v` by an explicit directed path ending at `v`. -/
theorem exists_isDirPath_inrank [Finite V] (G : MixedGraph V) (v : V) :
    ∃ (u : V) (p : G.DirWalk u v), p.IsDirPath ∧ p.length = G.inrank v :=
  Nat.sSup_mem ⟨0, by exact ⟨v, .nil, List.nodup_singleton v, rfl⟩⟩ (G.bddAbove_inrank_set v)

/-- For every vertex `v`, `G.inrank v ≤ G.maxrank`. -/
theorem inrank_le_maxrank [Finite V] (G : MixedGraph V) (v : V) :
    G.inrank v ≤ G.maxrank := by
  obtain ⟨u, p, hp, hlen⟩ := G.exists_isDirPath_inrank v
  rw [← hlen]
  exact le_csSup G.bddAbove_maxrank_set ⟨u, v, p, hp, rfl⟩

/-- Attainment of `G.maxrank` on a nonempty finite mixed graph. -/
theorem exists_isDirPath_maxrank [Finite V] [Nonempty V] (G : MixedGraph V) :
    ∃ (u v : V) (p : G.DirWalk u v), p.IsDirPath ∧ p.length = G.maxrank := by
  let v₀ : V := Classical.arbitrary V
  exact Nat.sSup_mem ⟨0, by exact ⟨v₀, v₀, .nil, List.nodup_singleton v₀, rfl⟩⟩
    G.bddAbove_maxrank_set

/-- Strictly increasing inrank along every arc in an acyclic finite mixed graph (`paper.tex:700`):
`G.Arc u v → G.inrank u < G.inrank v`. -/
theorem IsAcyclic.inrank_lt_of_arc [Finite V] {G : MixedGraph V} (hG : G.IsAcyclic) {u v : V}
    (h : G.Arc u v) : G.inrank u < G.inrank v := by
  obtain ⟨w, p, _, hlen⟩ := G.exists_isDirPath_inrank u
  let q : G.DirWalk w v := p.append (.cons h .nil)
  have hq : q.IsDirPath := hG.isDirPath q
  have hle := hq.length_le_inrank
  simp only [q, DirWalk.length_append, DirWalk.length_cons, DirWalk.length_nil, hlen] at hle
  omega

/-- Strictly increasing inrank along `Relation.TransGen G.Arc` in an acyclic finite mixed graph. -/
theorem IsAcyclic.inrank_lt_of_transGen [Finite V] {G : MixedGraph V} (hG : G.IsAcyclic)
    {u v : V} (h : Relation.TransGen G.Arc u v) : G.inrank u < G.inrank v := by
  induction h with
  | single hab => exact hG.inrank_lt_of_arc hab
  | tail _ hbc ih => exact ih.trans (hG.inrank_lt_of_arc hbc)

/-- Every induced layer `G[L_i]` of an acyclic finite mixed graph contains no directed arcs
(`paper.tex:700`). -/
theorem IsAcyclic.not_arc_of_mem_layer [Finite V] {G : MixedGraph V} (hG : G.IsAcyclic)
    {i : ℕ} {u v : V} (hu : u ∈ G.layer i) (hv : v ∈ G.layer i) : ¬ G.Arc u v := by
  intro harc
  have hlt := hG.inrank_lt_of_arc harc
  rw [hu, hv] at hlt
  exact Nat.lt_irrefl i hlt

/-! ### 3. Proper Mixed Colorings and Chromatic Number (`paper.tex:376, 460`) -/

/-- A *proper `k`-coloring* of a mixed graph `G` assigns colors in `Fin k` so that adjacent
vertices along undirected edges receive distinct colors and directed arcs strictly increase color
(`paper.tex:376`). -/
@[ext]
structure ProperColoring (G : MixedGraph V) (k : ℕ) where
  /-- Color assignment `c : V → Fin k`. -/
  color : V → Fin k
  /-- Undirected edges receive distinct colors. -/
  valid_edge : ∀ {u v : V}, G.Edge u v → color u ≠ color v
  /-- Directed arcs strictly increase color. -/
  valid_arc : ∀ {u v : V}, G.Arc u v → color u < color v

/-- `G.Colorable k` asserts that `G` admits a proper mixed `k`-coloring. -/
@[expose] def Colorable (G : MixedGraph V) (k : ℕ) : Prop :=
  Nonempty (G.ProperColoring k)

/-- Monotonicity of `G.Colorable k` in the palette size `k`. -/
theorem Colorable.mono {G : MixedGraph V} {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) (h : G.Colorable k₁) :
    G.Colorable k₂ := by
  obtain ⟨c⟩ := h
  exact ⟨{
    color := fun v ↦ Fin.castLE hk (c.color v)
    valid_edge := fun he heq ↦ c.valid_edge he (Fin.castLE_injective hk heq)
    valid_arc := fun ha ↦ c.valid_arc ha }⟩

/-- Every properly colorable mixed graph is acyclic (`paper.tex:378`). -/
theorem Colorable.isAcyclic {G : MixedGraph V} {k : ℕ} (h : G.Colorable k) : G.IsAcyclic := by
  obtain ⟨c⟩ := h
  rw [isAcyclic_iff_irrefl_transGen]
  have hlt : ∀ {u v : V}, Relation.TransGen G.Arc u v → c.color u < c.color v := by
    intro u v htr
    induction htr with
    | single hab => exact c.valid_arc hab
    | tail _ hbc ih => exact ih.trans (c.valid_arc hbc)
  exact fun v hvv ↦ Nat.lt_irrefl _ (hlt hvv)

/-- Every proper mixed `k`-coloring of `G` induces a proper `k`-coloring of `G.underlyingGraph`
(`paper.tex:688`). -/
def ProperColoring.toUnderlyingColoring {G : MixedGraph V} {k : ℕ} (c : G.ProperColoring k) :
    G.underlyingGraph.Coloring (Fin k) :=
  SimpleGraph.Coloring.mk c.color fun {u v} hadj ↦ by
    rcases hadj with he | ha | har
    · exact c.valid_edge he
    · exact Fin.ne_of_lt (c.valid_arc ha)
    · exact (Fin.ne_of_lt (c.valid_arc har)).symm

/-- Every finite acyclic mixed graph is `Nat.card V`-colorable (`paper.tex:471`). -/
theorem IsAcyclic.colorable_card [Finite V] {G : MixedGraph V} (hG : G.IsAcyclic) :
    G.Colorable (Nat.card V) := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  -- Sort vertices lexicographically by `(G.inrank v, equivFin v)`!
  let eqV : V ≃ Fin (Nat.card V) := Finite.equivFin V
  let score (v : V) : ℕ := (Nat.card V + 1) * G.inrank v + (eqV v).1
  have score_inj : Injective score := by
    intro u v huv
    have hmod := congrArg (· % (Nat.card V + 1)) huv
    have hu_lt : (eqV u).1 < Nat.card V + 1 := Nat.lt_succ_of_lt (eqV u).2
    have hv_lt : (eqV v).1 < Nat.card V + 1 := Nat.lt_succ_of_lt (eqV v).2
    simp only [score, Nat.mul_add_mod, Nat.mod_eq_of_lt hu_lt, Nat.mod_eq_of_lt hv_lt] at hmod
    exact eqV.injective (Fin.ext hmod)
  have score_arc : ∀ {u v : V}, G.Arc u v → score u < score v := by
    intro u v ha
    have hlt := hG.inrank_lt_of_arc ha
    have hu_lt : (eqV u).1 < Nat.card V + 1 := Nat.lt_succ_of_lt (eqV u).2
    calc (Nat.card V + 1) * G.inrank u + (eqV u).1
        < (Nat.card V + 1) * G.inrank u + (Nat.card V + 1) := Nat.add_lt_add_left hu_lt _
      _ = (Nat.card V + 1) * (G.inrank u + 1) := (Nat.mul_succ _ _).symm
      _ ≤ (Nat.card V + 1) * G.inrank v := Nat.mul_le_mul_left _ hlt
      _ ≤ (Nat.card V + 1) * G.inrank v + (eqV v).1 := Nat.le_add_right _ _
  -- Rank each vertex by `# {w : V | score w < score v} < Fintype.card V = Nat.card V`.
  let rk (v : V) : Fin (Nat.card V) :=
    ⟨(Finset.univ.filter fun w : V ↦ score w < score v).card, by
      have hsub : (Finset.univ.filter fun w : V ↦ score w < score v) ⊂ Finset.univ :=
        Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ _, fun heq ↦ by
          have hv : v ∈ Finset.univ.filter (fun w : V ↦ score w < score v) := by
            rw [heq]; exact Finset.mem_univ v
          exact Nat.lt_irrefl _ (Finset.mem_filter.mp hv).2⟩
      have hlt := Finset.card_lt_card hsub
      rwa [Finset.card_univ, ← Nat.card_eq_fintype_card] at hlt⟩
  have rk_strict : ∀ {u v : V}, score u < score v → rk u < rk v := by
    intro u v hlt
    change (Finset.univ.filter fun w : V ↦ score w < score u).card <
      (Finset.univ.filter fun w : V ↦ score w < score v).card
    refine Finset.card_lt_card (Finset.ssubset_iff_of_subset ?_ |>.mpr ⟨u, ?_, ?_⟩)
    · intro w hw
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
      exact hw.trans hlt
    · simp [hlt]
    · simp
  exact ⟨{
    color := rk
    valid_edge := fun {u v} he heq ↦ by
      rcases lt_trichotomy (score u) (score v) with h | h | h
      · exact (Fin.ne_of_lt (rk_strict h)) heq
      · exact he.ne (score_inj h)
      · exact (Fin.ne_of_lt (rk_strict h)) heq.symm
    valid_arc := fun ha ↦ rk_strict (score_arc ha) }⟩

/-- The *chromatic number* `χ(G)` of a mixed graph `G` (`paper.tex:460`), defined as the minimum
`k` such that `G.Colorable k`. -/
@[expose] noncomputable def chromaticNumber (G : MixedGraph V) : ℕ :=
  sInf {k : ℕ | G.Colorable k}

theorem chromaticNumber_eq_of_colorable_iff {W : Type*} {G₁ : MixedGraph V} {G₂ : MixedGraph W}
    (h : ∀ k, G₁.Colorable k ↔ G₂.Colorable k) :
    G₁.chromaticNumber = G₂.chromaticNumber := by
  simp only [chromaticNumber, h]

/-- Every finite acyclic mixed graph realizes `G.Colorable G.chromaticNumber`. -/
theorem IsAcyclic.colorable_chromaticNumber [Finite V] {G : MixedGraph V} (hG : G.IsAcyclic) :
    G.Colorable G.chromaticNumber :=
  Nat.sInf_mem (s := {k : ℕ | G.Colorable k}) ⟨Nat.card V, hG.colorable_card⟩

/-- Order characterization `G.chromaticNumber ≤ k ↔ G.Colorable k` for finite acyclic mixed
graphs. -/
theorem IsAcyclic.chromaticNumber_le_iff [Finite V] {G : MixedGraph V} (hG : G.IsAcyclic)
    {k : ℕ} : G.chromaticNumber ≤ k ↔ G.Colorable k :=
  ⟨fun h ↦ hG.colorable_chromaticNumber.mono h, fun h ↦ Nat.sInf_le h⟩

/-- Along any directed path `p : G.DirWalk u v` and proper `k`-coloring `c`,
`c.color u + p.length ≤ c.color v`. -/
theorem ProperColoring.color_add_length_le {G : MixedGraph V} {k : ℕ} (c : G.ProperColoring k) :
    ∀ {u v : V} (p : G.DirWalk u v), (c.color u).1 + p.length ≤ (c.color v).1
  | _, _, .nil => by simp
  | _, _, .cons h p => by
      have h1 : (c.color _).1 < (c.color _).1 := c.valid_arc h
      have h2 := c.color_add_length_le p
      simp only [DirWalk.length_cons]
      omega

end MixedGraph

end Papers.arxiv_2604_15274
