module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ryan DeWolfe, Paweł Prałat, François
   Théberge, "A Pragmatic Method for Comparing Clusterings with Overlaps and Outliers",
   arXiv:2602.14855 (v2), https://arxiv.org/abs/2602.14855v2. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Maps
public import Papers.arxiv_2602_14855.Defs

import Mathlib.Tactic.Linarith

/-!
# Graph-Aware Clustering Comparison

Graph-aware extensions of clusterings and the $F^*_{wo}$ similarity measure from
`arXiv:2602.14855v2` (*A Pragmatic Method for Comparing Clusterings with Overlaps and Outliers*):

1. **Induced edge clustering**: maps a vertex clustering $\mathcal{C}$ on a finite simple graph
   $G$ to the nonempty edge clusters $\mathcal{E}_G(\mathcal{C})$ of intra-cluster edges
   (`inducedEdgeCluster`, `inducedEdgeClustering`), whose outliers are precisely the
   inter-cluster edges (`mem_outliers_inducedEdgeClustering_iff`).
2. **Induced vertex clustering**: maps an edge clustering $\mathcal{E}$ on $G$ to the vertex
   clusters $\mathcal{C}_G(\mathcal{E})$ spanned by incident edges (`inducedVertexCluster`,
   `inducedVertexClustering`).
3. **Edge clustering closure**: defines $\bar{\mathcal{E}}_G(\mathcal{E}) =
   \mathcal{E}_G(\mathcal{C}_G(\mathcal{E}))$ (`edgeClusteringClosure`), establishes the Galois
   connection between `inducedVertexCluster` and `inducedEdgeCluster`, proves idempotence and
   outlier reduction, and verifies stability on induced clusterings.
4. **Graph-aware $F^*_{wo}$ and isomorphism invariance**: defines `graphEdgeFStarWO` and
   `graphClosedEdgeFStarWO`, and proves invariance under graph isomorphisms
   (`graphEdgeFStarWO_iso_invariant`).
5. **Intended-domain non-vacuity witness**: constructs an explicit graph on `Fin 5` exhibiting
   overlapping clusters, vertex outliers, inter-cluster edge outliers, strict inclusion under
   closure, and a non-trivial similarity score strictly between `0` and `1`.

## Main declarations

- `Papers.arxiv_2602_14855.inducedEdgeCluster`,
  `Papers.arxiv_2602_14855.inducedEdgeClustering`: edge clustering induced by vertex clusters.
- `Papers.arxiv_2602_14855.inducedVertexCluster`,
  `Papers.arxiv_2602_14855.inducedVertexClustering`: vertex clustering induced by edge clusters.
- `Papers.arxiv_2602_14855.edgeClusteringClosure`: closure of an edge clustering.
- `Papers.arxiv_2602_14855.graphEdgeFStarWO`,
  `Papers.arxiv_2602_14855.graphClosedEdgeFStarWO`: graph-aware $F^*_{wo}$ scores.
- `Papers.arxiv_2602_14855.graphEdgeFStarWO_iso_invariant`: invariance under graph isomorphisms.

## Source correspondence

- Section 5.2 (*Graph Aware Clustering Comparison*, `main.tex` lines 308–342):
  `inducedEdgeCluster`, `inducedEdgeClustering`, `inducedVertexCluster`,
  `inducedVertexClustering`, `edgeClusteringClosure`, `graphEdgeFStarWO`,
  `graphClosedEdgeFStarWO`, and their structural properties.

## Formalization notes

None in this module.
-/

public section

namespace Papers.arxiv_2602_14855

/-! ### Induced Edge Clustering -/

section InducedEdgeClustering

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The set of edges of `G` whose endpoints both lie in the vertex subset `c`. -/
@[expose, nolint defsWithUnderscore]
def inducedEdgeCluster (G : SimpleGraph V) [DecidableRel G.Adj]
    (c : Finset V) : Finset ↥G.edgeFinset :=
  Finset.univ.filter (fun e : ↥G.edgeFinset ↦ ∀ v ∈ (e : Sym2 V), v ∈ c)

/-- Unfolding lemma for `inducedEdgeCluster`. -/
lemma inducedEdgeCluster_def (G : SimpleGraph V) [DecidableRel G.Adj] (c : Finset V) :
    inducedEdgeCluster G c =
      Finset.univ.filter (fun e : ↥G.edgeFinset ↦ ∀ v ∈ (e : Sym2 V), v ∈ c) := rfl

/-- An edge belongs to `inducedEdgeCluster G c` iff both of its endpoints lie in `c`. -/
@[simp, grind =]
lemma mem_inducedEdgeCluster_iff {G : SimpleGraph V} [DecidableRel G.Adj]
    {c : Finset V} {e : ↥G.edgeFinset} :
    e ∈ inducedEdgeCluster G c ↔ ∀ v ∈ (e : Sym2 V), v ∈ c := by
  simp [inducedEdgeCluster]

/-- Explicit endpoint characterization for `inducedEdgeCluster` on `s(u, v)`. -/
lemma mem_inducedEdgeCluster_mk_iff {G : SimpleGraph V} [DecidableRel G.Adj]
    {c : Finset V} {u v : V} (h : s(u, v) ∈ G.edgeFinset) :
    (⟨s(u, v), h⟩ : ↥G.edgeFinset) ∈ inducedEdgeCluster G c ↔ u ∈ c ∧ v ∈ c := by
  simp [mem_inducedEdgeCluster_iff]

/-- `inducedEdgeCluster G` is monotone under inclusion of vertex sets. -/
lemma inducedEdgeCluster_mono {G : SimpleGraph V} [DecidableRel G.Adj]
    {c₁ c₂ : Finset V} (h : c₁ ⊆ c₂) :
    inducedEdgeCluster G c₁ ⊆ inducedEdgeCluster G c₂ := by
  intro e he
  rw [mem_inducedEdgeCluster_iff] at he ⊢
  exact fun v hv ↦ h (he v hv)

/-- The empty vertex set induces the empty edge set. -/
@[simp]
lemma inducedEdgeCluster_empty (G : SimpleGraph V) [DecidableRel G.Adj] :
    inducedEdgeCluster G ∅ = ∅ := by
  ext e
  simp only [mem_inducedEdgeCluster_iff, Finset.notMem_empty, iff_false, not_forall]
  exact ⟨(e : Sym2 V).out.1, Sym2.out_fst_mem _, id⟩

/-- The edge clustering $\mathcal{E}_G(\mathcal{C})$ induced by a vertex clustering `C`,
retaining all nonempty sets of intra-cluster edges. -/
@[expose, nolint defsWithUnderscore]
def inducedEdgeClustering (G : SimpleGraph V) [DecidableRel G.Adj]
    (C : Clustering V) : Clustering ↥G.edgeFinset where
  clusters := (C.clusters.image (inducedEdgeCluster G)).filter Finset.Nonempty
  nonempty_mem _ hc := (Finset.mem_filter.mp hc).2

/-- Unfolding lemma for `inducedEdgeClustering`. -/
lemma inducedEdgeClustering_def (G : SimpleGraph V) [DecidableRel G.Adj] (C : Clustering V) :
    (inducedEdgeClustering G C).clusters =
      (C.clusters.image (inducedEdgeCluster G)).filter Finset.Nonempty := rfl

/-- Membership characterization for `inducedEdgeClustering`. -/
lemma mem_inducedEdgeClustering_iff {G : SimpleGraph V} [DecidableRel G.Adj]
    {C : Clustering V} {ec : Finset ↥G.edgeFinset} :
    ec ∈ inducedEdgeClustering G C ↔
      ec.Nonempty ∧ ∃ c ∈ C, inducedEdgeCluster G c = ec := by
  simp only [Clustering.mem_iff, inducedEdgeClustering_def, Finset.mem_filter,
    Finset.mem_image]
  exact ⟨fun ⟨⟨c, hc, heq⟩, hne⟩ ↦ ⟨hne, c, hc, heq⟩,
    fun ⟨hne, c, hc, heq⟩ ↦ ⟨⟨c, hc, heq⟩, hne⟩⟩

/-- The empty vertex clustering induces the empty edge clustering. -/
@[simp]
lemma inducedEdgeClustering_empty (G : SimpleGraph V) [DecidableRel G.Adj] :
    inducedEdgeClustering G (∅ : Clustering V) = ∅ := by
  ext ec
  simp [inducedEdgeClustering_def, Clustering.clusters_empty]

/-- An edge `e` is an outlier of `inducedEdgeClustering G C` iff for every cluster `c ∈ C`,
at least one endpoint of `e` lies outside `c` (i.e., `e` is an inter-cluster edge). -/
theorem mem_outliers_inducedEdgeClustering_iff {G : SimpleGraph V} [DecidableRel G.Adj]
    {C : Clustering V} {e : ↥G.edgeFinset} :
    e ∈ (inducedEdgeClustering G C).outliers ↔ ∀ c ∈ C, ∃ v ∈ (e : Sym2 V), v ∉ c := by
  rw [Clustering.mem_outliers_iff]
  constructor
  · intro hout c hc
    by_contra hnot
    push Not at hnot
    have hemem : e ∈ inducedEdgeCluster G c := mem_inducedEdgeCluster_iff.mpr hnot
    have hcl : inducedEdgeCluster G c ∈ inducedEdgeClustering G C :=
      mem_inducedEdgeClustering_iff.mpr ⟨⟨e, hemem⟩, c, hc, rfl⟩
    exact hout (inducedEdgeCluster G c) hcl hemem
  · intro hinter ec hec he
    rcases mem_inducedEdgeClustering_iff.mp hec with ⟨_, c, hc, rfl⟩
    obtain ⟨v, hv, hvnot⟩ := hinter c hc
    exact hvnot (mem_inducedEdgeCluster_iff.mp he v hv)

/-- Endpoint characterization of inter-cluster outlier edges on `s(u, v)`. -/
lemma mem_outliers_inducedEdgeClustering_mk_iff {G : SimpleGraph V} [DecidableRel G.Adj]
    {C : Clustering V} {u v : V} (h : s(u, v) ∈ G.edgeFinset) :
    (⟨s(u, v), h⟩ : ↥G.edgeFinset) ∈ (inducedEdgeClustering G C).outliers ↔
      ∀ c ∈ C, u ∉ c ∨ v ∉ c := by
  rw [mem_outliers_inducedEdgeClustering_iff]
  refine forall₂_congr fun c _ ↦ ?_
  simp

end InducedEdgeClustering

/-! ### Induced Vertex Clustering -/

section InducedVertexClustering

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The set of vertices incident to at least one edge in `ec`. -/
@[expose, nolint defsWithUnderscore]
def inducedVertexCluster (G : SimpleGraph V) [DecidableRel G.Adj]
    (ec : Finset ↥G.edgeFinset) : Finset V :=
  Finset.univ.filter (fun v : V ↦ ∃ e ∈ ec, v ∈ (e : Sym2 V))

/-- Unfolding lemma for `inducedVertexCluster`. -/
lemma inducedVertexCluster_def (G : SimpleGraph V) [DecidableRel G.Adj]
    (ec : Finset ↥G.edgeFinset) :
    inducedVertexCluster G ec =
      Finset.univ.filter (fun v : V ↦ ∃ e ∈ ec, v ∈ (e : Sym2 V)) := rfl

/-- A vertex belongs to `inducedVertexCluster G ec` iff it is incident to some edge in `ec`. -/
@[simp, grind =]
lemma mem_inducedVertexCluster_iff {G : SimpleGraph V} [DecidableRel G.Adj]
    {ec : Finset ↥G.edgeFinset} {v : V} :
    v ∈ inducedVertexCluster G ec ↔ ∃ e ∈ ec, v ∈ (e : Sym2 V) := by
  simp [inducedVertexCluster]

/-- `inducedVertexCluster G` is monotone under inclusion of edge sets. -/
lemma inducedVertexCluster_mono {G : SimpleGraph V} [DecidableRel G.Adj]
    {ec₁ ec₂ : Finset ↥G.edgeFinset} (h : ec₁ ⊆ ec₂) :
    inducedVertexCluster G ec₁ ⊆ inducedVertexCluster G ec₂ := by
  intro v hv
  rcases mem_inducedVertexCluster_iff.mp hv with ⟨e, he, hve⟩
  exact mem_inducedVertexCluster_iff.mpr ⟨e, h he, hve⟩

/-- The empty edge set induces the empty vertex set. -/
@[simp]
lemma inducedVertexCluster_empty (G : SimpleGraph V) [DecidableRel G.Adj] :
    inducedVertexCluster G ∅ = ∅ := by
  ext v
  simp

/-- Any nonempty edge cluster induces a nonempty vertex cluster. -/
lemma inducedVertexCluster_nonempty {G : SimpleGraph V} [DecidableRel G.Adj]
    {ec : Finset ↥G.edgeFinset} (hec : ec.Nonempty) :
    (inducedVertexCluster G ec).Nonempty := by
  obtain ⟨e, he⟩ := hec
  exact ⟨(e : Sym2 V).out.1, mem_inducedVertexCluster_iff.mpr ⟨e, he, Sym2.out_fst_mem _⟩⟩

/-- The vertex clustering $\mathcal{C}_G(\mathcal{E})$ induced by an edge clustering `Ecl`. -/
@[expose, nolint defsWithUnderscore]
def inducedVertexClustering (G : SimpleGraph V) [DecidableRel G.Adj]
    (Ecl : Clustering ↥G.edgeFinset) : Clustering V where
  clusters := Ecl.clusters.image (inducedVertexCluster G)
  nonempty_mem _ hc := by
    rcases Finset.mem_image.mp hc with ⟨ec, hec, rfl⟩
    exact inducedVertexCluster_nonempty (Ecl.nonempty_mem ec hec)

/-- Unfolding lemma for `inducedVertexClustering`. -/
lemma inducedVertexClustering_def (G : SimpleGraph V) [DecidableRel G.Adj]
    (Ecl : Clustering ↥G.edgeFinset) :
    (inducedVertexClustering G Ecl).clusters = Ecl.clusters.image (inducedVertexCluster G) := rfl

/-- Membership characterization for `inducedVertexClustering`. -/
lemma mem_inducedVertexClustering_iff {G : SimpleGraph V} [DecidableRel G.Adj]
    {Ecl : Clustering ↥G.edgeFinset} {c : Finset V} :
    c ∈ inducedVertexClustering G Ecl ↔ ∃ ec ∈ Ecl, inducedVertexCluster G ec = c := by
  simp [Clustering.mem_iff, inducedVertexClustering_def]

/-- The empty edge clustering induces the empty vertex clustering. -/
@[simp]
lemma inducedVertexClustering_empty (G : SimpleGraph V) [DecidableRel G.Adj] :
    inducedVertexClustering G (∅ : Clustering ↥G.edgeFinset) = ∅ := by
  ext c
  simp [inducedVertexClustering_def, Clustering.clusters_empty]

end InducedVertexClustering

/-! ### Edge Clustering Closure and Galois Connection -/

section EdgeClosure

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- `inducedVertexCluster G` and `inducedEdgeCluster G` form a Galois connection between
sets of edges and sets of vertices. -/
lemma galoisConnection_inducedVertexCluster_inducedEdgeCluster
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    GaloisConnection (inducedVertexCluster G) (inducedEdgeCluster G) := by
  intro ec c
  constructor
  · intro h e he
    rw [mem_inducedEdgeCluster_iff]
    intro v hv
    exact h (mem_inducedVertexCluster_iff.mpr ⟨e, he, hv⟩)
  · intro h v hv
    rcases mem_inducedVertexCluster_iff.mp hv with ⟨e, he, hve⟩
    exact mem_inducedEdgeCluster_iff.mp (h he) v hve

/-- Every edge set `ec` is contained in the edge cluster induced by its spanned vertices. -/
theorem subset_inducedEdgeCluster_inducedVertexCluster
    (G : SimpleGraph V) [DecidableRel G.Adj] (ec : Finset ↥G.edgeFinset) :
    ec ⊆ inducedEdgeCluster G (inducedVertexCluster G ec) :=
  (galoisConnection_inducedVertexCluster_inducedEdgeCluster G).le_u_l ec

/-- The vertices spanned by the edges inside `c` are contained in `c`. -/
lemma inducedVertexCluster_inducedEdgeCluster_subset
    (G : SimpleGraph V) [DecidableRel G.Adj] (c : Finset V) :
    inducedVertexCluster G (inducedEdgeCluster G c) ⊆ c :=
  (galoisConnection_inducedVertexCluster_inducedEdgeCluster G).l_u_le c

/-- Taking induced edges and returning to vertices preserves the vertex span of an edge set. -/
@[simp]
lemma inducedVertexCluster_inducedEdgeCluster_inducedVertexCluster
    (G : SimpleGraph V) [DecidableRel G.Adj] (ec : Finset ↥G.edgeFinset) :
    inducedVertexCluster G (inducedEdgeCluster G (inducedVertexCluster G ec)) =
      inducedVertexCluster G ec :=
  (galoisConnection_inducedVertexCluster_inducedEdgeCluster G).l_u_l_eq_l ec

/-- Taking induced vertices and returning to edges preserves an induced edge cluster. -/
@[simp]
lemma inducedEdgeCluster_inducedVertexCluster_inducedEdgeCluster
    (G : SimpleGraph V) [DecidableRel G.Adj] (c : Finset V) :
    inducedEdgeCluster G (inducedVertexCluster G (inducedEdgeCluster G c)) =
      inducedEdgeCluster G c :=
  (galoisConnection_inducedVertexCluster_inducedEdgeCluster G).u_l_u_eq_u c

/-- The closure $\bar{\mathcal{E}}_G(\mathcal{E}) =
\mathcal{E}_G(\mathcal{C}_G(\mathcal{E}))$ of an edge clustering `Ecl`, adding all internal
edges whose endpoints both lie in the vertex span of a cluster of `Ecl`. -/
@[expose, nolint defsWithUnderscore]
def edgeClusteringClosure (G : SimpleGraph V) [DecidableRel G.Adj]
    (Ecl : Clustering ↥G.edgeFinset) : Clustering ↥G.edgeFinset :=
  inducedEdgeClustering G (inducedVertexClustering G Ecl)

/-- Unfolding lemma for `edgeClusteringClosure`. -/
lemma edgeClusteringClosure_def (G : SimpleGraph V) [DecidableRel G.Adj]
    (Ecl : Clustering ↥G.edgeFinset) :
    edgeClusteringClosure G Ecl = inducedEdgeClustering G (inducedVertexClustering G Ecl) := rfl

/-- The closure of the empty edge clustering is empty. -/
@[simp]
lemma edgeClusteringClosure_empty (G : SimpleGraph V) [DecidableRel G.Adj] :
    edgeClusteringClosure G (∅ : Clustering ↥G.edgeFinset) = ∅ := by
  simp [edgeClusteringClosure_def]

/-- Membership characterization for `edgeClusteringClosure`. -/
lemma mem_edgeClusteringClosure_iff {G : SimpleGraph V} [DecidableRel G.Adj]
    {Ecl : Clustering ↥G.edgeFinset} {ec' : Finset ↥G.edgeFinset} :
    ec' ∈ edgeClusteringClosure G Ecl ↔
      ∃ ec ∈ Ecl, inducedEdgeCluster G (inducedVertexCluster G ec) = ec' := by
  rw [edgeClusteringClosure_def, mem_inducedEdgeClustering_iff]
  constructor
  · rintro ⟨_, c, hc, rfl⟩
    rcases mem_inducedVertexClustering_iff.mp hc with ⟨ec, hec, rfl⟩
    exact ⟨ec, hec, rfl⟩
  · rintro ⟨ec, hec, rfl⟩
    have hne : (inducedEdgeCluster G (inducedVertexCluster G ec)).Nonempty :=
      (Ecl.nonempty_mem ec hec).mono (subset_inducedEdgeCluster_inducedVertexCluster G ec)
    exact ⟨hne, inducedVertexCluster G ec,
      mem_inducedVertexClustering_iff.mpr ⟨ec, hec, rfl⟩, rfl⟩

/-- Every cluster `ec ∈ Ecl` maps into `edgeClusteringClosure G Ecl` via its internal-edge
closure. -/
theorem mem_edgeClusteringClosure_of_mem (G : SimpleGraph V) [DecidableRel G.Adj]
    {Ecl : Clustering ↥G.edgeFinset} {ec : Finset ↥G.edgeFinset} (hec : ec ∈ Ecl) :
    inducedEdgeCluster G (inducedVertexCluster G ec) ∈ edgeClusteringClosure G Ecl :=
  mem_edgeClusteringClosure_iff.mpr ⟨ec, hec, rfl⟩

/-- Closing an edge clustering can only shrink its set of outlier edges. -/
theorem outliers_edgeClusteringClosure_subset (G : SimpleGraph V) [DecidableRel G.Adj]
    (Ecl : Clustering ↥G.edgeFinset) :
    (edgeClusteringClosure G Ecl).outliers ⊆ Ecl.outliers := by
  intro e he
  rw [Clustering.mem_outliers_iff] at he ⊢
  intro ec hec hemem
  exact he (inducedEdgeCluster G (inducedVertexCluster G ec))
    (mem_edgeClusteringClosure_of_mem G (Ecl := Ecl) hec)
    (subset_inducedEdgeCluster_inducedVertexCluster G ec hemem)

/-- Closing an edge clustering preserves its induced vertex clustering. -/
@[simp]
theorem inducedVertexClustering_edgeClusteringClosure (G : SimpleGraph V) [DecidableRel G.Adj]
    (Ecl : Clustering ↥G.edgeFinset) :
    inducedVertexClustering G (edgeClusteringClosure G Ecl) = inducedVertexClustering G Ecl := by
  ext c
  rw [← Clustering.mem_iff, ← Clustering.mem_iff,
    mem_inducedVertexClustering_iff, mem_inducedVertexClustering_iff]
  constructor
  · rintro ⟨ec', hec', rfl⟩
    rcases mem_edgeClusteringClosure_iff.mp hec' with ⟨ec, hec, rfl⟩
    exact ⟨ec, hec, (inducedVertexCluster_inducedEdgeCluster_inducedVertexCluster G ec).symm⟩
  · rintro ⟨ec, hec, rfl⟩
    exact ⟨inducedEdgeCluster G (inducedVertexCluster G ec),
      mem_edgeClusteringClosure_of_mem G hec,
      inducedVertexCluster_inducedEdgeCluster_inducedVertexCluster G ec⟩

/-- The edge clustering closure operator is idempotent. -/
@[simp]
theorem edgeClusteringClosure_idem (G : SimpleGraph V) [DecidableRel G.Adj]
    (Ecl : Clustering ↥G.edgeFinset) :
    edgeClusteringClosure G (edgeClusteringClosure G Ecl) = edgeClusteringClosure G Ecl := by
  rw [edgeClusteringClosure_def, inducedVertexClustering_edgeClusteringClosure G Ecl,
    ← edgeClusteringClosure_def]

/-- Passing from a vertex clustering `C` to edges, back to vertices, and back to edges
recovers `inducedEdgeClustering G C`. -/
@[simp]
theorem inducedEdgeClustering_inducedVertexClustering_inducedEdgeClustering
    (G : SimpleGraph V) [DecidableRel G.Adj] (C : Clustering V) :
    inducedEdgeClustering G (inducedVertexClustering G (inducedEdgeClustering G C)) =
      inducedEdgeClustering G C := by
  ext ec
  rw [← Clustering.mem_iff, ← Clustering.mem_iff,
    mem_inducedEdgeClustering_iff, mem_inducedEdgeClustering_iff]
  constructor
  · rintro ⟨hne, d, hd, rfl⟩
    rcases mem_inducedVertexClustering_iff.mp hd with ⟨ec₀, hec₀, rfl⟩
    rcases mem_inducedEdgeClustering_iff.mp hec₀ with ⟨_, c, hc, rfl⟩
    exact ⟨hne, c, hc, (inducedEdgeCluster_inducedVertexCluster_inducedEdgeCluster G c).symm⟩
  · rintro ⟨hne, c, hc, rfl⟩
    refine ⟨hne, inducedVertexCluster G (inducedEdgeCluster G c), ?_,
      inducedEdgeCluster_inducedVertexCluster_inducedEdgeCluster G c⟩
    exact mem_inducedVertexClustering_iff.mpr
      ⟨inducedEdgeCluster G c, mem_inducedEdgeClustering_iff.mpr ⟨hne, c, hc, rfl⟩, rfl⟩

/-- An edge clustering induced by a vertex clustering is already closed under
`edgeClusteringClosure`. -/
theorem edgeClusteringClosure_inducedEdgeClustering
    (G : SimpleGraph V) [DecidableRel G.Adj] (C : Clustering V) :
    edgeClusteringClosure G (inducedEdgeClustering G C) = inducedEdgeClustering G C :=
  inducedEdgeClustering_inducedVertexClustering_inducedEdgeClustering G C

end EdgeClosure

/-! ### Graph-Aware Comparison Scores and Isomorphism Invariance -/

section GraphAwareScores

variable {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]

/-- Graph-aware edge-level $F^*_{wo}$ similarity between two vertex clusterings `C₁` and `C₂`
on `G`, defined as `fStarWO (inducedEdgeClustering G C₁) (inducedEdgeClustering G C₂)`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def graphEdgeFStarWO (G : SimpleGraph V) [DecidableRel G.Adj]
    (C₁ C₂ : Clustering V) : ℝ :=
  fStarWO (inducedEdgeClustering G C₁) (inducedEdgeClustering G C₂)

/-- Unfolding lemma for `graphEdgeFStarWO`. -/
lemma graphEdgeFStarWO_def (G : SimpleGraph V) [DecidableRel G.Adj] (C₁ C₂ : Clustering V) :
    graphEdgeFStarWO G C₁ C₂ =
      fStarWO (inducedEdgeClustering G C₁) (inducedEdgeClustering G C₂) := rfl

/-- `graphEdgeFStarWO` is symmetric. -/
lemma graphEdgeFStarWO_comm (G : SimpleGraph V) [DecidableRel G.Adj] (C₁ C₂ : Clustering V) :
    graphEdgeFStarWO G C₁ C₂ = graphEdgeFStarWO G C₂ C₁ :=
  fStarWO_comm _ _

/-- `graphEdgeFStarWO` is nonnegative. -/
lemma graphEdgeFStarWO_nonneg (G : SimpleGraph V) [DecidableRel G.Adj] (C₁ C₂ : Clustering V) :
    0 ≤ graphEdgeFStarWO G C₁ C₂ :=
  fStarWO_nonneg _ _

/-- `graphEdgeFStarWO` is at most `1`. -/
lemma graphEdgeFStarWO_le_one (G : SimpleGraph V) [DecidableRel G.Adj] (C₁ C₂ : Clustering V) :
    graphEdgeFStarWO G C₁ C₂ ≤ 1 :=
  fStarWO_le_one _ _

/-- `graphEdgeFStarWO G C C = 1` whenever `G` has at least one edge. -/
lemma graphEdgeFStarWO_self (G : SimpleGraph V) [DecidableRel G.Adj]
    (hG : G.edgeFinset.Nonempty) (C : Clustering V) :
    graphEdgeFStarWO G C C = 1 := by
  have hne : Nonempty ↥G.edgeFinset := hG.to_subtype
  exact fStarWO_self (inducedEdgeClustering G C)

/-- Graph-aware comparison score between two edge clusterings `E₁` and `E₂` on `G` after
closing each clustering to include all intra-cluster edges. -/
@[expose, nolint defsWithUnderscore]
noncomputable def graphClosedEdgeFStarWO (G : SimpleGraph V) [DecidableRel G.Adj]
    (E₁ E₂ : Clustering ↥G.edgeFinset) : ℝ :=
  fStarWO (edgeClusteringClosure G E₁) (edgeClusteringClosure G E₂)

/-- Unfolding lemma for `graphClosedEdgeFStarWO`. -/
lemma graphClosedEdgeFStarWO_def (G : SimpleGraph V) [DecidableRel G.Adj]
    (E₁ E₂ : Clustering ↥G.edgeFinset) :
    graphClosedEdgeFStarWO G E₁ E₂ =
      fStarWO (edgeClusteringClosure G E₁) (edgeClusteringClosure G E₂) := rfl

/-- `graphClosedEdgeFStarWO` is symmetric. -/
lemma graphClosedEdgeFStarWO_comm (G : SimpleGraph V) [DecidableRel G.Adj]
    (E₁ E₂ : Clustering ↥G.edgeFinset) :
    graphClosedEdgeFStarWO G E₁ E₂ = graphClosedEdgeFStarWO G E₂ E₁ :=
  fStarWO_comm _ _

/-- `graphClosedEdgeFStarWO` is nonnegative. -/
lemma graphClosedEdgeFStarWO_nonneg (G : SimpleGraph V) [DecidableRel G.Adj]
    (E₁ E₂ : Clustering ↥G.edgeFinset) :
    0 ≤ graphClosedEdgeFStarWO G E₁ E₂ :=
  fStarWO_nonneg _ _

/-- `graphClosedEdgeFStarWO` is at most `1`. -/
lemma graphClosedEdgeFStarWO_le_one (G : SimpleGraph V) [DecidableRel G.Adj]
    (E₁ E₂ : Clustering ↥G.edgeFinset) :
    graphClosedEdgeFStarWO G E₁ E₂ ≤ 1 :=
  fStarWO_le_one _ _

/-- `graphClosedEdgeFStarWO G E E = 1` whenever `G` has at least one edge. -/
lemma graphClosedEdgeFStarWO_self (G : SimpleGraph V) [DecidableRel G.Adj]
    (hG : G.edgeFinset.Nonempty) (E : Clustering ↥G.edgeFinset) :
    graphClosedEdgeFStarWO G E E = 1 := by
  have hne : Nonempty ↥G.edgeFinset := hG.to_subtype
  exact fStarWO_self (edgeClusteringClosure G E)

/-- Comparing an edge clustering `E` to an induced edge clustering `inducedEdgeClustering G C`
via `graphClosedEdgeFStarWO` reduces to comparing `edgeClusteringClosure G E` directly with
`inducedEdgeClustering G C`. -/
theorem graphClosedEdgeFStarWO_inducedEdgeClustering_right
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (E : Clustering ↥G.edgeFinset) (C : Clustering V) :
    graphClosedEdgeFStarWO G E (inducedEdgeClustering G C) =
      fStarWO (edgeClusteringClosure G E) (inducedEdgeClustering G C) := by
  rw [graphClosedEdgeFStarWO_def G E, edgeClusteringClosure_inducedEdgeClustering G C]

omit [DecidableEq V] [DecidableEq W] in
/-- A graph isomorphism `φ : G ≃g H` induces a bijection between the finite edge sets
`↥G.edgeFinset` and `↥H.edgeFinset`. -/
@[expose, nolint defsWithUnderscore]
def mapEdgeFinsetEquiv (G : SimpleGraph V) (H : SimpleGraph W)
    [DecidableRel G.Adj] [DecidableRel H.Adj] (φ : G ≃g H) :
    ↥G.edgeFinset ≃ ↥H.edgeFinset where
  toFun e := ⟨(e : Sym2 V).map φ, SimpleGraph.mem_edgeFinset.mpr
    (φ.map_mem_edgeSet_iff.mpr (SimpleGraph.mem_edgeFinset.mp e.prop))⟩
  invFun e := ⟨(e : Sym2 W).map φ.symm, SimpleGraph.mem_edgeFinset.mpr
    (φ.symm.map_mem_edgeSet_iff.mpr (SimpleGraph.mem_edgeFinset.mp e.prop))⟩
  left_inv e := by
    apply Subtype.ext
    simp [Sym2.map_map]
  right_inv e := by
    apply Subtype.ext
    simp [Sym2.map_map]

omit [DecidableEq V] [DecidableEq W] in
/-- The underlying `Sym2` value of `mapEdgeFinsetEquiv G H φ e` is `(e : Sym2 V).map φ`. -/
@[simp]
lemma mapEdgeFinsetEquiv_coe (G : SimpleGraph V) (H : SimpleGraph W)
    [DecidableRel G.Adj] [DecidableRel H.Adj] (φ : G ≃g H) (e : ↥G.edgeFinset) :
    ((mapEdgeFinsetEquiv G H φ e : ↥H.edgeFinset) : Sym2 W) = (e : Sym2 V).map φ := rfl

omit [DecidableEq V] [DecidableEq W] in
/-- The underlying `Sym2` value of `(mapEdgeFinsetEquiv G H φ).symm e'` is
`(e' : Sym2 W).map φ.symm`. -/
@[simp]
lemma mapEdgeFinsetEquiv_symm_coe (G : SimpleGraph V) (H : SimpleGraph W)
    [DecidableRel G.Adj] [DecidableRel H.Adj] (φ : G ≃g H) (e' : ↥H.edgeFinset) :
    (((mapEdgeFinsetEquiv G H φ).symm e' : ↥G.edgeFinset) : Sym2 V) =
      (e' : Sym2 W).map φ.symm := rfl

/-- Induced edge clusters commute with graph isomorphisms. -/
lemma inducedEdgeCluster_map_iso {G : SimpleGraph V} {H : SimpleGraph W}
    [DecidableRel G.Adj] [DecidableRel H.Adj] (φ : G ≃g H) (c : Finset V) :
    inducedEdgeCluster H (c.map φ.toEquiv.toEmbedding) =
      (inducedEdgeCluster G c).map (mapEdgeFinsetEquiv G H φ).toEmbedding := by
  ext e'
  rw [mem_inducedEdgeCluster_iff, Finset.mem_map]
  constructor
  · intro he'
    refine ⟨(mapEdgeFinsetEquiv G H φ).symm e', ?_, (mapEdgeFinsetEquiv G H φ).apply_symm_apply e'⟩
    rw [mem_inducedEdgeCluster_iff, mapEdgeFinsetEquiv_symm_coe]
    intro v hv
    rcases Sym2.mem_map.mp hv with ⟨w, hw, rfl⟩
    have hmem := he' w hw
    rw [Finset.mem_map] at hmem
    rcases hmem with ⟨v₀, hv₀, hv₀eq⟩
    simp only [Equiv.coe_toEmbedding, RelIso.coe_fn_toEquiv] at hv₀eq
    have hv₀' : v₀ = φ.symm w := (φ.symm_apply_eq.mpr hv₀eq.symm).symm
    rwa [← hv₀']
  · rintro ⟨e, he, rfl⟩ w hw
    rw [Equiv.coe_toEmbedding, mapEdgeFinsetEquiv_coe, Sym2.mem_map] at hw
    rcases hw with ⟨v, hv, rfl⟩
    exact Finset.mem_map.mpr ⟨v, mem_inducedEdgeCluster_iff.mp he v hv, rfl⟩

/-- Induced edge clusterings commute with graph isomorphisms. -/
theorem inducedEdgeClustering_map_iso {G : SimpleGraph V} {H : SimpleGraph W}
    [DecidableRel G.Adj] [DecidableRel H.Adj] (φ : G ≃g H) (C : Clustering V) :
    inducedEdgeClustering H (C.map φ.toEquiv.toEmbedding) =
      (inducedEdgeClustering G C).map (mapEdgeFinsetEquiv G H φ).toEmbedding := by
  ext ec'
  rw [← Clustering.mem_iff, ← Clustering.mem_iff, mem_inducedEdgeClustering_iff,
    Clustering.mem_map_iff]
  constructor
  · rintro ⟨hne, d, hd, rfl⟩
    rcases Clustering.mem_map_iff.mp hd with ⟨c, hc, rfl⟩
    rw [inducedEdgeCluster_map_iso φ c] at hne ⊢
    refine ⟨inducedEdgeCluster G c, mem_inducedEdgeClustering_iff.mpr ⟨?_, c, hc, rfl⟩, rfl⟩
    exact Finset.map_nonempty.mp hne
  · rintro ⟨ec, hec, rfl⟩
    rcases mem_inducedEdgeClustering_iff.mp hec with ⟨hne, c, hc, rfl⟩
    refine ⟨Finset.Nonempty.map (f := (mapEdgeFinsetEquiv G H φ).toEmbedding) hne,
      c.map φ.toEquiv.toEmbedding,
      Clustering.mem_map_iff.mpr ⟨c, hc, rfl⟩, inducedEdgeCluster_map_iso φ c⟩

/-- Induced vertex clusters commute with graph isomorphisms. -/
lemma inducedVertexCluster_map_iso {G : SimpleGraph V} {H : SimpleGraph W}
    [DecidableRel G.Adj] [DecidableRel H.Adj] (φ : G ≃g H) (ec : Finset ↥G.edgeFinset) :
    inducedVertexCluster H (ec.map (mapEdgeFinsetEquiv G H φ).toEmbedding) =
      (inducedVertexCluster G ec).map φ.toEquiv.toEmbedding := by
  ext w
  rw [mem_inducedVertexCluster_iff, Finset.mem_map]
  constructor
  · rintro ⟨e', he', hwe'⟩
    rw [Finset.mem_map] at he'
    rcases he' with ⟨e, he, rfl⟩
    rw [Equiv.coe_toEmbedding, mapEdgeFinsetEquiv_coe, Sym2.mem_map] at hwe'
    rcases hwe' with ⟨v, hv, rfl⟩
    exact ⟨v, mem_inducedVertexCluster_iff.mpr ⟨e, he, hv⟩, rfl⟩
  · rintro ⟨v, hv, rfl⟩
    rcases mem_inducedVertexCluster_iff.mp hv with ⟨e, he, hve⟩
    refine ⟨mapEdgeFinsetEquiv G H φ e, Finset.mem_map.mpr ⟨e, he, rfl⟩, ?_⟩
    rw [mapEdgeFinsetEquiv_coe, Sym2.mem_map]
    exact ⟨v, hve, rfl⟩

/-- Induced vertex clusterings commute with graph isomorphisms. -/
theorem inducedVertexClustering_map_iso {G : SimpleGraph V} {H : SimpleGraph W}
    [DecidableRel G.Adj] [DecidableRel H.Adj] (φ : G ≃g H) (Ecl : Clustering ↥G.edgeFinset) :
    inducedVertexClustering H (Ecl.map (mapEdgeFinsetEquiv G H φ).toEmbedding) =
      (inducedVertexClustering G Ecl).map φ.toEquiv.toEmbedding := by
  ext d
  rw [← Clustering.mem_iff, ← Clustering.mem_iff, mem_inducedVertexClustering_iff,
    Clustering.mem_map_iff]
  constructor
  · rintro ⟨ec', hec', rfl⟩
    rcases Clustering.mem_map_iff.mp hec' with ⟨ec, hec, rfl⟩
    exact ⟨inducedVertexCluster G ec, mem_inducedVertexClustering_iff.mpr ⟨ec, hec, rfl⟩,
      (inducedVertexCluster_map_iso φ ec).symm⟩
  · rintro ⟨c, hc, rfl⟩
    rcases mem_inducedVertexClustering_iff.mp hc with ⟨ec, hec, rfl⟩
    exact ⟨ec.map (mapEdgeFinsetEquiv G H φ).toEmbedding,
      Clustering.mem_map_iff.mpr ⟨ec, hec, rfl⟩, inducedVertexCluster_map_iso φ ec⟩

/-- Edge clustering closure commutes with graph isomorphisms. -/
theorem edgeClusteringClosure_map_iso {G : SimpleGraph V} {H : SimpleGraph W}
    [DecidableRel G.Adj] [DecidableRel H.Adj] (φ : G ≃g H) (Ecl : Clustering ↥G.edgeFinset) :
    edgeClusteringClosure H (Ecl.map (mapEdgeFinsetEquiv G H φ).toEmbedding) =
      (edgeClusteringClosure G Ecl).map (mapEdgeFinsetEquiv G H φ).toEmbedding := by
  rw [edgeClusteringClosure_def, inducedVertexClustering_map_iso φ Ecl,
    inducedEdgeClustering_map_iso, ← edgeClusteringClosure_def]

/-- `graphEdgeFStarWO` is invariant under graph isomorphisms. -/
theorem graphEdgeFStarWO_iso_invariant {G : SimpleGraph V} {H : SimpleGraph W}
    [DecidableRel G.Adj] [DecidableRel H.Adj] (φ : G ≃g H) (C₁ C₂ : Clustering V) :
    graphEdgeFStarWO H (C₁.map φ.toEquiv.toEmbedding) (C₂.map φ.toEquiv.toEmbedding) =
      graphEdgeFStarWO G C₁ C₂ := by
  rw [graphEdgeFStarWO_def, inducedEdgeClustering_map_iso φ C₁,
    inducedEdgeClustering_map_iso φ C₂, fStarWO_map_equiv, ← graphEdgeFStarWO_def]

/-- `graphClosedEdgeFStarWO` is invariant under graph isomorphisms. -/
theorem graphClosedEdgeFStarWO_iso_invariant {G : SimpleGraph V} {H : SimpleGraph W}
    [DecidableRel G.Adj] [DecidableRel H.Adj]
    (φ : G ≃g H) (E₁ E₂ : Clustering ↥G.edgeFinset) :
    graphClosedEdgeFStarWO H (E₁.map (mapEdgeFinsetEquiv G H φ).toEmbedding)
      (E₂.map (mapEdgeFinsetEquiv G H φ).toEmbedding) = graphClosedEdgeFStarWO G E₁ E₂ := by
  rw [graphClosedEdgeFStarWO_def, edgeClusteringClosure_map_iso φ E₁,
    edgeClusteringClosure_map_iso φ E₂, fStarWO_map_equiv, ← graphClosedEdgeFStarWO_def]

end GraphAwareScores

/-! ### Intended-Domain Non-Vacuity Witness -/

section Witness

/-- Explicit simple graph on `Fin 5` formed by two triangles on `{0, 1, 2}` and `{2, 3, 4}`
joined by an additional bridge edge `{0, 4}`. -/
@[nolint defsWithUnderscore]
def witnessGraph : SimpleGraph (Fin 5) :=
  SimpleGraph.fromRel fun u v : Fin 5 ↦
    (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 2) ∨ (u = 0 ∧ v = 2) ∨
    (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 4) ∨ (u = 2 ∧ v = 4) ∨
    (u = 0 ∧ v = 4)

@[nolint defsWithUnderscore]
instance : DecidableRel witnessGraph.Adj :=
  fun u v ↦ inferInstanceAs (Decidable ((SimpleGraph.fromRel fun a b : Fin 5 ↦
    (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 2) ∨ (a = 0 ∧ b = 2) ∨
    (a = 2 ∧ b = 3) ∨ (a = 3 ∧ b = 4) ∨ (a = 2 ∧ b = 4) ∨
    (a = 0 ∧ b = 4)).Adj u v))

/-- Edge `{0, 1}` of `witnessGraph`. -/
@[nolint defsWithUnderscore]
def witnessEdge01 : ↥witnessGraph.edgeFinset :=
  ⟨s(0, 1), SimpleGraph.mem_edgeFinset.mpr (by decide)⟩

/-- Edge `{1, 2}` of `witnessGraph`. -/
@[nolint defsWithUnderscore]
def witnessEdge12 : ↥witnessGraph.edgeFinset :=
  ⟨s(1, 2), SimpleGraph.mem_edgeFinset.mpr (by decide)⟩

/-- Edge `{0, 2}` of `witnessGraph`. -/
@[nolint defsWithUnderscore]
def witnessEdge02 : ↥witnessGraph.edgeFinset :=
  ⟨s(0, 2), SimpleGraph.mem_edgeFinset.mpr (by decide)⟩

/-- Edge `{2, 3}` of `witnessGraph`. -/
@[nolint defsWithUnderscore]
def witnessEdge23 : ↥witnessGraph.edgeFinset :=
  ⟨s(2, 3), SimpleGraph.mem_edgeFinset.mpr (by decide)⟩

/-- Edge `{3, 4}` of `witnessGraph`. -/
@[nolint defsWithUnderscore]
def witnessEdge34 : ↥witnessGraph.edgeFinset :=
  ⟨s(3, 4), SimpleGraph.mem_edgeFinset.mpr (by decide)⟩

/-- Edge `{0, 4}` of `witnessGraph`. -/
@[nolint defsWithUnderscore]
def witnessEdge04 : ↥witnessGraph.edgeFinset :=
  ⟨s(0, 4), SimpleGraph.mem_edgeFinset.mpr (by decide)⟩

/-- First witness vertex clustering on `Fin 5` with two overlapping triangles `{0, 1, 2}` and
`{2, 3, 4}` sharing vertex `2`. -/
@[nolint defsWithUnderscore]
def witnessVertexClustering₁ : Clustering (Fin 5) where
  clusters := {({0, 1, 2} : Finset (Fin 5)), ({2, 3, 4} : Finset (Fin 5))}
  nonempty_mem c hc := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hc
    rcases hc with rfl | rfl <;> exact ⟨2, by decide⟩

/-- Second witness vertex clustering on `Fin 5` with overlapping clusters `{0, 1}` and
`{1, 2, 3}`, leaving vertex `4` as an outlier. -/
@[nolint defsWithUnderscore]
def witnessVertexClustering₂ : Clustering (Fin 5) where
  clusters := {({0, 1} : Finset (Fin 5)), ({1, 2, 3} : Finset (Fin 5))}
  nonempty_mem c hc := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hc
    rcases hc with rfl | rfl <;> exact ⟨1, by decide⟩

/-- Partial edge clustering on `witnessGraph` whose clusters `{0-1, 1-2}` and `{2-3, 3-4}` omit
internal triangle edges `{0, 2}` and `{2, 4}`. -/
@[nolint defsWithUnderscore]
def witnessPartialEdgeClustering : Clustering ↥witnessGraph.edgeFinset where
  clusters := {{witnessEdge01, witnessEdge12}, {witnessEdge23, witnessEdge34}}
  nonempty_mem ec hec := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hec
    rcases hec with rfl | rfl
    · exact ⟨witnessEdge01, Finset.mem_insert_self _ _⟩
    · exact ⟨witnessEdge23, Finset.mem_insert_self _ _⟩

/-- The two clusters of `witnessVertexClustering₁` overlap at vertex `2` and are distinct. -/
theorem witnessVertexClustering₁_overlapping :
    ({0, 1, 2} : Finset (Fin 5)) ∈ witnessVertexClustering₁ ∧
      ({2, 3, 4} : Finset (Fin 5)) ∈ witnessVertexClustering₁ ∧
      ({0, 1, 2} : Finset (Fin 5)) ≠ {2, 3, 4} ∧
      (2 : Fin 5) ∈ ({0, 1, 2} : Finset (Fin 5)) ∩ {2, 3, 4} := by
  refine ⟨?_, ?_, by decide, by decide⟩ <;>
    simp [Clustering.mem_iff, witnessVertexClustering₁]

/-- Vertex `4` is a genuine outlier of `witnessVertexClustering₂`, while `{0, 1}` and `{1, 2, 3}`
overlap at vertex `1`. -/
theorem witnessVertexClustering₂_overlap_and_outlier :
    (4 : Fin 5) ∈ witnessVertexClustering₂.outliers ∧
      ({0, 1} : Finset (Fin 5)) ∈ witnessVertexClustering₂ ∧
      ({1, 2, 3} : Finset (Fin 5)) ∈ witnessVertexClustering₂ ∧
      (1 : Fin 5) ∈ ({0, 1} : Finset (Fin 5)) ∩ {1, 2, 3} := by
  refine ⟨?_, ?_, ?_, by decide⟩
  · rw [Clustering.mem_outliers_iff]
    intro c hc
    simp only [Clustering.mem_iff, witnessVertexClustering₂, Finset.mem_insert,
      Finset.mem_singleton] at hc
    rcases hc with rfl | rfl <;> decide
  · simp [Clustering.mem_iff, witnessVertexClustering₂]
  · simp [Clustering.mem_iff, witnessVertexClustering₂]

/-- The bridge edge `witnessEdge04` is an inter-cluster outlier of `inducedEdgeClustering` for
`witnessVertexClustering₁` even though both endpoints `0` and `4` are covered vertices. -/
theorem witnessEdge04_outlier_of_inducedEdgeClustering :
    witnessEdge04 ∈ (inducedEdgeClustering witnessGraph witnessVertexClustering₁).outliers ∧
      (0 : Fin 5) ∈ witnessVertexClustering₁.covered ∧
      (4 : Fin 5) ∈ witnessVertexClustering₁.covered := by
  refine ⟨?_, ?_, ?_⟩
  · dsimp only [witnessEdge04]
    rw [mem_outliers_inducedEdgeClustering_mk_iff]
    intro c hc
    simp only [Clustering.mem_iff, witnessVertexClustering₁, Finset.mem_insert,
      Finset.mem_singleton] at hc
    rcases hc with rfl | rfl <;> decide
  · rw [Clustering.mem_covered_iff]
    exact ⟨{0, 1, 2}, by simp [Clustering.mem_iff, witnessVertexClustering₁], by decide⟩
  · rw [Clustering.mem_covered_iff]
    exact ⟨{2, 3, 4}, by simp [Clustering.mem_iff, witnessVertexClustering₁], by decide⟩

/-- The edge `witnessEdge02` is also an inter-cluster outlier of `inducedEdgeClustering` for
`witnessVertexClustering₂` between two covered vertices `0` and `2`. -/
theorem witnessEdge02_outlier_of_witnessVertexClustering₂ :
    witnessEdge02 ∈ (inducedEdgeClustering witnessGraph witnessVertexClustering₂).outliers := by
  dsimp only [witnessEdge02]
  rw [mem_outliers_inducedEdgeClustering_mk_iff]
  intro c hc
  simp only [Clustering.mem_iff, witnessVertexClustering₂, Finset.mem_insert,
    Finset.mem_singleton] at hc
  rcases hc with rfl | rfl <;> decide

/-- Closing `{witnessEdge01, witnessEdge12}` adds the missing internal triangle edge
`witnessEdge02`, giving a strict inclusion and shrinking the outlier set. -/
theorem witnessPartialEdgeClustering_strict_closure :
    ({witnessEdge01, witnessEdge12} : Finset ↥witnessGraph.edgeFinset) ⊂
      inducedEdgeCluster witnessGraph
        (inducedVertexCluster witnessGraph {witnessEdge01, witnessEdge12}) ∧
      witnessEdge02 ∈ witnessPartialEdgeClustering.outliers ∧
      witnessEdge02 ∉ (edgeClusteringClosure witnessGraph witnessPartialEdgeClustering).outliers ∧
      edgeClusteringClosure witnessGraph witnessPartialEdgeClustering ≠
        witnessPartialEdgeClustering := by
  have hsub : ({witnessEdge01, witnessEdge12} : Finset ↥witnessGraph.edgeFinset) ⊆
      inducedEdgeCluster witnessGraph
        (inducedVertexCluster witnessGraph {witnessEdge01, witnessEdge12}) :=
    subset_inducedEdgeCluster_inducedVertexCluster witnessGraph _
  have hmem02 : witnessEdge02 ∈ inducedEdgeCluster witnessGraph
      (inducedVertexCluster witnessGraph {witnessEdge01, witnessEdge12}) := by
    dsimp only [witnessEdge02]
    rw [mem_inducedEdgeCluster_mk_iff]
    refine ⟨?_, ?_⟩ <;> rw [mem_inducedVertexCluster_iff]
    · exact ⟨witnessEdge01, Finset.mem_insert_self _ _, Sym2.mem_mk_left 0 1⟩
    · exact ⟨witnessEdge12, Finset.mem_insert_of_mem (Finset.mem_singleton_self _),
        Sym2.mem_mk_right 1 2⟩
  have hnotmem02 : witnessEdge02 ∉
      ({witnessEdge01, witnessEdge12} : Finset ↥witnessGraph.edgeFinset) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    constructor <;> intro h <;> have hval := congrArg Subtype.val h <;> revert hval <;> decide
  have hout02 : witnessEdge02 ∈ witnessPartialEdgeClustering.outliers := by
    rw [Clustering.mem_outliers_iff]
    intro ec hec
    simp only [Clustering.mem_iff, witnessPartialEdgeClustering, Finset.mem_insert,
      Finset.mem_singleton] at hec
    rcases hec with rfl | rfl
    · exact hnotmem02
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      constructor <;> intro h <;> have hval := congrArg Subtype.val h <;> revert hval <;> decide
  have hclmem : inducedEdgeCluster witnessGraph
      (inducedVertexCluster witnessGraph {witnessEdge01, witnessEdge12}) ∈
      edgeClusteringClosure witnessGraph witnessPartialEdgeClustering :=
    mem_edgeClusteringClosure_of_mem witnessGraph
      (by simp [Clustering.mem_iff, witnessPartialEdgeClustering])
  have hnotout02 :
      witnessEdge02 ∉
        (edgeClusteringClosure witnessGraph witnessPartialEdgeClustering).outliers := by
    rw [Clustering.mem_outliers_iff]
    push Not
    exact ⟨_, hclmem, hmem02⟩
  refine ⟨Finset.ssubset_iff_subset_ne.mpr ⟨hsub, ?_⟩, hout02, hnotout02, ?_⟩
  · intro heq
    rw [← heq] at hmem02
    exact hnotmem02 hmem02
  · intro heq
    rw [heq] at hnotout02
    exact hnotout02 hout02

/-- If two clusterings share at least one outlier on a finite type, their `fStarWO` similarity
is strictly positive. -/
private lemma fStarWO_pos_of_mem_outliers {α : Type*} [Fintype α] [DecidableEq α]
    {E₁ E₂ : Clustering α} {x : α} (hx₁ : x ∈ E₁.outliers) (hx₂ : x ∈ E₂.outliers) :
    0 < fStarWO E₁ E₂ := by
  have hne : Nonempty α := ⟨x⟩
  rw [fStarWO_def]
  have hcardpos : (0 : ℝ) < (Fintype.card α : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hne1 : E₁.outliers.Nonempty := ⟨x, hx₁⟩
  have ho1pos : (0 : ℝ) < (E₁.outliers.card : ℝ) := Nat.cast_pos.mpr hne1.card_pos
  have hinter : (E₁.outliers ∩ E₂.outliers).Nonempty := ⟨x, Finset.mem_inter.mpr ⟨hx₁, hx₂⟩⟩
  have hfpos : 0 < fStar E₁.outliers E₂.outliers :=
    (fStar_pos_iff E₁.outliers E₂.outliers).mpr hinter
  have hasym1pos : 0 < asymFStarWO E₁ E₂ := by
    rw [asymFStarWO_def]
    have hterm1 : 0 < ((E₁.outliers.card : ℝ) / (Fintype.card α : ℝ)) *
        fStar E₁.outliers E₂.outliers :=
      mul_pos (div_pos ho1pos hcardpos) hfpos
    have hterm2 : 0 ≤ (((Finset.univ \ E₁.outliers).card : ℝ) /
        (Fintype.card α : ℝ)) * asymWeightedFStar E₁ E₂ :=
      mul_nonneg (by positivity) (asymWeightedFStar_nonneg E₁ E₂)
    linarith
  have hasym2nn : 0 ≤ asymFStarWO E₂ E₁ := asymFStarWO_nonneg E₂ E₁
  linarith

/-- The graph-aware score
`graphEdgeFStarWO witnessGraph witnessVertexClustering₁ witnessVertexClustering₂` lies strictly
between `0` and `1`. -/
theorem witness_graphEdgeFStarWO_strictly_between_zero_and_one :
    0 < graphEdgeFStarWO witnessGraph witnessVertexClustering₁ witnessVertexClustering₂ ∧
      graphEdgeFStarWO witnessGraph witnessVertexClustering₁ witnessVertexClustering₂ < 1 := by
  have hout2 : witnessEdge04 ∈
      (inducedEdgeClustering witnessGraph witnessVertexClustering₂).outliers := by
    dsimp only [witnessEdge04]
    rw [mem_outliers_inducedEdgeClustering_mk_iff]
    intro c hc
    simp only [Clustering.mem_iff, witnessVertexClustering₂, Finset.mem_insert,
      Finset.mem_singleton] at hc
    rcases hc with rfl | rfl <;> decide
  have hpos :
      0 < graphEdgeFStarWO witnessGraph witnessVertexClustering₁ witnessVertexClustering₂ := by
    rw [graphEdgeFStarWO_def]
    exact fStarWO_pos_of_mem_outliers witnessEdge04_outlier_of_inducedEdgeClustering.1 hout2
  have hlt :
      graphEdgeFStarWO witnessGraph witnessVertexClustering₁ witnessVertexClustering₂ < 1 := by
    refine lt_of_le_of_ne (graphEdgeFStarWO_le_one witnessGraph _ _) ?_
    intro h1
    rw [graphEdgeFStarWO_def] at h1
    have hne : Nonempty ↥witnessGraph.edgeFinset := ⟨witnessEdge04⟩
    have heq : inducedEdgeClustering witnessGraph witnessVertexClustering₁ =
        inducedEdgeClustering witnessGraph witnessVertexClustering₂ :=
      (fStarWO_eq_one_iff _ _).mp h1
    have h02in : witnessEdge02 ∈ inducedEdgeCluster witnessGraph ({0, 1, 2} : Finset (Fin 5)) := by
      dsimp only [witnessEdge02]
      rw [mem_inducedEdgeCluster_mk_iff]
      decide
    have hcl02 : inducedEdgeCluster witnessGraph ({0, 1, 2} : Finset (Fin 5)) ∈
        inducedEdgeClustering witnessGraph witnessVertexClustering₁ := by
      refine mem_inducedEdgeClustering_iff.mpr ⟨⟨witnessEdge02, h02in⟩, {0, 1, 2}, ?_, rfl⟩
      simp [Clustering.mem_iff, witnessVertexClustering₁]
    rw [heq] at hcl02
    have h02out := witnessEdge02_outlier_of_witnessVertexClustering₂
    rw [Clustering.mem_outliers_iff] at h02out
    exact h02out _ hcl02 h02in
  exact ⟨hpos, hlt⟩

end Witness

end Papers.arxiv_2602_14855
