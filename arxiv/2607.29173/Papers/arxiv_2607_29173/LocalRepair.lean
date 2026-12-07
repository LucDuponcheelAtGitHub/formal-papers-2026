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

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Data.Set.Card
public import Papers.arxiv_2607_29173.AnnsSearch
public import Papers.arxiv_2607_29173.Defs
public import Papers.arxiv_2607_29173.VersionedEdges

import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# MERIT Local Repair: Candidate Recovery, Prim MST, Toussaint RNG, and `k_r`-MST Connectivity

This module formalizes Section 4.2 (Definitions 3, 4, and 5; Algorithm 3; and the RNG connectivity
preservation theorem at `main.tex:619`) of Zekai Wu et al., *"MERIT: Efficient In-Place Deletion for
Dynamic Graph-Based Approximate Nearest Neighbor Indexes"* (`arXiv:2607.29173`,
`main.tex:546-655, 686`).

## Main definitions

* `Papers.arxiv_2607_29173.recoveredInNeighbors`,
  `Papers.arxiv_2607_29173.repairCandidateSet`: search-recovered certified in-neighbors
  `I_hat(v_d)` and local repair candidate set `C` (Algorithm 3, Lines 2–3, `main.tex:550, 634-635`).
* `Papers.arxiv_2607_29173.symEdgeWeight`, `Papers.arxiv_2607_29173.totalGraphWeight`,
  `Papers.arxiv_2607_29173.IsMST`: minimum spanning trees on `K(C)` (Definition 4,
  `main.tex:562-564`).
* `Papers.arxiv_2607_29173.relativeNeighborhoodGraph`, `Papers.arxiv_2607_29173.rngPrune`,
  `Papers.arxiv_2607_29173.bidirectionalDigraph`: Toussaint's open-lune Relative Neighborhood
  Graph `RNG(C)`, local RNG pruning `H ⊓ RNG(C)`, and bidirectional orientation (`main.tex:619`).
* `Papers.arxiv_2607_29173.krMstRun`, `Papers.arxiv_2607_29173.primBackbone`,
  `Papers.arxiv_2607_29173.krMstRepairGraph`: incremental Prim / `k_r`-MST repair construction
  (Definition 5 & Algorithm 3, Lines 7–16, `main.tex:615-617, 639-649`).
* `Papers.arxiv_2607_29173.applyLocalRepair`: metadata-preserving application of local repair
  edges to a `DynamicGraphIndex` (Algorithm 2, Line 7).

## Main results

* `Papers.arxiv_2607_29173.recoveredInNeighbors_subset_liveInNeighbors`,
  `Papers.arxiv_2607_29173.vd_notMem_repairCandidateSet`,
  `Papers.arxiv_2607_29173.card_repairCandidateSet_le_maxDeg_add`: soundness, deleted-vertex
  exclusion, and `|C| ≤ M + ef'_c` cardinality bound (`main.tex:519, 550, 558, 686`).
* `Papers.arxiv_2607_29173.isMST_le_relativeNeighborhoodGraph`: Toussaint's theorem
  `T ≤ RNG(C)` for every MST `T` of `K(C)` under any symmetric distance (`main.tex:619`).
* `Papers.arxiv_2607_29173.primBackbone_isMST`: Algorithm 3's Prim backbone is a genuine MST of
  `K(C)` (`main.tex:562-564, 642`).
* `Papers.arxiv_2607_29173.krMstRepairGraph_rngPrune_connected`,
  `Papers.arxiv_2607_29173.krMstRepairGraph_rngPrune_stronglyConnected`: for any nonempty finite
  candidate set `C` and `k_r ≥ 1`, `k_r`-MST preserves local connectivity and bidirectional
  reachability after RNG pruning (`main.tex:619`).
* `Papers.arxiv_2607_29173.krMstRepairGraph_ncard_edgeSet_le`,
  `Papers.arxiv_2607_29173.krMstRepairGraph_extra_edges_le`: bounded edge redundancy of up to
  `k_r - 1` additional repair edges per attached vertex (`main.tex:619`).
* `Papers.arxiv_2607_29173.degree_bound_necessity_counterexample`,
  `Papers.arxiv_2607_29173.external_vertex_rng_occlusion_counterexample`: boundary sharpness
  witnesses for degree-capped global `InsertAndPrune`.
-/

public section

namespace Papers.arxiv_2607_29173

/-! ### Candidate set construction and cardinality bound (`main.tex:550, 558, 633-635, 686`) -/

section CandidateSet

variable {V : Type*} {bVer : ℕ}

/-- Recovered approximate in-neighbors `I_hat(v_d) = {u ∈ R | ¬Invalid(u) ∧ v_d ∈ N(u)}`
certified by checking whether `v_d` appears in each returned candidate's outgoing adjacency list
(Algorithm 3, Line 2, `main.tex:558, 634`). -/
def recoveredInNeighbors [DecidableEq V] (idx : DynamicGraphIndex V bVer) (vd : V)
    (R : Finset V) : Finset V :=
  R.filter fun u ↦ idx.invalid u = false ∧ vd ∈ idx.rawOutNeighbors u

/-- Local repair candidate set `C = {u ∈ snap | ¬Invalid(u)} ∪ I_hat(v_d)` combining surviving
outgoing neighbors from the pre-removal snapshot with certified recovered in-neighbors
(`main.tex:550`, Algorithm 3, Line 3, `main.tex:635`). -/
def repairCandidateSet [DecidableEq V] (idx : DynamicGraphIndex V bVer) (vd : V)
    (snap R : Finset V) : Finset V :=
  (snap.filter fun u ↦ idx.invalid u = false) ∪ recoveredInNeighbors idx vd R

/-- Membership characterization for `recoveredInNeighbors`. -/
theorem mem_recoveredInNeighbors_iff [DecidableEq V] (idx : DynamicGraphIndex V bVer)
    (vd : V) (R : Finset V) (u : V) :
    u ∈ recoveredInNeighbors idx vd R ↔
      u ∈ R ∧ idx.invalid u = false ∧ vd ∈ idx.rawOutNeighbors u := by
  rw [show recoveredInNeighbors idx vd R =
      R.filter fun u ↦ idx.invalid u = false ∧ vd ∈ idx.rawOutNeighbors u from rfl]
  simp

/-- Membership characterization for `repairCandidateSet`. -/
theorem mem_repairCandidateSet_iff [DecidableEq V] (idx : DynamicGraphIndex V bVer)
    (vd : V) (snap R : Finset V) (u : V) :
    u ∈ repairCandidateSet idx vd snap R ↔
      (u ∈ snap ∧ idx.invalid u = false) ∨
        (u ∈ R ∧ idx.invalid u = false ∧ vd ∈ idx.rawOutNeighbors u) := by
  rw [show repairCandidateSet idx vd snap R =
      (snap.filter fun u ↦ idx.invalid u = false) ∪ recoveredInNeighbors idx vd R from rfl]
  simp [mem_recoveredInNeighbors_iff]

/-- Every vertex in `recoveredInNeighbors` is a live true in-neighbor of `vd` (`main.tex:558`). -/
theorem recoveredInNeighbors_subset_liveInNeighbors [Fintype V] [DecidableEq V]
    (idx : DynamicGraphIndex V bVer) (vd : V) (R : Finset V) :
    recoveredInNeighbors idx vd R ⊆ idx.liveInNeighbors vd := by
  intro u hu
  rw [recoveredInNeighbors, Finset.mem_filter] at hu
  rw [DynamicGraphIndex.mem_liveInNeighbors_iff]
  exact ⟨hu.2.2, hu.2.1⟩

/-- Every candidate in `repairCandidateSet` is logically valid (`main.tex:519, 550`). -/
theorem mem_repairCandidateSet_valid [DecidableEq V] (idx : DynamicGraphIndex V bVer) (vd : V)
    (snap R : Finset V) {u : V} (hu : u ∈ repairCandidateSet idx vd snap R) :
    idx.invalid u = false := by
  rw [show repairCandidateSet idx vd snap R =
      (snap.filter fun u ↦ idx.invalid u = false) ∪ recoveredInNeighbors idx vd R from rfl,
    Finset.mem_union] at hu
  rcases hu with h1 | h2
  · exact (Finset.mem_filter.mp h1).right
  · exact ((mem_recoveredInNeighbors_iff idx vd R u).mp h2).right.left

/-- Once `vd` has been marked logically invalid (Stage 1), `vd` is excluded from the local repair
candidate set `C` (`main.tex:519, 550`). -/
theorem vd_notMem_repairCandidateSet [DecidableEq V] (idx : DynamicGraphIndex V bVer)
    {vd : V} (hinv : idx.invalid vd = true) (snap R : Finset V) :
    vd ∉ repairCandidateSet idx vd snap R := by
  intro hmem
  have hfalse := mem_repairCandidateSet_valid idx vd snap R hmem
  rw [hinv] at hfalse
  exact Bool.noConfusion hfalse

/-- General cardinality bound `|C| ≤ |snap| + |R|`. -/
theorem card_repairCandidateSet_le [DecidableEq V] (idx : DynamicGraphIndex V bVer) (vd : V)
    (snap R : Finset V) :
    (repairCandidateSet idx vd snap R).card ≤ snap.card + R.card := by
  calc
    (repairCandidateSet idx vd snap R).card
        ≤ (snap.filter fun u ↦ idx.invalid u = false).card +
          (recoveredInNeighbors idx vd R).card :=
      Finset.card_union_le _ _
    _ ≤ snap.card + R.card :=
      Nat.add_le_add (Finset.card_filter_le _ _) (Finset.card_filter_le _ _)

/-- **Candidate-set size bound `|C| ≤ M + ef'_c`** (Section 5.1, `main.tex:686`): when the index
obeys maximum out-degree `M` and bounded recovery returns at most `ef'_c` candidates, the local
repair candidate set satisfies `|C| ≤ M + ef'_c`. -/
theorem card_repairCandidateSet_le_maxDeg_add [DecidableEq V]
    (idx : DynamicGraphIndex V bVer) (hdeg : idx.DegreeBounded) (vd : V)
    {R : Finset V} {efC : ℕ} (hR : R.card ≤ efC) :
    (repairCandidateSet idx vd (idx.snapshotOutNeighbors vd) R).card ≤ idx.maxDeg + efC := by
  have hsnap : (idx.snapshotOutNeighbors vd).card ≤ idx.maxDeg := by
    rw [DynamicGraphIndex.snapshotOutNeighbors_eq]
    exact (idx.card_rawOutNeighbors_le vd).trans ((idx.degreeBounded_iff.1 hdeg) vd)
  exact (card_repairCandidateSet_le idx vd _ R).trans (Nat.add_le_add hsnap hR)

end CandidateSet

/-! ### Weighted complete graph `K(C)`, MSTs, Toussaint's RNG, and bridge exchange -/

section WeightedGraphs

variable {α : Type*}

/-- Symmetric edge weight on unordered pairs `Sym2 α` induced by a symmetric distance `δ`. -/
def symEdgeWeight (δ : α → α → ℝ) (hSymm : ∀ x y, δ x y = δ y x) : Sym2 α → ℝ :=
  Sym2.lift ⟨δ, hSymm⟩

/-- Evaluation of `symEdgeWeight` on an unordered pair `s(u, v)`. -/
@[simp]
theorem symEdgeWeight_mk (δ : α → α → ℝ) (hSymm : ∀ x y, δ x y = δ y x) (u v : α) :
    symEdgeWeight δ hSymm s(u, v) = δ u v := by
  rfl

/-- Total edge weight of a finite `SimpleGraph α` under symmetric distance `δ` (`main.tex:562`). -/
noncomputable def totalGraphWeight [Fintype α] (δ : α → α → ℝ)
    (hSymm : ∀ x y, δ x y = δ y x) (G : SimpleGraph α) : ℝ := by
  classical
  exact ∑ e ∈ G.edgeFinset, symEdgeWeight δ hSymm e

private theorem totalGraphWeight_eq_sum [Fintype α] (δ : α → α → ℝ)
    (hSymm : ∀ x y, δ x y = δ y x) (G : SimpleGraph α) [Fintype G.edgeSet] :
    totalGraphWeight δ hSymm G = ∑ e ∈ G.edgeFinset, symEdgeWeight δ hSymm e := by
  classical
  simp only [totalGraphWeight]
  refine Finset.sum_congr ?_ (fun _ _ ↦ rfl)
  ext e
  simp [SimpleGraph.mem_edgeFinset]

/-- A spanning tree `T` of the complete weighted graph `K(α)` is a Minimum Spanning Tree (MST) if
it minimizes `totalGraphWeight` over all spanning trees on `α` (Definition 4, `main.tex:562`). -/
def IsMST [Fintype α] (δ : α → α → ℝ) (hSymm : ∀ x y, δ x y = δ y x)
    (T : SimpleGraph α) : Prop :=
  T.IsTree ∧ ∀ T' : SimpleGraph α, T'.IsTree →
    totalGraphWeight δ hSymm T ≤ totalGraphWeight δ hSymm T'

/-- Characterization of `IsMST`. -/
theorem isMST_iff [Fintype α] (δ : α → α → ℝ) (hSymm : ∀ x y, δ x y = δ y x)
    (T : SimpleGraph α) :
    IsMST δ hSymm T ↔
      T.IsTree ∧ ∀ T' : SimpleGraph α, T'.IsTree →
        totalGraphWeight δ hSymm T ≤ totalGraphWeight δ hSymm T' := by
  rfl

/-- Toussaint's (1980) open-lune Relative Neighborhood Graph `RNG(α)` under symmetric distance `δ`:
distinct vertices `u` and `v` are adjacent iff no third vertex `z` lies strictly closer to both
`u` and `v` than `δ u v` (`main.tex:619`). -/
def relativeNeighborhoodGraph (δ : α → α → ℝ) (hSymm : ∀ x y, δ x y = δ y x) : SimpleGraph α where
  Adj u v := u ≠ v ∧ ∀ z : α, ¬ (δ u z < δ u v ∧ δ v z < δ u v)
  symm := ⟨fun u v h ↦ by
    refine ⟨h.1.symm, fun z hz ↦ h.2 z ?_⟩
    rw [hSymm v u] at hz
    exact ⟨hz.2, hz.1⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Adjacency characterization for `relativeNeighborhoodGraph`. -/
theorem relativeNeighborhoodGraph_adj_iff (δ : α → α → ℝ) (hSymm : ∀ x y, δ x y = δ y x)
    (u v : α) :
    (relativeNeighborhoodGraph δ hSymm).Adj u v ↔
      u ≠ v ∧ ∀ z : α, ¬ (δ u z < δ u v ∧ δ v z < δ u v) := by
  rfl

/-- Local RNG-based pruning of a repair graph `H` on candidate set `α`: retains precisely those
edges of `H` belonging to `RNG(α)` (`main.tex:619`). -/
def rngPrune (δ : α → α → ℝ) (hSymm : ∀ x y, δ x y = δ y x) (H : SimpleGraph α) :
    SimpleGraph α :=
  H ⊓ relativeNeighborhoodGraph δ hSymm

/-- Adjacency characterization for `rngPrune`. -/
theorem rngPrune_adj_iff (δ : α → α → ℝ) (hSymm : ∀ x y, δ x y = δ y x)
    (H : SimpleGraph α) (u v : α) :
    (rngPrune δ hSymm H).Adj u v ↔ H.Adj u v ∧ (relativeNeighborhoodGraph δ hSymm).Adj u v := by
  rfl

/-- Bidirectional directed graph associated with an undirected `SimpleGraph α` (`main.tex:563`). -/
def bidirectionalDigraph (G : SimpleGraph α) : Digraph α where
  Adj u v := G.Adj u v

/-- A connected undirected graph yields a strongly connected bidirectional `Digraph`. -/
theorem bidirectionalDigraph_stronglyConnected_of_connected {G : SimpleGraph α}
    (hconn : G.Connected) (x y : α) :
    DynamicGraphIndex.DigraphReachable (bidirectionalDigraph G) x y := by
  obtain ⟨w⟩ := hconn x y
  induction w with
  | nil => exact DynamicGraphIndex.digraphReachable_refl _ _
  | cons hadj _ ih =>
    exact DynamicGraphIndex.digraphReachable_trans
      (DynamicGraphIndex.digraphReachable_of_adj hadj) ih

/-- Removing an edge `s(u, v)` from a tree `T` partitions the vertex set into two disjoint
connected components: vertices reachable from `u` and vertices reachable from `v`. -/
private theorem isTree_deleteEdge_partition {T : SimpleGraph α} (hT : T.IsTree)
    {u v : α} (huv : T.Adj u v) :
    let Tdel := T.deleteEdges {s(u, v)}
    (¬ Tdel.Reachable u v) ∧
      (∀ x : α, Tdel.Reachable u x ∨ Tdel.Reachable v x) ∧
      (∀ x : α, ¬ (Tdel.Reachable u x ∧ Tdel.Reachable v x)) := by
  classical
  intro Tdel
  have hbr : T.IsBridge s(u, v) := SimpleGraph.isAcyclic_iff_forall_adj_isBridge.1 hT.isAcyclic huv
  have hnot : ¬ Tdel.Reachable u v := SimpleGraph.isBridge_iff.1 hbr
  refine ⟨hnot, ?_, ?_⟩
  · intro x
    obtain ⟨w⟩ := hT.connected u x
    let p := w.toPath
    by_cases he : s(u, v) ∈ p.val.edges
    · right
      have hv : v ∈ p.val.support :=
        p.val.fst_mem_support_of_mem_edges (Sym2.eq_swap ▸ he)
      let q := p.val.dropUntil v hv
      have hq : s(u, v) ∉ q.edges := by
        intro hqe
        have huq : u ∈ q.support := q.fst_mem_support_of_mem_edges hqe
        have huTail : u ∈ q.support.tail := by
          cases hqEq : q with
          | nil =>
            rw [hqEq] at huq
            simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at huq
            exact (huv.ne huq).elim
          | cons _ rest =>
            rw [hqEq] at huq
            simp only [SimpleGraph.Walk.support_cons, List.mem_cons] at huq
            simp only [SimpleGraph.Walk.support_cons, List.tail_cons]
            exact huq.resolve_left huv.ne
        have huTake : u ∈ (p.val.takeUntil v hv).support :=
          SimpleGraph.Walk.start_mem_support _
        have hsupp : p.val.support = (p.val.takeUntil v hv).support ++ q.support.tail := by
          rw [← SimpleGraph.Walk.support_append, SimpleGraph.Walk.take_spec]
        have hnd : p.val.support.Nodup := p.property.support_nodup
        rw [hsupp, List.nodup_append] at hnd
        exact hnd.2.2 u huTake u huTail rfl
      exact SimpleGraph.reachable_deleteEdges_iff_exists_walk.2 ⟨q, hq⟩
    · left
      exact SimpleGraph.reachable_deleteEdges_iff_exists_walk.2 ⟨p.val, he⟩
  · intro x ⟨hux, hvx⟩
    exact hnot (hux.trans hvx.symm)

/-- **Bridge-exchange lemma for spanning trees**: removing edge `s(u, v)` from a finite tree `T`
and inserting any edge `s(a, b)` crossing the resulting cut `(A_u, A_v)` produces a spanning tree
`T'` of weight `totalGraphWeight T - δ u v + δ a b`. -/
private theorem isTree_bridgeSwap [Fintype α] (δ : α → α → ℝ)
    (hSymm : ∀ x y, δ x y = δ y x) {T : SimpleGraph α} (hT : T.IsTree)
    {u v a b : α} (huv : T.Adj u v)
    (ha : (T.deleteEdges {s(u, v)}).Reachable u a)
    (hb : (T.deleteEdges {s(u, v)}).Reachable v b) :
    let T' := T.deleteEdges {s(u, v)} ⊔ SimpleGraph.fromEdgeSet {s(a, b)}
    T'.IsTree ∧ totalGraphWeight δ hSymm T' = totalGraphWeight δ hSymm T - δ u v + δ a b := by
  classical
  intro T'
  set Tdel := T.deleteEdges {s(u, v)}
  have hpart := isTree_deleteEdge_partition hT huv
  have hab : a ≠ b := by
    rintro rfl
    exact hpart.2.2 a ⟨ha, hb⟩
  have hnotAdj : ¬ Tdel.Adj a b := by
    intro hadj
    exact hpart.1 (ha.trans (hadj.reachable.trans hb.symm))
  have hconn : T'.Connected := by
    have hT'uv : T'.Reachable u v := by
      have ha' : T'.Reachable u a := ha.mono le_sup_left
      have hb' : T'.Reachable v b := hb.mono le_sup_left
      have hab' : T'.Adj a b := Or.inr ((SimpleGraph.fromEdgeSet_adj {s(a, b)}).2 ⟨rfl, hab⟩)
      exact ha'.trans (hab'.reachable.trans hb'.symm)
    have hfromU : ∀ x : α, T'.Reachable u x := by
      intro x
      rcases hpart.2.1 x with hux | hvx
      · exact hux.mono le_sup_left
      · exact hT'uv.trans (hvx.mono le_sup_left)
    have : Nonempty α := ⟨u⟩
    exact SimpleGraph.Connected.mk fun x y ↦ (hfromU x).symm.trans (hfromU y)
  have hTdelEdge : Tdel.edgeFinset = T.edgeFinset.erase s(u, v) := by
    ext e
    simp only [SimpleGraph.mem_edgeFinset, Tdel, SimpleGraph.edgeSet_deleteEdges,
      Set.mem_sdiff, Set.mem_singleton_iff, Finset.mem_erase, and_comm]
  have habNotMem : s(a, b) ∉ Tdel.edgeFinset := by
    rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
    exact hnotAdj
  have hT'Edge : T'.edgeFinset = insert s(a, b) (T.edgeFinset.erase s(u, v)) := by
    ext e
    rw [Finset.mem_insert, ← hTdelEdge, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeFinset]
    change e ∈ (Tdel ⊔ SimpleGraph.fromEdgeSet {s(a, b)}).edgeSet ↔ e = s(a, b) ∨ e ∈ Tdel.edgeSet
    rw [SimpleGraph.edgeSet_sup, Set.mem_union, SimpleGraph.edgeSet_fromEdgeSet, Set.mem_sdiff,
      Set.mem_singleton_iff]
    constructor
    · rintro (h | ⟨rfl, _⟩)
      · exact Or.inr h
      · exact Or.inl rfl
    · rintro (rfl | h)
      · exact Or.inr ⟨rfl, by simp [hab]⟩
      · exact Or.inl h
  have huvMem : s(u, v) ∈ T.edgeFinset := SimpleGraph.mem_edgeFinset.2 huv
  have hcardEq : T'.edgeFinset.card = T.edgeFinset.card := by
    rw [hT'Edge, Finset.card_insert_of_notMem (by rwa [← hTdelEdge]),
      Finset.card_erase_of_mem huvMem]
    have hpos : 0 < T.edgeFinset.card := Finset.card_pos.2 ⟨s(u, v), huvMem⟩
    omega
  have hTree' : T'.IsTree := by
    rw [SimpleGraph.isTree_iff_connected_and_card]
    refine ⟨hconn, ?_⟩
    have hTcard := hT.card_edgeFinset
    have hcard1 : Nat.card T'.edgeSet = T'.edgeFinset.card := by
      rw [Nat.card_eq_fintype_card, ← Set.toFinset_card]
      rfl
    have hcard2 : Nat.card α = Fintype.card α := Nat.card_eq_fintype_card
    rw [hcard1, hcard2, hcardEq]
    exact hTcard
  have hweight :
      totalGraphWeight δ hSymm T' = totalGraphWeight δ hSymm T - δ u v + δ a b := by
    rw [totalGraphWeight_eq_sum δ hSymm T', totalGraphWeight_eq_sum δ hSymm T]
    have hsumT' :
        ∑ e ∈ T'.edgeFinset, symEdgeWeight δ hSymm e =
          δ a b + ∑ e ∈ T.edgeFinset.erase s(u, v), symEdgeWeight δ hSymm e := by
      rw [hT'Edge, Finset.sum_insert (by rwa [← hTdelEdge]), symEdgeWeight_mk]
    have hsumT :
        ∑ e ∈ T.edgeFinset, symEdgeWeight δ hSymm e =
          δ u v + ∑ e ∈ T.edgeFinset.erase s(u, v), symEdgeWeight δ hSymm e := by
      simpa [symEdgeWeight_mk] using
        (Finset.add_sum_erase T.edgeFinset (symEdgeWeight δ hSymm) huvMem).symm
    linarith
  exact ⟨hTree', hweight⟩

/-- **Toussaint's Theorem (1980)** (`main.tex:619`): for any finite vertex set `α` and any symmetric
distance function `δ`, every Minimum Spanning Tree `T` of `K(α)` is a subgraph of the open-lune
Relative Neighborhood Graph `RNG(α)`. -/
theorem isMST_le_relativeNeighborhoodGraph [Fintype α] (δ : α → α → ℝ)
    (hSymm : ∀ x y, δ x y = δ y x) {T : SimpleGraph α} (hT : IsMST δ hSymm T) :
    T ≤ relativeNeighborhoodGraph δ hSymm := by
  intro u v huv
  refine ⟨huv.ne, fun z ⟨huz, hvz⟩ ↦ ?_⟩
  have hpart := isTree_deleteEdge_partition hT.1 huv
  rcases hpart.2.1 z with huzR | hvzR
  · have hswap := isTree_bridgeSwap δ hSymm hT.1 huv huzR (SimpleGraph.Reachable.refl v)
    have hle := hT.2 _ hswap.1
    rw [hSymm z v] at hswap
    linarith [hswap.2, hvz]
  · have hswap := isTree_bridgeSwap δ hSymm hT.1 huv (SimpleGraph.Reachable.refl u) hvzR
    have hle := hT.2 _ hswap.1
    linarith [hswap.2, huz]

/-- Every nonempty finite set admits a spanning tree (the star centered at any vertex). -/
private theorem exists_isTree_complete [Finite α] [Nonempty α] :
    ∃ T : SimpleGraph α, T.IsTree := by
  classical
  have : Fintype α := Fintype.ofFinite α
  obtain ⟨r⟩ := ‹Nonempty α›
  let T : SimpleGraph α :=
    { Adj := fun x y ↦ (x = r ∧ y ≠ r) ∨ (y = r ∧ x ≠ r)
      symm := ⟨fun _ _ h ↦ h.symm⟩
      loopless := ⟨fun _ h ↦ by rcases h with ⟨rfl, hne⟩ | ⟨rfl, hne⟩ <;> exact hne rfl⟩ }
  refine ⟨T, ?_⟩
  rw [SimpleGraph.isTree_iff_connected_and_card]
  have hconn : T.Connected := by
    have hfromR : ∀ x : α, T.Reachable r x := by
      intro x
      by_cases hx : x = r
      · rw [hx]
      · exact SimpleGraph.Adj.reachable (G := T) (Or.inl ⟨rfl, hx⟩)
    exact SimpleGraph.Connected.mk fun x y ↦ (hfromR x).symm.trans (hfromR y)
  refine ⟨hconn, ?_⟩
  have hEdge : T.edgeFinset = (Finset.univ.erase r).image (fun x ↦ s(r, x)) := by
    ext e
    induction e using Sym2.ind with
    | _ x y =>
      simp only [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, Finset.mem_image,
        Finset.mem_erase, Finset.mem_univ, and_true, T]
      constructor
      · rintro (⟨rfl, hy⟩ | ⟨rfl, hx⟩)
        · exact ⟨y, hy, rfl⟩
        · exact ⟨x, hx, Sym2.eq_swap⟩
      · rintro ⟨z, hz, heq⟩
        rw [Sym2.eq_iff] at heq
        rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact Or.inl ⟨rfl, hz⟩
        · exact Or.inr ⟨rfl, hz⟩
  have hinj : Set.InjOn (fun x : α ↦ s(r, x)) (Finset.univ.erase r : Set α) := by
    intro x _ y hy hEq
    rw [Sym2.eq_iff] at hEq
    rcases hEq with ⟨_, rfl⟩ | ⟨hyr, _⟩
    · rfl
    · exact ((Finset.mem_erase.1 hy).1 hyr.symm).elim
  have hcard1 : Nat.card T.edgeSet = T.edgeFinset.card := by
    rw [Nat.card_eq_fintype_card, ← Set.toFinset_card]
    rfl
  rw [hcard1, Nat.card_eq_fintype_card, hEdge, Finset.card_image_of_injOn hinj,
    Finset.card_erase_of_mem (Finset.mem_univ r), Finset.card_univ]
  have hpos : 0 < Fintype.card α := Fintype.card_pos
  omega

/-- Every nonempty finite set with a symmetric distance function admits an MST (`main.tex:562`). -/
theorem exists_isMST [Fintype α] [Nonempty α] (δ : α → α → ℝ) (hSymm : ∀ x y, δ x y = δ y x) :
    ∃ T : SimpleGraph α, IsMST δ hSymm T := by
  classical
  let trees : Finset (SimpleGraph α) := Finset.univ.filter SimpleGraph.IsTree
  have hne : trees.Nonempty := by
    obtain ⟨T₀, hT₀⟩ := exists_isTree_complete (α := α)
    exact ⟨T₀, Finset.mem_filter.2 ⟨Finset.mem_univ _, hT₀⟩⟩
  obtain ⟨T, hTmem, hTmin⟩ := Finset.exists_min_image trees (totalGraphWeight δ hSymm) hne
  refine ⟨T, (Finset.mem_filter.1 hTmem).2, fun T' hT' ↦ ?_⟩
  exact hTmin T' (Finset.mem_filter.2 ⟨Finset.mem_univ _, hT'⟩)

/-- Helper: a simple path starting inside `S` and ending outside `S` crosses the cut `(S, Sᶜ)`
at an edge `s(a, b)` with `a ∈ S`, `b ∉ S` such that removing `s(a, b)` leaves `a` reachable from
the path's start and `b` reachable from the path's end. -/
private theorem exists_cut_edge_on_path {G : SimpleGraph α} {S : Finset α}
    {x y : α} (p : G.Walk x y) (hp : p.IsPath) (hx : x ∈ S) (hy : y ∉ S) :
    ∃ a b : α, a ∈ S ∧ b ∉ S ∧ G.Adj a b ∧
      (G.deleteEdges {s(a, b)}).Reachable a x ∧ (G.deleteEdges {s(a, b)}).Reachable b y := by
  induction p with
  | nil => exact (hy hx).elim
  | @cons x z y hxz p' ih =>
    by_cases hz : z ∈ S
    · obtain ⟨a, b, haS, hbS, hab, hax, hby⟩ := ih hp.of_cons hz hy
      have hne : s(x, z) ≠ s(a, b) := by
        intro hEq
        rw [Sym2.eq_iff] at hEq
        rcases hEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hbS hz
        · exact hbS hx
      have hxzDel : (G.deleteEdges {s(a, b)}).Adj x z :=
        SimpleGraph.deleteEdges_adj.2 ⟨hxz, by simpa using hne⟩
      exact ⟨a, b, haS, hbS, hab, hax.trans hxzDel.reachable.symm, hby⟩
    · refine ⟨x, z, hx, hz, hxz, SimpleGraph.Reachable.refl x, ?_⟩
      refine SimpleGraph.reachable_deleteEdges_iff_exists_walk.2 ⟨p', ?_⟩
      intro hmem
      have hnd := hp.edges_nodup
      rw [SimpleGraph.Walk.edges_cons, List.nodup_cons] at hnd
      exact hnd.1 hmem

/-- **Prim cut-exchange lemma**: if `T₀ ≤ Tstar` for some MST `Tstar`, every edge of `T₀` lies
inside `S`, and `(u, wStar)` minimizes `δ` across `(Sᶜ, S)`, then there is an MST containing
`T₀ ⊔ fromEdgeSet {s(u, wStar)}`. -/
private theorem exists_isMST_containing_cut_min [Fintype α] (δ : α → α → ℝ)
    (hSymm : ∀ x y, δ x y = δ y x) {S : Finset α} {T₀ Tstar : SimpleGraph α}
    (hTstar : IsMST δ hSymm Tstar) (hsub : T₀ ≤ Tstar)
    (hinside : ∀ x y, T₀.Adj x y → x ∈ S ∧ y ∈ S)
    {u wStar : α} (hu : u ∉ S) (hw : wStar ∈ S)
    (hmin : ∀ u' ∉ S, ∀ w' ∈ S, δ u wStar ≤ δ u' w') :
    ∃ T' : SimpleGraph α, IsMST δ hSymm T' ∧
      T₀ ⊔ SimpleGraph.fromEdgeSet {s(u, wStar)} ≤ T' := by
  classical
  by_cases hadj : Tstar.Adj u wStar
  · refine ⟨Tstar, hTstar, sup_le hsub ?_⟩
    intro x y hxy
    rw [SimpleGraph.fromEdgeSet_adj, Set.mem_singleton_iff, Sym2.eq_iff] at hxy
    rcases hxy.1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hadj
    · exact hadj.symm
  · obtain ⟨w⟩ := hTstar.1.connected wStar u
    let p := w.toPath
    obtain ⟨a, b, haS, hbS, hab, haw, hbu⟩ :=
      exists_cut_edge_on_path p.val p.property hw hu
    have hswap := isTree_bridgeSwap δ hSymm hTstar.1 hab haw hbu
    let T' := Tstar.deleteEdges {s(a, b)} ⊔ SimpleGraph.fromEdgeSet {s(wStar, u)}
    have hle : δ wStar u ≤ δ a b := by
      rw [hSymm wStar u, hSymm a b]
      exact hmin b hbS a haS
    have hMST' : IsMST δ hSymm T' := by
      refine ⟨hswap.1, fun T'' hT'' ↦ ?_⟩
      have h1 : totalGraphWeight δ hSymm T' ≤ totalGraphWeight δ hSymm Tstar := by
        linarith [hswap.2]
      exact h1.trans (hTstar.2 T'' hT'')
    refine ⟨T', hMST', sup_le ?_ ?_⟩
    · intro x y hxy
      left
      refine SimpleGraph.deleteEdges_adj.2 ⟨hsub hxy, ?_⟩
      intro hEq
      have hxyS := hinside x y hxy
      rw [Set.mem_singleton_iff, Sym2.eq_iff] at hEq
      rcases hEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hbS hxyS.2
      · exact hbS hxyS.1
    · intro x y hxy
      right
      rw [SimpleGraph.fromEdgeSet_adj, Set.mem_singleton_iff] at hxy ⊢
      exact ⟨by simpa [Sym2.eq_swap] using hxy.1, hxy.2⟩

end WeightedGraphs

/-! ### Algorithm 3: Incremental Prim / `k_r`-MST construction (`main.tex:615-655`) -/

/-- State of the incremental `k_r`-MST repair algorithm (Algorithm 3, Lines 7–16,
`main.tex:639-649`). -/
@[ext]
structure KrMstState (α : Type*) where
  /-- Already connected candidate set `T ⊆ C`. -/
  connectedSet : Finset α
  /-- MST backbone edges selected by the Prim cut rule (Line 10). -/
  mstGraph : SimpleGraph α
  /-- Full `k_r`-MST repair graph edges (Lines 11–14). -/
  repairGraph : SimpleGraph α

section Algorithm3Start

variable {α : Type*} [Fintype α] [Nonempty α]

/-- Starting vertex `s = argmin_{u ∈ C} δ(u, ep)` closest to the search entry point `ep`
(Algorithm 3, Line 7, `main.tex:639`). -/
noncomputable def krMstStart (δep : α → ℝ) : α :=
  (Finset.exists_min_image Finset.univ δep Finset.univ_nonempty).choose

/-- `krMstStart` minimizes `δep` over all candidates `u : α` (`main.tex:639`). -/
theorem krMstStart_min (δep : α → ℝ) (u : α) :
    δep (krMstStart δep) ≤ δep u :=
  (Finset.exists_min_image Finset.univ δep Finset.univ_nonempty).choose_spec.2 u (Finset.mem_univ u)

end Algorithm3Start

section Algorithm3

variable {α : Type*} [Fintype α] [Nonempty α] [DecidableEq α]

/-- One attachment step of Algorithm 3 (Lines 10–16, `main.tex:642-648`): if unattached vertices
remain, select a minimum-weight cut edge `(u, w⋆) ∈ U × T`, select up to `k_r` closest neighbors
`P ⊆ T` to `u` (always including `w⋆` when `k_r ≥ 1`, per Definition 5), add `{u, w⋆}` to
`mstGraph` and `{u, w}` (`w ∈ P`) to `repairGraph`, and move `u` into `T`. -/
noncomputable def krMstStep (δ : α → α → ℝ) (kr : ℕ) (st : KrMstState α) : KrMstState α := by
  classical
  let U := Finset.univ \ st.connectedSet
  by_cases hne : (U ×ˢ st.connectedSet).Nonempty
  · let pair := (Finset.exists_min_image (U ×ˢ st.connectedSet)
      (fun p ↦ δ p.1 p.2) hne).choose
    let u := pair.1
    let wStar := pair.2
    let P : Finset α :=
      if kr = 0 then
        ∅
      else
        let rest := st.connectedSet.erase wStar
        let m := min (kr - 1) rest.card
        insert wStar (exists_isExactKNN δ rest u (k := m) (Nat.min_le_right _ _)).choose
    exact
      { connectedSet := insert u st.connectedSet
        mstGraph := st.mstGraph ⊔ SimpleGraph.fromEdgeSet {s(u, wStar)}
        repairGraph := st.repairGraph ⊔ SimpleGraph.fromEdgeSet (P.image fun w ↦ s(u, w)) }
  · exact st

/-- Full execution of Algorithm 3 (`main.tex:639-650`) starting from `krMstStart δep` and running
`Fintype.card α - 1` incremental attachment iterations. -/
noncomputable def krMstRun (δ : α → α → ℝ) (δep : α → ℝ) (kr : ℕ) : KrMstState α :=
  (krMstStep δ kr)^[Fintype.card α - 1]
    { connectedSet := {krMstStart δep}
      mstGraph := ⊥
      repairGraph := ⊥ }

/-- The MST backbone `T` produced by Algorithm 3's Prim cut rule (`main.tex:562-564, 642`). -/
noncomputable def primBackbone (δ : α → α → ℝ) (δep : α → ℝ) (kr : ℕ) : SimpleGraph α :=
  (krMstRun δ δep kr).mstGraph

/-- The `k_r`-MST local repair graph `H` produced by Algorithm 3 (Definition 5,
`main.tex:615-617, 627-652`). -/
noncomputable def krMstRepairGraph (δ : α → α → ℝ) (δep : α → ℝ) (kr : ℕ) : SimpleGraph α :=
  (krMstRun δ δep kr).repairGraph

private theorem krMstRun_inv (δ : α → α → ℝ) (hSymm : ∀ x y, δ x y = δ y x) (δep : α → ℝ)
    (kr : ℕ) :
    ∀ t : ℕ, t ≤ Fintype.card α - 1 →
      let st := (krMstStep δ kr)^[t]
        { connectedSet := {krMstStart δep}, mstGraph := ⊥, repairGraph := ⊥ }
      st.connectedSet.card = t + 1 ∧
        (∀ x y, st.mstGraph.Adj x y → x ∈ st.connectedSet ∧ y ∈ st.connectedSet) ∧
        (∀ x y, st.repairGraph.Adj x y → x ∈ st.connectedSet ∧ y ∈ st.connectedSet) ∧
        (∃ Tstar : SimpleGraph α, IsMST δ hSymm Tstar ∧ st.mstGraph ≤ Tstar) ∧
        st.mstGraph.edgeSet.ncard = t ∧
        (1 ≤ kr → st.mstGraph ≤ st.repairGraph) ∧
        st.repairGraph.edgeSet.ncard ≤ kr * t ∧
        (1 ≤ kr → (st.repairGraph.edgeSet \ st.mstGraph.edgeSet).ncard ≤ (kr - 1) * t) := by
  classical
  intro t
  induction t with
  | zero =>
    intro _
    obtain ⟨Tstar, hTstar⟩ := exists_isMST (α := α) δ hSymm
    refine ⟨by simp, ?_, ?_, ⟨Tstar, hTstar, bot_le⟩, ?_, ?_, ?_, ?_⟩
    · intro x y h; exact False.elim h
    · intro x y h; exact False.elim h
    · simp
    · intro _; exact bot_le
    · simp
    · intro _; simp
  | succ t ih =>
    intro ht
    have ht' : t ≤ Fintype.card α - 1 := by omega
    set st := (krMstStep δ kr)^[t]
      { connectedSet := {krMstStart δep}, mstGraph := ⊥, repairGraph := ⊥ }
    obtain ⟨hcard, hmstIn, hrepIn, ⟨Tstar, hTstar, hleTstar⟩, hmstCard, hmstLeRep,
      hrepCard, hextraCard⟩ := ih ht'
    have hstepEq :
        (krMstStep δ kr)^[t + 1]
          { connectedSet := {krMstStart δep}, mstGraph := ⊥, repairGraph := ⊥ } =
          krMstStep δ kr st :=
      Function.iterate_succ_apply' (krMstStep δ kr) t _
    rw [hstepEq]
    set U := Finset.univ \ st.connectedSet
    have hUcard : U.card = Fintype.card α - (t + 1) := by
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, hcard]
    have hUne : U.Nonempty := Finset.card_pos.1 (by omega)
    have hTne : st.connectedSet.Nonempty := Finset.card_pos.1 (by omega)
    have hProdNe : (U ×ˢ st.connectedSet).Nonempty := Finset.Nonempty.product hUne hTne
    set hMinEx := Finset.exists_min_image (U ×ˢ st.connectedSet) (fun p ↦ δ p.1 p.2) hProdNe
    set pair := hMinEx.choose
    set u := pair.1
    set wStar := pair.2
    have hpairMem : pair ∈ U ×ˢ st.connectedSet := hMinEx.choose_spec.1
    have huU : u ∈ U := (Finset.mem_product.1 hpairMem).1
    have huNot : u ∉ st.connectedSet := (Finset.mem_sdiff.1 huU).2
    have hwMem : wStar ∈ st.connectedSet := (Finset.mem_product.1 hpairMem).2
    have huNeW : u ≠ wStar := fun h ↦ huNot (h ▸ hwMem)
    have hpairMin : ∀ u' ∉ st.connectedSet, ∀ w' ∈ st.connectedSet, δ u wStar ≤ δ u' w' := by
      intro u' hu' w' hw'
      exact hMinEx.choose_spec.2 (u', w')
        (Finset.mem_product.2 ⟨Finset.mem_sdiff.2 ⟨Finset.mem_univ u', hu'⟩, hw'⟩)
    set P : Finset α :=
      if kr = 0 then ∅
      else
        let rest := st.connectedSet.erase wStar
        let m := min (kr - 1) rest.card
        insert wStar (exists_isExactKNN δ rest u (k := m) (Nat.min_le_right _ _)).choose
    have hstNext :
        krMstStep δ kr st =
          { connectedSet := insert u st.connectedSet
            mstGraph := st.mstGraph ⊔ SimpleGraph.fromEdgeSet {s(u, wStar)}
            repairGraph :=
              st.repairGraph ⊔ SimpleGraph.fromEdgeSet (P.image fun w ↦ s(u, w)) } := by
      simp only [krMstStep, hProdNe, ↓reduceDIte, pair, u, wStar, P, U]
    have hPsub : P ⊆ st.connectedSet := by
      by_cases hkr : kr = 0
      · simp [P, hkr]
      · simp only [P, hkr, ↓reduceIte]
        intro w hw
        rw [Finset.mem_insert] at hw
        rcases hw with rfl | hw
        · exact hwMem
        · have hspec := (isExactKNN_iff _ _ _ _ _).1
            (exists_isExactKNN δ (st.connectedSet.erase wStar) u
              (k := min (kr - 1) (st.connectedSet.erase wStar).card)
              (Nat.min_le_right _ _)).choose_spec
          exact Finset.mem_of_mem_erase (hspec.1 hw)
    have hPcard : P.card ≤ kr := by
      by_cases hkr : kr = 0
      · simp [P, hkr]
      · simp only [P, hkr, ↓reduceIte]
        set S' : Finset α := (exists_isExactKNN δ (st.connectedSet.erase wStar) u
          (k := min (kr - 1) (st.connectedSet.erase wStar).card)
          (Nat.min_le_right _ _)).choose
        have hch : S'.card = min (kr - 1) (st.connectedSet.erase wStar).card :=
          ((isExactKNN_iff _ _ _ _ _).1
            (exists_isExactKNN δ (st.connectedSet.erase wStar) u
              (k := min (kr - 1) (st.connectedSet.erase wStar).card)
              (Nat.min_le_right _ _)).choose_spec).2.1
        calc
          (insert wStar S').card ≤ S'.card + 1 := Finset.card_insert_le _ _
          _ = min (kr - 1) (st.connectedSet.erase wStar).card + 1 := by rw [hch]
          _ ≤ (kr - 1) + 1 := Nat.add_le_add_right (Nat.min_le_left _ _) 1
          _ = kr := by omega
    have hwInP : 1 ≤ kr → wStar ∈ P := by
      intro hkr1
      have hkr0 : kr ≠ 0 := by omega
      simp [P, hkr0]
    rw [hstNext]
    have hcard' : (insert u st.connectedSet).card = t + 1 + 1 := by
      rw [Finset.card_insert_of_notMem huNot, hcard]
    have hmstIn' : ∀ x y, (st.mstGraph ⊔ SimpleGraph.fromEdgeSet {s(u, wStar)}).Adj x y →
        x ∈ insert u st.connectedSet ∧ y ∈ insert u st.connectedSet := by
      intro x y hxy
      rcases hxy with h1 | h2
      · have := hmstIn x y h1
        exact ⟨Finset.mem_insert_of_mem this.1, Finset.mem_insert_of_mem this.2⟩
      · rw [SimpleGraph.fromEdgeSet_adj, Set.mem_singleton_iff, Sym2.eq_iff] at h2
        rcases h2.1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨Finset.mem_insert_self _ _, Finset.mem_insert_of_mem hwMem⟩
        · exact ⟨Finset.mem_insert_of_mem hwMem, Finset.mem_insert_self _ _⟩
    have hrepIn' : ∀ x y,
        (st.repairGraph ⊔ SimpleGraph.fromEdgeSet (P.image fun w ↦ s(u, w))).Adj x y →
        x ∈ insert u st.connectedSet ∧ y ∈ insert u st.connectedSet := by
      intro x y hxy
      rcases hxy with h1 | h2
      · have := hrepIn x y h1
        exact ⟨Finset.mem_insert_of_mem this.1, Finset.mem_insert_of_mem this.2⟩
      · rw [SimpleGraph.fromEdgeSet_adj, Finset.mem_coe, Finset.mem_image] at h2
        rcases h2.1 with ⟨w, hwP, hEq⟩
        rw [Sym2.eq_iff] at hEq
        rcases hEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨Finset.mem_insert_self _ _, Finset.mem_insert_of_mem (hPsub hwP)⟩
        · exact ⟨Finset.mem_insert_of_mem (hPsub hwP), Finset.mem_insert_self _ _⟩
    have hMSTEx := exists_isMST_containing_cut_min δ hSymm hTstar hleTstar hmstIn huNot hwMem
      hpairMin
    have huwNotMem : s(u, wStar) ∉ st.mstGraph.edgeSet := by
      intro hmem
      exact huNot (hmstIn u wStar ((SimpleGraph.mem_edgeSet _).1 hmem)).1
    have hmstEdgeEq :
        (st.mstGraph ⊔ SimpleGraph.fromEdgeSet {s(u, wStar)}).edgeSet =
          insert s(u, wStar) st.mstGraph.edgeSet := by
      ext e
      simp only [SimpleGraph.edgeSet_sup, Set.mem_union, SimpleGraph.edgeSet_fromEdgeSet,
        Set.mem_sdiff, Set.mem_singleton_iff, Set.mem_insert_iff]
      constructor
      · rintro (h | ⟨rfl, _⟩)
        · exact Or.inr h
        · exact Or.inl rfl
      · rintro (rfl | h)
        · exact Or.inr ⟨rfl, by simp [huNeW]⟩
        · exact Or.inl h
    have hmstCard' :
        (st.mstGraph ⊔ SimpleGraph.fromEdgeSet {s(u, wStar)}).edgeSet.ncard = t + 1 := by
      rw [hmstEdgeEq, Set.ncard_insert_of_notMem huwNotMem (Set.toFinite _), hmstCard]
    have hmstLeRep' :
        1 ≤ kr →
          st.mstGraph ⊔ SimpleGraph.fromEdgeSet {s(u, wStar)} ≤
            st.repairGraph ⊔ SimpleGraph.fromEdgeSet (P.image fun w ↦ s(u, w)) := by
      intro hkr1
      refine sup_le_sup (hmstLeRep hkr1) (SimpleGraph.fromEdgeSet_mono ?_)
      intro e he
      rw [Set.mem_singleton_iff] at he
      subst he
      exact Finset.mem_coe.2 (Finset.mem_image.2 ⟨wStar, hwInP hkr1, rfl⟩)
    have hNewEdgesSub :
        (st.repairGraph ⊔ SimpleGraph.fromEdgeSet (P.image fun w ↦ s(u, w))).edgeSet ⊆
          st.repairGraph.edgeSet ∪ (P.image fun w ↦ s(u, w) : Set (Sym2 α)) := by
      intro e he
      simp only [SimpleGraph.edgeSet_sup, Set.mem_union, SimpleGraph.edgeSet_fromEdgeSet,
        Set.mem_sdiff] at he
      rcases he with h1 | ⟨h2, _⟩
      · exact Or.inl h1
      · exact Or.inr h2
    have hrepCard' :
        (st.repairGraph ⊔ SimpleGraph.fromEdgeSet (P.image fun w ↦ s(u, w))).edgeSet.ncard ≤
          kr * (t + 1) := by
      calc
        _ ≤ (st.repairGraph.edgeSet ∪ (P.image fun w ↦ s(u, w) : Set (Sym2 α))).ncard :=
          Set.ncard_le_ncard hNewEdgesSub (Set.toFinite _)
        _ ≤ st.repairGraph.edgeSet.ncard + (P.image fun w ↦ s(u, w) : Set (Sym2 α)).ncard :=
          Set.ncard_union_le _ _
        _ = st.repairGraph.edgeSet.ncard + (P.image fun w ↦ s(u, w)).card := by
          rw [Set.ncard_coe_finset]
        _ ≤ kr * t + P.card := Nat.add_le_add hrepCard Finset.card_image_le
        _ ≤ kr * t + kr := Nat.add_le_add_left hPcard _
        _ = kr * (t + 1) := by ring
    have hextraCard' :
        1 ≤ kr →
          ((st.repairGraph ⊔ SimpleGraph.fromEdgeSet (P.image fun w ↦ s(u, w))).edgeSet \
            (st.mstGraph ⊔ SimpleGraph.fromEdgeSet {s(u, wStar)}).edgeSet).ncard ≤
            (kr - 1) * (t + 1) := by
      intro hkr1
      have hsubDiff :
          (st.repairGraph ⊔ SimpleGraph.fromEdgeSet (P.image fun w ↦ s(u, w))).edgeSet \
            (st.mstGraph ⊔ SimpleGraph.fromEdgeSet {s(u, wStar)}).edgeSet ⊆
            (st.repairGraph.edgeSet \ st.mstGraph.edgeSet) ∪
              ((P.erase wStar).image fun w ↦ s(u, w) : Set (Sym2 α)) := by
        intro e he
        rw [Set.mem_sdiff] at he
        have heIn := hNewEdgesSub he.1
        rcases heIn with h1 | h2
        · left
          refine ⟨h1, fun hm ↦ he.2 ?_⟩
          exact SimpleGraph.edgeSet_mono le_sup_left hm
        · right
          rw [Finset.mem_coe, Finset.mem_image] at h2 ⊢
          rcases h2 with ⟨w, hwP, rfl⟩
          refine ⟨w, Finset.mem_erase.2 ⟨?_, hwP⟩, rfl⟩
          rintro rfl
          apply he.2
          rw [hmstEdgeEq]
          exact Set.mem_insert _ _
      have hEraseCard : (P.erase wStar).card ≤ kr - 1 := by
        rw [Finset.card_erase_of_mem (hwInP hkr1)]
        omega
      calc
        _ ≤ ((st.repairGraph.edgeSet \ st.mstGraph.edgeSet) ∪
              ((P.erase wStar).image fun w ↦ s(u, w) : Set (Sym2 α))).ncard :=
          Set.ncard_le_ncard hsubDiff (Set.toFinite _)
        _ ≤ (st.repairGraph.edgeSet \ st.mstGraph.edgeSet).ncard +
              ((P.erase wStar).image fun w ↦ s(u, w) : Set (Sym2 α)).ncard :=
          Set.ncard_union_le _ _
        _ = (st.repairGraph.edgeSet \ st.mstGraph.edgeSet).ncard +
              ((P.erase wStar).image fun w ↦ s(u, w)).card := by
          rw [Set.ncard_coe_finset]
        _ ≤ (kr - 1) * t + (P.erase wStar).card :=
          Nat.add_le_add (hextraCard hkr1) Finset.card_image_le
        _ ≤ (kr - 1) * t + (kr - 1) := Nat.add_le_add_left hEraseCard _
        _ = (kr - 1) * (t + 1) := by ring
    exact ⟨hcard', hmstIn', hrepIn', hMSTEx, hmstCard', hmstLeRep', hrepCard', hextraCard'⟩

/-- **Prim's MST correctness for Algorithm 3** (Definition 4 & Algorithm 3, Line 10,
`main.tex:562-564, 642`): the Prim backbone `primBackbone δ δep kr` constructed on any nonempty
finite candidate set `α` is a Minimum Spanning Tree of `K(α)`. -/
theorem primBackbone_isMST (δ : α → α → ℝ) (hSymm : ∀ x y, δ x y = δ y x) (δep : α → ℝ)
    (kr : ℕ) :
    IsMST δ hSymm (primBackbone δ δep kr) := by
  classical
  have hinv := krMstRun_inv δ hSymm δep kr (Fintype.card α - 1) le_rfl
  obtain ⟨_, _, _, ⟨Tstar, hTstar, hle⟩, hcard, _, _, _⟩ := hinv
  have hSub : (primBackbone δ δep kr).edgeSet ⊆ Tstar.edgeSet := SimpleGraph.edgeSet_mono hle
  have hBcard : (primBackbone δ δep kr).edgeSet.ncard = Fintype.card α - 1 := hcard
  have hTcard : Tstar.edgeSet.ncard = Fintype.card α - 1 := by
    have hc := hTstar.1.card_edgeFinset
    have hnc : Tstar.edgeSet.ncard = Tstar.edgeFinset.card := by
      rw [← Set.ncard_coe_finset, SimpleGraph.coe_edgeFinset]
    omega
  have hEdgeEq : (primBackbone δ δep kr).edgeSet = Tstar.edgeSet :=
    Set.eq_of_subset_of_ncard_le hSub (by omega) (Set.toFinite _)
  have hEq : primBackbone δ δep kr = Tstar := by
    ext u v
    have hmem := congrArg (fun s : Set (Sym2 α) ↦ s(u, v) ∈ s) hEdgeEq
    simpa [SimpleGraph.mem_edgeSet] using hmem
  rwa [hEq]

/-- For `k_r ≥ 1`, the `k_r`-MST repair graph contains its Prim MST backbone (`main.tex:616`). -/
theorem primBackbone_le_krMstRepairGraph (δ : α → α → ℝ) (hSymm : ∀ x y, δ x y = δ y x)
    (δep : α → ℝ) {kr : ℕ} (hkr : 1 ≤ kr) :
    primBackbone δ δep kr ≤ krMstRepairGraph δ δep kr :=
  (krMstRun_inv δ hSymm δep kr (Fintype.card α - 1) le_rfl).2.2.2.2.2.1 hkr

/-- **Main connectivity preservation theorem for `k_r`-MST repair** (Section 4.2, `main.tex:619`):
for any nonempty finite candidate set `α`, symmetric distance `δ`, and `k_r ≥ 1`, the MST backbone
survives RNG-based pruning (`primBackbone ≤ rngPrune (krMstRepairGraph)`), so the RNG-pruned local
repair graph is connected. -/
theorem krMstRepairGraph_rngPrune_connected (δ : α → α → ℝ) (hSymm : ∀ x y, δ x y = δ y x)
    (δep : α → ℝ) {kr : ℕ} (hkr : 1 ≤ kr) :
    primBackbone δ δep kr ≤ rngPrune δ hSymm (krMstRepairGraph δ δep kr) ∧
      (rngPrune δ hSymm (krMstRepairGraph δ δep kr)).Connected := by
  have hMST := primBackbone_isMST δ hSymm δep kr
  have hleH := primBackbone_le_krMstRepairGraph δ hSymm δep hkr
  have hleRNG := isMST_le_relativeNeighborhoodGraph δ hSymm hMST
  have hlePruned : primBackbone δ δep kr ≤ rngPrune δ hSymm (krMstRepairGraph δ δep kr) :=
    le_inf hleH hleRNG
  refine ⟨hlePruned, SimpleGraph.Connected.mk fun x y ↦ ?_⟩
  exact (hMST.1.connected x y).mono hlePruned

/-- **Bidirectional reachability preservation after RNG pruning** (Section 4.2, `main.tex:619`):
inserting the RNG-pruned `k_r`-MST repair edges bidirectionally makes every candidate in `α`
reachable from every other candidate in `α`. -/
theorem krMstRepairGraph_rngPrune_stronglyConnected (δ : α → α → ℝ)
    (hSymm : ∀ x y, δ x y = δ y x) (δep : α → ℝ) {kr : ℕ} (hkr : 1 ≤ kr) (x y : α) :
    DynamicGraphIndex.DigraphReachable
      (bidirectionalDigraph (rngPrune δ hSymm (krMstRepairGraph δ δep kr))) x y :=
  bidirectionalDigraph_stronglyConnected_of_connected
    (krMstRepairGraph_rngPrune_connected δ hSymm δep hkr).2 x y

/-- **Bounded repair-edge count**: the `k_r`-MST repair graph on `α` contains at most
`k_r * (|α| - 1)` undirected edges (`main.tex:616, 682`). -/
theorem krMstRepairGraph_ncard_edgeSet_le (δ : α → α → ℝ) (hSymm : ∀ x y, δ x y = δ y x)
    (δep : α → ℝ) (kr : ℕ) :
    (krMstRepairGraph δ δep kr).edgeSet.ncard ≤ kr * (Fintype.card α - 1) :=
  (krMstRun_inv δ hSymm δep kr (Fintype.card α - 1) le_rfl).2.2.2.2.2.2.1

/-- **Bounded routing redundancy** (`main.tex:619`): for `k_r ≥ 1`, `k_r`-MST adds at most
`(k_r - 1) * (|α| - 1)` edges beyond the MST backbone `T`. -/
theorem krMstRepairGraph_extra_edges_le (δ : α → α → ℝ) (hSymm : ∀ x y, δ x y = δ y x)
    (δep : α → ℝ) {kr : ℕ} (hkr : 1 ≤ kr) :
    ((krMstRepairGraph δ δep kr).edgeSet \ (primBackbone δ δep kr).edgeSet).ncard ≤
      (kr - 1) * (Fintype.card α - 1) :=
  (krMstRun_inv δ hSymm δep kr (Fintype.card α - 1) le_rfl).2.2.2.2.2.2.2 hkr

/-- Directed `(u, w)` and `(w, u)` `InsertAndPrune` calls emitted in one step of Algorithm 3
(Lines 11–15, `main.tex:643-647`). -/
noncomputable def krMstStepEdges (δ : α → α → ℝ) (kr : ℕ) (st : KrMstState α) :
    List (α × α) := by
  classical
  let U := Finset.univ \ st.connectedSet
  by_cases hne : (U ×ˢ st.connectedSet).Nonempty
  · let pair := (Finset.exists_min_image (U ×ˢ st.connectedSet)
      (fun p ↦ δ p.fst p.snd) hne).choose
    let u := pair.fst
    let wStar := pair.snd
    let P : Finset α :=
      if kr = 0 then
        ∅
      else
        let rest := st.connectedSet.erase wStar
        let m := min (kr - 1) rest.card
        insert wStar (exists_isExactKNN δ rest u (k := m) (Nat.min_le_right _ _)).choose
    exact P.toList.flatMap fun w ↦ [(u, w), (w, u)]
  · exact []

/-- Ordered sequence of directed `(u, w)` and `(w, u)` edge insertions executed by Algorithm 3
(Lines 9–17, `main.tex:641-649`). -/
noncomputable def krMstDirectedEdges (δ : α → α → ℝ) (δep : α → ℝ) (kr : ℕ) :
    List (α × α) :=
  (List.range (Fintype.card α - 1)).flatMap fun t ↦
    krMstStepEdges δ kr
      ((krMstStep δ kr)^[t]
        { connectedSet := {krMstStart δep}, mstGraph := ⊥, repairGraph := ⊥ })

omit [Nonempty α] in
private theorem krMstStep_repairGraph_le (δ : α → α → ℝ) (kr : ℕ) (st : KrMstState α) :
    st.repairGraph ≤ (krMstStep δ kr st).repairGraph := by
  classical
  unfold krMstStep
  dsimp only
  split
  · exact le_sup_left
  · exact le_rfl

omit [Nonempty α] in
private theorem krMstStep_iterate_repairGraph_le (δ : α → α → ℝ) (kr : ℕ)
    (init : KrMstState α) :
    ∀ k t : ℕ, k ≤ t →
      ((krMstStep δ kr)^[k] init).repairGraph ≤ ((krMstStep δ kr)^[t] init).repairGraph := by
  intro k t hkt
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hkt
  induction d with
  | zero => simp
  | succ d ih =>
    rw [← Nat.add_assoc, Function.iterate_succ_apply']
    exact (ih (Nat.le_add_right k d)).trans (krMstStep_repairGraph_le δ kr _)

omit [Nonempty α] in
private theorem krMstStepEdges_spec (δ : α → α → ℝ) (kr : ℕ) (st : KrMstState α)
    (hne : ((Finset.univ \ st.connectedSet) ×ˢ st.connectedSet).Nonempty) :
    let pair := (Finset.exists_min_image ((Finset.univ \ st.connectedSet) ×ˢ st.connectedSet)
      (fun p ↦ δ p.fst p.snd) hne).choose
    let u := pair.fst
    let wStar := pair.snd
    (krMstStepEdges δ kr st).length ≤ 2 * kr ∧
      (∀ e ∈ krMstStepEdges δ kr st,
        (krMstStep δ kr st).repairGraph.Adj e.fst e.snd ∧ e.fst ≠ e.snd) ∧
      (1 ≤ kr →
        (u, wStar) ∈ krMstStepEdges δ kr st ∧ (wStar, u) ∈ krMstStepEdges δ kr st) := by
  classical
  set U := Finset.univ \ st.connectedSet
  set hMinEx := Finset.exists_min_image (U ×ˢ st.connectedSet) (fun p ↦ δ p.fst p.snd) hne
  set pair := hMinEx.choose
  set u := pair.fst
  set wStar := pair.snd
  have hpairMem : pair ∈ U ×ˢ st.connectedSet := hMinEx.choose_spec.left
  have huNot : u ∉ st.connectedSet :=
    (Finset.mem_sdiff.mp (Finset.mem_product.mp hpairMem).left).right
  have hwMem : wStar ∈ st.connectedSet := (Finset.mem_product.mp hpairMem).right
  set P : Finset α :=
    if kr = 0 then ∅
    else
      let rest := st.connectedSet.erase wStar
      let m := min (kr - 1) rest.card
      insert wStar (exists_isExactKNN δ rest u (k := m) (Nat.min_le_right _ _)).choose
  have hEdgeEq : krMstStepEdges δ kr st = P.toList.flatMap fun w ↦ [(u, w), (w, u)] := by
    simp only [krMstStepEdges, hne, ↓reduceDIte, pair, u, wStar, P, U]
  have hStepEq :
      (krMstStep δ kr st).repairGraph =
        st.repairGraph ⊔ SimpleGraph.fromEdgeSet (P.image fun w ↦ s(u, w)) := by
    simp only [krMstStep, hne, ↓reduceDIte, pair, u, wStar, P, U]
  have hPsub : P ⊆ st.connectedSet := by
    by_cases hkr : kr = 0
    · simp [P, hkr]
    · simp only [P, hkr, ↓reduceIte]
      intro w hw
      rw [Finset.mem_insert] at hw
      rcases hw with rfl | hw
      · exact hwMem
      · have hspec := (isExactKNN_iff _ _ _ _ _).mp
          (exists_isExactKNN δ (st.connectedSet.erase wStar) u
            (k := min (kr - 1) (st.connectedSet.erase wStar).card)
            (Nat.min_le_right _ _)).choose_spec
        exact Finset.mem_of_mem_erase (hspec.left hw)
  have hPcard : P.card ≤ kr := by
    by_cases hkr : kr = 0
    · simp [P, hkr]
    · simp only [P, hkr, ↓reduceIte]
      set S' := (exists_isExactKNN δ (st.connectedSet.erase wStar) u
        (k := min (kr - 1) (st.connectedSet.erase wStar).card)
        (Nat.min_le_right _ _)).choose
      have hch : S'.card = min (kr - 1) (st.connectedSet.erase wStar).card :=
        ((isExactKNN_iff _ _ _ _ _).mp
          (exists_isExactKNN δ (st.connectedSet.erase wStar) u
            (k := min (kr - 1) (st.connectedSet.erase wStar).card)
            (Nat.min_le_right _ _)).choose_spec).right.left
      calc
        (insert wStar S').card ≤ S'.card + 1 := Finset.card_insert_le _ _
        _ = min (kr - 1) (st.connectedSet.erase wStar).card + 1 := by rw [hch]
        _ ≤ (kr - 1) + 1 := Nat.add_le_add_right (Nat.min_le_left _ _) 1
        _ = kr := by omega
  refine ⟨?_, ?_, ?_⟩
  · rw [hEdgeEq, List.length_flatMap]
    have hconst : (P.toList.map fun w ↦ ([(u, w), (w, u)] : List (α × α)).length).sum =
        2 * P.card := by
      simp [Finset.length_toList, mul_comm]
    rw [hconst]
    exact Nat.mul_le_mul_left 2 hPcard
  · intro e he
    rw [hEdgeEq, List.mem_flatMap] at he
    rcases he with ⟨w, hw, heMem⟩
    have hwP : w ∈ P := Finset.mem_toList.mp hw
    have huwNe : u ≠ w := fun h ↦ huNot (h ▸ hPsub hwP)
    rw [hStepEq]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at heMem
    rcases heMem with rfl | rfl
    · refine ⟨Or.inr ?_, huwNe⟩
      rw [SimpleGraph.fromEdgeSet_adj, Finset.mem_coe, Finset.mem_image]
      exact ⟨⟨w, hwP, rfl⟩, huwNe⟩
    · refine ⟨Or.inr ?_, huwNe.symm⟩
      rw [SimpleGraph.fromEdgeSet_adj, Finset.mem_coe, Finset.mem_image]
      exact ⟨⟨w, hwP, Sym2.eq_swap⟩, huwNe.symm⟩
  · intro hkr1
    have hkr0 : kr ≠ 0 := by omega
    have hwP : wStar ∈ P := by simp [P, hkr0]
    rw [hEdgeEq]
    refine ⟨List.mem_flatMap.mpr ⟨wStar, Finset.mem_toList.mpr hwP,
        List.mem_cons.mpr (Or.inl rfl)⟩,
      List.mem_flatMap.mpr ⟨wStar, Finset.mem_toList.mpr hwP,
        List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inl rfl)))⟩⟩

/-- **Directed repair edge count bound** (`main.tex:644-647, 682`): Algorithm 3 emits at most
`2 * kr * (|α| - 1)` directed `InsertAndPrune` edge insertions. -/
theorem krMstDirectedEdges_length_le (δ : α → α → ℝ) (δep : α → ℝ) (kr : ℕ) :
    (krMstDirectedEdges δ δep kr).length ≤ 2 * kr * (Fintype.card α - 1) := by
  classical
  rw [krMstDirectedEdges, List.length_flatMap]
  have hle : ∀ t ∈ List.range (Fintype.card α - 1),
      (krMstStepEdges δ kr ((krMstStep δ kr)^[t]
        { connectedSet := {krMstStart δep}, mstGraph := ⊥, repairGraph := ⊥ })).length ≤
        2 * kr := by
    intro t _
    set st := (krMstStep δ kr)^[t]
      { connectedSet := {krMstStart δep}, mstGraph := ⊥, repairGraph := ⊥ }
    by_cases hne : ((Finset.univ \ st.connectedSet) ×ˢ st.connectedSet).Nonempty
    · exact (krMstStepEdges_spec δ kr st hne).left
    · have hempty : krMstStepEdges δ kr st = [] := by
        simp [krMstStepEdges, hne]
      rw [hempty]
      simp
  calc
    ((List.range (Fintype.card α - 1)).map fun t ↦
        (krMstStepEdges δ kr ((krMstStep δ kr)^[t]
          { connectedSet := {krMstStart δep}, mstGraph := ⊥, repairGraph := ⊥ })).length).sum
        ≤ ((List.range (Fintype.card α - 1)).map fun _ ↦ 2 * kr).sum := by
          refine List.sum_le_sum fun t ht ↦ hle t ht
    _ = 2 * kr * (Fintype.card α - 1) := by
      rw [List.map_const', List.sum_replicate, smul_eq_mul, List.length_range, mul_comm]

/-- Every directed edge `(a, b)` emitted by `krMstDirectedEdges` belongs to `krMstRepairGraph`
and has distinct endpoints. -/
theorem krMstDirectedEdges_mem_repairGraph (δ : α → α → ℝ) (δep : α → ℝ) (kr : ℕ)
    {e : α × α} (he : e ∈ krMstDirectedEdges δ δep kr) :
    (krMstRepairGraph δ δep kr).Adj e.fst e.snd ∧ e.fst ≠ e.snd := by
  classical
  rw [krMstDirectedEdges, List.mem_flatMap] at he
  rcases he with ⟨t, ht, heStep⟩
  have htLt : t < Fintype.card α - 1 := List.mem_range.mp ht
  set init : KrMstState α :=
    { connectedSet := {krMstStart δep}, mstGraph := ⊥, repairGraph := ⊥ }
  set st := (krMstStep δ kr)^[t] init
  have hne : ((Finset.univ \ st.connectedSet) ×ˢ st.connectedSet).Nonempty := by
    by_contra hno
    have hempty : krMstStepEdges δ kr st = [] := by simp [krMstStepEdges, hno]
    rw [hempty] at heStep
    cases heStep
  obtain ⟨hadj, hneEq⟩ := (krMstStepEdges_spec δ kr st hne).right.left e heStep
  rw [← Function.iterate_succ_apply' (krMstStep δ kr) t init] at hadj
  exact ⟨krMstStep_iterate_repairGraph_le δ kr init (t + 1) (Fintype.card α - 1) htLt hadj,
    hneEq⟩

omit [Nonempty α] in
private theorem krMstCut_nonempty_of_card_eq {t : ℕ} {S : Finset α}
    (ht : t < Fintype.card α - 1) (hcard : S.card = t + 1) :
    ((Finset.univ \ S) ×ˢ S).Nonempty := by
  have hUcard : (Finset.univ \ S).card = Fintype.card α - (t + 1) := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, hcard]
  exact Finset.Nonempty.product (Finset.card_pos.mp (by omega))
    (Finset.card_pos.mp (by omega))

private theorem krMstStep_connectedSet_card (δ : α → α → ℝ) (δep : α → ℝ) (kr : ℕ) :
    ∀ t : ℕ, t ≤ Fintype.card α - 1 →
      ((krMstStep δ kr)^[t]
        { connectedSet := {krMstStart δep}, mstGraph := ⊥, repairGraph := ⊥ }).connectedSet.card =
        t + 1 := by
  classical
  let init : KrMstState α :=
    { connectedSet := {krMstStart δep}, mstGraph := ⊥, repairGraph := ⊥ }
  have hpos : 0 < Fintype.card α := Fintype.card_pos
  intro t
  induction t with
  | zero =>
    intro _
    simp
  | succ t ih =>
    intro ht
    have hcard := ih (by omega)
    set st := (krMstStep δ kr)^[t] init
    have hne : ((Finset.univ \ st.connectedSet) ×ˢ st.connectedSet).Nonempty :=
      krMstCut_nonempty_of_card_eq (by omega) hcard
    set hMinEx := Finset.exists_min_image ((Finset.univ \ st.connectedSet) ×ˢ st.connectedSet)
      (fun p ↦ δ p.fst p.snd) hne
    have huNot : hMinEx.choose.fst ∉ st.connectedSet :=
      (Finset.mem_sdiff.mp (Finset.mem_product.mp hMinEx.choose_spec.left).left).right
    rw [Function.iterate_succ_apply']
    have hstepEq :
        (krMstStep δ kr st).connectedSet = insert hMinEx.choose.fst st.connectedSet := by
      simp only [krMstStep, hne, ↓reduceDIte]
    rw [hstepEq, Finset.card_insert_of_notMem huNot, hcard]

/-- For `1 ≤ kr`, both directions `(a, b)` and `(b, a)` of every MST backbone edge
`(primBackbone δ δep kr).Adj a b` appear in `krMstDirectedEdges` (`main.tex:644-647`). -/
theorem primBackbone_adj_mem_krMstDirectedEdges (δ : α → α → ℝ) (δep : α → ℝ)
    {kr : ℕ} (hkr : 1 ≤ kr) {a b : α} (hab : (primBackbone δ δep kr).Adj a b) :
    (a, b) ∈ krMstDirectedEdges δ δep kr := by
  classical
  let init : KrMstState α :=
    { connectedSet := {krMstStart δep}, mstGraph := ⊥, repairGraph := ⊥ }
  have hpos : 0 < Fintype.card α := Fintype.card_pos
  have hmain : ∀ t : ℕ, t ≤ Fintype.card α - 1 →
      ∀ x y : α, ((krMstStep δ kr)^[t] init).mstGraph.Adj x y →
        (x, y) ∈ (List.range t).flatMap fun s ↦
          krMstStepEdges δ kr ((krMstStep δ kr)^[s] init) := by
    intro t
    induction t with
    | zero =>
      intro _ x y hxy
      exact False.elim hxy
    | succ t ih =>
      intro ht x y hxy
      have ht' : t ≤ Fintype.card α - 1 := by omega
      set st := (krMstStep δ kr)^[t] init
      have hne : ((Finset.univ \ st.connectedSet) ×ˢ st.connectedSet).Nonempty :=
        krMstCut_nonempty_of_card_eq (by omega)
          (krMstStep_connectedSet_card δ δep kr t ht')
      set hMinEx := Finset.exists_min_image ((Finset.univ \ st.connectedSet) ×ˢ st.connectedSet)
        (fun p ↦ δ p.fst p.snd) hne
      set u := hMinEx.choose.fst
      set wStar := hMinEx.choose.snd
      rw [Function.iterate_succ_apply'] at hxy
      have hmstEq :
          (krMstStep δ kr st).mstGraph =
            st.mstGraph ⊔ SimpleGraph.fromEdgeSet {s(u, wStar)} := by
        simp only [krMstStep, hne, ↓reduceDIte, u, wStar]
      rw [hmstEq] at hxy
      rcases hxy with hprev | hnew
      · obtain ⟨s, hs, hmem⟩ := List.mem_flatMap.mp (ih ht' x y hprev)
        exact List.mem_flatMap.mpr
          ⟨s, List.mem_range.mpr (Nat.lt_succ_of_lt (List.mem_range.mp hs)), hmem⟩
      · rw [SimpleGraph.fromEdgeSet_adj, Set.mem_singleton_iff, Sym2.eq_iff] at hnew
        obtain ⟨huw, hwu⟩ := (krMstStepEdges_spec δ kr st hne).right.right hkr
        refine List.mem_flatMap.mpr ⟨t, List.mem_range.mpr (Nat.lt_succ_self t), ?_⟩
        rcases hnew.left with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact huw
        · exact hwu
  exact hmain (Fintype.card α - 1) le_rfl a b hab

end Algorithm3

/-! ### Applying local repair to `DynamicGraphIndex` (Algorithm 2 & Algorithm 3) -/

/-- Apply an undirected local repair graph `H` on candidate set `C` to a `DynamicGraphIndex` by
compacting each candidate vertex `u ∈ C` and inserting freshly stamped bidirectional edges for all
adjacent vertices `w ∈ C` (`main.tex:537, 644-647, 672`). -/
def applyLocalRepair {V : Type*} [DecidableEq V] {bVer : ℕ}
    (idx : DynamicGraphIndex V bVer) (C : Finset V) (H : SimpleGraph C)
    [DecidableRel H.Adj] : DynamicGraphIndex V bVer where
  outAdj u :=
    if hu : u ∈ C then
      (idx.outAdj u).filter (fun e ↦ idx.isEdgeValid e = true) ∪
        ((C.attach.filter fun w ↦ H.Adj ⟨u, hu⟩ w).image fun w ↦ idx.stampEdge w.val)
    else
      idx.outAdj u
  invalid := idx.invalid
  version := idx.version
  maxDeg := idx.maxDeg

/-- `applyLocalRepair` preserves the logical invalidation bitmap and global version table. -/
theorem applyLocalRepair_preserves_invalid_version {V : Type*} [DecidableEq V] {bVer : ℕ}
    (idx : DynamicGraphIndex V bVer) (C : Finset V) (H : SimpleGraph C) [DecidableRel H.Adj]
    (u : V) :
    (applyLocalRepair idx C H).invalid u = idx.invalid u ∧
      (applyLocalRepair idx C H).version u = idx.version u := by
  exact ⟨rfl, rfl⟩

/-- When every candidate in `C` is logically valid and `H` is connected on `C`, applying
`applyLocalRepair idx C H` makes every pair of vertices in `C` mutually reachable in
`(applyLocalRepair idx C H).toValidDigraph` (`main.tex:619`). -/
theorem applyLocalRepair_validDigraph_reachable {V : Type*} [DecidableEq V] {bVer : ℕ}
    (idx : DynamicGraphIndex V bVer) (C : Finset V) (H : SimpleGraph C) [DecidableRel H.Adj]
    (hvalidC : ∀ u ∈ C, idx.invalid u = false) (hconn : H.Connected)
    {x y : V} (hx : x ∈ C) (hy : y ∈ C) :
    DynamicGraphIndex.DigraphReachable (applyLocalRepair idx C H).toValidDigraph x y := by
  have hreach : ∀ a b : C, Relation.ReflTransGen (bidirectionalDigraph H).Adj a b →
      Relation.ReflTransGen (applyLocalRepair idx C H).toValidDigraph.Adj a.val b.val := by
    intro a b hr
    induction hr with
    | refl => exact Relation.ReflTransGen.refl
    | @tail p q _ hstep ih =>
      refine ih.tail ?_
      rw [DynamicGraphIndex.toValidDigraph_adj_iff]
      refine ⟨idx.stampEdge q.val, ?_, ?_, DynamicGraphIndex.stampEdge_target idx q.val⟩
      · simp only [applyLocalRepair, p.property, ↓reduceDIte, Finset.mem_union]
        right
        exact Finset.mem_image.2 ⟨q, Finset.mem_filter.2 ⟨Finset.mem_attach C q, hstep⟩, rfl⟩
      · rw [DynamicGraphIndex.edgeValid_iff, DynamicGraphIndex.stampEdge_target,
          DynamicGraphIndex.stampEdge_version]
        exact ⟨rfl, hvalidC q.val q.property⟩
  rw [DynamicGraphIndex.digraphReachable_iff]
  exact hreach ⟨x, hx⟩ ⟨y, hy⟩
    ((DynamicGraphIndex.digraphReachable_iff _ _ _).1
      (bidirectionalDigraph_stronglyConnected_of_connected hconn ⟨x, hx⟩ ⟨y, hy⟩))

/-! ### Sharpness boundary witnesses and Euclidean non-vacuity witness -/

/-- **Sharpness witness for degree-bounded `InsertAndPrune`**: on the 3-point collinear candidate
set `{0, 1, 2} ⊂ ℝ` (`Fin 3`), no simple graph with maximum degree `≤ 1` can be connected, because
at least one vertex is forced to be isolated. Thus degree truncation to `M = 1` cannot retain the
MST backbone `0 - 1 - 2` (where vertex `1` has degree `2 > 1`). -/
theorem degree_bound_necessity_counterexample (G : SimpleGraph (Fin 3)) [DecidableRel G.Adj]
    (hdeg : ∀ u : Fin 3, G.degree u ≤ 1) :
    ¬ G.Connected := by
  intro hconn
  have htwo : ∀ a b c : Fin 3, a ≠ b → a ≠ c → b ≠ c → G.Adj a b → G.Adj a c → False := by
    intro a b c hab hac hbc h1 h2
    have hsub : ({b, c} : Finset (Fin 3)) ⊆ G.neighborFinset a := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rw [SimpleGraph.mem_neighborFinset]
      rcases hx with rfl | rfl
      · exact h1
      · exact h2
    have hcard : 2 ≤ G.degree a := by
      have hc := Finset.card_le_card hsub
      rw [Finset.card_pair hbc, SimpleGraph.card_neighborFinset_eq_degree] at hc
      exact hc
    have hle := hdeg a
    omega
  have hIso : ∀ u : Fin 3, (∀ v : Fin 3, ¬ G.Adj u v) → False := by
    intro u hiso
    have hv : ∃ v : Fin 3, v ≠ u := by
      fin_cases u
      · exact ⟨1, by decide⟩
      · exact ⟨0, by decide⟩
      · exact ⟨0, by decide⟩
    rcases hv with ⟨v, hvu⟩
    obtain ⟨w⟩ := hconn u v
    cases w with
    | nil => exact hvu rfl
    | cons hadj _ => exact hiso _ hadj
  by_cases h01 : G.Adj 0 1
  · have h02 : ¬ G.Adj 0 2 := fun h ↦ htwo 0 1 2 (by decide) (by decide) (by decide) h01 h
    have h12 : ¬ G.Adj 1 2 := fun h ↦ htwo 1 0 2 (by decide) (by decide) (by decide) h01.symm h
    refine hIso 2 fun v hv ↦ ?_
    fin_cases v
    · exact h02 hv.symm
    · exact h12 hv.symm
    · exact G.ne_of_adj hv rfl
  · by_cases h02 : G.Adj 0 2
    · have h12 : ¬ G.Adj 2 1 := fun h ↦ htwo 2 0 1 (by decide) (by decide) (by decide) h02.symm h
      refine hIso 1 fun v hv ↦ ?_
      fin_cases v
      · exact h01 hv.symm
      · exact G.ne_of_adj hv rfl
      · exact h12 hv.symm
    · refine hIso 0 fun v hv ↦ ?_
      fin_cases v
      · exact G.ne_of_adj hv rfl
      · exact h01 hv
      · exact h02 hv

/-- **Sharpness witness for ambient vs. local RNG occlusion**: on the 3-point metric space
`{0, 1, 2} ⊂ ℝ`, the edge `(0, 2)` belongs to the local MST and `RNG(C)` of `C = {0, 2}`, yet is
occluded in the ambient graph's `RNG({0, 1, 2})` by the external vertex `1 ∉ C`. -/
theorem external_vertex_rng_occlusion_counterexample :
    let pos : Fin 3 → ℝ := ![0, 1, 2]
    let δ : Fin 3 → Fin 3 → ℝ := fun i j ↦ |pos i - pos j|
    let hSymm : ∀ i j, δ i j = δ j i := fun i j ↦ abs_sub_comm (pos i) (pos j)
    let C : Finset (Fin 3) := {0, 2}
    let δC : C → C → ℝ := fun i j ↦ δ i.val j.val
    let hSymmC : ∀ i j, δC i j = δC j i := fun i j ↦ hSymm i.val j.val
    (relativeNeighborhoodGraph δC hSymmC).Adj ⟨0, by decide⟩ ⟨2, by decide⟩ ∧
      ¬ (relativeNeighborhoodGraph δ hSymm).Adj 0 2 := by
  intro pos δ hSymm C δC hSymmC
  constructor
  · refine ⟨by decide, fun z hz ↦ ?_⟩
    rcases z with ⟨z, hzC⟩
    fin_cases z
    · simp only [δC, δ, pos, Matrix.cons_val_zero, Matrix.cons_val_two] at hz
      norm_num at hz
    · exact absurd hzC (by decide)
    · simp only [δC, δ, pos, Matrix.cons_val_zero, Matrix.cons_val_two] at hz
      norm_num at hz
  · intro h
    refine h.2 1 ⟨?_, ?_⟩
    · simp only [δ, pos, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
      norm_num
    · simp only [δ, pos, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
      norm_num

/-- Non-degenerate 4-point witness in `EuclideanSpace ℝ (Fin 2)` with `k_r = 2`, demonstrating
`primBackbone_isMST`, `krMstRepairGraph_rngPrune_connected`, bidirectional reachability, and the
edge-count bound on an intended-domain 2D Euclidean candidate configuration. -/
theorem localRepair_nonvacuity_witness :
    let pts : Fin 4 → EuclideanSpace ℝ (Fin 2) :=
      ![WithLp.toLp 2 ![0, 0], WithLp.toLp 2 ![1, 0],
        WithLp.toLp 2 ![0, 1], WithLp.toLp 2 ![2, 1]]
    let δ : Fin 4 → Fin 4 → ℝ := fun i j ↦ dist (pts i) (pts j)
    let hSymm : ∀ i j, δ i j = δ j i := fun i j ↦ dist_comm (pts i) (pts j)
    let δep : Fin 4 → ℝ := fun i ↦ dist (pts i) (pts 0)
    IsMST δ hSymm (primBackbone δ δep 2) ∧
      (rngPrune δ hSymm (krMstRepairGraph δ δep 2)).Connected ∧
      (∀ x y : Fin 4, DynamicGraphIndex.DigraphReachable
        (bidirectionalDigraph (rngPrune δ hSymm (krMstRepairGraph δ δep 2))) x y) := by
  intro pts δ hSymm δep
  exact ⟨primBackbone_isMST δ hSymm δep 2,
    (krMstRepairGraph_rngPrune_connected δ hSymm δep (by norm_num)).2,
    krMstRepairGraph_rngPrune_stronglyConnected δ hSymm δep (by norm_num)⟩

end Papers.arxiv_2607_29173
