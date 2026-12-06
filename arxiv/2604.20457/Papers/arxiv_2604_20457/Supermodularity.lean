module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yixin Cao, Peng Li, "Cluster Vertex
   Deletion on Chordal Graphs", arXiv:2604.20457, https://arxiv.org/abs/2604.20457. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.Chordal.Defs
public import Papers.arxiv_2604_20457.Defs

import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
import Mathlib.Combinatorics.SimpleGraph.Walk.Operations
import Mathlib.Combinatorics.SimpleGraph.Walk.Subwalks
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import TauCeti.Combinatorics.SimpleGraph.CycleGraph
import TauCeti.Combinatorics.SimpleGraph.Paths

/-!
# Supermodularity of Optimal Cluster Subgraph Weights (Theorem 1.2 / Section 4)

This module proves Theorem 1.2 (`thm:submodular`) of Cao and Li, *Cluster Vertex Deletion on
Chordal Graphs* (`arXiv:2604.20457`): for any weighted chordal graph `H` and any clique `K` of
`H`, the function `g : 2^K → ℚ` mapping `X ⊆ K` to the maximum weight of an induced cluster
subgraph of `H` having `X` as a cluster is supermodular.

Following Section 4 of the paper, given incomparable subsets `A₁, A₂ ⊆ K` and optimal solutions
`S₁, S₂` with clusters `A₁, A₂`, we restrict to the connected component of `H[S₁ ∪ S₂]` containing
`A₁ ∪ A₂`, construct the auxiliary bipartite cluster interaction graph `B`, prove that no clique
is a cluster in both `S₁` and `S₂` (Equation (4)), show that `B` is connected and that the edge
`A₁A₂` is a bridge of `B` (Equation (1)) by ruling out chordless cycles of length `≥ 4`, and
recombine the two sides of `B - A₁A₂` into valid solutions `S_cup` and `S_cap` with clusters
`A₁ ∪ A₂` and `A₁ ∩ A₂` satisfying `w(S_cup) + w(S_cap) = w(S₁) + w(S₂)`.

## Main definitions

* `ClusterBipartiteNode`: tagged vertex type for clusters of `S₁` and `S₂`.
* `clusterBipartiteGraph`: the auxiliary bipartite cluster interaction graph `B`.

## Main results

* `no_common_cluster`: Equation (4) — no clique appears as a cluster in both `S₁` and `S₂`.
* `clusterBipartiteGraph_connected`: connectivity of `B`.
* `clusterBipartiteGraph_bridge`: Equation (1) — the edge `A₁A₂` is a bridge of `B`.
* `clusterWeightWith_supermodular`: subset form of Theorem 1.2.
* `theorem_supermodular`: Theorem 1.2 (`thm:submodular`) stated as `IsSupermodular` on `Finset K`,
  together with `isSubmodular_neg_clusterWeightWith` in `Cslib.Algorithms.Lean.Submodular`.
-/

public section

namespace Papers.arxiv_2604_20457

open SimpleGraph

section AuxiliaryHelpers

variable {V : Type*}

/-- Boundary edge extraction along a walk starting in `S` and ending outside `S`. -/
private lemma exists_boundary_adj_of_walk {G : SimpleGraph V} {S : Set V}
    {a b : V} (p : G.Walk a b) (ha : a ∈ S) (hb : b ∉ S) :
    ∃ u v : V, u ∈ S ∧ v ∉ S ∧ G.Adj u v := by
  induction p with
  | nil => exact (hb ha).elim
  | @cons u v _ hadj _ ih =>
    by_cases hv : v ∈ S
    · exact ih hv hb
    · exact ⟨u, v, ha, hv, hadj⟩

/-- Shortest walk between non-adjacent vertices `x ≠ y` whose internal vertices lie in `M` yields
a chordless path of length at least `2`. -/
private lemma exists_shortest_chordless_path {G : SimpleGraph V} {M : Set V} {x y : V}
    (hne : x ≠ y) (hnadj : ¬ G.Adj x y)
    (hex : ∃ p : G.Walk x y, ∀ z ∈ p.support, z = x ∨ z = y ∨ z ∈ M) :
    ∃ p : G.Walk x y, p.IsPath ∧ p.IsChordless ∧ 2 ≤ p.length ∧
      (∀ z ∈ p.support, z = x ∨ z = y ∨ z ∈ M) ∧
      (∀ z ∈ p.support.tail, z = y ∨ z ∈ M) := by
  classical
  let P : ℕ → Prop := fun n ↦ ∃ p : G.Walk x y, p.length = n ∧
    ∀ z ∈ p.support, z = x ∨ z = y ∨ z ∈ M
  obtain ⟨p₀, hp₀⟩ := hex
  have hP0 : ∃ n, P n := ⟨p₀.length, p₀, rfl, hp₀⟩
  obtain ⟨p, hplen, hpsupp⟩ : P (Nat.find hP0) := Nat.find_spec hP0
  have hmin : ∀ q : G.Walk x y,
      (∀ z ∈ q.support, z = x ∨ z = y ∨ z ∈ M) → p.length ≤ q.length :=
    fun q hq ↦ hplen ▸ Nat.find_min' hP0 ⟨q, rfl, hq⟩
  have hp_path : p.IsPath := p.bypass_eq_self_iff_isPath.mp (p.length_le_bypass_length_iff.mp
    (hmin p.bypass fun z hz ↦ hpsupp z (p.support_bypass_subset_support hz)))
  have hp_len : 2 ≤ p.length := by
    rcases p with _ | ⟨hadj, _ | _⟩
    · exact (hne rfl).elim
    · exact (hnadj hadj).elim
    · simp
  refine ⟨p, hp_path, ?_, hp_len, hpsupp,
    fun z hz ↦ (hpsupp z (List.mem_of_mem_tail hz)).resolve_left
      fun hzx ↦ hp_path.start_notMem_tail_support (hzx ▸ hz)⟩
  rw [Walk.isChordless_iff_forall_mem_edges]
  intro a b ha hb hadj
  by_contra hnotMem
  obtain ⟨ia, hia_eq, hia_le⟩ := Walk.mem_support_iff_exists_getVert.mp ha
  obtain ⟨ib, hib_eq, hib_le⟩ := Walk.mem_support_iff_exists_getVert.mp hb
  wlog hle : ia ≤ ib generalizing a b ia ib
  · rw [Sym2.eq_swap] at hnotMem
    exact this hb ha hadj.symm hnotMem ib hib_eq hib_le ia hia_eq hia_le (by omega)
  have hlt : ia + 1 < ib := by
    rcases eq_or_lt_of_le hle with rfl | hlt'
    · exact (hadj.ne (hia_eq.symm.trans hib_eq)).elim
    · by_cases heq : ia + 1 = ib
      · exact (hnotMem (hia_eq ▸ hib_eq ▸ heq ▸
          p.mk_mem_edges_iff_exists.mpr ⟨ia, by omega, rfl⟩)).elim
      · omega
  let q : G.Walk x y :=
    ((p.take ia).copy rfl hia_eq).append (Walk.cons hadj ((p.drop ib).copy hib_eq rfl))
  have hq_supp : ∀ z ∈ q.support, z = x ∨ z = y ∨ z ∈ M := fun z hz ↦ by
    rw [Walk.mem_support_append_iff, Walk.support_cons, List.mem_cons] at hz
    rcases hz with hz1 | hza | hz2
    · exact hpsupp z ((p.isSubwalk_take ia).support_subset (by simpa using hz1))
    · exact hza ▸ hpsupp a ha
    · exact hpsupp z ((p.isSubwalk_drop ib).support_subset (by simpa using hz2))
  have hq_len : q.length < p.length := by
    simp only [q, Walk.length_append, Walk.length_cons, Walk.length_copy, Walk.take_length,
      Walk.drop_length]
    omega
  exact absurd (hmin q hq_supp) (by omega)

/-- A chordless `u`-`v` path of length `≥ 2` whose internal vertices are non-adjacent to a common
neighbor `x₀` of `u` and `v` closes with `v - x₀ - u` to a chordless cycle of length `≥ 4`,
contradicting chordality. -/
private lemma false_of_chordal_of_apex_walk {G : SimpleGraph V} (hG : G.IsChordal)
    {x₀ u v : V} {M : Set V} (huv_ne : u ≠ v) (huv_nadj : ¬ G.Adj u v)
    (hx₀u : G.Adj x₀ u) (hx₀v : G.Adj x₀ v)
    (hx₀M : ∀ z ∈ M, z ≠ x₀ ∧ ¬ G.Adj x₀ z)
    (hwalk : ∃ p : G.Walk u v, ∀ z ∈ p.support, z = u ∨ z = v ∨ z ∈ M) : False := by
  obtain ⟨p1, hp1_path, hp1_cl, hp1_len, hp1_supp, hp1_tail⟩ :=
    exists_shortest_chordless_path huv_ne huv_nadj hwalk
  let p2 : G.Walk v u := Walk.cons hx₀v.symm (Walk.cons hx₀u .nil)
  have hx₀_ne_u : x₀ ≠ u := hx₀u.ne
  have hx₀_ne_v : x₀ ≠ v := hx₀v.ne
  have hp2_path : p2.IsPath := by
    rw [Walk.cons_isPath_iff, Walk.cons_isPath_iff]
    refine ⟨⟨Walk.IsPath.nil, ?_⟩, ?_⟩
    · simp [hx₀_ne_u]
    · simp [hx₀_ne_v.symm, huv_ne.symm]
  have hp2_cl : p2.IsChordless := by
    rw [Walk.isChordless_iff_forall_mem_edges]
    intro a b ha hb hadj
    simp only [p2, Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
      or_false] at ha hb
    simp only [p2, Walk.edges_cons, Walk.edges_nil, List.mem_cons, List.not_mem_nil, or_false]
    rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
    · exact (hadj.ne rfl).elim
    · exact .inl rfl
    · exact (huv_nadj hadj.symm).elim
    · exact .inl (Sym2.eq_swap)
    · exact (hadj.ne rfl).elim
    · exact .inr rfl
    · exact (huv_nadj hadj).elim
    · exact .inr (Sym2.eq_swap)
    · exact (hadj.ne rfl).elim
  have hx₀_notMem_p1 : x₀ ∉ p1.support := by
    intro hx₀p1
    rcases hp1_supp x₀ hx₀p1 with h | h | h
    · exact hx₀_ne_u h
    · exact hx₀_ne_v h
    · exact (hx₀M x₀ h).1 rfl
  have hdisj : p1.support.tail.Disjoint p2.support.tail := by
    intro z hz1 hz2
    simp only [p2, Walk.support_cons, Walk.support_nil, List.tail_cons, List.mem_cons,
      List.not_mem_nil, or_false] at hz2
    rcases hz2 with rfl | rfl
    · exact hx₀_notMem_p1 (List.mem_of_mem_tail hz1)
    · exact hp1_path.start_notMem_tail_support hz1
  have hcyc : (p1.append p2).IsCycle :=
    hp1_path.isCycle_append hp2_path hdisj (.inl (by omega))
  have hlen : 4 ≤ (p1.append p2).length := by
    rw [Walk.length_append]
    have : p2.length = 2 := rfl
    omega
  refine isChordal_iff.mp hG hcyc hlen ?_
  rw [Walk.isChordless_iff_forall_mem_edges]
  intro a b ha hb hadj
  rw [Walk.edges_append, List.mem_append]
  rw [Walk.mem_support_append_iff] at ha hb
  by_cases ha1 : a ∈ p1.support <;> by_cases hb1 : b ∈ p1.support
  · exact .inl (hp1_cl.mem_edges ha1 hb1 hadj)
  · have hb2 : b ∈ p2.support := hb.resolve_left hb1
    have hbx₀ : b = x₀ := by
      simp only [p2, Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
        or_false] at hb2
      rcases hb2 with rfl | rfl | rfl
      · exact (hb1 p1.end_mem_support).elim
      · rfl
      · exact (hb1 p1.start_mem_support).elim
    subst hbx₀
    rcases hp1_supp a ha1 with rfl | rfl | haM
    · exact .inr (by simp [p2, Sym2.eq_swap])
    · exact .inr (by simp [p2])
    · exact ((hx₀M a haM).2 hadj.symm).elim
  · have ha2 : a ∈ p2.support := ha.resolve_left ha1
    have hax₀ : a = x₀ := by
      simp only [p2, Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
        or_false] at ha2
      rcases ha2 with rfl | rfl | rfl
      · exact (ha1 p1.end_mem_support).elim
      · rfl
      · exact (ha1 p1.start_mem_support).elim
    subst hax₀
    rcases hp1_supp b hb1 with rfl | rfl | hbM
    · exact .inr (by simp [p2])
    · exact .inr (by simp [p2, Sym2.eq_swap])
    · exact ((hx₀M b hbM).2 hadj).elim
  · exact .inr (hp2_cl.mem_edges (ha.resolve_left ha1) (hb.resolve_left hb1) hadj)

end AuxiliaryHelpers

section ClusterBipartite

variable {V : Type*}

/-- Nodes of the auxiliary bipartite graph `B` in Section 4: left nodes are clusters of `S₁`,
right nodes are clusters of `S₂`. -/
abbrev ClusterBipartiteNode (H : SimpleGraph V) (S₁ S₂ : Finset V) : Type _ :=
  {C : Finset V // C ∈ clustersOf H S₁} ⊕ {C : Finset V // C ∈ clustersOf H S₂}

/-- Underlying vertex set of a node in the auxiliary bipartite graph `B`. -/
def ClusterBipartiteNode.verts {H : SimpleGraph V} {S₁ S₂ : Finset V} :
    ClusterBipartiteNode H S₁ S₂ → Finset V
  | .inl c => c.1
  | .inr c => c.1

/-- Auxiliary bipartite graph `B` (Section 4): two nodes on opposite sides are adjacent iff there
is at least one edge of `H` between their corresponding clusters. -/
def clusterBipartiteGraph (H : SimpleGraph V) (S₁ S₂ : Finset V) :
    SimpleGraph (ClusterBipartiteNode H S₁ S₂) where
  Adj x y := match x, y with
    | .inl c₁, .inr c₂ => ∃ u ∈ c₁.1, ∃ v ∈ c₂.1, H.Adj u v
    | .inr c₂, .inl c₁ => ∃ u ∈ c₁.1, ∃ v ∈ c₂.1, H.Adj u v
    | _, _ => False
  symm := ⟨by
    rintro (c₁ | c₂) (d₁ | d₂) h
    · exact False.elim h
    · exact h
    · exact h
    · exact False.elim h⟩
  loopless := ⟨by rintro (c₁ | c₂) h <;> exact h⟩

theorem clusterBipartiteGraph_adj_inl_inr {H : SimpleGraph V} {S₁ S₂ : Finset V}
    {c₁ : {C // C ∈ clustersOf H S₁}} {c₂ : {C // C ∈ clustersOf H S₂}} :
    (clusterBipartiteGraph H S₁ S₂).Adj (.inl c₁) (.inr c₂) ↔
      ∃ u ∈ c₁.1, ∃ v ∈ c₂.1, H.Adj u v :=
  Iff.rfl

theorem clusterBipartiteGraph_adj_inr_inl {H : SimpleGraph V} {S₁ S₂ : Finset V}
    {c₂ : {C // C ∈ clustersOf H S₂}} {c₁ : {C // C ∈ clustersOf H S₁}} :
    (clusterBipartiteGraph H S₁ S₂).Adj (.inr c₂) (.inl c₁) ↔
      ∃ u ∈ c₁.1, ∃ v ∈ c₂.1, H.Adj u v :=
  Iff.rfl

variable [Fintype V] [DecidableEq V]

/-- Equation (4) (`main.tex:476-482`): in a connected graph `H` with `V(H) = S₁ ∪ S₂` and
incomparable distinguished clusters `A₁, A₂`, no clique appears as a cluster in both `S₁` and
`S₂`. -/
theorem no_common_cluster {H : SimpleGraph V} (hconn : H.Connected)
    {A₁ A₂ S₁ S₂ : Finset V} (hcov : S₁ ∪ S₂ = Finset.univ)
    (_h12 : ¬ A₁ ⊆ A₂) (h21 : ¬ A₂ ⊆ A₁)
    (_hS₁ : IsClusterSolution H S₁) (_hS₂ : IsClusterSolution H S₂)
    (hA₁ : IsClusterOf H S₁ A₁) (_hA₂ : IsClusterOf H S₂ A₂)
    {C : Finset V} (hC₁ : IsClusterOf H S₁ C) (hC₂ : IsClusterOf H S₂ C) : False := by
  have hne_univ : C ≠ Finset.univ := by
    intro hCu
    have hCA₁ : C = A₁ := by
      by_contra hne
      obtain ⟨a, ha⟩ := hA₁.nonempty
      exact Finset.disjoint_left.mp (hC₁.disjoint_of_ne hA₁ hne) (hCu ▸ Finset.mem_univ a) ha
    exact h21 fun v _ ↦ hCA₁ ▸ hCu ▸ Finset.mem_univ v
  obtain ⟨y, hy⟩ : ∃ y : V, y ∉ C := by
    by_contra h
    push Not at h
    exact hne_univ (Finset.eq_univ_of_forall h)
  obtain ⟨x, hx⟩ := hC₁.nonempty
  obtain ⟨p⟩ := hconn x y
  obtain ⟨u, v, huC, hvC, hadj⟩ := exists_boundary_adj_of_walk (S := (C : Set V)) p hx hy
  have hv_mem : v ∈ S₁ ∪ S₂ := hcov ▸ Finset.mem_univ v
  rcases Finset.mem_union.mp hv_mem with hv₁ | hv₂
  · exact hvC (hC₁.closed u huC v hv₁ hadj)
  · exact hvC (hC₂.closed u huC v hv₂ hadj)

/-- Non-adjacency characterization (`main.tex:489-491`): two distinct nodes of `B` are nonadjacent
in `B` if and only if their clusters are disjoint and have no edges between them in `H`. -/
theorem not_adj_clusterBipartiteGraph_iff {H : SimpleGraph V} (hconn : H.Connected)
    {A₁ A₂ S₁ S₂ : Finset V} (hcov : S₁ ∪ S₂ = Finset.univ)
    (h12 : ¬ A₁ ⊆ A₂) (h21 : ¬ A₂ ⊆ A₁)
    (hS₁ : IsClusterSolution H S₁) (hS₂ : IsClusterSolution H S₂)
    (hA₁ : IsClusterOf H S₁ A₁) (hA₂ : IsClusterOf H S₂ A₂)
    {x y : ClusterBipartiteNode H S₁ S₂} (hne : x ≠ y) :
    ¬ (clusterBipartiteGraph H S₁ S₂).Adj x y ↔
      Disjoint x.verts y.verts ∧ ∀ u ∈ x.verts, ∀ v ∈ y.verts, ¬ H.Adj u v := by
  constructor
  · intro hnadj
    cases x with
    | inl c₁ =>
      cases y with
      | inl d₁ =>
        have hcd : c₁.1 ≠ d₁.1 := fun h ↦ hne (congrArg Sum.inl (Subtype.ext h))
        have hc₁ := (mem_clustersOf_iff hS₁).mp c₁.2
        have hd₁ := (mem_clustersOf_iff hS₁).mp d₁.2
        exact ⟨hc₁.disjoint_of_ne hd₁ hcd, fun u hu v hv ↦ hc₁.no_adj_of_ne hd₁ hcd hu hv⟩
      | inr c₂ =>
        have hno : ∀ u ∈ c₁.1, ∀ v ∈ c₂.1, ¬ H.Adj u v := fun u hu v hv hadj ↦
          hnadj ⟨u, hu, v, hv, hadj⟩
        refine ⟨Finset.disjoint_left.mpr fun z hz₁ hz₂ ↦ ?_, hno⟩
        have hc₁ := (mem_clustersOf_iff hS₁).mp c₁.2
        have hc₂ := (mem_clustersOf_iff hS₂).mp c₂.2
        have hne_set : c₁.1 ≠ c₂.1 := fun h ↦
          no_common_cluster hconn hcov h12 h21 hS₁ hS₂ hA₁ hA₂ hc₁ (h ▸ hc₂)
        by_cases hsub : c₁.1 ⊆ c₂.1
        · have hssub : c₁.1 ⊂ c₂.1 := ssubset_iff_subset_ne.mpr ⟨hsub, hne_set⟩
          obtain ⟨w, hw₂, hw₁⟩ := Finset.exists_of_ssubset hssub
          have hzw : z ≠ w := fun h ↦ hw₁ (h ▸ hz₁)
          exact hno z hz₁ w hw₂ (hc₂.isClique hz₂ hw₂ hzw)
        · obtain ⟨w, hw₁, hw₂⟩ := Finset.not_subset.mp hsub
          have hwz : w ≠ z := fun h ↦ hw₂ (h ▸ hz₂)
          exact hno w hw₁ z hz₂ (hc₁.isClique hw₁ hz₁ hwz)
    | inr c₂ =>
      cases y with
      | inl c₁ =>
        have hno : ∀ u ∈ c₂.1, ∀ v ∈ c₁.1, ¬ H.Adj u v := fun u hu v hv hadj ↦
          hnadj ⟨v, hv, u, hu, hadj.symm⟩
        refine ⟨Finset.disjoint_left.mpr fun z hz₂ hz₁ ↦ ?_, hno⟩
        have hc₁ := (mem_clustersOf_iff hS₁).mp c₁.2
        have hc₂ := (mem_clustersOf_iff hS₂).mp c₂.2
        have hne_set : c₁.1 ≠ c₂.1 := fun h ↦
          no_common_cluster hconn hcov h12 h21 hS₁ hS₂ hA₁ hA₂ hc₁ (h ▸ hc₂)
        by_cases hsub : c₁.1 ⊆ c₂.1
        · have hssub : c₁.1 ⊂ c₂.1 := ssubset_iff_subset_ne.mpr ⟨hsub, hne_set⟩
          obtain ⟨w, hw₂, hw₁⟩ := Finset.exists_of_ssubset hssub
          have hzw : z ≠ w := fun h ↦ hw₁ (h ▸ hz₁)
          exact hno w hw₂ z hz₁ (hc₂.isClique hw₂ hz₂ hzw.symm)
        · obtain ⟨w, hw₁, hw₂⟩ := Finset.not_subset.mp hsub
          have hwz : w ≠ z := fun h ↦ hw₂ (h ▸ hz₂)
          exact hno z hz₂ w hw₁ (hc₁.isClique hz₁ hw₁ hwz.symm)
      | inr d₂ =>
        have hcd : c₂.1 ≠ d₂.1 := fun h ↦ hne (congrArg Sum.inr (Subtype.ext h))
        have hc₂ := (mem_clustersOf_iff hS₂).mp c₂.2
        have hd₂ := (mem_clustersOf_iff hS₂).mp d₂.2
        exact ⟨hc₂.disjoint_of_ne hd₂ hcd, fun u hu v hv ↦ hc₂.no_adj_of_ne hd₂ hcd hu hv⟩
  · rintro ⟨_, hno⟩ hadj
    cases x with
    | inl c₁ =>
      cases y with
      | inl d₁ => exact hadj
      | inr c₂ =>
        obtain ⟨u, hu, v, hv, huv⟩ := hadj
        exact hno u hu v hv huv
    | inr c₂ =>
      cases y with
      | inl c₁ =>
        obtain ⟨u, hu, v, hv, huv⟩ := hadj
        exact hno v hv u hu huv.symm
      | inr d₂ => exact hadj

/-- Connectivity of the auxiliary bipartite graph `B` (`main.tex:493-502`). -/
theorem clusterBipartiteGraph_connected {H : SimpleGraph V} (hconn : H.Connected)
    {A₁ A₂ S₁ S₂ : Finset V} (hcov : S₁ ∪ S₂ = Finset.univ)
    (h12 : ¬ A₁ ⊆ A₂) (h21 : ¬ A₂ ⊆ A₁)
    (hS₁ : IsClusterSolution H S₁) (hS₂ : IsClusterSolution H S₂)
    (hA₁ : IsClusterOf H S₁ A₁) (hA₂ : IsClusterOf H S₂ A₂) :
    (clusterBipartiteGraph H S₁ S₂).Connected := by
  let B := clusterBipartiteGraph H S₁ S₂
  have hA₁mem : A₁ ∈ clustersOf H S₁ := (mem_clustersOf_iff hS₁).mpr hA₁
  let root : ClusterBipartiteNode H S₁ S₂ := .inl ⟨A₁, hA₁mem⟩
  have : Nonempty (ClusterBipartiteNode H S₁ S₂) := ⟨root⟩
  refine Connected.mk (fun x y ↦ ?_)
  suffices hreach : ∀ z : ClusterBipartiteNode H S₁ S₂, B.Reachable root z by
    exact (hreach x).symm.trans (hreach y)
  intro z
  by_contra hnr
  let U : Set V := {v : V | ∃ w : ClusterBipartiteNode H S₁ S₂, ¬ B.Reachable root w ∧ v ∈ w.verts}
  obtain ⟨v_z, hv_z⟩ : z.verts.Nonempty := by
    cases z with
    | inl c₁ => exact ((mem_clustersOf_iff hS₁).mp c₁.2).nonempty
    | inr c₂ => exact ((mem_clustersOf_iff hS₂).mp c₂.2).nonempty
  have hvz_U : v_z ∈ U := ⟨z, hnr, hv_z⟩
  obtain ⟨a₁, ha₁⟩ := hA₁.nonempty
  have ha₁_notU : a₁ ∉ U := by
    rintro ⟨w, hwnr, ha₁w⟩
    have hneq : root ≠ w := fun h ↦ hwnr (h ▸ Reachable.refl root)
    have hadj : B.Adj root w := by
      by_contra hnadj
      have hdisj := (not_adj_clusterBipartiteGraph_iff hconn hcov h12 h21 hS₁ hS₂ hA₁ hA₂ hneq).mp
        hnadj
      exact Finset.disjoint_left.mp hdisj.1 ha₁ ha₁w
    exact hwnr hadj.reachable
  obtain ⟨p⟩ := hconn v_z a₁
  obtain ⟨u, v, huU, hvU, huv⟩ := exists_boundary_adj_of_walk (S := U) p hvz_U ha₁_notU
  obtain ⟨wu, hwunr, huw⟩ := huU
  have hv_mem : v ∈ S₁ ∪ S₂ := hcov ▸ Finset.mem_univ v
  have hex_wv : ∃ wv : ClusterBipartiteNode H S₁ S₂, v ∈ wv.verts ∧ B.Adj wu wv := by
    cases wu with
    | inl c₁ =>
      have hc₁ := (mem_clustersOf_iff hS₁).mp c₁.2
      have hv₂ : v ∈ S₂ := by
        rcases Finset.mem_union.mp hv_mem with hv₁ | hv₂
        · exact (hvU ⟨.inl c₁, hwunr, hc₁.closed u huw v hv₁ huv⟩).elim
        · exact hv₂
      let C₂ := clusterContaining H S₂ v
      have hC₂mem : C₂ ∈ clustersOf H S₂ :=
        (mem_clustersOf_iff hS₂).mpr (isClusterOf_clusterContaining hS₂ hv₂)
      have hvC₂ : v ∈ C₂ := mem_clusterContaining.mpr ⟨hv₂, .inl rfl⟩
      exact ⟨.inr ⟨C₂, hC₂mem⟩, hvC₂, ⟨u, huw, v, hvC₂, huv⟩⟩
    | inr c₂ =>
      have hc₂ := (mem_clustersOf_iff hS₂).mp c₂.2
      have hv₁ : v ∈ S₁ := by
        rcases Finset.mem_union.mp hv_mem with hv₁ | hv₂
        · exact hv₁
        · exact (hvU ⟨.inr c₂, hwunr, hc₂.closed u huw v hv₂ huv⟩).elim
      let C₁ := clusterContaining H S₁ v
      have hC₁mem : C₁ ∈ clustersOf H S₁ :=
        (mem_clustersOf_iff hS₁).mpr (isClusterOf_clusterContaining hS₁ hv₁)
      have hvC₁ : v ∈ C₁ := mem_clusterContaining.mpr ⟨hv₁, .inl rfl⟩
      exact ⟨.inl ⟨C₁, hC₁mem⟩, hvC₁, ⟨v, hvC₁, u, huw, huv.symm⟩⟩
  obtain ⟨wv, hvwv, hadj⟩ := hex_wv
  have hwvnr : ¬ B.Reachable root wv := fun hr ↦ hwunr (hr.trans hadj.symm.reachable)
  exact hvU ⟨wv, hwvnr, hvwv⟩

/-- Equation (1) (`main.tex:506-545`): the edge `A₁A₂` is a bridge of `B`, i.e. deleting the edge
`A₁A₂` from `B` disconnects `A₁` from `A₂`. -/
theorem clusterBipartiteGraph_bridge {H : SimpleGraph V} (hH : H.IsChordal) (hconn : H.Connected)
    {K A₁ A₂ S₁ S₂ : Finset V} (hK : H.IsClique (K : Set V))
    (hA₁K : A₁ ⊆ K) (hA₂K : A₂ ⊆ K) (hcov : S₁ ∪ S₂ = Finset.univ)
    (h12 : ¬ A₁ ⊆ A₂) (h21 : ¬ A₂ ⊆ A₁)
    (hS₁ : IsClusterSolution H S₁) (hS₂ : IsClusterSolution H S₂)
    (hA₁ : IsClusterOf H S₁ A₁) (hA₂ : IsClusterOf H S₂ A₂) :
    let a₁ : ClusterBipartiteNode H S₁ S₂ := .inl ⟨A₁, (mem_clustersOf_iff hS₁).mpr hA₁⟩
    let a₂ : ClusterBipartiteNode H S₁ S₂ := .inr ⟨A₂, (mem_clustersOf_iff hS₂).mpr hA₂⟩
    ¬ ((clusterBipartiteGraph H S₁ S₂).deleteEdges {s(a₁, a₂)}).Reachable a₁ a₂ := by
  classical
  intro a₁ a₂ hreach
  let B := clusterBipartiteGraph H S₁ S₂
  let B' := B.deleteEdges {s(a₁, a₂)}
  have hreach' : B'.Reachable a₂ a₁ := hreach.symm
  let P : ℕ → Prop := fun n ↦ ∃ p : B'.Walk a₂ a₁, p.length = n
  have hP0 : ∃ n, P n := let ⟨p⟩ := hreach'; ⟨p.length, p, rfl⟩
  obtain ⟨p, hplen⟩ : P (Nat.find hP0) := Nat.find_spec hP0
  have hmin : ∀ q : B'.Walk a₂ a₁, p.length ≤ q.length :=
    fun q ↦ hplen ▸ Nat.find_min' hP0 ⟨q, rfl⟩
  have hp_path : p.IsPath := p.bypass_eq_self_iff_isPath.mp (p.length_le_bypass_length_iff.mp
    (hmin p.bypass))
  set k := p.length
  have hk_ne0 : k ≠ 0 := by
    intro hk0
    have h0 : p.getVert 0 = p.getVert k := by rw [hk0]
    rw [Walk.getVert_zero, Walk.getVert_length] at h0
    exact Sum.inr_ne_inl h0
  have hk_ne1 : k ≠ 1 := by
    intro hk1
    have hadj : B'.Adj (p.getVert 0) (p.getVert 1) := p.adj_getVert_succ (by omega)
    rw [Walk.getVert_zero, show p.getVert 1 = a₁ from hk1 ▸ p.getVert_length] at hadj
    exact hadj.2 (by simp [Sym2.eq_swap])
  -- Bipartite parity along p: even indices are `.inr` (in `S₂`), odd indices are `.inl` (in `S₁`).
  have hparity : ∀ i ≤ k,
      (Even i → (p.getVert i).isRight = true) ∧ (Odd i → (p.getVert i).isLeft = true) := by
    intro i hi
    induction i with
    | zero =>
      refine ⟨fun _ ↦ by simp [Walk.getVert_zero, a₂], fun ho ↦ by simp at ho⟩
    | succ i ih =>
      have hadj : B.Adj (p.getVert i) (p.getVert (i + 1)) :=
        (p.adj_getVert_succ (by omega)).1
      have hprev := ih (by omega)
      constructor
      · intro hev
        have hodd : Odd i := Nat.not_even_iff_odd.mp (Nat.even_add_one.mp hev)
        have hL := hprev.2 hodd
        cases hu : p.getVert i <;> cases hv : p.getVert (i + 1)
        · rw [hu, hv] at hadj; exact False.elim hadj
        · rfl
        · rw [hu] at hL; simp at hL
        · rw [hu] at hL; simp at hL
      · intro hodd
        have hev : Even i := Nat.not_odd_iff_even.mp (Nat.odd_add_one.mp hodd)
        have hR := hprev.1 hev
        cases hu : p.getVert i <;> cases hv : p.getVert (i + 1)
        · rw [hu] at hR; simp at hR
        · rw [hu] at hR; simp at hR
        · rfl
        · rw [hu, hv] at hadj; exact False.elim hadj
  have hk_odd : Odd k := by
    rcases Nat.even_or_odd k with hev | hodd
    · have hR := (hparity k le_rfl).1 hev
      rw [Walk.getVert_length] at hR
      simp [a₁] at hR
    · exact hodd
  have hk_ge3 : 3 ≤ k := by
    obtain ⟨m, hm⟩ := hk_odd
    omega
  -- No non-consecutive chords in `B` except `(0, k)`.
  have hget_inj : ∀ {i j : ℕ}, i ≤ k → j ≤ k → p.getVert i = p.getVert j → i = j := by
    intro i j hi hj heq
    have hnodup : p.support.Nodup := hp_path.support_nodup
    have hlen_supp : p.support.length = k + 1 := Walk.length_support p
    have hi' : i < p.support.length := by omega
    have hj' : j < p.support.length := by omega
    have hget : p.support[i] = p.support[j] := by
      rw [← Walk.getVert_eq_support_getElem p hi, ← Walk.getVert_eq_support_getElem p hj]
      exact heq
    exact (List.Nodup.getElem_inj_iff hnodup).mp hget
  have hno_chord : ∀ {i j : ℕ}, i < j → j ≤ k → j ≠ i + 1 → ¬ (i = 0 ∧ j = k) →
      ¬ B.Adj (p.getVert i) (p.getVert j) := by
    intro i j hij hjk hstep hnot0k hadj
    have hne_edge : s(p.getVert i, p.getVert j) ∉ ({s(a₁, a₂)} : Set _) := by
      rw [Set.mem_singleton_iff]
      intro heq
      rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have hi_k : i = k := hget_inj (by omega) le_rfl (h1.trans p.getVert_length.symm)
        omega
      · have hi_0 : i = 0 := hget_inj (by omega) (Nat.zero_le k) (h1.trans p.getVert_zero.symm)
        have hj_k : j = k := hget_inj hjk le_rfl (h2.trans p.getVert_length.symm)
        exact hnot0k ⟨hi_0, hj_k⟩
    have hadj' : B'.Adj (p.getVert i) (p.getVert j) :=
      deleteEdges_adj.mpr ⟨hadj, hne_edge⟩
    let q : B'.Walk a₂ a₁ :=
      (p.take i).append (Walk.cons hadj' (p.drop j))
    have hq_len : q.length < k := by
      simp only [q, Walk.length_append, Walk.length_cons, Walk.take_length, Walk.drop_length]
      omega
    exact absurd (hmin q) (by omega)
  -- Non-consecutive clusters are disjoint and have no edges between them in `H`.
  have hdisj_no_adj : ∀ {i j : ℕ}, i < j → j ≤ k → j ≠ i + 1 → ¬ (i = 0 ∧ j = k) →
      Disjoint (p.getVert i).verts (p.getVert j).verts ∧
        ∀ u ∈ (p.getVert i).verts, ∀ v ∈ (p.getVert j).verts, ¬ H.Adj u v := by
    intro i j hij hjk hstep hnot0k
    have hne : p.getVert i ≠ p.getVert j := fun heq ↦ by
      have := hget_inj (by omega) hjk heq; omega
    exact (not_adj_clusterBipartiteGraph_iff hconn hcov h12 h21 hS₁ hS₂ hA₁ hA₂ hne).mp
      (hno_chord hij hjk hstep hnot0k)
  -- Each cluster along `p` is a clique of `H`.
  have hclique : ∀ i ≤ k, H.IsClique ((p.getVert i).verts : Set V) := by
    intro i _
    cases hu : p.getVert i with
    | inl c₁ => exact ((mem_clustersOf_iff hS₁).mp c₁.2).isClique
    | inr c₂ => exact ((mem_clustersOf_iff hS₂).mp c₂.2).isClique
  -- For each step `i < k`, extract an `H`-edge between `C_i` and `C_{i+1}`.
  have hex_edge : ∀ i (hi : i < k),
      ∃ u ∈ (p.getVert i).verts, ∃ v ∈ (p.getVert (i + 1)).verts, H.Adj u v := by
    intro i hi
    have hadj : B.Adj (p.getVert i) (p.getVert (i + 1)) := (p.adj_getVert_succ hi).1
    cases hu : p.getVert i with
    | inl c₁ =>
      cases hv : p.getVert (i + 1) with
      | inl d₁ => rw [hu, hv] at hadj; exact False.elim hadj
      | inr c₂ => rw [hu, hv] at hadj; exact hadj
    | inr c₂ =>
      cases hv : p.getVert (i + 1) with
      | inl c₁ =>
        rw [hu, hv] at hadj
        obtain ⟨v, hv₁, u, hu₂, hvu⟩ := hadj
        exact ⟨u, hu₂, v, hv₁, hvu.symm⟩
      | inr d₂ => rw [hu, hv] at hadj; exact False.elim hadj
  choose xp hxp_mem xm hxm_mem hxp_adj using hex_edge
  let x₀ : V := xp 0 (by omega)
  let vend : V := xm (k - 1) (by omega)
  have hx₀_A₂ : x₀ ∈ A₂ := by
    have := hxp_mem 0 (by omega)
    simpa [Walk.getVert_zero, a₂, ClusterBipartiteNode.verts] using this
  have hvend_A₁ : vend ∈ A₁ := by
    have := hxm_mem (k - 1) (by omega)
    have hidx : k - 1 + 1 = k := by omega
    rw [hidx, Walk.getVert_length] at this
    simpa [a₁, ClusterBipartiteNode.verts] using this
  have hx₀_notA₁ : x₀ ∉ A₁ := by
    intro hx₀A₁
    have h1k := hdisj_no_adj (i := 1) (j := k) (by omega) le_rfl (by omega) (by omega)
    have hx1 : xm 0 (by omega) ∈ (p.getVert 1).verts := hxm_mem 0 (by omega)
    have hx₀_k : x₀ ∈ (p.getVert k).verts := by
      rw [Walk.getVert_length]; simpa [a₁, ClusterBipartiteNode.verts] using hx₀A₁
    exact h1k.2 (xm 0 (by omega)) hx1 x₀ hx₀_k (hxp_adj 0 (by omega)).symm
  have hx₀_ne_vend : x₀ ≠ vend := fun h ↦ hx₀_notA₁ (h ▸ hvend_A₁)
  have hx₀_adj_vend : H.Adj x₀ vend := hK (hA₂K hx₀_A₂) (hA₁K hvend_A₁) hx₀_ne_vend
  -- Build walk from `xp i` to `vend` using vertices in `{xp i} ∪ ⋃_{j = i+1}^{k-1} C_j ∪ {vend}`.
  let tailSet : ℕ → Set V := fun s ↦ ⋃ j, ⋃ (_ : s ≤ j ∧ j < k), ((p.getVert j).verts : Set V)
  have hwalk_tail : ∀ i (hi : 1 ≤ i) (hlt : i < k),
      ∃ q : H.Walk (xp i hlt) vend,
        ∀ z ∈ q.support, z = xp i hlt ∨ z = vend ∨ z ∈ tailSet (i + 1) := by
    intro i hi hlt
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (show i + 1 ≤ k by omega)
    induction d generalizing i with
    | zero =>
      have hik : i = k - 1 := by omega
      subst hik
      refine ⟨Walk.cons (hxp_adj (k - 1) hlt) .nil, fun z hz ↦ ?_⟩
      simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
        or_false] at hz
      rcases hz with rfl | rfl
      · exact .inl rfl
      · exact .inr (.inl rfl)
    | succ d ih =>
      have hi1_lt : i + 1 < k := by omega
      obtain ⟨q, hq⟩ := ih (i + 1) (by omega) hi1_lt (by omega)
      have hxm_in : xm i hlt ∈ tailSet (i + 1) :=
        Set.mem_iUnion.mpr ⟨i + 1, Set.mem_iUnion.mpr ⟨⟨le_rfl, hi1_lt⟩, hxm_mem i hlt⟩⟩
      have hxp1_in : xp (i + 1) hi1_lt ∈ tailSet (i + 1) :=
        Set.mem_iUnion.mpr ⟨i + 1, Set.mem_iUnion.mpr ⟨⟨le_rfl, hi1_lt⟩, hxp_mem (i + 1) hi1_lt⟩⟩
      have hsub : tailSet (i + 2) ⊆ tailSet (i + 1) := by
        intro z hz
        obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hz
        obtain ⟨⟨h1, h2⟩, hzj⟩ := Set.mem_iUnion.mp hj
        exact Set.mem_iUnion.mpr ⟨j, Set.mem_iUnion.mpr ⟨⟨by omega, h2⟩, hzj⟩⟩
      by_cases heq : xm i hlt = xp (i + 1) hi1_lt
      · refine ⟨Walk.cons (heq ▸ hxp_adj i hlt) q, fun z hz ↦ ?_⟩
        rw [Walk.support_cons, List.mem_cons] at hz
        rcases hz with rfl | hz'
        · exact .inl rfl
        · rcases hq z hz' with rfl | rfl | hzT
          · exact .inr (.inr hxp1_in)
          · exact .inr (.inl rfl)
          · exact .inr (.inr (hsub hzT))
      · have hcl : H.Adj (xm i hlt) (xp (i + 1) hi1_lt) :=
          hclique (i + 1) (by omega) (hxm_mem i hlt) (hxp_mem (i + 1) hi1_lt) heq
        refine ⟨Walk.cons (hxp_adj i hlt) (Walk.cons hcl q), fun z hz ↦ ?_⟩
        rw [Walk.support_cons, Walk.support_cons, List.mem_cons, List.mem_cons] at hz
        rcases hz with rfl | rfl | hz'
        · exact .inl rfl
        · exact .inr (.inr hxm_in)
        · rcases hq z hz' with rfl | rfl | hzT
          · exact .inr (.inr hxp1_in)
          · exact .inr (.inl rfl)
          · exact .inr (.inr (hsub hzT))
  have hx₀_tailSet : ∀ z ∈ tailSet 2, z ≠ x₀ ∧ ¬ H.Adj x₀ z := by
    intro z hz
    obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hz
    obtain ⟨⟨hj2, hjk⟩, hzj⟩ := Set.mem_iUnion.mp hj
    have h0j := hdisj_no_adj (i := 0) (j := j) (by omega) (by omega) (by omega) (by omega)
    have hx₀0 : x₀ ∈ (p.getVert 0).verts := hxp_mem 0 (by omega)
    exact ⟨fun heq ↦ Finset.disjoint_left.mp h0j.1 hx₀0 (heq ▸ hzj), h0j.2 x₀ hx₀0 z hzj⟩
  have hC1_Ck := hdisj_no_adj (i := 1) (j := k) (by omega) le_rfl (by omega) (by omega)
  have hvend_k : vend ∈ (p.getVert k).verts := by
    have hidx : k - 1 + 1 = k := by omega
    simpa [hidx] using hxm_mem (k - 1) (by omega)
  obtain ⟨q1, hq1⟩ := hwalk_tail 1 le_rfl (by omega)
  by_cases hadj_x0_xp1 : H.Adj x₀ (xp 1 (by omega))
  · -- Case 1: `x₀` is adjacent to `x₁⁺`.
    have hxp1_1 : xp 1 (by omega) ∈ (p.getVert 1).verts := hxp_mem 1 (by omega)
    have hu_ne_v : xp 1 (by omega) ≠ vend := fun h ↦
      Finset.disjoint_left.mp hC1_Ck.1 hxp1_1 (h ▸ hvend_k)
    have hu_nadj_v : ¬ H.Adj (xp 1 (by omega)) vend := hC1_Ck.2 _ hxp1_1 _ hvend_k
    exact false_of_chordal_of_apex_walk hH hu_ne_v hu_nadj_v hadj_x0_xp1 hx₀_adj_vend
      hx₀_tailSet ⟨q1, hq1⟩
  · -- Case 2: `x₀` is not adjacent to `x₁⁺`.
    have hxm1_1 : xm 0 (by omega) ∈ (p.getVert 1).verts := hxm_mem 0 (by omega)
    have hxp1_1 : xp 1 (by omega) ∈ (p.getVert 1).verts := hxp_mem 1 (by omega)
    have hxm1_ne_xp1 : xm 0 (by omega) ≠ xp 1 (by omega) := fun h ↦
      hadj_x0_xp1 (h ▸ hxp_adj 0 (by omega))
    have hxm1_adj_xp1 : H.Adj (xm 0 (by omega)) (xp 1 (by omega)) :=
      hclique 1 (by omega) hxm1_1 hxp1_1 hxm1_ne_xp1
    have hu_ne_v : xm 0 (by omega) ≠ vend := fun h ↦
      Finset.disjoint_left.mp hC1_Ck.1 hxm1_1 (h ▸ hvend_k)
    have hu_nadj_v : ¬ H.Adj (xm 0 (by omega)) vend := hC1_Ck.2 _ hxm1_1 _ hvend_k
    let M : Set V := insert (xp 1 (by omega)) (tailSet 2)
    have hx₀_M : ∀ z ∈ M, z ≠ x₀ ∧ ¬ H.Adj x₀ z := by
      intro z hz
      rcases Set.mem_insert_iff.mp hz with rfl | hzT
      · refine ⟨fun heq ↦ ?_, hadj_x0_xp1⟩
        have h02 := hdisj_no_adj (i := 0) (j := 2) (by omega) (by omega) (by omega) (by omega)
        exact h02.2 x₀ (hxp_mem 0 (by omega)) (xm 1 (by omega)) (hxm_mem 1 (by omega))
          (heq ▸ hxp_adj 1 (by omega))
      · exact hx₀_tailSet z hzT
    refine false_of_chordal_of_apex_walk hH hu_ne_v hu_nadj_v (hxp_adj 0 (by omega)) hx₀_adj_vend
      hx₀_M ⟨Walk.cons hxm1_adj_xp1 q1, fun z hz ↦ ?_⟩
    rw [Walk.support_cons, List.mem_cons] at hz
    rcases hz with rfl | hz'
    · exact .inl rfl
    · rcases hq1 z hz' with rfl | rfl | hzT
      · exact .inr (.inr (Set.mem_insert _ _))
      · exact .inr (.inl rfl)
      · exact .inr (.inr (Set.mem_insert_of_mem _ hzT))

end ClusterBipartite

section SupermodularityProof

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Core connected case of Theorem 1.2: construct `S_cup` and `S_cap` with clusters `A₁ ∪ A₂` and
`A₁ ∩ A₂` whose total weight equals `w(S₁) + w(S₂)`. -/
private lemma supermodular_connected_core {H : SimpleGraph V} (hH : H.IsChordal)
    (hconn : H.Connected) (w : V → ℚ) {K A₁ A₂ S₁ S₂ : Finset V}
    (hK : H.IsClique (K : Set V)) (hA₁K : A₁ ⊆ K) (hA₂K : A₂ ⊆ K)
    (hcov : S₁ ∪ S₂ = Finset.univ) (h12 : ¬ A₁ ⊆ A₂) (h21 : ¬ A₂ ⊆ A₁)
    (hS₁w : IsClusterSolutionWith H A₁ S₁) (hS₂w : IsClusterSolutionWith H A₂ S₂) :
    ∃ S_cup S_cap : Finset V,
      IsClusterSolutionWith H (A₁ ∪ A₂) S_cup ∧
      IsClusterSolutionWith H (A₁ ∩ A₂) S_cap ∧
      setWeight w S_cup + setWeight w S_cap = setWeight w S₁ + setWeight w S₂ := by
  classical
  have hA₁_ne : A₁.Nonempty := by
    obtain ⟨x, hx₁, _⟩ := Finset.not_subset.mp h12; exact ⟨x, hx₁⟩
  have hA₂_ne : A₂.Nonempty := by
    obtain ⟨x, hx₂, _⟩ := Finset.not_subset.mp h21; exact ⟨x, hx₂⟩
  have hA₁_cl : H.IsClique (A₁ : Set V) := hK.subset (Finset.coe_subset.mpr hA₁K)
  have hA₂_cl : H.IsClique (A₂ : Set V) := hK.subset (Finset.coe_subset.mpr hA₂K)
  have hA₁ : IsClusterOf H S₁ A₁ :=
    ((isClusterSolutionWith_iff_isClusterOf hA₁_cl hA₁_ne).mp hS₁w).2
  have hA₂ : IsClusterOf H S₂ A₂ :=
    ((isClusterSolutionWith_iff_isClusterOf hA₂_cl hA₂_ne).mp hS₂w).2
  have hS₁ := hS₁w.isClusterSolution
  have hS₂ := hS₂w.isClusterSolution
  let B := clusterBipartiteGraph H S₁ S₂
  let a₁ : ClusterBipartiteNode H S₁ S₂ := .inl ⟨A₁, (mem_clustersOf_iff hS₁).mpr hA₁⟩
  let a₂ : ClusterBipartiteNode H S₁ S₂ := .inr ⟨A₂, (mem_clustersOf_iff hS₂).mpr hA₂⟩
  let B' := B.deleteEdges {s(a₁, a₂)}
  have hbridge : ¬ B'.Reachable a₁ a₂ :=
    clusterBipartiteGraph_bridge hH hconn hK hA₁K hA₂K hcov h12 h21 hS₁ hS₂ hA₁ hA₂
  let C₁_left : Finset (Finset V) := (clustersOf H S₁).filter fun C ↦
    ∃ hC : C ∈ clustersOf H S₁, B'.Reachable a₁ (.inl ⟨C, hC⟩)
  let C₂_left : Finset (Finset V) := (clustersOf H S₁).filter fun C ↦
    ∃ hC : C ∈ clustersOf H S₁, ¬ B'.Reachable a₁ (.inl ⟨C, hC⟩)
  let C₁_right : Finset (Finset V) := (clustersOf H S₂).filter fun C ↦
    ∃ hC : C ∈ clustersOf H S₂, B'.Reachable a₁ (.inr ⟨C, hC⟩)
  let C₂_right : Finset (Finset V) := (clustersOf H S₂).filter fun C ↦
    ∃ hC : C ∈ clustersOf H S₂, ¬ B'.Reachable a₁ (.inr ⟨C, hC⟩)
  have hA₁_in_C₁ : A₁ ∈ C₁_left := by
    simp only [C₁_left, Finset.mem_filter]
    exact ⟨(mem_clustersOf_iff hS₁).mpr hA₁, (mem_clustersOf_iff hS₁).mpr hA₁, Reachable.refl a₁⟩
  have hA₂_in_C₂ : A₂ ∈ C₂_right := by
    simp only [C₂_right, Finset.mem_filter]
    exact ⟨(mem_clustersOf_iff hS₂).mpr hA₂, (mem_clustersOf_iff hS₂).mpr hA₂, hbridge⟩
  have hA₁_not_C₂ : A₁ ∉ C₂_left := by
    simp only [C₂_left, Finset.mem_filter, not_and]
    rintro _ ⟨_, hnr⟩; exact hnr (Reachable.refl a₁)
  have hA₂_not_C₁ : A₂ ∉ C₁_right := by
    simp only [C₁_right, Finset.mem_filter, not_and]
    rintro _ ⟨_, hr⟩; exact hbridge hr
  -- Crossing edges in `B` between reachable and unreachable sets must be `s(a₁, a₂)`.
  have hcross_only_bridge : ∀ (x y : ClusterBipartiteNode H S₁ S₂),
      B'.Reachable a₁ x → ¬ B'.Reachable a₁ y → B.Adj x y → s(x, y) = s(a₁, a₂) := by
    intro x y hx hy hadj
    by_contra hne
    have hadj' : B'.Adj x y :=
      deleteEdges_adj.mpr ⟨hadj, fun hm ↦ hne (Set.mem_singleton_iff.mp hm)⟩
    exact hy (hx.trans hadj'.reachable)
  have hno_cross_cup : ∀ C₁ ∈ C₁_left, ∀ C₂ ∈ C₂_right, (C₁ ≠ A₁ ∨ C₂ ≠ A₂) →
      Disjoint C₁ C₂ ∧ ∀ u ∈ C₁, ∀ v ∈ C₂, ¬ H.Adj u v := by
    intro C₁ hC₁ C₂ hC₂ hne
    obtain ⟨hC₁m, _, hr₁⟩ := Finset.mem_filter.mp hC₁
    obtain ⟨hC₂m, _, hr₂⟩ := Finset.mem_filter.mp hC₂
    have hnadj : ¬ B.Adj (.inl ⟨C₁, hC₁m⟩) (.inr ⟨C₂, hC₂m⟩) := by
      intro hadj
      have heq := hcross_only_bridge _ _ hr₁ hr₂ hadj
      rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, _⟩
      · have h1' : C₁ = A₁ := congrArg Subtype.val (Sum.inl.inj h1)
        have h2' : C₂ = A₂ := congrArg Subtype.val (Sum.inr.inj h2)
        exact hne.elim (fun h ↦ h h1') (fun h ↦ h h2')
      · exact Sum.inl_ne_inr h1
    exact (not_adj_clusterBipartiteGraph_iff hconn hcov h12 h21 hS₁ hS₂ hA₁ hA₂
      Sum.inl_ne_inr).mp hnadj
  have hno_cross_cap : ∀ C₁ ∈ C₂_left, ∀ C₂ ∈ C₁_right,
      Disjoint C₁ C₂ ∧ ∀ u ∈ C₁, ∀ v ∈ C₂, ¬ H.Adj u v := by
    intro C₁ hC₁ C₂ hC₂
    obtain ⟨hC₁m, _, hr₁⟩ := Finset.mem_filter.mp hC₁
    obtain ⟨hC₂m, _, hr₂⟩ := Finset.mem_filter.mp hC₂
    have hnadj : ¬ B.Adj (.inl ⟨C₁, hC₁m⟩) (.inr ⟨C₂, hC₂m⟩) := by
      intro hadj
      have heq := hcross_only_bridge _ _ hr₂ hr₁ hadj.symm
      rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨h1, h2⟩
      · exact Sum.inr_ne_inl h1
      · have h1' : C₂ = A₂ := congrArg Subtype.val (Sum.inr.inj h1)
        exact hA₂_not_C₁ (h1' ▸ hC₂)
    exact (not_adj_clusterBipartiteGraph_iff hconn hcov h12 h21 hS₁ hS₂ hA₁ hA₂
      Sum.inl_ne_inr).mp hnadj
  -- Define `S_cup` and `S_cap`.
  let S_cup : Finset V := (C₁_left.biUnion id) ∪ (C₂_right.biUnion id)
  let S_cap : Finset V := (C₁_right.biUnion id) ∪ (C₂_left.biUnion id) ∪ (A₁ ∩ A₂)
  -- Helper: `C₁_left \ {A₁}` and `C₂_right \ {A₂}` are disjoint from `A₁ ∪ A₂` and have no edges to
  -- `A₁ ∪ A₂` or each other.
  let R₁ := C₁_left.erase A₁
  let R₂ := C₂_right.erase A₂
  have hS_cup_eq : S_cup = (A₁ ∪ A₂) ∪ R₁.biUnion id ∪ R₂.biUnion id := by
    ext v
    simp only [S_cup, R₁, R₂, Finset.mem_union, Finset.mem_biUnion, Finset.mem_erase, id_eq]
    constructor
    · rintro (⟨C, hC, hvC⟩ | ⟨C, hC, hvC⟩)
      · by_cases hCA : C = A₁
        · exact .inl (.inl (.inl (hCA ▸ hvC)))
        · exact .inl (.inr ⟨C, ⟨hCA, hC⟩, hvC⟩)
      · by_cases hCA : C = A₂
        · exact .inl (.inl (.inr (hCA ▸ hvC)))
        · exact .inr ⟨C, ⟨hCA, hC⟩, hvC⟩
    · rintro (((hv | hv) | ⟨C, ⟨_, hC⟩, hvC⟩) | ⟨C, ⟨_, hC⟩, hvC⟩)
      · exact .inl ⟨A₁, hA₁_in_C₁, hv⟩
      · exact .inr ⟨A₂, hA₂_in_C₂, hv⟩
      · exact .inl ⟨C, hC, hvC⟩
      · exact .inr ⟨C, hC, hvC⟩
  have hR₁_sol : IsClusterSolution H (R₁.biUnion id) := by
    refine isClusterSolution_biUnion_of_no_edges (fun C hC ↦ ?_) (fun C hC D hD hne u hu v hv ↦ ?_)
    · have hC₁ := (mem_clustersOf_iff hS₁).mp (Finset.mem_filter.mp (Finset.mem_of_mem_erase hC)).1
      exact IsClusterSolution.of_isClique hC₁.isClique
    · have hC₁ := (mem_clustersOf_iff hS₁).mp (Finset.mem_filter.mp (Finset.mem_of_mem_erase hC)).1
      have hD₁ := (mem_clustersOf_iff hS₁).mp (Finset.mem_filter.mp (Finset.mem_of_mem_erase hD)).1
      exact hC₁.no_adj_of_ne hD₁ hne hu hv
  have hR₂_sol : IsClusterSolution H (R₂.biUnion id) := by
    refine isClusterSolution_biUnion_of_no_edges (fun C hC ↦ ?_) (fun C hC D hD hne u hu v hv ↦ ?_)
    · have hC₂ := (mem_clustersOf_iff hS₂).mp (Finset.mem_filter.mp (Finset.mem_of_mem_erase hC)).1
      exact IsClusterSolution.of_isClique hC₂.isClique
    · have hC₂ := (mem_clustersOf_iff hS₂).mp (Finset.mem_filter.mp (Finset.mem_of_mem_erase hC)).1
      have hD₂ := (mem_clustersOf_iff hS₂).mp (Finset.mem_filter.mp (Finset.mem_of_mem_erase hD)).1
      exact hC₂.no_adj_of_ne hD₂ hne hu hv
  have hno_A_R₁ : ∀ u ∈ A₁ ∪ A₂, ∀ v ∈ R₁.biUnion id, ¬ H.Adj u v := by
    intro u hu v hv
    obtain ⟨C, hC, hvC⟩ := Finset.mem_biUnion.mp hv
    obtain ⟨hCne, hCmem⟩ := Finset.mem_erase.mp hC
    have hC₁ := (mem_clustersOf_iff hS₁).mp (Finset.mem_filter.mp hCmem).1
    rcases Finset.mem_union.mp hu with hu₁ | hu₂
    · exact hA₁.no_adj_of_ne hC₁ (Ne.symm hCne) hu₁ hvC
    · exact fun hadj ↦ (hno_cross_cup C hCmem A₂ hA₂_in_C₂ (.inl hCne)).2 v hvC u hu₂ hadj.symm
  have hno_A_R₂ : ∀ u ∈ A₁ ∪ A₂, ∀ v ∈ R₂.biUnion id, ¬ H.Adj u v := by
    intro u hu v hv
    obtain ⟨C, hC, hvC⟩ := Finset.mem_biUnion.mp hv
    obtain ⟨hCne, hCmem⟩ := Finset.mem_erase.mp hC
    have hC₂ := (mem_clustersOf_iff hS₂).mp (Finset.mem_filter.mp hCmem).1
    rcases Finset.mem_union.mp hu with hu₁ | hu₂
    · exact (hno_cross_cup A₁ hA₁_in_C₁ C hCmem (.inr hCne)).2 u hu₁ v hvC
    · exact hA₂.no_adj_of_ne hC₂ (Ne.symm hCne) hu₂ hvC
  have hno_R₁_R₂ : ∀ u ∈ R₁.biUnion id, ∀ v ∈ R₂.biUnion id, ¬ H.Adj u v := by
    intro u hu v hv
    obtain ⟨C, hC, huC⟩ := Finset.mem_biUnion.mp hu
    obtain ⟨D, hD, hvD⟩ := Finset.mem_biUnion.mp hv
    exact (hno_cross_cup C (Finset.mem_of_mem_erase hC) D (Finset.mem_of_mem_erase hD)
      (.inl (Finset.ne_of_mem_erase hC))).2 u huC v hvD
  have hA12_cl : H.IsClique ((A₁ ∪ A₂ : Finset V) : Set V) :=
    hK.subset (Finset.coe_subset.mpr (Finset.union_subset hA₁K hA₂K))
  have hS_cup_valid : IsClusterSolutionWith H (A₁ ∪ A₂) S_cup := by
    rw [hS_cup_eq, isClusterSolutionWith_iff]
    refine ⟨((IsClusterSolution.of_isClique hA12_cl).union_of_no_edges hR₁_sol
      hno_A_R₁).union_of_no_edges hR₂_sol ?_, ?_, ?_⟩
    · intro u hu v hv
      rcases Finset.mem_union.mp hu with huA | huR₁
      · exact hno_A_R₂ u huA v hv
      · exact hno_R₁_R₂ u huR₁ v hv
    · exact Finset.subset_union_left.trans Finset.subset_union_left
    · intro u hu v hv hadj
      rcases Finset.mem_union.mp hv with hv' | hvR₂
      · rcases Finset.mem_union.mp hv' with hvA | hvR₁
        · exact hvA
        · exact (hno_A_R₁ u hu v hvR₁ hadj).elim
      · exact (hno_A_R₂ u hu v hvR₂ hadj).elim
  -- Now verify `S_cap`.
  have hC₁r_sol : IsClusterSolution H (C₁_right.biUnion id) := by
    refine isClusterSolution_biUnion_of_no_edges (fun C hC ↦ ?_) (fun C hC D hD hne u hu v hv ↦ ?_)
    · exact IsClusterSolution.of_isClique
        ((mem_clustersOf_iff hS₂).mp (Finset.mem_filter.mp hC).1).isClique
    · exact ((mem_clustersOf_iff hS₂).mp (Finset.mem_filter.mp hC).1).no_adj_of_ne
        ((mem_clustersOf_iff hS₂).mp (Finset.mem_filter.mp hD).1) hne hu hv
  have hC₂l_sol : IsClusterSolution H (C₂_left.biUnion id) := by
    refine isClusterSolution_biUnion_of_no_edges (fun C hC ↦ ?_) (fun C hC D hD hne u hu v hv ↦ ?_)
    · exact IsClusterSolution.of_isClique
        ((mem_clustersOf_iff hS₁).mp (Finset.mem_filter.mp hC).1).isClique
    · exact ((mem_clustersOf_iff hS₁).mp (Finset.mem_filter.mp hC).1).no_adj_of_ne
        ((mem_clustersOf_iff hS₁).mp (Finset.mem_filter.mp hD).1) hne hu hv
  have hno_C₁r_C₂l : ∀ u ∈ C₁_right.biUnion id, ∀ v ∈ C₂_left.biUnion id, ¬ H.Adj u v := by
    intro u hu v hv hadj
    obtain ⟨C, hC, huC⟩ := Finset.mem_biUnion.mp hu
    obtain ⟨D, hD, hvD⟩ := Finset.mem_biUnion.mp hv
    exact (hno_cross_cap D hD C hC).2 v hvD u huC hadj.symm
  have hno_cap_C₁r : ∀ u ∈ A₁ ∩ A₂, ∀ v ∈ C₁_right.biUnion id, ¬ H.Adj u v := by
    intro u hu v hv
    obtain ⟨C, hC, hvC⟩ := Finset.mem_biUnion.mp hv
    have hCne : C ≠ A₂ := fun h ↦ hA₂_not_C₁ (h ▸ hC)
    exact hA₂.no_adj_of_ne ((mem_clustersOf_iff hS₂).mp (Finset.mem_filter.mp hC).1)
      (Ne.symm hCne) (Finset.mem_inter.mp hu).2 hvC
  have hno_cap_C₂l : ∀ u ∈ A₁ ∩ A₂, ∀ v ∈ C₂_left.biUnion id, ¬ H.Adj u v := by
    intro u hu v hv
    obtain ⟨C, hC, hvC⟩ := Finset.mem_biUnion.mp hv
    have hCne : C ≠ A₁ := fun h ↦ hA₁_not_C₂ (h ▸ hC)
    exact hA₁.no_adj_of_ne ((mem_clustersOf_iff hS₁).mp (Finset.mem_filter.mp hC).1)
      (Ne.symm hCne) (Finset.mem_inter.mp hu).1 hvC
  have hAcap_cl : H.IsClique ((A₁ ∩ A₂ : Finset V) : Set V) :=
    hA₁_cl.subset (Finset.coe_subset.mpr Finset.inter_subset_left)
  have hS_cap_valid : IsClusterSolutionWith H (A₁ ∩ A₂) S_cap := by
    rw [isClusterSolutionWith_iff]
    refine ⟨(hC₁r_sol.union_of_no_edges hC₂l_sol hno_C₁r_C₂l).union_of_no_edges
      (IsClusterSolution.of_isClique hAcap_cl) ?_, Finset.subset_union_right, ?_⟩
    · intro u hu v hv hadj
      rcases Finset.mem_union.mp hu with hu₁ | hu₂
      · exact hno_cap_C₁r v hv u hu₁ hadj.symm
      · exact hno_cap_C₂l v hv u hu₂ hadj.symm
    · intro u hu v hv hadj
      rcases Finset.mem_union.mp hv with hv' | hvA
      · rcases Finset.mem_union.mp hv' with hv₁ | hv₂
        · exact (hno_cap_C₁r u hu v hv₁ hadj).elim
        · exact (hno_cap_C₂l u hu v hv₂ hadj).elim
      · exact hvA
  -- Weight conservation: `w(S_cup) + w(S_cap) = w(S₁) + w(S₂)`.
  have hdisj_A_R₁ : Disjoint (A₁ ∪ A₂) (R₁.biUnion id) := by
    rw [Finset.disjoint_left]
    intro v hvA hvR₁
    obtain ⟨C, hC, hvC⟩ := Finset.mem_biUnion.mp hvR₁
    obtain ⟨hCne, hCmem⟩ := Finset.mem_erase.mp hC
    have hC₁ := (mem_clustersOf_iff hS₁).mp (Finset.mem_filter.mp hCmem).1
    rcases Finset.mem_union.mp hvA with hv₁ | hv₂
    · exact Finset.disjoint_left.mp (hA₁.disjoint_of_ne hC₁ (Ne.symm hCne)) hv₁ hvC
    · exact Finset.disjoint_left.mp (hno_cross_cup C hCmem A₂ hA₂_in_C₂ (.inl hCne)).1 hvC hv₂
  have hdisj_AR₁_R₂ : Disjoint ((A₁ ∪ A₂) ∪ R₁.biUnion id) (R₂.biUnion id) := by
    rw [Finset.disjoint_left]
    intro v hvL hvR₂
    obtain ⟨D, hD, hvD⟩ := Finset.mem_biUnion.mp hvR₂
    obtain ⟨hDne, hDmem⟩ := Finset.mem_erase.mp hD
    have hD₂ := (mem_clustersOf_iff hS₂).mp (Finset.mem_filter.mp hDmem).1
    rcases Finset.mem_union.mp hvL with hvA | hvR₁
    · rcases Finset.mem_union.mp hvA with hv₁ | hv₂
      · exact Finset.disjoint_left.mp (hno_cross_cup A₁ hA₁_in_C₁ D hDmem (.inr hDne)).1 hv₁ hvD
      · exact Finset.disjoint_left.mp (hA₂.disjoint_of_ne hD₂ (Ne.symm hDne)) hv₂ hvD
    · obtain ⟨C, hC, hvC⟩ := Finset.mem_biUnion.mp hvR₁
      exact Finset.disjoint_left.mp (hno_cross_cup C (Finset.mem_of_mem_erase hC) D hDmem
        (.inr hDne)).1 hvC hvD
  have hdisj_C₁r_C₂l : Disjoint (C₁_right.biUnion id) (C₂_left.biUnion id) := by
    rw [Finset.disjoint_left]
    intro v hv₁ hv₂
    obtain ⟨C, hC, hvC⟩ := Finset.mem_biUnion.mp hv₁
    obtain ⟨D, hD, hvD⟩ := Finset.mem_biUnion.mp hv₂
    exact Finset.disjoint_left.mp (hno_cross_cap D hD C hC).1 hvD hvC
  have hdisj_cap_rest : Disjoint ((C₁_right.biUnion id) ∪ (C₂_left.biUnion id)) (A₁ ∩ A₂) := by
    rw [Finset.disjoint_left]
    intro v hvL hvA
    rcases Finset.mem_union.mp hvL with hv₁ | hv₂
    · obtain ⟨C, hC, hvC⟩ := Finset.mem_biUnion.mp hv₁
      have hCne : C ≠ A₂ := fun h ↦ hA₂_not_C₁ (h ▸ hC)
      exact Finset.disjoint_left.mp
        (hA₂.disjoint_of_ne ((mem_clustersOf_iff hS₂).mp (Finset.mem_filter.mp hC).1)
          (Ne.symm hCne)) (Finset.mem_inter.mp hvA).2 hvC
    · obtain ⟨C, hC, hvC⟩ := Finset.mem_biUnion.mp hv₂
      have hCne : C ≠ A₁ := fun h ↦ hA₁_not_C₂ (h ▸ hC)
      exact Finset.disjoint_left.mp
        (hA₁.disjoint_of_ne ((mem_clustersOf_iff hS₁).mp (Finset.mem_filter.mp hC).1)
          (Ne.symm hCne)) (Finset.mem_inter.mp hvA).1 hvC
  have hpd_R₁ : (R₁ : Set (Finset V)).PairwiseDisjoint id :=
    (pairwiseDisjoint_clustersOf hS₁).subset fun C hC ↦
      (Finset.mem_filter.mp (Finset.mem_of_mem_erase hC)).1
  have hpd_R₂ : (R₂ : Set (Finset V)).PairwiseDisjoint id :=
    (pairwiseDisjoint_clustersOf hS₂).subset fun C hC ↦
      (Finset.mem_filter.mp (Finset.mem_of_mem_erase hC)).1
  have hpd_C₁r : (C₁_right : Set (Finset V)).PairwiseDisjoint id :=
    (pairwiseDisjoint_clustersOf hS₂).subset fun C hC ↦ (Finset.mem_filter.mp hC).1
  have hpd_C₂l : (C₂_left : Set (Finset V)).PairwiseDisjoint id :=
    (pairwiseDisjoint_clustersOf hS₁).subset fun C hC ↦ (Finset.mem_filter.mp hC).1
  have hwt_cup : setWeight w S_cup =
      setWeight w (A₁ ∪ A₂) + ∑ C ∈ R₁, setWeight w C + ∑ C ∈ R₂, setWeight w C := by
    rw [hS_cup_eq, setWeight_union_of_disjoint w hdisj_AR₁_R₂,
      setWeight_union_of_disjoint w hdisj_A_R₁,
      setWeight_biUnion w R₁ id hpd_R₁, setWeight_biUnion w R₂ id hpd_R₂]
    rfl
  have hwt_cap : setWeight w S_cap =
      (∑ C ∈ C₁_right, setWeight w C) + (∑ C ∈ C₂_left, setWeight w C) +
        setWeight w (A₁ ∩ A₂) := by
    rw [setWeight_union_of_disjoint w hdisj_cap_rest,
      setWeight_union_of_disjoint w hdisj_C₁r_C₂l,
      setWeight_biUnion w C₁_right id hpd_C₁r, setWeight_biUnion w C₂_left id hpd_C₂l]
    rfl
  have hpart₁ : clustersOf H S₁ = C₁_left ∪ C₂_left := by
    ext C
    simp only [C₁_left, C₂_left, Finset.mem_union, Finset.mem_filter]
    constructor
    · intro hC
      by_cases hr : B'.Reachable a₁ (.inl ⟨C, hC⟩)
      · exact .inl ⟨hC, hC, hr⟩
      · exact .inr ⟨hC, hC, hr⟩
    · rintro (⟨hC, _⟩ | ⟨hC, _⟩) <;> exact hC
  have hdisj₁ : Disjoint C₁_left C₂_left := by
    rw [Finset.disjoint_left]
    intro C h1 h2
    obtain ⟨_, _, hr⟩ := Finset.mem_filter.mp h1
    obtain ⟨_, _, hnr⟩ := Finset.mem_filter.mp h2
    exact hnr hr
  have hpart₂ : clustersOf H S₂ = C₁_right ∪ C₂_right := by
    ext C
    simp only [C₁_right, C₂_right, Finset.mem_union, Finset.mem_filter]
    constructor
    · intro hC
      by_cases hr : B'.Reachable a₁ (.inr ⟨C, hC⟩)
      · exact .inl ⟨hC, hC, hr⟩
      · exact .inr ⟨hC, hC, hr⟩
    · rintro (⟨hC, _⟩ | ⟨hC, _⟩) <;> exact hC
  have hdisj₂ : Disjoint C₁_right C₂_right := by
    rw [Finset.disjoint_left]
    intro C h1 h2
    obtain ⟨_, _, hr⟩ := Finset.mem_filter.mp h1
    obtain ⟨_, _, hnr⟩ := Finset.mem_filter.mp h2
    exact hnr hr
  have hsum₁ : setWeight w S₁ =
      setWeight w A₁ + (∑ C ∈ R₁, setWeight w C) + ∑ C ∈ C₂_left, setWeight w C := by
    rw [setWeight_eq_sum_clustersOf hS₁ w, hpart₁, Finset.sum_union hdisj₁,
      ← Finset.add_sum_erase C₁_left (setWeight w) hA₁_in_C₁]
  have hsum₂ : setWeight w S₂ =
      (∑ C ∈ C₁_right, setWeight w C) + setWeight w A₂ + ∑ C ∈ R₂, setWeight w C := by
    rw [setWeight_eq_sum_clustersOf hS₂ w, hpart₂, Finset.sum_union hdisj₂,
      ← Finset.add_sum_erase C₂_right (setWeight w) hA₂_in_C₂]
    linarith
  have hA_wt := setWeight_union_add_inter w A₁ A₂
  refine ⟨S_cup, S_cap, hS_cup_valid, hS_cap_valid, ?_⟩
  linarith

/-- **Theorem 1.2 (`thm:submodular`, subset form)**: for any weighted chordal graph `H`, clique
`K` of `H`, and subsets `A₁, A₂ ⊆ K`,
`g(A₁) + g(A₂) ≤ g(A₁ ∪ A₂) + g(A₁ ∩ A₂)`. -/
theorem clusterWeightWith_supermodular {H : SimpleGraph V} (hH : H.IsChordal) (w : V → ℚ)
    {K A₁ A₂ : Finset V} (hK : H.IsClique (K : Set V)) (hA₁ : A₁ ⊆ K) (hA₂ : A₂ ⊆ K) :
    clusterWeightWith H w A₁ + clusterWeightWith H w A₂ ≤
      clusterWeightWith H w (A₁ ∪ A₂) + clusterWeightWith H w (A₁ ∩ A₂) := by
  classical
  by_cases h12 : A₁ ⊆ A₂
  · rw [Finset.union_eq_right.mpr h12, Finset.inter_eq_left.mpr h12]
    exact le_of_eq (add_comm _ _)
  by_cases h21 : A₂ ⊆ A₁
  · rw [Finset.union_eq_left.mpr h21, Finset.inter_eq_right.mpr h21]
  obtain ⟨S₁, hS₁, hw₁⟩ :=
    exists_optimal_clusterSolutionWith w (hK.subset (Finset.coe_subset.mpr hA₁))
  obtain ⟨S₂, hS₂, hw₂⟩ :=
    exists_optimal_clusterSolutionWith w (hK.subset (Finset.coe_subset.mpr hA₂))
  let Uall : Finset V := S₁ ∪ S₂
  let Hall := H.induce (Uall : Set V)
  obtain ⟨a₀, ha₀₁, _⟩ := Finset.not_subset.mp h12
  have ha₀_Uall : a₀ ∈ Uall := Finset.mem_union_left S₂ (hS₁.subset ha₀₁)
  let U₀ : Finset V := Uall.filter fun v ↦
    ∃ hv : v ∈ Uall, Hall.Reachable ⟨a₀, ha₀_Uall⟩ ⟨v, hv⟩
  let U₁ : Finset V := Uall \ U₀
  have hU₀_sub : U₀ ⊆ Uall := Finset.filter_subset _ _
  have hA12_U₀ : A₁ ∪ A₂ ⊆ U₀ := by
    intro v hv
    have hvUall : v ∈ Uall := by
      rcases Finset.mem_union.mp hv with hv₁ | hv₂
      · exact Finset.mem_union_left S₂ (hS₁.subset hv₁)
      · exact Finset.mem_union_right S₁ (hS₂.subset hv₂)
    refine Finset.mem_filter.mpr ⟨hvUall, hvUall, ?_⟩
    rcases eq_or_ne a₀ v with rfl | hne
    · exact Reachable.refl _
    · have hvK : v ∈ K := (Finset.union_subset hA₁ hA₂) hv
      exact (show Hall.Adj ⟨a₀, ha₀_Uall⟩ ⟨v, hvUall⟩ from hK (hA₁ ha₀₁) hvK hne).reachable
  -- No edges of `H` between `U₀` and `U₁`.
  have hno_U₀_U₁ : ∀ u ∈ U₀, ∀ v ∈ U₁, ¬ H.Adj u v := by
    intro u hu v hv hadj
    obtain ⟨huall, _, hru⟩ := Finset.mem_filter.mp hu
    obtain ⟨hvall, hvnot⟩ := Finset.mem_sdiff.mp hv
    apply hvnot
    refine Finset.mem_filter.mpr ⟨hvall, hvall, hru.trans ?_⟩
    exact (show Hall.Adj ⟨u, huall⟩ ⟨v, hvall⟩ from hadj).reachable
  -- Restrict to `H₀ = H.induce U₀`.
  let H₀ := H.induce (U₀ : Set V)
  have hH₀_chordal : H₀.IsChordal := hH.induce (U₀ : Set V)
  have hH₀_conn : H₀.Connected := by
    have ha₀_U₀ : a₀ ∈ U₀ := hA12_U₀ (Finset.mem_union_left A₂ ha₀₁)
    have : Nonempty (U₀ : Set V) := ⟨⟨a₀, ha₀_U₀⟩⟩
    refine Connected.mk (fun x y ↦ ?_)
    suffices hr : ∀ z : (U₀ : Set V), H₀.Reachable ⟨a₀, ha₀_U₀⟩ z by
      exact (hr x).symm.trans (hr y)
    intro ⟨z, hz⟩
    obtain ⟨hzall, _, ⟨p⟩⟩ := Finset.mem_filter.mp hz
    have hpsupp : ∀ t ∈ p.support, t.1 ∈ U₀ := by
      intro t ht
      refine Finset.mem_filter.mpr ⟨t.2, t.2, ⟨p.takeUntil t ht⟩⟩
    -- Lift walk `p` in `Hall` to a walk in `H₀`.
    have hwalk : ∀ {a b : (Uall : Set V)} (q : Hall.Walk a b)
        (hq : ∀ t ∈ q.support, t.1 ∈ U₀),
        H₀.Reachable ⟨a.1, hq a q.start_mem_support⟩ ⟨b.1, hq b q.end_mem_support⟩ := by
      intro a b q hq
      induction q with
      | nil => exact Reachable.refl _
      | @cons u v w hadj rest ih =>
        have hu0 : u.1 ∈ U₀ := hq u (by simp)
        have hv0 : v.1 ∈ U₀ := hq v (by simp)
        have hrest : ∀ t ∈ rest.support, t.1 ∈ U₀ := fun t ht ↦ hq t (by simp [ht])
        exact (show H₀.Adj ⟨u.1, hu0⟩ ⟨v.1, hv0⟩ from hadj).reachable.trans (ih hrest)
    exact hwalk p hpsupp
  let A₁' : Finset (U₀ : Set V) := A₁.subtype (· ∈ U₀)
  let A₂' : Finset (U₀ : Set V) := A₂.subtype (· ∈ U₀)
  let S₁' : Finset (U₀ : Set V) := S₁.subtype (· ∈ U₀)
  let S₂' : Finset (U₀ : Set V) := S₂.subtype (· ∈ U₀)
  let K' : Finset (U₀ : Set V) := A₁' ∪ A₂'
  have hK' : H₀.IsClique (K' : Set (U₀ : Set V)) := by
    intro x hx y hy hne
    have hx' : x.1 ∈ A₁ ∪ A₂ := by
      rcases Finset.mem_union.mp (Finset.mem_coe.mp hx) with h | h
      · exact Finset.mem_union_left _ (Finset.mem_subtype.mp h)
      · exact Finset.mem_union_right _ (Finset.mem_subtype.mp h)
    have hy' : y.1 ∈ A₁ ∪ A₂ := by
      rcases Finset.mem_union.mp (Finset.mem_coe.mp hy) with h | h
      · exact Finset.mem_union_left _ (Finset.mem_subtype.mp h)
      · exact Finset.mem_union_right _ (Finset.mem_subtype.mp h)
    exact hK (Finset.union_subset hA₁ hA₂ hx') (Finset.union_subset hA₁ hA₂ hy')
      (Subtype.coe_ne_coe.mpr hne)
  have hcov' : S₁' ∪ S₂' = Finset.univ := by
    ext ⟨v, hv⟩
    simp only [S₁', S₂', Finset.mem_union, Finset.mem_subtype, Finset.mem_univ, iff_true]
    exact Finset.mem_union.mp (hU₀_sub hv)
  have h12' : ¬ A₁' ⊆ A₂' := fun h ↦ h12 fun v hv ↦ by
    have hv0 : v ∈ U₀ := hA12_U₀ (Finset.mem_union_left _ hv)
    have hmem : (⟨v, hv0⟩ : (U₀ : Set V)) ∈ A₁' := Finset.mem_subtype.mpr hv
    exact Finset.mem_subtype.mp (h hmem)
  have h21' : ¬ A₂' ⊆ A₁' := fun h ↦ h21 fun v hv ↦ by
    have hv0 : v ∈ U₀ := hA12_U₀ (Finset.mem_union_right _ hv)
    have hmem : (⟨v, hv0⟩ : (U₀ : Set V)) ∈ A₂' := Finset.mem_subtype.mpr hv
    exact Finset.mem_subtype.mp (h hmem)
  have hS₁' : IsClusterSolutionWith H₀ A₁' S₁' := by
    rw [isClusterSolutionWith_iff]
    refine ⟨isClusterSolution_iff.mpr fun a b c ha hb hc hab hbc ↦ ?_,
      fun x hx ↦ Finset.mem_subtype.mpr (hS₁.subset (Finset.mem_subtype.mp hx)),
      fun x hx y hy hxy ↦ Finset.mem_subtype.mpr
        (hS₁.closed x.1 (Finset.mem_subtype.mp hx) y.1 (Finset.mem_subtype.mp hy) hxy)⟩
    rcases isClusterSolution_iff.mp hS₁.isClusterSolution (Finset.mem_subtype.mp ha)
      (Finset.mem_subtype.mp hb) (Finset.mem_subtype.mp hc) hab hbc with heq | hadj
    · exact .inl (Subtype.ext heq)
    · exact .inr hadj
  have hS₂' : IsClusterSolutionWith H₀ A₂' S₂' := by
    rw [isClusterSolutionWith_iff]
    refine ⟨isClusterSolution_iff.mpr fun a b c ha hb hc hab hbc ↦ ?_,
      fun x hx ↦ Finset.mem_subtype.mpr (hS₂.subset (Finset.mem_subtype.mp hx)),
      fun x hx y hy hxy ↦ Finset.mem_subtype.mpr
        (hS₂.closed x.1 (Finset.mem_subtype.mp hx) y.1 (Finset.mem_subtype.mp hy) hxy)⟩
    rcases isClusterSolution_iff.mp hS₂.isClusterSolution (Finset.mem_subtype.mp ha)
      (Finset.mem_subtype.mp hb) (Finset.mem_subtype.mp hc) hab hbc with heq | hadj
    · exact .inl (Subtype.ext heq)
    · exact .inr hadj
  obtain ⟨Scup', Scap', hScup', hScap', hwt'⟩ :=
    supermodular_connected_core hH₀_chordal hH₀_conn (fun v : (U₀ : Set V) ↦ w v.1)
      hK' Finset.subset_union_left Finset.subset_union_right hcov' h12' h21' hS₁' hS₂'
  let lift : Finset (U₀ : Set V) → Finset V :=
    fun T ↦ T.map ⟨Subtype.val, Subtype.val_injective⟩
  have hlift_sub (T : Finset (U₀ : Set V)) : lift T ⊆ U₀ := fun v hv ↦ by
    obtain ⟨x, _, rfl⟩ := Finset.mem_map.mp hv; exact x.2
  have hlift_sol {T : Finset (U₀ : Set V)} (hT : IsClusterSolution H₀ T) :
      IsClusterSolution H (lift T) := by
    rw [isClusterSolution_iff] at hT ⊢
    intro a b c ha hb hc hab hbc
    obtain ⟨a', ha', rfl⟩ := Finset.mem_map.mp ha
    obtain ⟨b', hb', rfl⟩ := Finset.mem_map.mp hb
    obtain ⟨c', hc', rfl⟩ := Finset.mem_map.mp hc
    rcases hT ha' hb' hc' hab hbc with heq | hadj
    · exact .inl (congrArg Subtype.val heq)
    · exact .inr hadj
  have hlift_A₁ : lift A₁' = A₁ := by
    ext v; simp only [lift, A₁', Finset.mem_map, Finset.mem_subtype, Function.Embedding.coeFn_mk]
    exact ⟨fun ⟨x, hx, heq⟩ ↦ heq ▸ hx, fun hv ↦
      ⟨⟨v, hA12_U₀ (Finset.mem_union_left _ hv)⟩, hv, rfl⟩⟩
  have hlift_A₂ : lift A₂' = A₂ := by
    ext v; simp only [lift, A₂', Finset.mem_map, Finset.mem_subtype, Function.Embedding.coeFn_mk]
    exact ⟨fun ⟨x, hx, heq⟩ ↦ heq ▸ hx, fun hv ↦
      ⟨⟨v, hA12_U₀ (Finset.mem_union_right _ hv)⟩, hv, rfl⟩⟩
  have hlift_union : lift (A₁' ∪ A₂') = A₁ ∪ A₂ := by
    rw [← hlift_A₁, ← hlift_A₂]; simp [lift, Finset.map_union]
  have hlift_inter : lift (A₁' ∩ A₂') = A₁ ∩ A₂ := by
    rw [← hlift_A₁, ← hlift_A₂]; simp [lift, Finset.map_inter]
  have hlift_S₁ : lift S₁' = S₁ ∩ U₀ := by
    ext v; simp only [lift, S₁', Finset.mem_map, Finset.mem_subtype, Finset.mem_inter,
      Function.Embedding.coeFn_mk]
    exact ⟨fun ⟨x, hx, heq⟩ ↦ heq ▸ ⟨hx, x.2⟩, fun ⟨hv₁, hv₀⟩ ↦ ⟨⟨v, hv₀⟩, hv₁, rfl⟩⟩
  have hlift_S₂ : lift S₂' = S₂ ∩ U₀ := by
    ext v; simp only [lift, S₂', Finset.mem_map, Finset.mem_subtype, Finset.mem_inter,
      Function.Embedding.coeFn_mk]
    exact ⟨fun ⟨x, hx, heq⟩ ↦ heq ▸ ⟨hx, x.2⟩, fun ⟨hv₂, hv₀⟩ ↦ ⟨⟨v, hv₀⟩, hv₂, rfl⟩⟩
  let T₁ : Finset V := S₁ ∩ U₁
  let T₂ : Finset V := S₂ ∩ U₁
  let Scup : Finset V := lift Scup' ∪ T₁
  let Scap : Finset V := lift Scap' ∪ T₂
  have hdisj_U₀_U₁ : Disjoint U₀ U₁ := Finset.disjoint_sdiff
  have hScup_valid : IsClusterSolutionWith H (A₁ ∪ A₂) Scup := by
    rw [isClusterSolutionWith_iff]
    refine ⟨(hlift_sol hScup'.isClusterSolution).union_of_no_edges
        (hS₁.isClusterSolution.subset Finset.inter_subset_left)
        fun u hu v hv ↦ hno_U₀_U₁ u (hlift_sub Scup' hu) v (Finset.mem_inter.mp hv).2,
      ?_, ?_⟩
    · rw [← hlift_union]
      exact (Finset.map_subset_map.mpr hScup'.subset).trans Finset.subset_union_left
    · intro u hu v hv hadj
      rcases Finset.mem_union.mp hv with hv0 | hv1
      · obtain ⟨v', hv', rfl⟩ := Finset.mem_map.mp hv0
        have hu0 : u ∈ U₀ := hA12_U₀ hu
        have hu' : ⟨u, hu0⟩ ∈ A₁' ∪ A₂' := by
          rcases Finset.mem_union.mp hu with h | h
          · exact Finset.mem_union_left _ (Finset.mem_subtype.mpr h)
          · exact Finset.mem_union_right _ (Finset.mem_subtype.mpr h)
        have hv'_in := hScup'.closed ⟨u, hu0⟩ hu' v' hv' hadj
        rw [← hlift_union]
        exact Finset.mem_map.mpr ⟨v', hv'_in, rfl⟩
      · exact (hno_U₀_U₁ u (hA12_U₀ hu) v (Finset.mem_inter.mp hv1).2 hadj).elim
  have hScap_valid : IsClusterSolutionWith H (A₁ ∩ A₂) Scap := by
    rw [isClusterSolutionWith_iff]
    refine ⟨(hlift_sol hScap'.isClusterSolution).union_of_no_edges
        (hS₂.isClusterSolution.subset Finset.inter_subset_left)
        fun u hu v hv ↦ hno_U₀_U₁ u (hlift_sub Scap' hu) v (Finset.mem_inter.mp hv).2,
      ?_, ?_⟩
    · rw [← hlift_inter]
      exact (Finset.map_subset_map.mpr hScap'.subset).trans Finset.subset_union_left
    · intro u hu v hv hadj
      rcases Finset.mem_union.mp hv with hv0 | hv1
      · obtain ⟨v', hv', rfl⟩ := Finset.mem_map.mp hv0
        have hu0 : u ∈ U₀ := hA12_U₀ (Finset.mem_union_left _ (Finset.mem_inter.mp hu).1)
        have hu' : ⟨u, hu0⟩ ∈ A₁' ∩ A₂' :=
          Finset.mem_inter.mpr ⟨Finset.mem_subtype.mpr (Finset.mem_inter.mp hu).1,
            Finset.mem_subtype.mpr (Finset.mem_inter.mp hu).2⟩
        have hv'_in := hScap'.closed ⟨u, hu0⟩ hu' v' hv' hadj
        rw [← hlift_inter]
        exact Finset.mem_map.mpr ⟨v', hv'_in, rfl⟩
      · exact (hno_U₀_U₁ u (hA12_U₀ (Finset.mem_union_left _ (Finset.mem_inter.mp hu).1))
          v (Finset.mem_inter.mp hv1).2 hadj).elim
  have hS₁_split : setWeight w S₁ = setWeight w (lift S₁') + setWeight w T₁ := by
    rw [hlift_S₁]
    have hEq : (S₁ ∩ U₀) ∪ T₁ = S₁ := by
      ext v
      simp only [T₁, U₁, Uall, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
      constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      · intro hv
        by_cases h0 : v ∈ U₀
        · exact .inl ⟨hv, h0⟩
        · exact .inr ⟨hv, .inl hv, h0⟩
    rw [← setWeight_union_of_disjoint w
      (hdisj_U₀_U₁.mono Finset.inter_subset_right Finset.inter_subset_right), hEq]
  have hS₂_split : setWeight w S₂ = setWeight w (lift S₂') + setWeight w T₂ := by
    rw [hlift_S₂]
    have hEq : (S₂ ∩ U₀) ∪ T₂ = S₂ := by
      ext v
      simp only [T₂, U₁, Uall, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
      constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      · intro hv
        by_cases h0 : v ∈ U₀
        · exact .inl ⟨hv, h0⟩
        · exact .inr ⟨hv, .inr hv, h0⟩
    rw [← setWeight_union_of_disjoint w
      (hdisj_U₀_U₁.mono Finset.inter_subset_right Finset.inter_subset_right), hEq]
  have hScup_wt : setWeight w Scup = setWeight w (lift Scup') + setWeight w T₁ :=
    setWeight_union_of_disjoint w
      (hdisj_U₀_U₁.mono (hlift_sub Scup') Finset.inter_subset_right)
  have hScap_wt : setWeight w Scap = setWeight w (lift Scap') + setWeight w T₂ :=
    setWeight_union_of_disjoint w
      (hdisj_U₀_U₁.mono (hlift_sub Scap') Finset.inter_subset_right)
  have hlift_wt (T : Finset (U₀ : Set V)) :
      setWeight w (lift T) = setWeight (fun v : (U₀ : Set V) ↦ w v.1) T :=
    setWeight_map w ⟨Subtype.val, Subtype.val_injective⟩ T
  have hle_cup := setWeight_le_clusterWeightWith (w := w) hScup_valid
  have hle_cap := setWeight_le_clusterWeightWith (w := w) hScap_valid
  rw [hlift_wt] at hS₁_split hS₂_split hScup_wt hScap_wt
  linarith

/-- **Theorem 1.2 (`thm:submodular`)**: for a fixed clique `K` of a weighted chordal graph `H`,
the function `g : 2^K → ℚ` mapping each `X ⊆ K` to the weight of a maximum-weight cluster
solution of `H` in which `X` appears as a cluster is supermodular. -/
theorem theorem_supermodular {H : SimpleGraph V} (hH : H.IsChordal) (w : V → ℚ)
    {K : Finset V} (hK : H.IsClique (K : Set V)) :
    IsSupermodular (fun X : Finset K ↦
      clusterWeightWith H w (X.map ⟨Subtype.val, Subtype.val_injective⟩)) := by
  rw [isSupermodular_iff]
  intro X Y
  have hX : X.map ⟨Subtype.val, Subtype.val_injective⟩ ⊆ K := fun v hv ↦ by
    obtain ⟨x, _, rfl⟩ := Finset.mem_map.mp hv; exact x.2
  have hY : Y.map ⟨Subtype.val, Subtype.val_injective⟩ ⊆ K := fun v hv ↦ by
    obtain ⟨y, _, rfl⟩ := Finset.mem_map.mp hv; exact y.2
  have hunion : (X ∪ Y).map ⟨Subtype.val, Subtype.val_injective⟩ =
      X.map ⟨Subtype.val, Subtype.val_injective⟩ ∪ Y.map ⟨Subtype.val, Subtype.val_injective⟩ :=
    Finset.map_union _ _
  have hinter : (X ∩ Y).map ⟨Subtype.val, Subtype.val_injective⟩ =
      X.map ⟨Subtype.val, Subtype.val_injective⟩ ∩ Y.map ⟨Subtype.val, Subtype.val_injective⟩ :=
    Finset.map_inter _ _
  rw [hunion, hinter]
  exact clusterWeightWith_supermodular hH w hK hX hY

/-- Equivalent submodular formulation of Theorem 1.2 in `Cslib.Algorithms.Lean.Submodular`. -/
theorem isSubmodular_neg_clusterWeightWith {H : SimpleGraph V} (hH : H.IsChordal) (w : V → ℚ)
    {K : Finset V} (hK : H.IsClique (K : Set V)) :
    Cslib.Algorithms.Lean.Submodular.IsSubmodular (fun X : Finset K ↦
      -clusterWeightWith H w (X.map ⟨Subtype.val, Subtype.val_injective⟩)) :=
  isSupermodular_iff_isSubmodular_neg.mp (theorem_supermodular hH w hK)

end SupermodularityProof

end Papers.arxiv_2604_20457
