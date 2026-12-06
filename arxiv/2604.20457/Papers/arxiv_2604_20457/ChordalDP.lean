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

public import PaperLib.Combinatorics.SimpleGraph.Chordal.JunctionTree
public import PaperLib.Combinatorics.SimpleGraph.RootedTree
public import Papers.arxiv_2604_20457.Defs
public import Papers.arxiv_2604_20457.Supermodularity

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith

/-!
# Dynamic Programming on Clique Trees (Section 3)

This module formalizes Section 3 of Cao and Li, *Cluster Vertex Deletion on Chordal Graphs*
(`arXiv:2604.20457`), built on `SimpleGraph.IsJunctionTree` and `SimpleGraph.IsTree` rooted-tree
decompositions:

1. **Subproblem subgraphs**: for a rooted clique tree `(T, bag)` with root `R`, each node `K`
   defines `G_K = G[(⋃_{Q ∈ T_K} Q) \ P(K)]` (`subVerts`, `subVal`).
2. **Proposition 3.1 (`lem:chordal-clusters`)**: every cluster `C` of a solution of `G_K` lies
   in `Q \ P(K)` for some `Q ∈ T_K` (`prop_chordal_clusters`).
3. **Lemma 3.2 (`lem:subproblem`)**: when a cluster `C` intersects `K`, every connected component
   of `G_K - N[C]` is a connected component of `G_Q` for some `Q ∈ T_K \ {K}` (`lemma_subproblem`).
4. **Surviving subtree decomposition (`main.tex:359`)**: `G_K - N[C]` decomposes as the disjoint
   union (with no cross edges) of `G_Z` over all `Z ∈ T_K \ {K}` with `Z ∩ C = ∅` and
   `P(Z) ∩ C ≠ ∅`, so `ψ(G_K - N[C]) = ∑ Z, ψ(G_Z)`.
5. **Supermodularity of `f_v` (`main.tex:324-338`)**: deduced directly from Theorem 1.2
   (`isSupermodular_dpObjective`).
6. **Dynamic programming recurrence (`eq:2`, `main.tex:346-354`)**: exact recurrence for
   `ψ(G_K)` (`chordal_dp_recurrence`).
7. **Telescoping identity**: rewriting `ψ(G_K - N[X ∪ {v}])` via nonnegative child surpluses
   `Δ_M = ψ(G_M) - ∑_{Z child of M} ψ(G_Z) ≥ 0` (`dpObjective_eq_telescoped`), enabling exact
   bipartite `s`-`t` min-cut maximization in `ClosureMinCut.lean`.

## Main definitions

* `bagFinset`, `parentBag`, `subtreeNodes`, `childrenNodes`, `subVerts`, `subVal`,
  `survivingRoots`, `dpObjective`, `childSurplus`.

## Main results

* `prop_chordal_clusters`: Proposition 3.1 (`lem:chordal-clusters`).
* `lemma_subproblem`: Lemma 3.2 (`lem:subproblem`).
* `maxClusterWeightOn_subVerts_sdiff_closedNeighbors`: exact subtree-sum formula for
  `ψ(G_K - N[C])`.
* `isSupermodular_dpObjective`: supermodularity of `f_v`.
* `chordal_dp_recurrence`: Equation (2) (`eq:2`).
* `sum_survivingRoots_eq_telescoped`, `dpObjective_eq_telescoped`: telescoping weighted-coverage
  identity for `f_v`.
-/

public section

namespace Papers.arxiv_2604_20457

open SimpleGraph

section CliqueTreeSetup

variable {V I : Type*}
variable {G : SimpleGraph V} {T : SimpleGraph I} {bag : I → Set V}

/-- Finite set of vertices belonging to bag `K` of a junction tree. -/
noncomputable def bagFinset [Fintype V] (bag : I → Set V) (K : I) : Finset V :=
  (Set.toFinite (bag K)).toFinset

theorem mem_bagFinset [Fintype V] {bag : I → Set V} {K : I} {v : V} :
    v ∈ bagFinset bag K ↔ v ∈ bag K :=
  Set.Finite.mem_toFinset _

theorem bagFinset_isClique [Fintype V] (hJT : G.IsJunctionTree T bag) (K : I) :
    G.IsClique ((bagFinset bag K : Finset V) : Set V) := by
  intro u hu v hv hne
  exact hJT.bag_isClique K (mem_bagFinset.mp (Finset.mem_coe.mp hu))
    (mem_bagFinset.mp (Finset.mem_coe.mp hv)) hne

/-- The parent bag `P(K)` in the rooted clique tree `(T, R)`, with `P(R) = ∅`. -/
noncomputable def parentBag [Fintype V] [DecidableEq I] (hJT : G.IsJunctionTree T bag)
    (R K : I) : Finset V :=
  if K = R then ∅ else bagFinset bag (hJT.isTree.treeParent R K)

@[simp]
theorem parentBag_root [Fintype V] [DecidableEq I] (hJT : G.IsJunctionTree T bag) (R : I) :
    parentBag hJT R R = ∅ := by
  simp [parentBag]

theorem parentBag_of_ne [Fintype V] [DecidableEq I] (hJT : G.IsJunctionTree T bag)
    {R K : I} (hKR : K ≠ R) :
    parentBag hJT R K = bagFinset bag (hJT.isTree.treeParent R K) := by
  simp [parentBag, hKR]

/-- Nodes of the subtree `T_K` rooted at `K`. -/
noncomputable def subtreeNodes [Fintype I] (hJT : G.IsJunctionTree T bag) (R K : I) : Finset I := by
  classical
  exact Finset.univ.filter fun Q ↦ hJT.isTree.IsAncestor R K Q

theorem mem_subtreeNodes [Fintype I] {hJT : G.IsJunctionTree T bag} {R K Q : I} :
    Q ∈ subtreeNodes hJT R K ↔ hJT.isTree.IsAncestor R K Q := by
  classical
  simp [subtreeNodes]

theorem self_mem_subtreeNodes [Fintype I] (hJT : G.IsJunctionTree T bag) (R K : I) :
    K ∈ subtreeNodes hJT R K :=
  mem_subtreeNodes.mpr (hJT.isTree.isAncestor_refl R K)

/-- Children of `K` in the rooted tree `(T, R)`. -/
noncomputable def childrenNodes [Fintype I] (hJT : G.IsJunctionTree T bag) (R K : I) :
    Finset I := by
  classical
  exact Finset.univ.filter fun Q ↦ hJT.isTree.IsChild R K Q

theorem mem_childrenNodes [Fintype I] {hJT : G.IsJunctionTree T bag} {R K Q : I} :
    Q ∈ childrenNodes hJT R K ↔ hJT.isTree.IsChild R K Q := by
  classical
  simp [childrenNodes]

/-- Vertex set `V(G_K) = (⋃_{Q ∈ T_K} Q) \ P(K)` of the subproblem at node `K`. -/
noncomputable def subVerts [Fintype V] [Fintype I] [DecidableEq V] [DecidableEq I]
    (hJT : G.IsJunctionTree T bag) (R K : I) : Finset V :=
  ((subtreeNodes hJT R K).biUnion (bagFinset bag)) \ parentBag hJT R K

theorem mem_subVerts [Fintype V] [Fintype I] [DecidableEq V] [DecidableEq I]
    {hJT : G.IsJunctionTree T bag} {R K : I} {v : V} :
    v ∈ subVerts hJT R K ↔
      (∃ Q ∈ subtreeNodes hJT R K, v ∈ bagFinset bag Q) ∧ v ∉ parentBag hJT R K := by
  simp [subVerts]

/-- Optimal cluster subgraph weight `ψ(G_K, w)`. -/
noncomputable def subVal [Fintype V] [Fintype I] [DecidableEq V] [DecidableEq I]
    (hJT : G.IsJunctionTree T bag) (w : V → ℚ) (R K : I) : ℚ :=
  maxClusterWeightOn G w (subVerts hJT R K)

theorem subVal_eq [Fintype V] [Fintype I] [DecidableEq V] [DecidableEq I]
    (hJT : G.IsJunctionTree T bag) (w : V → ℚ) (R K : I) :
    subVal hJT w R K = maxClusterWeightOn G w (subVerts hJT R K) := by
  rfl

/-- Objective function `f_v(X) = w(X ∪ {v}) + ψ(G_K - N[X ∪ {v}])` for Section 3. -/
noncomputable def dpObjective [Fintype V] [Fintype I] [DecidableEq V] [DecidableEq I]
    (hJT : G.IsJunctionTree T bag) (w : V → ℚ) (R K : I) (v : V) (X : Finset V) : ℚ :=
  setWeight w (insert v X) +
    maxClusterWeightOn G w (subVerts hJT R K \ closedNeighborFinset G (insert v X))

theorem dpObjective_eq [Fintype V] [Fintype I] [DecidableEq V] [DecidableEq I]
    (hJT : G.IsJunctionTree T bag) (w : V → ℚ) (R K : I) (v : V) (X : Finset V) :
    dpObjective hJT w R K v X = setWeight w (insert v X) +
      maxClusterWeightOn G w (subVerts hJT R K \ closedNeighborFinset G (insert v X)) := by
  rfl

/-- Child surplus `Δ_M = ψ(G_M) - ∑_{Z child of M} ψ(G_Z)`. -/
noncomputable def childSurplus [Fintype V] [Fintype I] [DecidableEq V] [DecidableEq I]
    (hJT : G.IsJunctionTree T bag) (w : V → ℚ) (R M : I) : ℚ :=
  subVal hJT w R M - ∑ Z ∈ childrenNodes hJT R M, subVal hJT w R Z

theorem childSurplus_eq [Fintype V] [Fintype I] [DecidableEq V] [DecidableEq I]
    (hJT : G.IsJunctionTree T bag) (w : V → ℚ) (R M : I) :
    childSurplus hJT w R M = subVal hJT w R M - ∑ Z ∈ childrenNodes hJT R M, subVal hJT w R Z := by
  rfl

/-- Maximal surviving subtrees `Z ∈ T_K \ {K}` with `Z ∩ C = ∅` and `P(Z) ∩ C ≠ ∅`. -/
noncomputable def survivingRoots [Fintype V] [Fintype I] [DecidableEq V] [DecidableEq I]
    (hJT : G.IsJunctionTree T bag) (R K : I) (C : Finset V) : Finset I := by
  classical
  exact (subtreeNodes hJT R K \ {K}).filter fun Z ↦
    Disjoint (bagFinset bag Z) C ∧ (parentBag hJT R Z ∩ C).Nonempty

theorem mem_survivingRoots [Fintype V] [Fintype I] [DecidableEq V] [DecidableEq I]
    {hJT : G.IsJunctionTree T bag} {R K : I} {C : Finset V} {Z : I} :
    Z ∈ survivingRoots hJT R K C ↔
      Z ∈ subtreeNodes hJT R K \ {K} ∧
        Disjoint (bagFinset bag Z) C ∧ (parentBag hJT R Z ∩ C).Nonempty := by
  classical
  simp [survivingRoots]

private lemma exists_boundary_edge_tree {S : Set I} {a b : I} (p : T.Walk a b)
    (ha : a ∈ S) (hb : b ∉ S) : ∃ x y : I, T.Adj x y ∧ x ∈ S ∧ y ∉ S := by
  induction p with
  | nil => exact (hb ha).elim
  | @cons u v _ hadj _ ih =>
    by_cases hv : v ∈ S
    · exact ih hv hb
    · exact ⟨u, v, hadj, ha, hv⟩

/-- Crossing a subtree boundary in a rooted tree must use the edge `(K, treeParent R K)`. -/
private lemma eq_of_adj_sector_crossing (hT : T.IsTree) {R K x y : I}
    (hxy : T.Adj x y) (hx : hT.IsAncestor R K x) (hy : ¬ hT.IsAncestor R K y) :
    x = K ∧ y = hT.treeParent R K := by
  rcases hT.adj_iff_isChild_or_isChild (o := R) |>.mp hxy with hchild | hpar
  · exact (hy (hT.isAncestor_trans hx hchild.isAncestor)).elim
  · have hxR : x ≠ R := hpar.ne_root
    have hpy : hT.treeParent R x = y := hT.isAncestor_treeParent_of_isChild hpar
    rcases (hT.isAncestor_iff_eq_or_isAncestor_treeParent hxR).mp hx with rfl | hanc
    · exact ⟨rfl, hpy.symm⟩
    · exact (hy (hpy ▸ hanc)).elim

/-- Running intersection across a subtree boundary: if `v` lies in some bag inside `T_K` and some
bag outside `T_K`, then `K ≠ R` and `v ∈ bag K ∩ P(K)`. -/
theorem mem_bag_and_parentBag_of_crossing [Fintype V] [DecidableEq I]
    (hJT : G.IsJunctionTree T bag)
    {R K Q₁ Q₂ : I} (hQ₁ : hJT.isTree.IsAncestor R K Q₁) (hQ₂ : ¬ hJT.isTree.IsAncestor R K Q₂)
    {v : V} (hv₁ : v ∈ bag Q₁) (hv₂ : v ∈ bag Q₂) :
    K ≠ R ∧ v ∈ bagFinset bag K ∧ v ∈ parentBag hJT R K := by
  have hKR : K ≠ R := by
    intro h; subst h
    exact hQ₂ (hJT.isTree.isAncestor_root K Q₂)
  obtain ⟨p⟩ := hJT.isTreeDecomposition.preconnected_fiber v ⟨Q₁, hv₁⟩ ⟨Q₂, hv₂⟩
  obtain ⟨x, y, hxy, hxS, hyS⟩ :=
    exists_boundary_edge_tree (S := {t : {t : I | v ∈ bag t} | hJT.isTree.IsAncestor R K t.1})
      p hQ₁ hQ₂
  obtain ⟨hxK, hyP⟩ := eq_of_adj_sector_crossing hJT.isTree hxy hxS hyS
  refine ⟨hKR, mem_bagFinset.mpr (hxK ▸ x.2), ?_⟩
  rw [parentBag_of_ne hJT hKR]
  exact mem_bagFinset.mpr (hyP ▸ y.2)

section FiniteSubtreeProps

variable [Fintype V] [Fintype I]

/-- For every `v ∈ V(G_K)`, every bag containing `v` lies inside `T_K`. -/
theorem isAncestor_of_mem_subVerts_of_mem_bag [DecidableEq V] [DecidableEq I]
    (hJT : G.IsJunctionTree T bag) {R K Q : I} {v : V}
    (hv : v ∈ subVerts hJT R K) (hvQ : v ∈ bagFinset bag Q) :
    hJT.isTree.IsAncestor R K Q := by
  obtain ⟨hv_u, hv_notP⟩ := Finset.mem_sdiff.mp hv
  obtain ⟨M, hM, hvM⟩ := Finset.mem_biUnion.mp hv_u
  by_contra hQnot
  have ⟨_, _, hvP⟩ := mem_bag_and_parentBag_of_crossing hJT (mem_subtreeNodes.mp hM) hQnot
    (mem_bagFinset.mp hvM) (mem_bagFinset.mp hvQ)
  exact hv_notP hvP

/-- At the root `R`, `V(G_R) = V(G)` and `ψ(G_R) = ψ(G)`. -/
theorem subVerts_root [DecidableEq V] [DecidableEq I] (hJT : G.IsJunctionTree T bag) (R : I) :
    subVerts hJT R R = Finset.univ := by
  ext v
  simp only [subVerts, parentBag_root, Finset.sdiff_empty, Finset.mem_biUnion, mem_subtreeNodes,
    mem_bagFinset, Finset.mem_univ, iff_true]
  obtain ⟨Q, hQ⟩ := hJT.isTreeDecomposition.exists_mem_of_vertex v
  exact ⟨Q, hJT.isTree.isAncestor_root R Q, hQ⟩

theorem subVal_root [DecidableEq V] [DecidableEq I] (hJT : G.IsJunctionTree T bag) (w : V → ℚ)
    (R : I) : subVal hJT w R R = maxClusterWeight G w := by
  rw [subVal, subVerts_root, maxClusterWeightOn_univ]

/-- If `K` is an ancestor of `Q`, then `V(G_Q) ⊆ V(G_K)`. -/
theorem subVerts_subset_of_isAncestor [DecidableEq V] [DecidableEq I]
    (hJT : G.IsJunctionTree T bag) {R K Q : I} (hKQ : hJT.isTree.IsAncestor R K Q) :
    subVerts hJT R Q ⊆ subVerts hJT R K := by
  intro v hv
  obtain ⟨hv_u, hv_notPQ⟩ := Finset.mem_sdiff.mp hv
  obtain ⟨M, hMQ, hvM⟩ := Finset.mem_biUnion.mp hv_u
  have hMK : hJT.isTree.IsAncestor R K M :=
    hJT.isTree.isAncestor_trans hKQ (mem_subtreeNodes.mp hMQ)
  refine Finset.mem_sdiff.mpr
    ⟨Finset.mem_biUnion.mpr ⟨M, mem_subtreeNodes.mpr hMK, hvM⟩, fun hvPK ↦ ?_⟩
  by_cases hKR : K = R
  · rw [hKR, parentBag_root] at hvPK; exact Finset.notMem_empty v hvPK
  · rw [parentBag_of_ne hJT hKR] at hvPK
    have hPK_notQ : ¬ hJT.isTree.IsAncestor R Q (hJT.isTree.treeParent R K) := by
      intro hanc
      have h1 := hJT.isTree.isAncestor_trans hKQ hanc
      have hlen1 := hJT.isTree.vertexLength_le_of_isAncestor h1
      have hlen2 := hJT.isTree.vertexLength_treeParent_add_one hKR
      omega
    have ⟨_, _, hvPQ⟩ := mem_bag_and_parentBag_of_crossing hJT (mem_subtreeNodes.mp hMQ) hPK_notQ
      (mem_bagFinset.mp hvM) (mem_bagFinset.mp hvPK)
    exact hv_notPQ hvPQ

/-- If `Q` is a strict descendant of `K`, then `V(G_Q)` is disjoint from `bag K`. -/
theorem disjoint_subVerts_bag_of_strict_descendant [DecidableEq V] [DecidableEq I]
    (hJT : G.IsJunctionTree T bag) {R K Q : I} (hKQ : hJT.isTree.IsAncestor R K Q) (hne : Q ≠ K) :
    Disjoint (subVerts hJT R Q) (bagFinset bag K) := by
  rw [Finset.disjoint_left]
  intro v hvQ hvK
  have hQ_anc_K := isAncestor_of_mem_subVerts_of_mem_bag hJT hvQ hvK
  exact hne (hJT.isTree.isAncestor_antisymm hQ_anc_K hKQ)

/-- If neither `Q₁` nor `Q₂` is an ancestor of the other, then `V(G_{Q₁})` and `V(G_{Q₂})` are
disjoint and have no edges of `G` between them. -/
theorem disjoint_and_no_edge_subVerts_of_incomparable [DecidableEq V] [DecidableEq I]
    (hJT : G.IsJunctionTree T bag) {R Q₁ Q₂ : I}
    (h12 : ¬ hJT.isTree.IsAncestor R Q₁ Q₂) (h21 : ¬ hJT.isTree.IsAncestor R Q₂ Q₁) :
    Disjoint (subVerts hJT R Q₁) (subVerts hJT R Q₂) ∧
      ∀ u ∈ subVerts hJT R Q₁, ∀ v ∈ subVerts hJT R Q₂, ¬ G.Adj u v := by
  have hsec_disj : ∀ M : I, hJT.isTree.IsAncestor R Q₁ M → ¬ hJT.isTree.IsAncestor R Q₂ M := by
    intro M h1M h2M
    -- Both `Q₁` and `Q₂` lie on `uniquePath R M`, so one is an ancestor of the other.
    have hd1 := hJT.isTree.isAncestor_iff_dist_add_dist_eq.mp h1M
    have hd2 := hJT.isTree.isAncestor_iff_dist_add_dist_eq.mp h2M
    rcases le_total (T.dist R Q₁) (T.dist R Q₂) with hle | hle
    · apply h12
      rw [IsTree.isAncestor_def]
      have hp := hJT.isTree.uniquePath_append_of_mem_support h2M
      have hlen2 : (hJT.isTree.uniquePath R Q₂).length = T.dist R Q₂ :=
        hJT.isTree.uniquePath_length_eq_dist R Q₂
      have hlen1 : (hJT.isTree.uniquePath R Q₁).length = T.dist R Q₁ :=
        hJT.isTree.uniquePath_length_eq_dist R Q₁
      have hp1 := hJT.isTree.uniquePath_append_of_mem_support h1M
      have hget1 : (hJT.isTree.uniquePath R M).getVert (T.dist R Q₁) = Q₁ := by
        rw [← hp1, Walk.getVert_append]; simp [hlen1]
      have hget2 : (hJT.isTree.uniquePath R M).getVert (T.dist R Q₁) =
          (hJT.isTree.uniquePath R Q₂).getVert (T.dist R Q₁) := by
        rw [← hp, Walk.getVert_append]
        split_ifs with hlt
        · rfl
        · have heq : T.dist R Q₁ = T.dist R Q₂ := by omega
          rw [heq, ← hlen2, Nat.sub_self, Walk.getVert_zero, Walk.getVert_length]
      rw [← hget1, hget2]
      exact Walk.getVert_mem_support _ _
    · apply h21
      rw [IsTree.isAncestor_def]
      have hp := hJT.isTree.uniquePath_append_of_mem_support h1M
      have hlen1 : (hJT.isTree.uniquePath R Q₁).length = T.dist R Q₁ :=
        hJT.isTree.uniquePath_length_eq_dist R Q₁
      have hlen2 : (hJT.isTree.uniquePath R Q₂).length = T.dist R Q₂ :=
        hJT.isTree.uniquePath_length_eq_dist R Q₂
      have hp2 := hJT.isTree.uniquePath_append_of_mem_support h2M
      have hget2 : (hJT.isTree.uniquePath R M).getVert (T.dist R Q₂) = Q₂ := by
        rw [← hp2, Walk.getVert_append]; simp [hlen2]
      have hget1 : (hJT.isTree.uniquePath R M).getVert (T.dist R Q₂) =
          (hJT.isTree.uniquePath R Q₁).getVert (T.dist R Q₂) := by
        rw [← hp, Walk.getVert_append]
        split_ifs with hlt
        · rfl
        · have heq : T.dist R Q₂ = T.dist R Q₁ := by omega
          rw [heq, ← hlen1, Nat.sub_self, Walk.getVert_zero, Walk.getVert_length]
      rw [← hget2, hget1]
      exact Walk.getVert_mem_support _ _
  refine ⟨Finset.disjoint_left.mpr fun v hv₁ hv₂ ↦ ?_, fun u hu v hv hadj ↦ ?_⟩
  · obtain ⟨M, hM₁, hvM⟩ := Finset.mem_biUnion.mp (Finset.mem_sdiff.mp hv₁).1
    exact hsec_disj M (mem_subtreeNodes.mp hM₁)
      (isAncestor_of_mem_subVerts_of_mem_bag hJT hv₂ hvM)
  · obtain ⟨M, huM, hvM⟩ := hJT.isTreeDecomposition.exists_bag_of_adj hadj
    exact hsec_disj M (isAncestor_of_mem_subVerts_of_mem_bag hJT hu (mem_bagFinset.mpr huM))
      (isAncestor_of_mem_subVerts_of_mem_bag hJT hv (mem_bagFinset.mpr hvM))

/-- `V(G_K) \ K = ⨆_{Q child of K} V(G_Q)`. -/
theorem subVerts_sdiff_bag_eq_biUnion_children [DecidableEq V] [DecidableEq I]
    (hJT : G.IsJunctionTree T bag) (R K : I) :
    subVerts hJT R K \ bagFinset bag K = (childrenNodes hJT R K).biUnion (subVerts hJT R) := by
  ext v
  simp only [Finset.mem_sdiff, Finset.mem_biUnion, mem_childrenNodes]
  constructor
  · rintro ⟨hvK, hvnotK⟩
    obtain ⟨M, hMK, hvM⟩ := Finset.mem_biUnion.mp (Finset.mem_sdiff.mp hvK).1
    have hMne : M ≠ K := fun heq ↦ hvnotK (heq ▸ hvM)
    obtain ⟨Q, ⟨hQch, hQM⟩, _⟩ :=
      (hJT.isTree.mem_sector_ne_iff_existsUnique_child (o := R)).mp ⟨mem_subtreeNodes.mp hMK, hMne⟩
    refine ⟨Q, hQch, Finset.mem_sdiff.mpr
      ⟨Finset.mem_biUnion.mpr ⟨M, mem_subtreeNodes.mpr hQM, hvM⟩, ?_⟩⟩
    rw [parentBag_of_ne hJT hQch.ne_root, hJT.isTree.isAncestor_treeParent_of_isChild hQch]
    exact hvnotK
  · rintro ⟨Q, hQch, hvQ⟩
    exact ⟨subVerts_subset_of_isAncestor hJT hQch.isAncestor hvQ,
      Finset.disjoint_left.mp (disjoint_subVerts_bag_of_strict_descendant hJT hQch.isAncestor
        hQch.ne.symm) hvQ⟩

/-- Distinct children of `K` have disjoint subproblem vertex sets with no cross edges. -/
theorem children_subVerts_disjoint_and_no_edges [DecidableEq V] [DecidableEq I]
    (hJT : G.IsJunctionTree T bag) (R K : I) :
    ((childrenNodes hJT R K : Set I).PairwiseDisjoint (subVerts hJT R)) ∧
      ∀ Q₁ ∈ childrenNodes hJT R K, ∀ Q₂ ∈ childrenNodes hJT R K, Q₁ ≠ Q₂ →
        ∀ u ∈ subVerts hJT R Q₁, ∀ v ∈ subVerts hJT R Q₂, ¬ G.Adj u v := by
  have hincomp : ∀ {Q₁ Q₂ : I}, hJT.isTree.IsChild R K Q₁ → hJT.isTree.IsChild R K Q₂ → Q₁ ≠ Q₂ →
      ¬ hJT.isTree.IsAncestor R Q₁ Q₂ ∧ ¬ hJT.isTree.IsAncestor R Q₂ Q₁ := by
    intro Q₁ Q₂ h1 h2 hne
    have hdisj := hJT.isTree.disjoint_sector_of_isChild_ne h1 h2 hne
    exact ⟨fun h ↦ Set.disjoint_left.mp hdisj h (hJT.isTree.self_mem_sector R Q₂),
      fun h ↦ Set.disjoint_left.mp hdisj (hJT.isTree.self_mem_sector R Q₁) h⟩
  refine ⟨fun Q₁ h1 Q₂ h2 hne ↦ ?_, fun Q₁ h1 Q₂ h2 hne ↦ ?_⟩
  · obtain ⟨h12, h21⟩ := hincomp (mem_childrenNodes.mp h1) (mem_childrenNodes.mp h2) hne
    exact (disjoint_and_no_edge_subVerts_of_incomparable hJT h12 h21).1
  · obtain ⟨h12, h21⟩ := hincomp (mem_childrenNodes.mp h1) (mem_childrenNodes.mp h2) hne
    exact (disjoint_and_no_edge_subVerts_of_incomparable hJT h12 h21).2

/-- `ψ(G_K - K) = ∑_{Q child of K} ψ(G_Q)`. -/
theorem maxClusterWeightOn_subVerts_sdiff_bag [DecidableEq V] [DecidableEq I]
    (hJT : G.IsJunctionTree T bag) (w : V → ℚ) (R K : I) :
    maxClusterWeightOn G w (subVerts hJT R K \ bagFinset bag K) =
      ∑ Q ∈ childrenNodes hJT R K, subVal hJT w R Q := by
  rw [subVerts_sdiff_bag_eq_biUnion_children]
  obtain ⟨hpd, hno⟩ := children_subVerts_disjoint_and_no_edges hJT R K
  exact maxClusterWeightOn_biUnion_of_no_edges w hpd hno

/-- The child surplus `Δ_M = ψ(G_M) - ∑_{Z child of M} ψ(G_Z)` is always nonnegative. -/
theorem childSurplus_nonneg [DecidableEq V] [DecidableEq I] (hJT : G.IsJunctionTree T bag)
    (w : V → ℚ) (R M : I) : 0 ≤ childSurplus hJT w R M := by
  rw [childSurplus, ← maxClusterWeightOn_subVerts_sdiff_bag hJT w R M, subVal]
  have hle := maxClusterWeightOn_mono (G := G) w
    (Finset.sdiff_subset : subVerts hJT R M \ bagFinset bag M ⊆ subVerts hJT R M)
  linarith

/-- Leaf base case (`main.tex:257-260`): if `K` has no children, `V(G_K) = K \ P(K)` is a clique,
so `ψ(G_K) = ω(G_K)` (and equals `w(K \ P(K))` when weights are nonnegative). -/
theorem subVerts_of_leaf [DecidableEq V] [DecidableEq I] (hJT : G.IsJunctionTree T bag)
    {R K : I} (hleaf : childrenNodes hJT R K = ∅) :
    subVerts hJT R K = bagFinset bag K \ parentBag hJT R K := by
  have hsub : subVerts hJT R K \ bagFinset bag K = ∅ := by
    rw [subVerts_sdiff_bag_eq_biUnion_children, hleaf, Finset.biUnion_empty]
  ext v
  simp only [subVerts, Finset.mem_sdiff, Finset.mem_biUnion, mem_subtreeNodes]
  constructor
  · rintro ⟨⟨Q, hQ, hvQ⟩, hvnotP⟩
    have hvK : v ∈ bagFinset bag K := by
      by_contra hvnotK
      have hv_in : v ∈ subVerts hJT R K \ bagFinset bag K :=
        Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr
          ⟨Finset.mem_biUnion.mpr ⟨Q, mem_subtreeNodes.mpr hQ, hvQ⟩, hvnotP⟩, hvnotK⟩
      rw [hsub] at hv_in
      exact Finset.notMem_empty v hv_in
    exact ⟨hvK, hvnotP⟩
  · rintro ⟨hvK, hvnotP⟩
    exact ⟨⟨K, hJT.isTree.isAncestor_refl R K, hvK⟩, hvnotP⟩

end FiniteSubtreeProps

end CliqueTreeSetup

section Section3Results

variable {V I : Type*} [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I]
variable {G : SimpleGraph V} {T : SimpleGraph I} {bag : I → Set V}

/-- Every clique contained in `V(G_K)` lies inside `bag Q \ P(K)` for some `Q ∈ T_K`. -/
theorem exists_subtree_bag_containing_clique (hJT : G.IsJunctionTree T bag) (R K : I)
    {C : Finset V} (hC_sub : C ⊆ subVerts hJT R K) (hC_cl : G.IsClique (C : Set V)) :
    ∃ Q ∈ subtreeNodes hJT R K, C ⊆ bagFinset bag Q \ parentBag hJT R K := by
  by_cases hne : C.Nonempty
  · obtain ⟨M, hMmax, hCM⟩ := G.exists_mem_maximalCliquesFinset_of_isClique hC_cl
    obtain ⟨Q, hQ⟩ := hJT.exists_bag_eq_of_maximal_isClique (mem_maximalCliquesFinset_iff.mp hMmax)
    obtain ⟨v₀, hv₀⟩ := hne
    have hv₀Q : v₀ ∈ bagFinset bag Q := mem_bagFinset.mpr (hQ.symm ▸ Finset.mem_coe.mpr (hCM hv₀))
    have hQK : hJT.isTree.IsAncestor R K Q :=
      isAncestor_of_mem_subVerts_of_mem_bag hJT (hC_sub hv₀) hv₀Q
    refine ⟨Q, mem_subtreeNodes.mpr hQK, fun v hv ↦ Finset.mem_sdiff.mpr
      ⟨mem_bagFinset.mpr (hQ.symm ▸ Finset.mem_coe.mpr (hCM hv)),
        (Finset.mem_sdiff.mp (hC_sub hv)).2⟩⟩
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne]
    exact ⟨K, self_mem_subtreeNodes hJT R K, Finset.empty_subset _⟩

/-- **Proposition 3.1 (`lem:chordal-clusters`)**: for every cluster `C` of a solution `S_K` of
`G_K`, there exists a node `Q ∈ T_K` such that `C ⊆ Q \ P(K)`. -/
theorem prop_chordal_clusters (hJT : G.IsJunctionTree T bag) (R K : I) {S C : Finset V}
    (hS : S ⊆ subVerts hJT R K) (hC : IsClusterOf G S C) :
    ∃ Q ∈ subtreeNodes hJT R K, C ⊆ bagFinset bag Q \ parentBag hJT R K :=
  exists_subtree_bag_containing_clique hJT R K (hC.subset.trans hS) hC.isClique

/-- No-intersection case (`main.tex:278-281`): if an optimal solution `S` of `G_K` is disjoint
from `K`, then `ψ(G_K) = ∑_{Q child of K} ψ(G_Q)`. -/
theorem subVal_of_disjoint_bag (hJT : G.IsJunctionTree T bag) (w : V → ℚ) (R K : I)
    {S : Finset V} (hS_sub : S ⊆ subVerts hJT R K) (hS_sol : IsClusterSolution G S)
    (hS_opt : setWeight w S = subVal hJT w R K) (hdisj : Disjoint S (bagFinset bag K)) :
    subVal hJT w R K = ∑ Q ∈ childrenNodes hJT R K, subVal hJT w R Q := by
  have hsub : S ⊆ subVerts hJT R K \ bagFinset bag K :=
    Finset.subset_sdiff.mpr ⟨hS_sub, hdisj⟩
  have hle1 : subVal hJT w R K ≤ ∑ Q ∈ childrenNodes hJT R K, subVal hJT w R Q := by
    rw [← hS_opt, ← maxClusterWeightOn_subVerts_sdiff_bag hJT w R K]
    exact setWeight_le_maxClusterWeightOn hsub hS_sol
  have hle2 : ∑ Q ∈ childrenNodes hJT R K, subVal hJT w R Q ≤ subVal hJT w R K := by
    have := childSurplus_nonneg hJT w R K
    rw [childSurplus] at this
    linarith
  exact le_antisymm hle1 hle2

/-- Key separation lemma: if `C` is a clique intersecting `bag K` and `Q ∈ T_K` satisfies
`Disjoint (bagFinset bag Q) C`, then `V(G_Q)` is completely disjoint from `N[C]`. -/
theorem disjoint_subVerts_closedNeighbors_of_disjoint_bag (hJT : G.IsJunctionTree T bag)
    {R K Q : I} (hQK : hJT.isTree.IsAncestor R K Q) {C : Finset V}
    (hC_cl : G.IsClique (C : Set V)) (hCK : (C ∩ bagFinset bag K).Nonempty)
    (hQC : Disjoint (bagFinset bag Q) C) :
    Disjoint (subVerts hJT R Q) (closedNeighborFinset G C) := by
  have hQneK : Q ≠ K := by
    rintro rfl
    obtain ⟨c, hc⟩ := hCK
    exact Finset.disjoint_left.mp hQC (Finset.mem_inter.mp hc).2 (Finset.mem_inter.mp hc).1
  obtain ⟨c, hc⟩ := hCK
  have hcC : c ∈ C := (Finset.mem_inter.mp hc).1
  have hcK : c ∈ bagFinset bag K := (Finset.mem_inter.mp hc).2
  have hK_notQ : ¬ hJT.isTree.IsAncestor R Q K :=
    fun h ↦ hQneK (hJT.isTree.isAncestor_antisymm h hQK)
  -- Helper: no bag inside `T_Q` can contain any vertex of `C`.
  have hno_C_in_TQ : ∀ M : I, hJT.isTree.IsAncestor R Q M → ∀ x ∈ C, x ∉ bagFinset bag M := by
    intro M hQM x hxC hxM
    by_cases hxc : x = c
    · subst hxc
      have ⟨_, hxQ, _⟩ := mem_bag_and_parentBag_of_crossing hJT hQM hK_notQ
        (mem_bagFinset.mp hxM) (mem_bagFinset.mp hcK)
      exact Finset.disjoint_left.mp hQC hxQ hxC
    · obtain ⟨B₁, hxB₁, hcB₁⟩ := hJT.isTreeDecomposition.exists_bag_of_adj (hC_cl hxC hcC hxc)
      by_cases hB₁Q : hJT.isTree.IsAncestor R Q B₁
      · have ⟨_, hcQ, _⟩ := mem_bag_and_parentBag_of_crossing hJT hB₁Q hK_notQ hcB₁
          (mem_bagFinset.mp hcK)
        exact Finset.disjoint_left.mp hQC hcQ hcC
      · have ⟨_, hxQ, _⟩ := mem_bag_and_parentBag_of_crossing hJT hQM hB₁Q
          (mem_bagFinset.mp hxM) hxB₁
        exact Finset.disjoint_left.mp hQC hxQ hxC
  rw [Finset.disjoint_left]
  intro y hyQ hyN
  rcases mem_closedNeighborFinset.mp hyN with hyC | ⟨x, hxC, hxy⟩
  · obtain ⟨M, hMQ, hyM⟩ := Finset.mem_biUnion.mp (Finset.mem_sdiff.mp hyQ).1
    exact hno_C_in_TQ M (mem_subtreeNodes.mp hMQ) y hyC hyM
  · obtain ⟨B₀, hxB₀, hyB₀⟩ := hJT.isTreeDecomposition.exists_bag_of_adj hxy
    have hB₀Q : hJT.isTree.IsAncestor R Q B₀ :=
      isAncestor_of_mem_subVerts_of_mem_bag hJT hyQ (mem_bagFinset.mpr hyB₀)
    exact hno_C_in_TQ B₀ hB₀Q x hxC (mem_bagFinset.mpr hxB₀)

/-- **Lemma 3.2 (`lem:subproblem`)**: if `C ⊆ V(G_K)` is a clique with `C ∩ K ≠ ∅`, then every
connected component of `G_K - N[C]` is a connected component of `G_Q` for some node `Q ∈ T_K \ {K}`.
-/
theorem lemma_subproblem (hJT : G.IsJunctionTree T bag) (R K : I) {C : Finset V}
    (hC_cl : G.IsClique (C : Set V)) (hCK : (C ∩ bagFinset bag K).Nonempty)
    (A : (G.induce
      ((subVerts hJT R K \ closedNeighborFinset G C : Finset V) : Set V)).ConnectedComponent) :
    ∃ (Q : I) (_ : Q ∈ subtreeNodes hJT R K) (_ : Q ≠ K),
      ∃ A' : (G.induce ((subVerts hJT R Q : Finset V) : Set V)).ConnectedComponent,
        (Subtype.val '' A.supp : Set V) = Subtype.val '' A'.supp := by
  classical
  let U := subVerts hJT R K \ closedNeighborFinset G C
  let Averts : Set V := Subtype.val '' A.supp
  have hA_ne : Averts.Nonempty := by
    obtain ⟨x, hx⟩ := A.nonempty_supp
    exact ⟨x.1, x, hx, rfl⟩
  have hA_sub_U : Averts ⊆ (U : Set V) := by
    rintro v ⟨x, _, rfl⟩; exact Finset.mem_coe.mpr x.2
  have hA_sub_K : Averts ⊆ (subVerts hJT R K : Set V) :=
    hA_sub_U.trans (Finset.coe_subset.mpr Finset.sdiff_subset)
  -- Pick `Q ∈ T_K` of maximum depth (`T.vertexLength R Q`) with `Averts ⊆ V(G_Q)`.
  let cands : Finset I := (subtreeNodes hJT R K).filter fun Q ↦ Averts ⊆ (subVerts hJT R Q : Set V)
  have hcands_ne : cands.Nonempty :=
    ⟨K, Finset.mem_filter.mpr ⟨self_mem_subtreeNodes hJT R K, hA_sub_K⟩⟩
  obtain ⟨Q, hQ_mem, hQ_max⟩ := Finset.exists_max_image cands (fun Q ↦ T.vertexLength R Q) hcands_ne
  obtain ⟨hQT, hA_sub_Q⟩ := Finset.mem_filter.mp hQ_mem
  have hQK : hJT.isTree.IsAncestor R K Q := mem_subtreeNodes.mp hQT
  -- Show `Disjoint (bagFinset bag Q) C`.
  have hQC : Disjoint (bagFinset bag Q) C := by
    rw [Finset.disjoint_left]
    intro x hxQ hxC
    -- Since `Q` is a clique containing `x ∈ C`, `Q ⊆ N[C]`, so `Averts` is disjoint from `bag Q`.
    have hA_disj_Q : ∀ v ∈ Averts, v ∉ bagFinset bag Q := by
      intro v hvA hvQ
      have hvN : v ∈ closedNeighborFinset G C := by
        rcases eq_or_ne x v with rfl | hxv
        · exact subset_closedNeighborFinset G C hxC
        · exact mem_closedNeighborFinset.mpr
            (.inr ⟨x, hxC, bagFinset_isClique hJT Q hxQ hvQ hxv⟩)
      exact (Finset.mem_sdiff.mp (Finset.mem_coe.mp (hA_sub_U hvA))).2 hvN
    -- Hence `Averts ⊆ V(G_Q) \ Q = ⋃_{Z child of Q} V(G_Z)`.
    obtain ⟨v₀, hv₀A⟩ := hA_ne
    have hv₀_diff : v₀ ∈ subVerts hJT R Q \ bagFinset bag Q :=
      Finset.mem_sdiff.mpr ⟨Finset.mem_coe.mp (hA_sub_Q hv₀A), hA_disj_Q v₀ hv₀A⟩
    rw [subVerts_sdiff_bag_eq_biUnion_children] at hv₀_diff
    obtain ⟨Z, hZch, hv₀Z⟩ := Finset.mem_biUnion.mp hv₀_diff
    -- Since `A` is connected and child subproblems have no cross edges, `Averts ⊆ V(G_Z)`.
    have hA_sub_Z : Averts ⊆ (subVerts hJT R Z : Set V) := by
      intro v hvA
      obtain ⟨xv, hxv, rfl⟩ := hvA
      obtain ⟨xv₀, hxv₀, hEq₀⟩ := hv₀A
      have hreach : (G.induce (U : Set V)).Reachable xv₀ xv :=
        ConnectedComponent.exact (hxv₀.trans hxv.symm)
      obtain ⟨p⟩ := hreach
      have hwalk : ∀ {a b : (U : Set V)} (q : (G.induce (U : Set V)).Walk a b),
          (∀ t ∈ q.support, t.1 ∈ Averts) → a.1 ∈ subVerts hJT R Z → b.1 ∈ subVerts hJT R Z := by
        intro a b q hq haZ
        induction q with
        | nil => exact haZ
        | @cons u w t huw rest ih =>
          have hw_diff : w.1 ∈ subVerts hJT R Q \ bagFinset bag Q :=
            Finset.mem_sdiff.mpr ⟨Finset.mem_coe.mp (hA_sub_Q (hq w (by simp))),
              hA_disj_Q w.1 (hq w (by simp))⟩
          rw [subVerts_sdiff_bag_eq_biUnion_children] at hw_diff
          obtain ⟨Z', hZ'ch, hwZ'⟩ := Finset.mem_biUnion.mp hw_diff
          have hZZ' : Z = Z' := by
            by_contra hne
            exact (children_subVerts_disjoint_and_no_edges hJT R Q).2 Z hZch Z' hZ'ch hne
              u.1 haZ w.1 hwZ' huw
          exact ih (fun s hs ↦ hq s (by simp [hs])) (hZZ' ▸ hwZ')
      have hpA : ∀ t ∈ p.support, t.1 ∈ Averts := fun t ht ↦ by
        have htr : (G.induce (U : Set V)).Reachable xv₀ t := ⟨p.takeUntil t ht⟩
        refine ⟨t, ?_, rfl⟩
        change (G.induce (U : Set V)).connectedComponentMk t = A
        rw [← hxv₀]
        exact ConnectedComponent.sound htr.symm
      exact hwalk p hpA (hEq₀ ▸ hv₀Z)
    have hZ_in : Z ∈ cands := Finset.mem_filter.mpr
      ⟨mem_subtreeNodes.mpr
        (hJT.isTree.isAncestor_trans hQK (mem_childrenNodes.mp hZch).isAncestor),
        hA_sub_Z⟩
    have hle := hQ_max Z hZ_in
    have hgt := (mem_childrenNodes.mp hZch).vertexLength_eq
    omega
  have hQneK : Q ≠ K := by
    rintro rfl
    obtain ⟨c, hc⟩ := hCK
    exact Finset.disjoint_left.mp hQC (Finset.mem_inter.mp hc).2 (Finset.mem_inter.mp hc).1
  have hQ_disj_N : Disjoint (subVerts hJT R Q) (closedNeighborFinset G C) :=
    disjoint_subVerts_closedNeighbors_of_disjoint_bag hJT hQK hC_cl hCK hQC
  have hQ_sub_U : subVerts hJT R Q ⊆ U :=
    Finset.subset_sdiff.mpr ⟨subVerts_subset_of_isAncestor hJT hQK, hQ_disj_N⟩
  obtain ⟨v₀, hv₀A⟩ := hA_ne
  obtain ⟨xv₀, hxv₀, rfl⟩ := hv₀A
  let y₀ : (subVerts hJT R Q : Set V) := ⟨xv₀.1, hA_sub_Q ⟨xv₀, hxv₀, rfl⟩⟩
  refine ⟨Q, hQT, hQneK, (G.induce (subVerts hJT R Q : Set V)).connectedComponentMk y₀, ?_⟩
  ext v
  constructor
  · rintro ⟨x, hx, rfl⟩
    have hreach : (G.induce (U : Set V)).Reachable xv₀ x :=
      ConnectedComponent.exact (hxv₀.trans hx.symm)
    obtain ⟨p⟩ := hreach
    have hwalk : ∀ {a b : (U : Set V)} (q : (G.induce (U : Set V)).Walk a b)
        (hq : ∀ t ∈ q.support, t.1 ∈ subVerts hJT R Q),
        (G.induce (subVerts hJT R Q : Set V)).Reachable
          ⟨a.1, hq a q.start_mem_support⟩
          ⟨b.1, hq b q.end_mem_support⟩ := by
      intro a b q hq
      induction q with
      | nil => exact Reachable.refl _
      | @cons u w t huw rest ih =>
        have huQ : u.1 ∈ subVerts hJT R Q := hq u (by simp)
        have hwQ : w.1 ∈ subVerts hJT R Q := hq w (by simp)
        have hadj : (G.induce (subVerts hJT R Q : Set V)).Adj ⟨u.1, huQ⟩ ⟨w.1, hwQ⟩ := huw
        exact hadj.reachable.trans (ih fun s hs ↦ hq s (by simp [hs]))
    have hpQ : ∀ t ∈ p.support, t.1 ∈ subVerts hJT R Q := fun t ht ↦ by
      have htr : (G.induce (U : Set V)).Reachable xv₀ t := ⟨p.takeUntil t ht⟩
      have htA : t ∈ A.supp := by
        change (G.induce (U : Set V)).connectedComponentMk t = A
        rw [← hxv₀]; exact ConnectedComponent.sound htr.symm
      exact Finset.mem_coe.mp (hA_sub_Q ⟨t, htA, rfl⟩)
    refine ⟨⟨x.1, hpQ x p.end_mem_support⟩, ?_, rfl⟩
    exact ConnectedComponent.sound (hwalk p hpQ).symm
  · rintro ⟨y, hy, rfl⟩
    have hreach : (G.induce (subVerts hJT R Q : Set V)).Reachable y₀ y :=
      (ConnectedComponent.exact hy).symm
    obtain ⟨p⟩ := hreach
    have hwalk : ∀ {a b : (subVerts hJT R Q : Set V)}
        (q : (G.induce (subVerts hJT R Q : Set V)).Walk a b),
        (G.induce (U : Set V)).Reachable ⟨a.1, hQ_sub_U a.2⟩ ⟨b.1, hQ_sub_U b.2⟩ := by
      intro a b q
      induction q with
      | nil => exact Reachable.refl _
      | @cons u w t huw rest ih =>
        have hadj : (G.induce (U : Set V)).Adj ⟨u.1, hQ_sub_U u.2⟩ ⟨w.1, hQ_sub_U w.2⟩ := huw
        exact hadj.reachable.trans ih
    refine ⟨⟨y.1, hQ_sub_U y.2⟩, ?_, rfl⟩
    change (G.induce (U : Set V)).connectedComponentMk ⟨y.1, hQ_sub_U y.2⟩ = A
    rw [← hxv₀]
    exact ConnectedComponent.sound (hwalk p).symm

omit [Fintype I] in
/-- Monotonicity of bag intersection along tree paths from `K`: if `C` is a clique intersecting
`bag K`, `Z ∈ T_K \ {K}`, and `bag Z` intersects `C`, then `P(Z)` also intersects `C`. -/
theorem parentBag_inter_nonempty_of_bag_inter (hJT : G.IsJunctionTree T bag) {R K Z : I}
    (hZK : hJT.isTree.IsAncestor R K Z) (hZne : Z ≠ K) {C : Finset V}
    (hC_cl : G.IsClique (C : Set V)) (hCK : (C ∩ bagFinset bag K).Nonempty)
    (hZC : (bagFinset bag Z ∩ C).Nonempty) : (parentBag hJT R Z ∩ C).Nonempty := by
  have hZR : Z ≠ R := by
    intro h; subst h
    exact hZne (hJT.isTree.isAncestor_antisymm hZK (hJT.isTree.isAncestor_root Z K)).symm
  obtain ⟨x, hx⟩ := hZC
  have hxZ := (Finset.mem_inter.mp hx).1
  have hxC := (Finset.mem_inter.mp hx).2
  obtain ⟨c, hc⟩ := hCK
  have hcC := (Finset.mem_inter.mp hc).1
  have hcK := (Finset.mem_inter.mp hc).2
  have hK_notZ : ¬ hJT.isTree.IsAncestor R Z K :=
    fun h ↦ hZne (hJT.isTree.isAncestor_antisymm h hZK)
  by_cases hxc : x = c
  · subst hxc
    have ⟨_, _, hxPZ⟩ := mem_bag_and_parentBag_of_crossing hJT (hJT.isTree.isAncestor_refl R Z)
      hK_notZ (mem_bagFinset.mp hxZ) (mem_bagFinset.mp hcK)
    exact ⟨x, Finset.mem_inter.mpr ⟨hxPZ, hxC⟩⟩
  · obtain ⟨B₀, hxB₀, hcB₀⟩ := hJT.isTreeDecomposition.exists_bag_of_adj (hC_cl hxC hcC hxc)
    by_cases hB₀Z : hJT.isTree.IsAncestor R Z B₀
    · have ⟨_, _, hcPZ⟩ := mem_bag_and_parentBag_of_crossing hJT hB₀Z hK_notZ hcB₀
        (mem_bagFinset.mp hcK)
      exact ⟨c, Finset.mem_inter.mpr ⟨hcPZ, hcC⟩⟩
    · have ⟨_, _, hxPZ⟩ := mem_bag_and_parentBag_of_crossing hJT (hJT.isTree.isAncestor_refl R Z)
        hB₀Z (mem_bagFinset.mp hxZ) hxB₀
      exact ⟨x, Finset.mem_inter.mpr ⟨hxPZ, hxC⟩⟩

/-- Exact subtree decomposition (`main.tex:359`): if `C ⊆ V(G_K)` is a clique with `C ∩ K ≠ ∅`,
then `V(G_K) \ N[C]` is the disjoint union (with no cross edges) of `V(G_Z)` over
`Z ∈ survivingRoots hJT R K C`. -/
theorem subVerts_sdiff_closedNeighbors_eq_biUnion (hJT : G.IsJunctionTree T bag) (R K : I)
    {C : Finset V} (hC_cl : G.IsClique (C : Set V)) (hCK : (C ∩ bagFinset bag K).Nonempty) :
    subVerts hJT R K \ closedNeighborFinset G C =
      (survivingRoots hJT R K C).biUnion (subVerts hJT R) := by
  classical
  ext v
  simp only [Finset.mem_sdiff, Finset.mem_biUnion, survivingRoots, Finset.mem_filter,
    Finset.mem_singleton, mem_subtreeNodes]
  constructor
  · rintro ⟨hvK, hvnotN⟩
    obtain ⟨M, hMK, hvM⟩ := Finset.mem_biUnion.mp (Finset.mem_sdiff.mp hvK).1
    have hM_disj : Disjoint (bagFinset bag M) C := by
      rw [Finset.disjoint_left]
      intro c hcM hcC
      apply hvnotN
      rcases eq_or_ne c v with rfl | hcv
      · exact subset_closedNeighborFinset G C hcC
      · exact mem_closedNeighborFinset.mpr
          (.inr ⟨c, hcC, bagFinset_isClique hJT M hcM hvM hcv⟩)
    -- Walk up from `M` to `K`: take the highest ancestor `Z` of `M` in `T_K` disjoint from `C`.
    let ancs : Finset I := (subtreeNodes hJT R K).filter fun Z ↦
      hJT.isTree.IsAncestor R Z M ∧ Disjoint (bagFinset bag Z) C
    have hancs_ne : ancs.Nonempty :=
      ⟨M, Finset.mem_filter.mpr ⟨hMK, hJT.isTree.isAncestor_refl R M, hM_disj⟩⟩
    obtain ⟨Z, hZ_mem, hZ_min⟩ := Finset.exists_min_image ancs (fun Z ↦ T.vertexLength R Z) hancs_ne
    obtain ⟨hZK_mem, hZM, hZ_disj⟩ := Finset.mem_filter.mp hZ_mem
    have hZK := mem_subtreeNodes.mp hZK_mem
    have hZneK : Z ≠ K := by
      rintro rfl
      obtain ⟨c, hc⟩ := hCK
      exact Finset.disjoint_left.mp hZ_disj (Finset.mem_inter.mp hc).2 (Finset.mem_inter.mp hc).1
    have hZR : Z ≠ R := by
      intro h; subst h
      exact hZneK (hJT.isTree.isAncestor_antisymm hZK (hJT.isTree.isAncestor_root Z K)).symm
    let pZ := hJT.isTree.treeParent R Z
    have hpZK : hJT.isTree.IsAncestor R K pZ := by
      rcases (hJT.isTree.isAncestor_iff_eq_or_isAncestor_treeParent hZR).mp hZK with rfl | h
      · exact (hZneK rfl).elim
      · exact h
    have hpZM : hJT.isTree.IsAncestor R pZ M :=
      hJT.isTree.isAncestor_trans (hJT.isTree.treeParent_isAncestor hZR) hZM
    have hpZ_hit : (parentBag hJT R Z ∩ C).Nonempty := by
      rw [parentBag_of_ne hJT hZR]
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      have hpZ_disj : Disjoint (bagFinset bag pZ) C := Finset.disjoint_iff_inter_eq_empty.mpr hempty
      have hpZ_in : pZ ∈ ancs := Finset.mem_filter.mpr ⟨mem_subtreeNodes.mpr hpZK, hpZM, hpZ_disj⟩
      have hle := hZ_min pZ hpZ_in
      have hlen : T.vertexLength R pZ + 1 = T.vertexLength R Z :=
        hJT.isTree.vertexLength_treeParent_add_one hZR
      omega
    have hv_notPZ : v ∉ parentBag hJT R Z := by
      intro hvPZ
      obtain ⟨c, hc⟩ := hpZ_hit
      have hcPZ := (Finset.mem_inter.mp hc).1
      have hcC := (Finset.mem_inter.mp hc).2
      rw [parentBag_of_ne hJT hZR] at hvPZ hcPZ
      apply hvnotN
      rcases eq_or_ne c v with rfl | hcv
      · exact subset_closedNeighborFinset G C hcC
      · exact mem_closedNeighborFinset.mpr
          (.inr ⟨c, hcC, bagFinset_isClique hJT pZ hcPZ hvPZ hcv⟩)
    exact ⟨Z, ⟨⟨hZK, hZneK⟩, hZ_disj, hpZ_hit⟩,
      Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨M, mem_subtreeNodes.mpr hZM, hvM⟩, hv_notPZ⟩⟩
  · rintro ⟨Z, ⟨⟨hZK, _⟩, hZ_disj, _⟩, hvZ⟩
    exact ⟨subVerts_subset_of_isAncestor hJT hZK hvZ,
      Finset.disjoint_left.mp
        (disjoint_subVerts_closedNeighbors_of_disjoint_bag hJT hZK hC_cl hCK hZ_disj) hvZ⟩

/-- Distinct surviving roots are incomparable, hence their subproblems are disjoint with no cross
edges. -/
theorem survivingRoots_disjoint_and_no_edges (hJT : G.IsJunctionTree T bag) (R K : I)
    {C : Finset V} (hC_cl : G.IsClique (C : Set V)) (hCK : (C ∩ bagFinset bag K).Nonempty) :
    ((survivingRoots hJT R K C : Set I).PairwiseDisjoint (subVerts hJT R)) ∧
      ∀ Z₁ ∈ survivingRoots hJT R K C, ∀ Z₂ ∈ survivingRoots hJT R K C, Z₁ ≠ Z₂ →
        ∀ u ∈ subVerts hJT R Z₁, ∀ v ∈ subVerts hJT R Z₂, ¬ G.Adj u v := by
  have hincomp : ∀ Z₁ ∈ survivingRoots hJT R K C, ∀ Z₂ ∈ survivingRoots hJT R K C, Z₁ ≠ Z₂ →
      ¬ hJT.isTree.IsAncestor R Z₁ Z₂ := by
    intro Z₁ h1 Z₂ h2 hne h12
    classical
    obtain ⟨h1_sub, h1_disj, _⟩ := Finset.mem_filter.mp h1
    obtain ⟨h2_sub, _, h2_hit⟩ := Finset.mem_filter.mp h2
    have hZ₂K := mem_subtreeNodes.mp (Finset.mem_sdiff.mp h2_sub).1
    have hZ₂neK : Z₂ ≠ K := by simpa using (Finset.mem_sdiff.mp h2_sub).2
    have hZ₂R : Z₂ ≠ R := by
      intro h; subst h
      exact hZ₂neK (hJT.isTree.isAncestor_antisymm hZ₂K (hJT.isTree.isAncestor_root Z₂ K)).symm
    have hZ₁_pZ₂ : hJT.isTree.IsAncestor R Z₁ (hJT.isTree.treeParent R Z₂) := by
      rcases (hJT.isTree.isAncestor_iff_eq_or_isAncestor_treeParent hZ₂R).mp h12 with rfl | h
      · exact (hne rfl).elim
      · exact h
    have hpZ₂_hit : (bagFinset bag (hJT.isTree.treeParent R Z₂) ∩ C).Nonempty := by
      rwa [parentBag_of_ne hJT hZ₂R] at h2_hit
    -- Walk up from `treeParent R Z₂` to `Z₁`: monotonicity along `T_K` would force `Z₁ ∩ C ≠ ∅`.
    obtain ⟨x, hx⟩ := hpZ₂_hit
    have hxP := (Finset.mem_inter.mp hx).1
    have hxC := (Finset.mem_inter.mp hx).2
    obtain ⟨c, hc⟩ := hCK
    have hcC := (Finset.mem_inter.mp hc).1
    have hcK := (Finset.mem_inter.mp hc).2
    have hZ₁K := mem_subtreeNodes.mp (Finset.mem_sdiff.mp h1_sub).1
    have hZ₁neK : Z₁ ≠ K := by simpa using (Finset.mem_sdiff.mp h1_sub).2
    have hK_notZ₁ : ¬ hJT.isTree.IsAncestor R Z₁ K :=
      fun h ↦ hZ₁neK (hJT.isTree.isAncestor_antisymm h hZ₁K)
    by_cases hxc : x = c
    · subst hxc
      have ⟨_, hxZ₁, _⟩ := mem_bag_and_parentBag_of_crossing hJT hZ₁_pZ₂ hK_notZ₁
        (mem_bagFinset.mp hxP) (mem_bagFinset.mp hcK)
      exact Finset.disjoint_left.mp h1_disj hxZ₁ hxC
    · obtain ⟨B₀, hxB₀, hcB₀⟩ := hJT.isTreeDecomposition.exists_bag_of_adj (hC_cl hxC hcC hxc)
      by_cases hB₀Z₁ : hJT.isTree.IsAncestor R Z₁ B₀
      · have ⟨_, hcZ₁, _⟩ := mem_bag_and_parentBag_of_crossing hJT hB₀Z₁ hK_notZ₁ hcB₀
          (mem_bagFinset.mp hcK)
        exact Finset.disjoint_left.mp h1_disj hcZ₁ hcC
      · have ⟨_, hxZ₁, _⟩ := mem_bag_and_parentBag_of_crossing hJT hZ₁_pZ₂ hB₀Z₁
          (mem_bagFinset.mp hxP) hxB₀
        exact Finset.disjoint_left.mp h1_disj hxZ₁ hxC
  refine ⟨fun Z₁ h1 Z₂ h2 hne ↦ ?_, fun Z₁ h1 Z₂ h2 hne ↦ ?_⟩
  · exact (disjoint_and_no_edge_subVerts_of_incomparable hJT (hincomp Z₁ h1 Z₂ h2 hne)
      (hincomp Z₂ h2 Z₁ h1 (Ne.symm hne))).1
  · exact (disjoint_and_no_edge_subVerts_of_incomparable hJT (hincomp Z₁ h1 Z₂ h2 hne)
      (hincomp Z₂ h2 Z₁ h1 (Ne.symm hne))).2

/-- Exact DP-table evaluation of `ψ(G_K - N[C])` (`main.tex:359`). -/
theorem maxClusterWeightOn_subVerts_sdiff_closedNeighbors (hJT : G.IsJunctionTree T bag)
    (w : V → ℚ) (R K : I) {C : Finset V} (hC_cl : G.IsClique (C : Set V))
    (hCK : (C ∩ bagFinset bag K).Nonempty) :
    maxClusterWeightOn G w (subVerts hJT R K \ closedNeighborFinset G C) =
      ∑ Z ∈ survivingRoots hJT R K C, subVal hJT w R Z := by
  rw [subVerts_sdiff_closedNeighbors_eq_biUnion hJT R K hC_cl hCK]
  obtain ⟨hpd, hno⟩ := survivingRoots_disjoint_and_no_edges hJT R K hC_cl hCK
  exact maxClusterWeightOn_biUnion_of_no_edges w hpd hno

/-- Supermodularity of `f_v` (`main.tex:324-338`), deduced directly from Theorem 1.2. -/
theorem isSupermodular_dpObjective (hJT : G.IsJunctionTree T bag) (w : V → ℚ) (R K Q : I)
    (hQ : Q ∈ subtreeNodes hJT R K) {v : V}
    (hv : v ∈ (bagFinset bag Q ∩ bagFinset bag K) \ parentBag hJT R K) :
    let U : Finset V := (bagFinset bag Q \ parentBag hJT R K).erase v
    IsSupermodular (fun X : Finset U ↦
      dpObjective hJT w R K v (X.map ⟨Subtype.val, Subtype.val_injective⟩)) := by
  intro U
  let VK := subVerts hJT R K
  let H := G.induce (VK : Set V)
  have hH_chordal : H.IsChordal := hJT.isChordal.induce (VK : Set V)
  let K' : Finset (VK : Set V) := (bagFinset bag Q \ parentBag hJT R K).subtype (· ∈ VK)
  have hQ_sub_VK : bagFinset bag Q \ parentBag hJT R K ⊆ VK := by
    intro u hu
    obtain ⟨huQ, huP⟩ := Finset.mem_sdiff.mp hu
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨Q, hQ, huQ⟩, huP⟩
  have hK'_cl : H.IsClique (K' : Set (VK : Set V)) := by
    intro a ha b hb hne
    have haQ := (Finset.mem_sdiff.mp (Finset.mem_subtype.mp (Finset.mem_coe.mp ha))).1
    have hbQ := (Finset.mem_sdiff.mp (Finset.mem_subtype.mp (Finset.mem_coe.mp hb))).1
    exact bagFinset_isClique hJT Q haQ hbQ (Subtype.coe_ne_coe.mpr hne)
  -- Show `dpObjective hJT w R K v Y = clusterWeightWith H (w ∘ val) ((insert v Y).subtype VK)`
  -- for every `Y ⊆ U`.
  have hdp_eq : ∀ Y : Finset V, Y ⊆ U →
      dpObjective hJT w R K v Y =
        clusterWeightWith H (fun u ↦ w u.1) ((insert v Y).subtype (· ∈ VK)) := by
    intro Y hYU
    have hIns_sub : insert v Y ⊆ VK := by
      intro u hu
      rcases Finset.mem_insert.mp hu with rfl | huY
      · exact hQ_sub_VK (Finset.mem_sdiff.mpr
          ⟨(Finset.mem_inter.mp (Finset.mem_sdiff.mp hv).1).1, (Finset.mem_sdiff.mp hv).2⟩)
      · exact hQ_sub_VK (Finset.mem_of_mem_erase (hYU huY))
    have hIns_cl :
        H.IsClique (((insert v Y).subtype (· ∈ VK) : Finset (VK : Set V)) : Set (VK : Set V)) := by
      intro a ha b hb hne
      have haQ : a.1 ∈ bagFinset bag Q := by
        rcases Finset.mem_insert.mp (Finset.mem_subtype.mp (Finset.mem_coe.mp ha)) with h | h
        · exact h ▸ (Finset.mem_inter.mp (Finset.mem_sdiff.mp hv).1).1
        · exact (Finset.mem_sdiff.mp (Finset.mem_of_mem_erase (hYU h))).1
      have hbQ : b.1 ∈ bagFinset bag Q := by
        rcases Finset.mem_insert.mp (Finset.mem_subtype.mp (Finset.mem_coe.mp hb)) with h | h
        · exact h ▸ (Finset.mem_inter.mp (Finset.mem_sdiff.mp hv).1).1
        · exact (Finset.mem_sdiff.mp (Finset.mem_of_mem_erase (hYU h))).1
      exact bagFinset_isClique hJT Q haQ hbQ (Subtype.coe_ne_coe.mpr hne)
    rw [clusterWeightWith_eq_add_maxClusterWeightOn (fun u ↦ w u.1) hIns_cl, dpObjective]
    have hwt1 : setWeight (fun u : (VK : Set V) ↦ w u.1) ((insert v Y).subtype (· ∈ VK)) =
        setWeight w (insert v Y) := by
      have h := setWeight_map w
        (⟨Subtype.val, Subtype.val_injective⟩ : (VK : Set V) ↪ V)
        ((insert v Y).subtype (· ∈ VK))
      refine h.symm.trans (congrArg (setWeight w) ?_)
      ext u
      simp only [Finset.mem_map, Finset.mem_subtype, Function.Embedding.coeFn_mk]
      exact ⟨fun ⟨a, ha, h⟩ ↦ h ▸ ha, fun hu ↦ ⟨⟨u, hIns_sub hu⟩, hu, rfl⟩⟩
    rw [hwt1]
    congr 1
    -- Both sides compute `maxClusterWeightOn` on `VK \ N[insert v Y]`.
    obtain ⟨S₁, hS₁_sub, hS₁_sol, hS₁_wt⟩ :=
      exists_optimal_clusterSolutionOn G w (VK \ closedNeighborFinset G (insert v Y))
    obtain ⟨S₂, hS₂_sub, hS₂_sol, hS₂_wt⟩ :=
      exists_optimal_clusterSolutionOn H (fun u ↦ w u.1)
        (Finset.univ \ closedNeighborFinset H ((insert v Y).subtype (· ∈ VK)))
    have hmem_iff (u : (VK : Set V)) :
        u ∈ Finset.univ \ closedNeighborFinset H ((insert v Y).subtype (· ∈ VK)) ↔
          u.1 ∈ VK \ closedNeighborFinset G (insert v Y) := by
      have huVK : u.1 ∈ VK := Finset.mem_coe.mp u.2
      simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, mem_closedNeighborFinset,
        Finset.mem_subtype, huVK]
      constructor
      · intro hnot hN
        apply hnot
        rcases hN with hu | ⟨x, hx, hxu⟩
        · exact .inl hu
        · exact .inr ⟨⟨x, hIns_sub hx⟩, hx, hxu⟩
      · intro hnot hN
        apply hnot
        rcases hN with hu | ⟨x, hx, hxu⟩
        · exact .inl hu
        · exact .inr ⟨x.1, hx, hxu⟩
    have hle1 : maxClusterWeightOn G w (VK \ closedNeighborFinset G (insert v Y)) ≤
        maxClusterWeightOn H (fun u ↦ w u.1)
          (Finset.univ \ closedNeighborFinset H ((insert v Y).subtype (· ∈ VK))) := by
      let S₁' : Finset (VK : Set V) := S₁.subtype (· ∈ VK)
      have hS₁'_sub : S₁' ⊆ Finset.univ \ closedNeighborFinset H ((insert v Y).subtype (· ∈ VK)) :=
        fun u hu ↦ (hmem_iff u).mpr (hS₁_sub (Finset.mem_subtype.mp hu))
      have hS₁'_sol : IsClusterSolution H S₁' := by
        rw [isClusterSolution_iff] at hS₁_sol ⊢
        intro a b c ha hb hc hab hbc
        rcases hS₁_sol (Finset.mem_subtype.mp ha) (Finset.mem_subtype.mp hb)
          (Finset.mem_subtype.mp hc) hab hbc with heq | hadj
        · exact .inl (Subtype.ext heq)
        · exact .inr hadj
      have hwt_eq : setWeight (fun u : (VK : Set V) ↦ w u.1) S₁' = setWeight w S₁ := by
        have h := setWeight_map w
          (⟨Subtype.val, Subtype.val_injective⟩ : (VK : Set V) ↪ V) S₁'
        refine h.symm.trans (congrArg (setWeight w) ?_)
        ext u
        simp only [S₁', Finset.mem_map, Finset.mem_subtype, Function.Embedding.coeFn_mk]
        exact ⟨fun ⟨a, ha, h⟩ ↦ h ▸ ha,
          fun hu ↦ ⟨⟨u, (Finset.mem_sdiff.mp (hS₁_sub hu)).1⟩, hu, rfl⟩⟩
      rw [← hS₁_wt, ← hwt_eq]
      exact setWeight_le_maxClusterWeightOn hS₁'_sub hS₁'_sol
    have hle2 : maxClusterWeightOn H (fun u ↦ w u.1)
          (Finset.univ \ closedNeighborFinset H ((insert v Y).subtype (· ∈ VK))) ≤
        maxClusterWeightOn G w (VK \ closedNeighborFinset G (insert v Y)) := by
      let S₂' : Finset V := S₂.map ⟨Subtype.val, Subtype.val_injective⟩
      have hS₂'_sub : S₂' ⊆ VK \ closedNeighborFinset G (insert v Y) := by
        intro u hu
        obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp hu
        exact (hmem_iff x).mp (hS₂_sub hx)
      have hS₂'_sol : IsClusterSolution G S₂' := by
        rw [isClusterSolution_iff] at hS₂_sol ⊢
        intro a b c ha hb hc hab hbc
        obtain ⟨a', ha', rfl⟩ := Finset.mem_map.mp ha
        obtain ⟨b', hb', rfl⟩ := Finset.mem_map.mp hb
        obtain ⟨c', hc', rfl⟩ := Finset.mem_map.mp hc
        rcases hS₂_sol ha' hb' hc' hab hbc with heq | hadj
        · exact .inl (congrArg Subtype.val heq)
        · exact .inr hadj
      have hwt_eq : setWeight w S₂' = setWeight (fun u : (VK : Set V) ↦ w u.1) S₂ :=
        setWeight_map w ⟨Subtype.val, Subtype.val_injective⟩ S₂
      rw [← hS₂_wt, ← hwt_eq]
      exact setWeight_le_maxClusterWeightOn hS₂'_sub hS₂'_sol
    exact le_antisymm hle1 hle2
  rw [isSupermodular_iff]
  intro X Y
  let emb : U ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
  have hX_sub : X.map emb ⊆ U := fun u hu ↦ by
    obtain ⟨x, _, rfl⟩ := Finset.mem_map.mp hu; exact x.2
  have hY_sub : Y.map emb ⊆ U := fun u hu ↦ by
    obtain ⟨y, _, rfl⟩ := Finset.mem_map.mp hu; exact y.2
  have hXY_u : (X ∪ Y).map emb = X.map emb ∪ Y.map emb := Finset.map_union _ _
  have hXY_i : (X ∩ Y).map emb = X.map emb ∩ Y.map emb := Finset.map_inter _ _
  rw [hdp_eq _ hX_sub, hdp_eq _ hY_sub, hXY_u, hXY_i,
    hdp_eq _ (Finset.union_subset hX_sub hY_sub),
    hdp_eq _ (Finset.inter_subset_left.trans hX_sub)]
  have hA₁_sub : (insert v (X.map emb)).subtype (· ∈ VK) ⊆ K' := by
    intro u hu
    refine Finset.mem_subtype.mpr ?_
    rcases Finset.mem_insert.mp (Finset.mem_subtype.mp hu) with h | h
    · exact h ▸ Finset.mem_sdiff.mpr
        ⟨(Finset.mem_inter.mp (Finset.mem_sdiff.mp hv).1).1, (Finset.mem_sdiff.mp hv).2⟩
    · exact Finset.mem_of_mem_erase (hX_sub h)
  have hA₂_sub : (insert v (Y.map emb)).subtype (· ∈ VK) ⊆ K' := by
    intro u hu
    refine Finset.mem_subtype.mpr ?_
    rcases Finset.mem_insert.mp (Finset.mem_subtype.mp hu) with h | h
    · exact h ▸ Finset.mem_sdiff.mpr
        ⟨(Finset.mem_inter.mp (Finset.mem_sdiff.mp hv).1).1, (Finset.mem_sdiff.mp hv).2⟩
    · exact Finset.mem_of_mem_erase (hY_sub h)
  have hu_eq : (insert v (X.map emb ∪ Y.map emb)).subtype (· ∈ VK) =
      (insert v (X.map emb)).subtype (· ∈ VK) ∪ (insert v (Y.map emb)).subtype (· ∈ VK) := by
    ext u; simp [or_left_comm, or_assoc]
  have hi_eq : (insert v (X.map emb ∩ Y.map emb)).subtype (· ∈ VK) =
      (insert v (X.map emb)).subtype (· ∈ VK) ∩ (insert v (Y.map emb)).subtype (· ∈ VK) := by
    ext u; simp [or_and_left]
  rw [hu_eq, hi_eq]
  exact clusterWeightWith_supermodular hH_chordal (fun u ↦ w u.1) hK'_cl hA₁_sub hA₂_sub

/-- **Equation (2) (`eq:2`, Section 3)**: exact dynamic programming recurrence for `ψ(G_K)` on a
rooted clique tree. -/
theorem chordal_dp_recurrence (hJT : G.IsJunctionTree T bag) (w : V → ℚ) (R K : I) :
    (∑ Q ∈ childrenNodes hJT R K, subVal hJT w R Q) ≤ subVal hJT w R K ∧
    (∀ Q ∈ subtreeNodes hJT R K, ∀ v ∈ (bagFinset bag Q ∩ bagFinset bag K) \ parentBag hJT R K,
      ∀ X ⊆ (bagFinset bag Q \ parentBag hJT R K).erase v,
        dpObjective hJT w R K v X ≤ subVal hJT w R K) ∧
    (subVal hJT w R K = ∑ Q ∈ childrenNodes hJT R K, subVal hJT w R Q ∨
      ∃ Q ∈ subtreeNodes hJT R K, ∃ v ∈ (bagFinset bag Q ∩ bagFinset bag K) \ parentBag hJT R K,
        ∃ X ⊆ (bagFinset bag Q \ parentBag hJT R K).erase v,
          subVal hJT w R K = dpObjective hJT w R K v X) := by
  refine ⟨?_, ?_, ?_⟩
  · have := childSurplus_nonneg hJT w R K
    rw [childSurplus] at this; linarith
  · intro Q hQ v hv X hX
    have hIns_sub : insert v X ⊆ subVerts hJT R K := by
      intro u hu
      rcases Finset.mem_insert.mp hu with rfl | huX
      · exact Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr
          ⟨Q, hQ, (Finset.mem_inter.mp (Finset.mem_sdiff.mp hv).1).1⟩, (Finset.mem_sdiff.mp hv).2⟩
      · have huQ := Finset.mem_of_mem_erase (hX huX)
        exact Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr
          ⟨Q, hQ, (Finset.mem_sdiff.mp huQ).1⟩, (Finset.mem_sdiff.mp huQ).2⟩
    have hIns_cl : G.IsClique ((insert v X : Finset V) : Set V) := by
      intro a ha b hb hne
      have haQ : a ∈ bagFinset bag Q := by
        rcases Finset.mem_insert.mp (Finset.mem_coe.mp ha) with rfl | h
        · exact (Finset.mem_inter.mp (Finset.mem_sdiff.mp hv).1).1
        · exact (Finset.mem_sdiff.mp (Finset.mem_of_mem_erase (hX h))).1
      have hbQ : b ∈ bagFinset bag Q := by
        rcases Finset.mem_insert.mp (Finset.mem_coe.mp hb) with rfl | h
        · exact (Finset.mem_inter.mp (Finset.mem_sdiff.mp hv).1).1
        · exact (Finset.mem_sdiff.mp (Finset.mem_of_mem_erase (hX h))).1
      exact bagFinset_isClique hJT Q haQ hbQ hne
    obtain ⟨S', hS'_sub, hS'_sol, hS'_wt⟩ :=
      exists_optimal_clusterSolutionOn G w (subVerts hJT R K \ closedNeighborFinset G (insert v X))
    have hdisj : Disjoint (insert v X) S' := Finset.disjoint_left.mpr fun u hu huS ↦
      (Finset.mem_sdiff.mp (hS'_sub huS)).2 (subset_closedNeighborFinset G (insert v X) hu)
    have hno : ∀ a ∈ insert v X, ∀ b ∈ S', ¬ G.Adj a b := fun a ha b hb hadj ↦
      (Finset.mem_sdiff.mp (hS'_sub hb)).2 (mem_closedNeighborFinset.mpr (.inr ⟨a, ha, hadj⟩))
    have hSol : IsClusterSolution G (insert v X ∪ S') :=
      (IsClusterSolution.of_isClique hIns_cl).union_of_no_edges hS'_sol hno
    have hSub : insert v X ∪ S' ⊆ subVerts hJT R K :=
      Finset.union_subset hIns_sub (hS'_sub.trans Finset.sdiff_subset)
    rw [dpObjective, ← hS'_wt, ← setWeight_union_of_disjoint w hdisj]
    exact setWeight_le_maxClusterWeightOn hSub hSol
  · obtain ⟨S, hS_sub, hS_sol, hS_wt⟩ := exists_optimal_clusterSolutionOn G w (subVerts hJT R K)
    by_cases hdisj : Disjoint S (bagFinset bag K)
    · exact .inl (subVal_of_disjoint_bag hJT w R K hS_sub hS_sol hS_wt hdisj)
    · right
      obtain ⟨v, hvS, hvK⟩ := Finset.not_disjoint_iff.mp hdisj
      let Ct := clusterContaining G S v
      have hCt : IsClusterOf G S Ct := isClusterOf_clusterContaining hS_sol hvS
      have hvCt : v ∈ Ct := mem_clusterContaining.mpr ⟨hvS, .inl rfl⟩
      obtain ⟨Q, hQ, hCt_Q⟩ := prop_chordal_clusters hJT R K hS_sub hCt
      have hv_in : v ∈ (bagFinset bag Q ∩ bagFinset bag K) \ parentBag hJT R K :=
        Finset.mem_sdiff.mpr ⟨Finset.mem_inter.mpr ⟨(Finset.mem_sdiff.mp (hCt_Q hvCt)).1, hvK⟩,
          (Finset.mem_sdiff.mp (hCt_Q hvCt)).2⟩
      let X := Ct.erase v
      have hX_sub : X ⊆ (bagFinset bag Q \ parentBag hJT R K).erase v :=
        Finset.erase_subset_erase v hCt_Q
      have hIns : insert v X = Ct := Finset.insert_erase hvCt
      have hrest_sub : S \ Ct ⊆ subVerts hJT R K \ closedNeighborFinset G Ct := by
        intro u hu
        obtain ⟨huS, huCt⟩ := Finset.mem_sdiff.mp hu
        refine Finset.mem_sdiff.mpr ⟨hS_sub huS, fun huN ↦ ?_⟩
        rcases mem_closedNeighborFinset.mp huN with h | ⟨a, haCt, hau⟩
        · exact huCt h
        · exact huCt (hCt.closed a haCt u huS hau)
      have hrest_sol : IsClusterSolution G (S \ Ct) := hS_sol.subset Finset.sdiff_subset
      have hwt_split : setWeight w S = setWeight w Ct + setWeight w (S \ Ct) := by
        have := setWeight_sdiff_add_inter w S Ct
        rw [Finset.inter_eq_right.mpr hCt.subset] at this
        linarith
      have hle1 : subVal hJT w R K ≤ dpObjective hJT w R K v X := by
        rw [subVal, dpObjective, hIns, ← hS_wt, hwt_split]
        linarith [setWeight_le_maxClusterWeightOn (w := w) hrest_sub hrest_sol]
      have hle2 : dpObjective hJT w R K v X ≤ subVal hJT w R K := by
        -- Reuse the upper bound just proved.
        obtain ⟨S', hS'_sub, hS'_sol, hS'_wt⟩ :=
          exists_optimal_clusterSolutionOn G w (subVerts hJT R K \ closedNeighborFinset G Ct)
        have hdisj' : Disjoint Ct S' := Finset.disjoint_left.mpr fun u hu huS ↦
          (Finset.mem_sdiff.mp (hS'_sub huS)).2 (subset_closedNeighborFinset G Ct hu)
        have hno' : ∀ a ∈ Ct, ∀ b ∈ S', ¬ G.Adj a b := fun a ha b hb hadj ↦
          (Finset.mem_sdiff.mp (hS'_sub hb)).2 (mem_closedNeighborFinset.mpr (.inr ⟨a, ha, hadj⟩))
        rw [dpObjective, hIns, ← hS'_wt, ← setWeight_union_of_disjoint w hdisj']
        exact setWeight_le_maxClusterWeightOn
          (Finset.union_subset (hCt.subset.trans hS_sub) (hS'_sub.trans Finset.sdiff_subset))
          ((IsClusterSolution.of_isClique hCt.isClique).union_of_no_edges hS'_sol hno')
      exact ⟨Q, hQ, v, hv_in, X, hX_sub, le_antisymm hle1 hle2⟩

end Section3Results

section TelescopingAndMinCut

variable {V I : Type*} [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I]
variable {G : SimpleGraph V} {T : SimpleGraph I} {bag : I → Set V}

/-- Telescoping identity over a rooted subtree: expressing `∑_{Z ∈ survivingRoots} ψ(G_Z)` in
terms of nonnegative child surpluses `Δ_M = childSurplus hJT w R M`. -/
theorem sum_survivingRoots_eq_telescoped (hJT : G.IsJunctionTree T bag) (w : V → ℚ) (R K : I)
    {C : Finset V} (hC_cl : G.IsClique (C : Set V)) (hCK : (C ∩ bagFinset bag K).Nonempty) :
    ∑ Z ∈ survivingRoots hJT R K C, subVal hJT w R Z =
      (∑ Z ∈ childrenNodes hJT R K, subVal hJT w R Z) -
        ∑ M ∈ (subtreeNodes hJT R K \ {K}).filter fun M ↦ (bagFinset bag M ∩ C).Nonempty,
          childSurplus hJT w R M := by
  classical
  let hit (M : I) : ℚ := if (bagFinset bag M ∩ C).Nonempty then 1 else 0
  let pHit (Z : I) : ℚ := if (parentBag hJT R Z ∩ C).Nonempty then 1 else 0
  have hhitK : hit K = 1 := by
    have hK' : (bagFinset bag K ∩ C).Nonempty := by rwa [Finset.inter_comm]
    simp [hit, hK']
  -- For every `Z ∈ T_K \ {K}`, `hit Z = 1 → pHit Z = 1`, so `pHit Z - hit Z` is the exact
  -- indicator of `Z ∈ survivingRoots hJT R K C`.
  have hind : ∀ Z ∈ subtreeNodes hJT R K \ {K},
      (if Z ∈ survivingRoots hJT R K C then subVal hJT w R Z else 0) =
        subVal hJT w R Z * (pHit Z - hit Z) := by
    intro Z hZ
    have hZK := mem_subtreeNodes.mp (Finset.mem_sdiff.mp hZ).1
    have hZneK : Z ≠ K := by simpa using (Finset.mem_sdiff.mp hZ).2
    by_cases hZC : (bagFinset bag Z ∩ C).Nonempty
    · have hpZC := parentBag_inter_nonempty_of_bag_inter hJT hZK hZneK hC_cl hCK hZC
      have hnotS : Z ∉ survivingRoots hJT R K C := by
        simp only [survivingRoots, Finset.mem_filter, not_and]
        intro _ hdisj _
        obtain ⟨x, hx⟩ := hZC
        exact Finset.disjoint_left.mp hdisj (Finset.mem_inter.mp hx).1 (Finset.mem_inter.mp hx).2
      simp [hit, pHit, hZC, hpZC, hnotS]
    · have hdisj : Disjoint (bagFinset bag Z) C :=
        Finset.disjoint_iff_inter_eq_empty.mpr (Finset.not_nonempty_iff_eq_empty.mp hZC)
      by_cases hpZC : (parentBag hJT R Z ∩ C).Nonempty
      · have hinS : Z ∈ survivingRoots hJT R K C := by
          simp only [survivingRoots, Finset.mem_filter]
          exact ⟨hZ, hdisj, hpZC⟩
        simp [hit, pHit, hZC, hpZC, hinS]
      · have hnotS : Z ∉ survivingRoots hJT R K C := by
          simp only [survivingRoots, Finset.mem_filter, not_and]
          intro _ _ h; exact hpZC h
        simp [hit, pHit, hZC, hpZC, hnotS]
  have hLHS : ∑ Z ∈ survivingRoots hJT R K C, subVal hJT w R Z =
      ∑ Z ∈ subtreeNodes hJT R K \ {K}, subVal hJT w R Z * (pHit Z - hit Z) := by
    have hf : (subtreeNodes hJT R K \ {K}).filter (· ∈ survivingRoots hJT R K C) =
        survivingRoots hJT R K C := by
      ext Z
      simp only [Finset.mem_filter, and_iff_right_iff_imp]
      intro hZ; exact (Finset.mem_filter.mp hZ).1
    rw [← hf, Finset.sum_filter]
    exact Finset.sum_congr rfl hind
  -- Split `∑_{Z ∈ T_K \ {K}} ψ(G_Z) * pHit Z` by grouping over the parent `M ∈ T_K` of `Z`.
  have hgroup : ∑ Z ∈ subtreeNodes hJT R K \ {K}, subVal hJT w R Z * pHit Z =
      ∑ M ∈ subtreeNodes hJT R K,
        (∑ Z ∈ childrenNodes hJT R M, subVal hJT w R Z) * hit M := by
    have hbiU : (subtreeNodes hJT R K).biUnion (childrenNodes hJT R) =
        subtreeNodes hJT R K \ {K} := by
      ext Z
      simp only [Finset.mem_biUnion, mem_subtreeNodes, mem_childrenNodes, Finset.mem_sdiff,
        Finset.mem_singleton]
      constructor
      · rintro ⟨M, hKM, hMZ⟩
        refine ⟨hJT.isTree.isAncestor_trans hKM hMZ.isAncestor, fun hZK ↦ ?_⟩
        subst hZK
        have := hJT.isTree.isAncestor_antisymm hKM hMZ.isAncestor
        exact hMZ.ne this.symm
      · rintro ⟨hKZ, hZneK⟩
        have hZR : Z ≠ R := by
          intro h; subst h
          exact hZneK (hJT.isTree.isAncestor_antisymm hKZ (hJT.isTree.isAncestor_root Z K)).symm
        refine ⟨hJT.isTree.treeParent R Z, ?_, hJT.isTree.isChild_treeParent hZR⟩
        rcases (hJT.isTree.isAncestor_iff_eq_or_isAncestor_treeParent hZR).mp hKZ with rfl | h
        · exact (hZneK rfl).elim
        · exact h
    have hpd : (subtreeNodes hJT R K : Set I).PairwiseDisjoint (childrenNodes hJT R) := by
      intro M₁ _ M₂ _ hne
      change Disjoint (childrenNodes hJT R M₁) (childrenNodes hJT R M₂)
      rw [Finset.disjoint_left]
      intro Z h1 h2
      exact hne ((mem_childrenNodes.mp h1).unique_parent (mem_childrenNodes.mp h2))
    rw [← hbiU, Finset.sum_biUnion hpd]
    refine Finset.sum_congr rfl fun M _ ↦ ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun Z hZ ↦ ?_
    have hch := mem_childrenNodes.mp hZ
    have hp_eq : parentBag hJT R Z = bagFinset bag M := by
      rw [parentBag_of_ne hJT hch.ne_root, hJT.isTree.isAncestor_treeParent_of_isChild hch]
    simp only [pHit, hit, hp_eq]
  -- Now combine `hLHS` and `hgroup`.
  rw [hLHS]
  have hsplit : ∑ Z ∈ subtreeNodes hJT R K \ {K}, subVal hJT w R Z * (pHit Z - hit Z) =
      (∑ Z ∈ subtreeNodes hJT R K \ {K}, subVal hJT w R Z * pHit Z) -
        ∑ Z ∈ subtreeNodes hJT R K \ {K}, subVal hJT w R Z * hit Z := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun Z _ ↦ mul_sub _ _ _
  rw [hsplit, hgroup]
  have hK_mem : K ∈ subtreeNodes hJT R K := self_mem_subtreeNodes hJT R K
  have hpeel : ∑ M ∈ subtreeNodes hJT R K,
      (∑ Z ∈ childrenNodes hJT R M, subVal hJT w R Z) * hit M =
      (∑ Z ∈ childrenNodes hJT R K, subVal hJT w R Z) +
        ∑ M ∈ subtreeNodes hJT R K \ {K},
          (∑ Z ∈ childrenNodes hJT R M, subVal hJT w R Z) * hit M := by
    rw [← Finset.add_sum_erase _ _ hK_mem, hhitK, mul_one, Finset.sdiff_singleton_eq_erase]
  rw [hpeel]
  have hdiff : (∑ M ∈ subtreeNodes hJT R K \ {K},
        (∑ Z ∈ childrenNodes hJT R M, subVal hJT w R Z) * hit M) -
      (∑ M ∈ subtreeNodes hJT R K \ {K}, subVal hJT w R M * hit M) =
      - ∑ M ∈ (subtreeNodes hJT R K \ {K}).filter fun M ↦ (bagFinset bag M ∩ C).Nonempty,
          childSurplus hJT w R M := by
    rw [Finset.sum_filter, ← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun M _ ↦ ?_
    by_cases hMC : (bagFinset bag M ∩ C).Nonempty <;> simp [hit, childSurplus, hMC]
  linarith

/-- Telescoped weighted-coverage representation of `dpObjective`: for fixed `K`, `Q ∈ T_K`, and
`v ∈ (Q ∩ K) \ P(K)`,
`f_v(X) = base(K, v) + ∑_{u ∈ X} w(u) - ∑_{M ∈ T_K \ {K}, v ∉ M} Δ_M · 1_{M ∩ X ≠ ∅}`. -/
theorem dpObjective_eq_telescoped (hJT : G.IsJunctionTree T bag) (w : V → ℚ) (R K Q : I)
    {v : V} (hv : v ∈ (bagFinset bag Q ∩ bagFinset bag K) \ parentBag hJT R K)
    {X : Finset V} (hX : X ⊆ (bagFinset bag Q \ parentBag hJT R K).erase v) :
    dpObjective hJT w R K v X =
      w v + (∑ Z ∈ childrenNodes hJT R K, subVal hJT w R Z) -
        (∑ M ∈ (subtreeNodes hJT R K \ {K}).filter fun M ↦ v ∈ bagFinset bag M,
          childSurplus hJT w R M) +
        (setWeight w X -
          ∑ M ∈ (subtreeNodes hJT R K \ {K}).filter fun M ↦ v ∉ bagFinset bag M,
            if (bagFinset bag M ∩ X).Nonempty then childSurplus hJT w R M else 0) := by
  classical
  have hv_notX : v ∉ X := fun hvX ↦ (Finset.mem_erase.mp (hX hvX)).1 rfl
  have hIns_cl : G.IsClique ((insert v X : Finset V) : Set V) := by
    intro a ha b hb hne
    have haQ : a ∈ bagFinset bag Q := by
      rcases Finset.mem_insert.mp (Finset.mem_coe.mp ha) with rfl | h
      · exact (Finset.mem_inter.mp (Finset.mem_sdiff.mp hv).1).1
      · exact (Finset.mem_sdiff.mp (Finset.mem_of_mem_erase (hX h))).1
    have hbQ : b ∈ bagFinset bag Q := by
      rcases Finset.mem_insert.mp (Finset.mem_coe.mp hb) with rfl | h
      · exact (Finset.mem_inter.mp (Finset.mem_sdiff.mp hv).1).1
      · exact (Finset.mem_sdiff.mp (Finset.mem_of_mem_erase (hX h))).1
    exact bagFinset_isClique hJT Q haQ hbQ hne
  have hCK : (insert v X ∩ bagFinset bag K).Nonempty :=
    ⟨v, Finset.mem_inter.mpr ⟨Finset.mem_insert_self v X,
      (Finset.mem_inter.mp (Finset.mem_sdiff.mp hv).1).2⟩⟩
  rw [dpObjective, setWeight_insert_of_notMem w hv_notX,
    maxClusterWeightOn_subVerts_sdiff_closedNeighbors hJT w R K hIns_cl hCK,
    sum_survivingRoots_eq_telescoped hJT w R K hIns_cl hCK]
  -- Split the filter `(bag M ∩ insert v X).Nonempty` by whether `v ∈ bag M`.
  have hsplit_sum :
      (∑ M ∈ (subtreeNodes hJT R K \ {K}).filter fun M ↦ (bagFinset bag M ∩ insert v X).Nonempty,
        childSurplus hJT w R M) =
      (∑ M ∈ (subtreeNodes hJT R K \ {K}).filter fun M ↦ v ∈ bagFinset bag M,
        childSurplus hJT w R M) +
      (∑ M ∈ (subtreeNodes hJT R K \ {K}).filter fun M ↦ v ∉ bagFinset bag M,
        if (bagFinset bag M ∩ X).Nonempty then childSurplus hJT w R M else 0) := by
    rw [Finset.sum_filter, Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun M _ ↦ ?_
    by_cases hvM : v ∈ bagFinset bag M
    · have hhit : (bagFinset bag M ∩ insert v X).Nonempty :=
        ⟨v, Finset.mem_inter.mpr ⟨hvM, Finset.mem_insert_self v X⟩⟩
      simp only [hvM, hhit, ↓reduceIte, not_true_eq_false, add_zero]
    · have hiff : (bagFinset bag M ∩ insert v X).Nonempty ↔ (bagFinset bag M ∩ X).Nonempty := by
        constructor
        · rintro ⟨u, hu⟩
          obtain ⟨huM, huI⟩ := Finset.mem_inter.mp hu
          rcases Finset.mem_insert.mp huI with rfl | huX
          · exact (hvM huM).elim
          · exact ⟨u, Finset.mem_inter.mpr ⟨huM, huX⟩⟩
        · rintro ⟨u, hu⟩
          obtain ⟨huM, huX⟩ := Finset.mem_inter.mp hu
          exact ⟨u, Finset.mem_inter.mpr ⟨huM, Finset.mem_insert_of_mem huX⟩⟩
      simp only [hvM, hiff, ↓reduceIte, not_false_eq_true, zero_add]
  linarith

end TelescopingAndMinCut

end Papers.arxiv_2604_20457
