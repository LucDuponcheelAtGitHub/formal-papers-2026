module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: T. Wu, S. Lu, X. Dong, "A sharp upper bound
   on the number of spanning forests of regular graphs", arXiv:2610.05722v1,
   https://arxiv.org/abs/2610.05722v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.MatrixTree.Laplacian

import TauCeti.Combinatorics.SimpleGraph.Acyclic

/-!
# Spanning Forests and Componentwise Euler Identities

This module defines bundled spanning forests `Papers.«arxiv-2610.05722».SpanningForest` of a
simple graph `G : SimpleGraph V` and establishes their combinatorial edge and connected-component
APIs, componentwise Euler identities, and forest-count upper bounds (`arXiv:2610.05722`).

## Main declarations

- **Spanning forests & enumeration**: `Papers.«arxiv-2610.05722».SpanningForest`,
  `Papers.«arxiv-2610.05722».instCoeOutSpanningForest`,
  `Papers.«arxiv-2610.05722».spanningForestEquivSubtype`,
  `Papers.«arxiv-2610.05722».instFintypeSpanningForest`,
  `Papers.«arxiv-2610.05722».instFintypeConnectedComponentSpanningForest`,
  `Papers.«arxiv-2610.05722».instDecidableEqConnectedComponentSpanningForest`,
  `Papers.«arxiv-2610.05722».SpanningForest.bot`,
  `Papers.«arxiv-2610.05722».instInhabitedSpanningForest`,
  `Papers.«arxiv-2610.05722».SpanningForest.ofSpanningTree`,
  `Papers.«arxiv-2610.05722».SpanningForest.edgeFinsetClassical`,
  `Papers.«arxiv-2610.05722».spanningForestCount`,
  `Papers.«arxiv-2610.05722».spanningForestCount_pos`,
  `Papers.«arxiv-2610.05722».spanningForestCount_le_two_pow_card_edges`,
  `Papers.«arxiv-2610.05722».spanningForestCount_lt_two_pow_card_edges_of_not_isAcyclic`,
  `Papers.«arxiv-2610.05722».spanningForestCount_lt_two_pow_card_edges_of_isRegularOfDegree`.
- **Components & Euler**: `Papers.«arxiv-2610.05722».SpanningForest.componentFinset`,
  `mem_componentFinset`, `nonempty_componentFinset`, `pairwise_disjoint_componentFinset`,
  `pairwiseDisjoint_componentFinset`, `biUnion_componentFinset_eq_univ`,
  `disjiUnion_componentFinset_eq_univ`, `componentEdgeFinset`, `mem_componentEdgeFinset`,
  `pairwise_disjoint_componentEdgeFinset`, `pairwiseDisjoint_componentEdgeFinset`,
  `card_componentEdgeFinset_add_one`, `disjiUnion_componentEdgeFinset_eq`,
  `biUnion_componentEdgeFinset_eq`, `card_edgeFinsetClassical_add_card_connectedComponent`.
- **Witness**: `Papers.«arxiv-2610.05722».witness_spanningForestCount_top_fin_three`.

## Source correspondence

Corresponds to `arXiv:2610.05722`
(`A_sharp_upper_bound_on_the_number_of_spanning_forests_of_regular_graphs.tex`,
`arXiv:2610.05722`):
- **Section 1 (lines 124–141)**: `Papers.«arxiv-2610.05722».SpanningForest`,
  `Papers.«arxiv-2610.05722».spanningForestCount`, and forest-count upper bounds.

-/

public section

namespace Papers.arxiv_2610_05722

open SimpleGraph
open scoped BigOperators

/-! ### 1. Bundled Spanning Forests and Enumeration -/

section SpanningForestBasic

variable {V : Type*}

/-- A spanning forest of `G : SimpleGraph V`: a spanning subgraph `toSimpleGraph ≤ G` that is
acyclic. -/
@[ext]
structure SpanningForest (G : SimpleGraph V) where
  /-- The underlying acyclic simple graph. -/
  toSimpleGraph : SimpleGraph V
  /-- Containment in the ambient graph `G`. -/
  le : toSimpleGraph ≤ G
  /-- The underlying graph is acyclic. -/
  isAcyclic : toSimpleGraph.IsAcyclic

/-- Coercion from a bundled spanning forest to its underlying `SimpleGraph V`. -/
instance instCoeOutSpanningForest {G : SimpleGraph V} :
    CoeOut (SpanningForest G) (SimpleGraph V) where coe := SpanningForest.toSimpleGraph

/-- Equivalence between `SpanningForest G` and `{H : SimpleGraph V // H ≤ G ∧ H.IsAcyclic}`. -/
def spanningForestEquivSubtype (G : SimpleGraph V) :
    SpanningForest G ≃ {H : SimpleGraph V // H ≤ G ∧ H.IsAcyclic} where
  toFun F := ⟨F.toSimpleGraph, F.le, F.isAcyclic⟩; invFun H := ⟨H.1, H.2.1, H.2.2⟩
  left_inv _ := rfl; right_inv _ := rfl
@[simp] theorem spanningForestEquivSubtype_apply {G : SimpleGraph V} (F : SpanningForest G) :
    spanningForestEquivSubtype G F = ⟨F.toSimpleGraph, F.le, F.isAcyclic⟩ := by rfl
@[simp] theorem spanningForestEquivSubtype_symm_apply {G : SimpleGraph V}
    (H : {H : SimpleGraph V // H ≤ G ∧ H.IsAcyclic}) :
    (spanningForestEquivSubtype G).symm H = ⟨H.1, H.2.1, H.2.2⟩ := by rfl

/-- The type of spanning forests of a graph on a finite vertex type is finite. -/
noncomputable instance instFintypeSpanningForest [Fintype V] (G : SimpleGraph V) :
    Fintype (SpanningForest G) := by
  classical
  have hG : Finite (SimpleGraph V) := Finite.of_injective edgeSet edgeSet_injective
  have hF : Finite (SpanningForest G) :=
    Finite.of_equiv {H : SimpleGraph V // H ≤ G ∧ H.IsAcyclic} (spanningForestEquivSubtype G).symm
  exact Fintype.ofFinite (SpanningForest G)
/-- Finiteness instance for the connected components of a spanning forest on finite `V`. -/
noncomputable scoped instance instFintypeConnectedComponentSpanningForest [Fintype V]
    {G : SimpleGraph V} (F : SpanningForest G) : Fintype F.toSimpleGraph.ConnectedComponent := by
  classical exact Fintype.ofFinite F.toSimpleGraph.ConnectedComponent
/-- Classical decidable equality for connected components of a spanning forest. -/
noncomputable scoped instance instDecidableEqConnectedComponentSpanningForest
    {G : SimpleGraph V} (F : SpanningForest G) :
    DecidableEq F.toSimpleGraph.ConnectedComponent := by classical exact inferInstance

/-- The edgeless spanning forest `⊥` of `G`. -/
def SpanningForest.bot (G : SimpleGraph V) : SpanningForest G := ⟨⊥, bot_le, isAcyclic_bot⟩
@[simp] theorem SpanningForest.bot_toSimpleGraph (G : SimpleGraph V) :
    (SpanningForest.bot G).toSimpleGraph = ⊥ := by rfl
/-- Every graph admits at least the empty spanning forest `SpanningForest.bot G`. -/
instance instInhabitedSpanningForest (G : SimpleGraph V) : Inhabited (SpanningForest G) :=
  ⟨SpanningForest.bot G⟩
/-- View a bundled spanning tree of `G` as a spanning forest of `G`. -/
def SpanningForest.ofSpanningTree {G : SimpleGraph V} (T : G.SpanningTree) : SpanningForest G :=
  ⟨T.toSimpleGraph, T.le, T.isTree.isAcyclic⟩
@[simp] theorem SpanningForest.ofSpanningTree_toSimpleGraph {G : SimpleGraph V}
    (T : G.SpanningTree) :
    (SpanningForest.ofSpanningTree T).toSimpleGraph = T.toSimpleGraph := by rfl
/-- Coercion from spanning trees to spanning forests is injective. -/
theorem SpanningForest.ofSpanningTree_injective (G : SimpleGraph V) :
    Function.Injective (SpanningForest.ofSpanningTree (G := G)) := fun _ _ h ↦
  SpanningTree.ext (congrArg SpanningForest.toSimpleGraph h)

/-- Classical finite edge set of a spanning forest on a finite vertex type. -/
noncomputable def SpanningForest.edgeFinsetClassical [Fintype V] {G : SimpleGraph V}
    (F : SpanningForest G) : Finset (Sym2 V) := F.toSimpleGraph.edgeFinsetClassical
/-- Definitional expansion of `SpanningForest.edgeFinsetClassical`. -/
theorem SpanningForest.edgeFinsetClassical_def [Fintype V] {G : SimpleGraph V}
    (F : SpanningForest G) : F.edgeFinsetClassical = F.toSimpleGraph.edgeFinsetClassical := by rfl
@[simp, grind =] theorem SpanningForest.mem_edgeFinsetClassical [Fintype V] {G : SimpleGraph V}
    (F : SpanningForest G) (e : Sym2 V) :
    e ∈ F.edgeFinsetClassical ↔ e ∈ F.toSimpleGraph.edgeSet :=
  SimpleGraph.mem_edgeFinsetClassical F.toSimpleGraph e
@[simp] theorem SpanningForest.coe_edgeFinsetClassical [Fintype V] {G : SimpleGraph V}
    (F : SpanningForest G) : (F.edgeFinsetClassical : Set (Sym2 V)) = F.toSimpleGraph.edgeSet :=
  SimpleGraph.coe_edgeFinsetClassical F.toSimpleGraph
/-- A spanning forest is uniquely determined by its classical edge finset. -/
theorem SpanningForest.edgeFinsetClassical_injective [Fintype V] {G : SimpleGraph V} :
    Function.Injective (fun F : SpanningForest G ↦ F.edgeFinsetClassical) := fun F₁ F₂ h ↦ by
  dsimp only at h; exact SpanningForest.ext (edgeSet_injective (by
    rw [← F₁.coe_edgeFinsetClassical, ← F₂.coe_edgeFinsetClassical, h]))
/-- The edges of any spanning forest of `G` form a subset of `G.edgeFinsetClassical`. -/
theorem SpanningForest.edgeFinsetClassical_subset_edgeFinsetClassical [Fintype V]
    {G : SimpleGraph V} (F : SpanningForest G) : F.edgeFinsetClassical ⊆ G.edgeFinsetClassical :=
  fun e he ↦ (SimpleGraph.mem_edgeFinsetClassical G e).mpr
    (edgeSet_mono F.le ((SpanningForest.mem_edgeFinsetClassical F e).mp he))
/-- The edges of any spanning forest of `G` form a subset of `G.edgeFinset`. -/
theorem SpanningForest.edgeFinsetClassical_subset_edgeFinset [Fintype V]
    {G : SimpleGraph V} [Fintype G.edgeSet] (F : SpanningForest G) :
    F.edgeFinsetClassical ⊆ G.edgeFinset := fun e he ↦
  mem_edgeFinset.mpr (edgeSet_mono F.le ((SpanningForest.mem_edgeFinsetClassical F e).mp he))
/-- Every spanning forest of `G` has at most as many edges as `G`. -/
theorem SpanningForest.card_edgeFinsetClassical_le [Fintype V]
    {G : SimpleGraph V} [Fintype G.edgeSet] (F : SpanningForest G) :
    F.edgeFinsetClassical.card ≤ G.edgeFinset.card :=
  Finset.card_le_card F.edgeFinsetClassical_subset_edgeFinset

/-- The number of spanning forests of a graph `G` on a finite vertex type. -/
noncomputable def spanningForestCount [Fintype V] (G : SimpleGraph V) : ℕ :=
  Fintype.card (SpanningForest G)
/-- Definitional expansion of `spanningForestCount`. -/
theorem spanningForestCount_def [Fintype V] (G : SimpleGraph V) :
    spanningForestCount G = Fintype.card (SpanningForest G) := by rfl
/-- Every finite simple graph has at least one spanning forest (namely `⊥`). -/
theorem spanningForestCount_pos [Fintype V] (G : SimpleGraph V) : 0 < spanningForestCount G :=
  Fintype.card_pos_iff.mpr ⟨SpanningForest.bot G⟩
/-- The number of spanning forests of `G` is at most `2 ^ |E(G)|`. -/
theorem spanningForestCount_le_two_pow_card_edges [Fintype V] (G : SimpleGraph V)
    [Fintype G.edgeSet] : spanningForestCount G ≤ 2 ^ G.edgeFinset.card := by
  rw [spanningForestCount_def, ← Finset.card_powerset G.edgeFinset, ← Fintype.card_coe]
  exact Fintype.card_le_of_injective
    (fun F : SpanningForest G ↦ ⟨F.edgeFinsetClassical,
      Finset.mem_powerset.mpr F.edgeFinsetClassical_subset_edgeFinset⟩)
    (fun _ _ h ↦ SpanningForest.edgeFinsetClassical_injective (congrArg Subtype.val h))
/-- If `G` contains a cycle (`¬G.IsAcyclic`), then `G` has strictly fewer than `2 ^ |E(G)|`
spanning forests. -/
theorem spanningForestCount_lt_two_pow_card_edges_of_not_isAcyclic [Fintype V]
    (G : SimpleGraph V) [Fintype G.edgeSet] (h : ¬G.IsAcyclic) :
    spanningForestCount G < 2 ^ G.edgeFinset.card := by
  classical
  let T : Finset (Finset (Sym2 V)) := G.edgeFinset.powerset.erase G.edgeFinset
  have hle : spanningForestCount G ≤ T.card := by
    rw [spanningForestCount_def, ← Fintype.card_coe]
    refine Fintype.card_le_of_injective
      (fun F : SpanningForest G ↦ ⟨F.edgeFinsetClassical, Finset.mem_erase.mpr ⟨fun heq ↦ by
        have hedge : F.toSimpleGraph.edgeSet = G.edgeSet := by
          rw [← F.coe_edgeFinsetClassical, heq, coe_edgeFinset]
        exact h ((edgeSet_injective hedge) ▸ F.isAcyclic),
        Finset.mem_powerset.mpr F.edgeFinsetClassical_subset_edgeFinset⟩⟩)
      (fun _ _ hEq ↦ SpanningForest.edgeFinsetClassical_injective (congrArg Subtype.val hEq))
  rw [Finset.card_erase_of_mem (Finset.mem_powerset.mpr Finset.Subset.rfl),
    Finset.card_powerset] at hle
  have hpos : 0 < 2 ^ G.edgeFinset.card := pow_pos (by decide) _
  omega
/-- Every nonempty finite `r`-regular graph with `r ≥ 2` contains a cycle and hence has strictly
fewer than `2 ^ |E(G)|` spanning forests. -/
theorem spanningForestCount_lt_two_pow_card_edges_of_isRegularOfDegree [Fintype V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] [Fintype G.edgeSet] {r : ℕ} (hr : 2 ≤ r)
    (hreg : G.IsRegularOfDegree r) : spanningForestCount G < 2 ^ G.edgeFinset.card :=
  spanningForestCount_lt_two_pow_card_edges_of_not_isAcyclic G fun hacyc ↦ by
    have hle : r ≤ 1 := hacyc.degree_le_one_of_isRegularOfDegree hreg; omega

end SpanningForestBasic

/-! ### 2. Connected Components and Componentwise Euler Identities -/

section SpanningForestComponents

variable {V : Type*} [Fintype V] {G : SimpleGraph V}

/-- The finite vertex set of a connected component `C` of a spanning forest `F`. -/
noncomputable def SpanningForest.componentFinset (F : SpanningForest G)
    (C : F.toSimpleGraph.ConnectedComponent) : Finset V := by
  classical exact Finset.univ.filter fun v ↦ F.toSimpleGraph.connectedComponentMk v = C
/-- Definitional expansion of `SpanningForest.componentFinset`. -/
theorem SpanningForest.componentFinset_def (F : SpanningForest G)
    (C : F.toSimpleGraph.ConnectedComponent)
    [DecidablePred fun v ↦ F.toSimpleGraph.connectedComponentMk v = C] :
    F.componentFinset C =
      Finset.univ.filter fun v ↦ F.toSimpleGraph.connectedComponentMk v = C := by
  classical ext v; simp [componentFinset]
@[simp, grind =] theorem SpanningForest.mem_componentFinset (F : SpanningForest G)
    (C : F.toSimpleGraph.ConnectedComponent) (v : V) :
    v ∈ F.componentFinset C ↔ F.toSimpleGraph.connectedComponentMk v = C := by
  classical simp [componentFinset]
@[simp] theorem SpanningForest.coe_componentFinset (F : SpanningForest G)
    (C : F.toSimpleGraph.ConnectedComponent) : (F.componentFinset C : Set V) = C.supp := by
  ext v; simp
/-- Every connected component of a spanning forest contains at least one vertex. -/
theorem SpanningForest.nonempty_componentFinset (F : SpanningForest G)
    (C : F.toSimpleGraph.ConnectedComponent) : (F.componentFinset C).Nonempty :=
  let ⟨v, hv⟩ := C.nonempty_supp; ⟨v, (F.mem_componentFinset C v).mpr hv⟩
/-- Distinct connected components of a spanning forest have disjoint vertex finsets. -/
theorem SpanningForest.pairwise_disjoint_componentFinset (F : SpanningForest G) :
    Pairwise fun C₁ C₂ : F.toSimpleGraph.ConnectedComponent ↦
      Disjoint (F.componentFinset C₁) (F.componentFinset C₂) := fun _ _ hne ↦
  Finset.disjoint_left.mpr fun v h1 h2 ↦
    hne (((F.mem_componentFinset _ v).mp h1).symm.trans ((F.mem_componentFinset _ v).mp h2))
/-- Set-level pairwise disjointness of the vertex sets of the components of `F`. -/
theorem SpanningForest.pairwiseDisjoint_componentFinset (F : SpanningForest G) :
    (↑(Finset.univ : Finset F.toSimpleGraph.ConnectedComponent) : Set _).PairwiseDisjoint
      F.componentFinset := F.pairwise_disjoint_componentFinset.set_pairwise _
@[simp] theorem SpanningForest.biUnion_componentFinset_eq_univ [DecidableEq V]
    (F : SpanningForest G) : Finset.univ.biUnion F.componentFinset = Finset.univ := by
  ext v; simp [F.mem_componentFinset]
/-- Disjoint-union partition of `Finset.univ` into the vertex sets of the components of `F`. -/
theorem SpanningForest.disjiUnion_componentFinset_eq_univ (F : SpanningForest G) :
    Finset.univ.disjiUnion F.componentFinset F.pairwiseDisjoint_componentFinset =
      Finset.univ := by
  ext v; simp [F.mem_componentFinset]

/-- The finite edge set of a connected component `C` of a spanning forest `F`. -/
noncomputable def SpanningForest.componentEdgeFinset (F : SpanningForest G)
    (C : F.toSimpleGraph.ConnectedComponent) : Finset (Sym2 V) := by
  classical
  exact F.toSimpleGraph.edgeFinsetClassical.filter fun e ↦ ∀ v ∈ e, v ∈ F.componentFinset C
/-- Definitional expansion of `SpanningForest.componentEdgeFinset`. -/
theorem SpanningForest.componentEdgeFinset_def (F : SpanningForest G)
    (C : F.toSimpleGraph.ConnectedComponent)
    [DecidablePred fun e : Sym2 V ↦ ∀ v ∈ e, v ∈ F.componentFinset C] :
    F.componentEdgeFinset C =
      F.toSimpleGraph.edgeFinsetClassical.filter fun e ↦ ∀ v ∈ e, v ∈ F.componentFinset C := by
  classical ext e; simp [componentEdgeFinset]
@[simp, grind =] theorem SpanningForest.mem_componentEdgeFinset (F : SpanningForest G)
    (C : F.toSimpleGraph.ConnectedComponent) (e : Sym2 V) :
    e ∈ F.componentEdgeFinset C ↔
      e ∈ F.toSimpleGraph.edgeFinsetClassical ∧ ∀ v ∈ e, v ∈ F.componentFinset C := by
  classical simp [componentEdgeFinset]
/-- Distinct connected components of a spanning forest have disjoint edge finsets. -/
theorem SpanningForest.pairwise_disjoint_componentEdgeFinset (F : SpanningForest G) :
    Pairwise fun C₁ C₂ : F.toSimpleGraph.ConnectedComponent ↦
      Disjoint (F.componentEdgeFinset C₁) (F.componentEdgeFinset C₂) := fun _ _ hne ↦
  Finset.disjoint_left.mpr fun e h1 h2 ↦ by
    induction e using Sym2.ind with | _ u v =>
      exact Finset.disjoint_left.mp (F.pairwise_disjoint_componentFinset hne)
        (((F.mem_componentEdgeFinset _ _).mp h1).2 u (Sym2.mem_mk_left u v))
        (((F.mem_componentEdgeFinset _ _).mp h2).2 u (Sym2.mem_mk_left u v))
/-- Set-level pairwise disjointness of the edge sets of the components of `F`. -/
theorem SpanningForest.pairwiseDisjoint_componentEdgeFinset (F : SpanningForest G) :
    (↑(Finset.univ : Finset F.toSimpleGraph.ConnectedComponent) : Set _).PairwiseDisjoint
      F.componentEdgeFinset := F.pairwise_disjoint_componentEdgeFinset.set_pairwise _
/-- Disjoint-union partition of `F.edgeFinsetClassical` into the edge sets of its components. -/
theorem SpanningForest.disjiUnion_componentEdgeFinset_eq (F : SpanningForest G) :
    Finset.univ.disjiUnion F.componentEdgeFinset F.pairwiseDisjoint_componentEdgeFinset =
      F.edgeFinsetClassical := by
  ext e; rw [Finset.mem_disjiUnion, SpanningForest.edgeFinsetClassical_def]
  refine ⟨fun ⟨_, _, he⟩ ↦ ((F.mem_componentEdgeFinset _ _).mp he).1, fun he ↦ ?_⟩
  induction e using Sym2.ind with | _ u v =>
    have hadj : F.toSimpleGraph.Adj u v := (SimpleGraph.mem_edgeFinsetClassical _ _).mp he
    refine ⟨F.toSimpleGraph.connectedComponentMk u, Finset.mem_univ _,
      (F.mem_componentEdgeFinset _ _).mpr ⟨he, fun w hw ↦ (F.mem_componentFinset _ _).mpr ?_⟩⟩
    rcases Sym2.mem_iff.mp hw with rfl | rfl
    · rfl
    · exact (ConnectedComponent.connectedComponentMk_eq_of_adj hadj).symm
/-- Union partition of `F.edgeFinsetClassical` into the edge sets of its components. -/
theorem SpanningForest.biUnion_componentEdgeFinset_eq [DecidableEq V] (F : SpanningForest G) :
    Finset.univ.biUnion F.componentEdgeFinset = F.edgeFinsetClassical := by
  rw [← F.disjiUnion_componentEdgeFinset_eq, Finset.disjiUnion_eq_biUnion]

/-- **Euler's tree identity for components**: each connected component `C` of a spanning forest
`F` satisfies `|E(C)| + 1 = |V(C)|`. -/
theorem SpanningForest.card_componentEdgeFinset_add_one (F : SpanningForest G)
    (C : F.toSimpleGraph.ConnectedComponent) :
    (F.componentEdgeFinset C).card + 1 = (F.componentFinset C).card := by
  classical
  have htree := (F.isAcyclic.isTree_connectedComponent C).card_edgeFinset
  have hV : Fintype.card C = (F.componentFinset C).card := by
    rw [← Fintype.card_coe (F.componentFinset C)]
    exact Fintype.card_congr ⟨fun ⟨v, hv⟩ ↦ ⟨v, (F.mem_componentFinset C v).mpr hv⟩,
      fun ⟨v, hv⟩ ↦ ⟨v, (F.mem_componentFinset C v).mp hv⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  have hE : C.toSimpleGraph.edgeFinset.card = (F.componentEdgeFinset C).card := by
    refine Finset.card_bij (fun e _ ↦ Sym2.map Subtype.val e) (fun e he ↦ ?_)
      (fun _ _ _ _ heq ↦ Sym2.map.injective Subtype.val_injective heq) (fun e he ↦ ?_)
    · induction e using Sym2.ind with | _ u v =>
        rw [mem_edgeFinset, mem_edgeSet, ConnectedComponent.toSimpleGraph_adj] at he
        refine (F.mem_componentEdgeFinset C _).mpr
          ⟨(SimpleGraph.mem_edgeFinsetClassical _ _).mpr he, fun w hw ↦ ?_⟩
        rcases Sym2.mem_iff.mp (by simpa only [Sym2.map_mk] using hw) with rfl | rfl
        · exact (F.mem_componentFinset C u.1).mpr u.2
        · exact (F.mem_componentFinset C v.1).mpr v.2
    · rw [F.mem_componentEdgeFinset, SimpleGraph.mem_edgeFinsetClassical] at he
      induction e using Sym2.ind with | _ u v =>
        have hu : u ∈ C.supp := (F.mem_componentFinset C u).mp (he.2 u (Sym2.mem_mk_left u v))
        have hv : v ∈ C.supp := (F.mem_componentFinset C v).mp (he.2 v (Sym2.mem_mk_right u v))
        refine ⟨s(⟨u, hu⟩, ⟨v, hv⟩), ?_, rfl⟩
        rw [mem_edgeFinset, mem_edgeSet, ConnectedComponent.toSimpleGraph_adj]; exact he.1
  omega
/-- **Global forest Euler identity**: for any spanning forest `F` on a finite vertex type `V`,
`|E(F)| + |π₀(F)| = |V|`. -/
theorem SpanningForest.card_edgeFinsetClassical_add_card_connectedComponent
    (F : SpanningForest G) :
    F.edgeFinsetClassical.card + Fintype.card F.toSimpleGraph.ConnectedComponent =
      Fintype.card V := by
  have hE : F.edgeFinsetClassical.card =
      ∑ C : F.toSimpleGraph.ConnectedComponent, (F.componentEdgeFinset C).card := by
    rw [← F.disjiUnion_componentEdgeFinset_eq, Finset.card_disjiUnion]
  have hV : Fintype.card V =
      ∑ C : F.toSimpleGraph.ConnectedComponent, (F.componentFinset C).card := by
    rw [← Finset.card_univ, ← F.disjiUnion_componentFinset_eq_univ, Finset.card_disjiUnion]
  rw [hE, hV, Fintype.card_eq_sum_ones, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun C _ ↦ F.card_componentEdgeFinset_add_one C

end SpanningForestComponents

/-! ### 3. Non-Vacuity and Concrete Verification Witnesses -/

section Witnesses

/-- Concrete `Fin 3` spanning-forest count witness: `⊤ : SimpleGraph (Fin 3)` has `7` spanning
forests (strictly fewer than `2 ^ 3 = 8`, since `⊤` has a triangle). -/
theorem witness_spanningForestCount_top_fin_three :
    spanningForestCount (⊤ : SimpleGraph (Fin 3)) = 7 ∧
    spanningForestCount (⊤ : SimpleGraph (Fin 3)) <
      2 ^ (⊤ : SimpleGraph (Fin 3)).edgeFinset.card := by
  classical
  let G : SimpleGraph (Fin 3) := ⊤
  let c : G.Walk 0 0 := Walk.cons (by decide : G.Adj 0 1)
    (Walk.cons (by decide : G.Adj 1 2) (Walk.cons (by decide : G.Adj 2 0) Walk.nil))
  have hnotAcyc : ¬G.IsAcyclic := fun hacyc ↦ hacyc c
    { edges_nodup := by simp [c], ne_nil := by simp [c], support_nodup := by simp [c] }
  let good : Finset (Finset (Sym2 (Fin 3))) := G.edgeFinset.powerset.filter (·.card ≤ 2)
  have hcount : spanningForestCount G = good.card := by
    rw [spanningForestCount_def, ← Fintype.card_coe]
    refine Fintype.card_congr
      { toFun := fun F ↦ ⟨F.edgeFinsetClassical, Finset.mem_filter.mpr
          ⟨Finset.mem_powerset.mpr F.edgeFinsetClassical_subset_edgeFinset, by
            have hEuler := F.card_edgeFinsetClassical_add_card_connectedComponent
            have hpos := Fintype.card_pos_iff.mpr ⟨F.toSimpleGraph.connectedComponentMk 0⟩
            rw [Fintype.card_fin] at hEuler; omega⟩⟩
        invFun := fun S ↦
          { toSimpleGraph := fromEdgeSet (S.1 : Set (Sym2 (Fin 3)))
            le := fun u v huv ↦ mem_edgeFinset.mp
              (Finset.mem_powerset.mp (Finset.mem_filter.mp S.2).1 huv.1)
            isAcyclic := fun v c hc ↦ by
              have hlen := hc.three_le_length; rw [← Walk.length_edges] at hlen
              have hnd := List.toFinset_card_of_nodup hc.edges_nodup
              have hle2 := (Finset.mem_filter.mp S.2).2
              have hc2 := Finset.card_le_card (fun e he ↦ ((edgeSet_fromEdgeSet _).subset
                (c.edges_subset_edgeSet (List.mem_toFinset.mp he))).1 : c.edges.toFinset ⊆ S.1)
              omega }
        left_inv := fun F ↦ SpanningForest.ext (edgeSet_injective (by
          ext e; simp only [edgeSet_fromEdgeSet, Set.mem_sdiff, Finset.mem_coe,
            SpanningForest.mem_edgeFinsetClassical]
          exact ⟨And.left, fun he ↦ ⟨he, F.toSimpleGraph.not_isDiag_of_mem_edgeSet he⟩⟩))
        right_inv := fun S ↦ Subtype.ext (by
          rw [← Finset.coe_inj, SpanningForest.coe_edgeFinsetClassical, edgeSet_fromEdgeSet]
          ext e; simp only [Set.mem_sdiff, Finset.mem_coe, and_iff_left_iff_imp]
          exact fun he ↦ G.not_isDiag_of_mem_edgeFinset
            (Finset.mem_powerset.mp (Finset.mem_filter.mp S.2).1 he)) }
  exact ⟨hcount.trans (by decide : good.card = 7),
    spanningForestCount_lt_two_pow_card_edges_of_not_isAcyclic G hnotAcyc⟩

end Witnesses

end Papers.arxiv_2610_05722
