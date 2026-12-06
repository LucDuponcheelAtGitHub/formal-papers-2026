module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ken-ichi Kawarabayashi, Hirotaka Yoneda,
   Masataka Yoneda, "The Balanced Four-Color Theorem", arXiv:2607.13025 (v1),
   https://arxiv.org/abs/2607.13025. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.StructuralDecomposition.CombinatorialWagner
public import PaperLib.Combinatorics.StructuralDecomposition.FourColor
public import PaperLib.Combinatorics.StructuralDecomposition.PlanarRotation
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Papers.arxiv_2607_13025.SubsetSum

/-!
# Bicolored Subgraphs, Connected Components, and Component Penalty Bounds

This module formalizes the bicolored subgraphs $H_i = G[V_1 \cup V_i]$, the spanning bipartite
union $H = H_2 \cup \dots \cup H_k$, the planar bipartite edge bound and impossibility of all
$H_2, H_3, H_4$ being connected when $|V_1| \ge n / 2$ (Section 3, Propositions 2 and 3), and the
component variables $a_{i,j}, b_{i,j}, e_{i,j}, p_{i,j}$ and penalty inequalities (Section 4.1,
Table 1 and Lemmas 4–8) of Ken-ichi Kawarabayashi, Hirotaka Yoneda, and Masataka Yoneda,
*The Balanced Four-Color Theorem* (`arXiv:2607.13025v1`).

## Main declarations

* `Papers.arxiv_2607_13025.colorClass`, `Papers.arxiv_2607_13025.bicolorSet`,
  `Papers.arxiv_2607_13025.bicolorSubgraph`, `Papers.arxiv_2607_13025.bicolorUnionGraph`:
  color classes $V_i$, bicolored vertex sets $V_1 \cup V_i$, induced bicolored subgraphs
  $H_i = G[V_1 \cup V_i]$, and the spanning bipartite subgraph $H = H_2 \cup \dots \cup H_k$.
* `Papers.arxiv_2607_13025.compVertexSet`,
  `Papers.arxiv_2607_13025.compColorOneCard`, `Papers.arxiv_2607_13025.compColorOtherCard`,
  `Papers.arxiv_2607_13025.compEdgeCard`, `Papers.arxiv_2607_13025.compPenalty`:
  connected-component vertex support $C_{i,j} \subseteq V_1 \cup V_i$ and the Table 1 parameters
  $a_{i,j}, b_{i,j}, e_{i,j}, p_{i,j}$.
* `Papers.arxiv_2607_13025.ncard_edgeSet_le_two_mul_card_sub_four_of_isWagnerPlanar`:
  Proposition 2 (`\label{prop:bipartite-max}`), $|E(G)| \le 2n - 4$ for bipartite Wagner-planar
  graphs on $n \ge 3$ vertices.
* `Papers.arxiv_2607_13025.exists_not_connected_bicolorSubgraph_of_half_le`,
  `Papers.arxiv_2607_13025.exists_not_connected_bicolorSubgraph_of_isWagnerPlanar`:
  Proposition 3 (`\label{prop:not-all-connected}`), when $|V_1| \ge n / 2$, at least one of
  $H_2, H_3, H_4$ is not connected.
* `Papers.arxiv_2607_13025.ncard_edgeSet_bicolorUnionGraph_le_sub_sum_vertexPenalty`:
  Lemma 4 (`\label{lem:bipartite-max-refine}`).
* `Papers.arxiv_2607_13025.sum_compEdgeCard_add_compPenalty_le`:
  Lemma 5 (`\label{lem:exy2}`).
* `Papers.arxiv_2607_13025.max_le_compEdgeCard_add_compPenalty`:
  Lemma 6 (`\label{lem:exy3}`).
* `Papers.arxiv_2607_13025.sum_compColorOneCard_add_compColorOtherCard`:
  Lemma 7 (`\label{lem:sum-ab}`).
* `Papers.arxiv_2607_13025.sum_max_compColorOtherCard_sub_compColorOneCard_le` and
  `Papers.arxiv_2607_13025.exists_color_sum_penalty_le_neg_two_and_two_le_components`:
  Lemma 8 (`\label{lem:penalty1}`) and its two-component consequence when
  $|V_1| > \left\lceil \frac{n + \alpha + 2}{k - 2} \right\rceil$.
-/

@[expose] public section

namespace Papers.arxiv_2607_13025

open SimpleGraph

/-! ### Color classes, bicolored subgraphs $H_i$, and spanning bipartite union $H$ -/

/-- The color class $V_i := \{v \in V : \varphi(v) = i\}$ of a proper coloring
$\varphi : G.\mathrm{Coloring}\, C$. -/
def colorClass {V C : Type*} {G : SimpleGraph V} (φ : G.Coloring C) (i : C) : Set V :=
  {v : V | φ v = i}

/-- Definitional expansion of `colorClass`. -/
theorem colorClass_def {V C : Type*} {G : SimpleGraph V} (φ : G.Coloring C) (i : C) :
    colorClass φ i = {v : V | φ v = i} := rfl

@[simp, grind =]
theorem mem_colorClass_iff {V C : Type*} {G : SimpleGraph V} {φ : G.Coloring C} {i : C} {v : V} :
    v ∈ colorClass φ i ↔ φ v = i := Iff.rfl

/-- Distinct color classes are disjoint. -/
theorem disjoint_colorClass {V C : Type*} {G : SimpleGraph V} (φ : G.Coloring C) {i j : C}
    (hij : i ≠ j) : Disjoint (colorClass φ i) (colorClass φ j) :=
  Set.disjoint_left.mpr fun _ hi hj ↦ hij (hi.symm.trans hj)

/-- Each color class of a proper coloring is an independent set in `G`. -/
theorem isIndepSet_colorClass {V C : Type*} {G : SimpleGraph V} (φ : G.Coloring C) (i : C) :
    G.IsIndepSet (colorClass φ i) :=
  fun _ hu _ hv _ hadj ↦ φ.valid hadj (hu.trans hv.symm)

/-- The sum of the cardinalities of all color classes equals `Nat.card V`. -/
theorem sum_ncard_colorClass {V C : Type*} [Finite V] [Fintype C] {G : SimpleGraph V}
    (φ : G.Coloring C) :
    ∑ i : C, (colorClass φ i).ncard = Nat.card V := by
  classical
  cases nonempty_fintype V
  have hcard : ∀ i : C, (colorClass φ i).ncard = (Finset.univ.filter (fun v : V ↦ φ v = i)).card :=
    fun i ↦ by
      rw [Set.ncard_eq_toFinset_card' (colorClass φ i)]
      congr 1; ext v; simp
  simp_rw [hcard]
  rw [Nat.card_eq_fintype_card, ← Finset.card_univ]
  exact (Finset.card_eq_sum_card_fiberwise (f := fun v : V ↦ φ v)
    (s := (Finset.univ : Finset V)) (t := (Finset.univ : Finset C))
    (fun _ _ ↦ Finset.mem_univ _)).symm

/-- The bicolored vertex set
$V_{c_0} \cup V_i = \{v \in V : \varphi(v) = c_0 \lor \varphi(v) = i\}$. -/
def bicolorSet {V C : Type*} {G : SimpleGraph V} (φ : G.Coloring C) (c₀ i : C) : Set V :=
  colorClass φ c₀ ∪ colorClass φ i

/-- Definitional expansion of `bicolorSet`. -/
theorem bicolorSet_def {V C : Type*} {G : SimpleGraph V} (φ : G.Coloring C) (c₀ i : C) :
    bicolorSet φ c₀ i = colorClass φ c₀ ∪ colorClass φ i := by
  unfold bicolorSet
  rfl

@[simp, grind =]
theorem mem_bicolorSet_iff {V C : Type*} {G : SimpleGraph V} {φ : G.Coloring C} {c₀ i : C}
    {v : V} : v ∈ bicolorSet φ c₀ i ↔ φ v = c₀ ∨ φ v = i := by
  unfold bicolorSet
  simp

/-- For `i ≠ c₀`, the cardinality of `bicolorSet φ c₀ i` is `|V_{c₀}| + |V_i|`. -/
theorem ncard_bicolorSet {V C : Type*} [Finite V] {G : SimpleGraph V} (φ : G.Coloring C)
    {c₀ i : C} (hi : i ≠ c₀) :
    (bicolorSet φ c₀ i).ncard = (colorClass φ c₀).ncard + (colorClass φ i).ncard := by
  rw [bicolorSet_def]
  exact Set.ncard_union_eq (disjoint_colorClass φ hi.symm)

/-- The induced bicolored subgraph $H_i := G[V_{c_0} \cup V_i]$. -/
def bicolorSubgraph {V C : Type*} {G : SimpleGraph V} (φ : G.Coloring C) (c₀ i : C) :
    SimpleGraph (bicolorSet φ c₀ i) :=
  G.induce (bicolorSet φ c₀ i)

/-- Definitional expansion of `bicolorSubgraph`. -/
theorem bicolorSubgraph_def {V C : Type*} {G : SimpleGraph V} (φ : G.Coloring C) (c₀ i : C) :
    bicolorSubgraph φ c₀ i = G.induce (bicolorSet φ c₀ i) := by
  unfold bicolorSubgraph
  rfl

@[simp, grind =]
theorem bicolorSubgraph_adj {V C : Type*} {G : SimpleGraph V} (φ : G.Coloring C) (c₀ i : C)
    (x y : bicolorSet φ c₀ i) :
    (bicolorSubgraph φ c₀ i).Adj x y ↔ G.Adj x.1 y.1 := by
  unfold bicolorSubgraph
  rfl

/-- The spanning bipartite subgraph $H := H_2 \cup \dots \cup H_k$ consisting of all vertices of `G`
and all edges of `G` having one endpoint in $V_{c_0}$. -/
def bicolorUnionGraph {V C : Type*} {G : SimpleGraph V} (φ : G.Coloring C) (c₀ : C) :
    SimpleGraph V :=
  cutSubgraph G (colorClass φ c₀)

/-- Definitional expansion of `bicolorUnionGraph`. -/
theorem bicolorUnionGraph_def {V C : Type*} {G : SimpleGraph V} (φ : G.Coloring C) (c₀ : C) :
    bicolorUnionGraph φ c₀ = cutSubgraph G (colorClass φ c₀) := by
  unfold bicolorUnionGraph
  rfl

@[simp, grind =]
theorem bicolorUnionGraph_adj {V C : Type*} {G : SimpleGraph V} (φ : G.Coloring C) (c₀ : C)
    (u v : V) :
    (bicolorUnionGraph φ c₀).Adj u v ↔ G.Adj u v ∧ (φ u = c₀ ↔ φ v ≠ c₀) := by
  rw [bicolorUnionGraph_def, cutSubgraph_adj, mem_colorClass_iff, mem_colorClass_iff]

/-- Because $\varphi$ is a proper coloring, an edge of `G` belongs to $H = \text{bicolorUnionGraph}$
if and only if one of its endpoints has color $c_0$. -/
theorem bicolorUnionGraph_adj_iff_or {V C : Type*} {G : SimpleGraph V} (φ : G.Coloring C)
    (c₀ : C) (u v : V) :
    (bicolorUnionGraph φ c₀).Adj u v ↔ G.Adj u v ∧ (φ u = c₀ ∨ φ v = c₀) := by
  rw [bicolorUnionGraph_adj]
  refine and_congr_right fun hadj ↦ ?_
  have hne : φ u ≠ φ v := φ.valid hadj
  constructor
  · intro hiff
    by_cases hu : φ u = c₀
    · exact Or.inl hu
    · exact Or.inr (by_contra fun hv ↦ hu (hiff.mpr hv))
  · rintro (hu | hv)
    · exact ⟨fun _ ↦ hu ▸ hne.symm, fun _ ↦ hu⟩
    · exact ⟨fun hu ↦ (hne (hu.trans hv.symm)).elim, fun hnv ↦ (hnv hv).elim⟩

/-- `bicolorUnionGraph φ c₀` is a spanning subgraph of `G`. -/
theorem bicolorUnionGraph_le {V C : Type*} {G : SimpleGraph V} (φ : G.Coloring C) (c₀ : C) :
    bicolorUnionGraph φ c₀ ≤ G :=
  cutSubgraph_le G (colorClass φ c₀)

/-- `bicolorUnionGraph φ c₀` is $2$-colorable (bipartite with parts $V_{c_0}$ and
$V \setminus V_{c_0}$). -/
theorem colorable_two_bicolorUnionGraph {V C : Type*} {G : SimpleGraph V} (φ : G.Coloring C)
    (c₀ : C) : (bicolorUnionGraph φ c₀).Colorable 2 :=
  colorable_two_cutSubgraph G (colorClass φ c₀)

/-- `bicolorUnionGraph φ c₀` is bipartite with parts `colorClass φ c₀` and `{v : V | φ v ≠ c₀}`. -/
theorem isBipartiteWith_bicolorUnionGraph {V C : Type*} {G : SimpleGraph V} (φ : G.Coloring C)
    (c₀ : C) :
    (bicolorUnionGraph φ c₀).IsBipartiteWith (colorClass φ c₀) {v : V | φ v ≠ c₀} where
  disjoint := Set.disjoint_left.mpr fun _ h1 h2 ↦ h2 h1
  mem_of_adj _ _ hadj := by
    rcases (bicolorUnionGraph_adj_iff_or φ c₀ _ _).mp hadj with ⟨hadjG, hu | hv⟩
    · exact Or.inl ⟨hu, fun hv ↦ φ.valid hadjG (hu.trans hv.symm)⟩
    · exact Or.inr ⟨fun hu ↦ φ.valid hadjG (hu.trans hv.symm), hv⟩

/-- For `i ≠ c₀`, `bicolorSubgraph φ c₀ i` is bipartite with parts
`{x | φ x.1 = c₀}` and `{x | φ x.1 = i}`. -/
theorem isBipartiteWith_bicolorSubgraph {V C : Type*} {G : SimpleGraph V} (φ : G.Coloring C)
    {c₀ i : C} (hi : i ≠ c₀) :
    (bicolorSubgraph φ c₀ i).IsBipartiteWith
      {x : bicolorSet φ c₀ i | φ x.1 = c₀} {x : bicolorSet φ c₀ i | φ x.1 = i} where
  disjoint := Set.disjoint_left.mpr fun _ h1 h2 ↦ hi (h2.symm.trans h1)
  mem_of_adj x y hadj := by
    rw [bicolorSubgraph_adj] at hadj
    have hne : φ x.1 ≠ φ y.1 := φ.valid hadj
    rcases mem_bicolorSet_iff.mp x.2 with hx | hx <;>
      rcases mem_bicolorSet_iff.mp y.2 with hy | hy
    · exact (hne (hx.trans hy.symm)).elim
    · exact Or.inl ⟨hx, hy⟩
    · exact Or.inr ⟨hx, hy⟩
    · exact (hne (hx.trans hy.symm)).elim

/-- For any vertex `v` of color `i ≠ c₀`, its degree in $H = \text{bicolorUnionGraph}$ equals its
degree in $H_i = \text{bicolorSubgraph}$ (`d_H(v) = d_{H_i}(v)`). -/
private lemma degree_bicolorUnionGraph_eq_bicolorSubgraph {V C : Type*} [Fintype V]
    {G : SimpleGraph V} (φ : G.Coloring C) {c₀ i : C} (hi : i ≠ c₀)
    [Fintype (bicolorSet φ c₀ i)] [DecidableRel (bicolorUnionGraph φ c₀).Adj]
    [DecidableRel (bicolorSubgraph φ c₀ i).Adj] {v : V} (hv : φ v = i) :
    (bicolorUnionGraph φ c₀).degree v =
      (bicolorSubgraph φ c₀ i).degree ⟨v, mem_bicolorSet_iff.mpr (Or.inr hv)⟩ := by
  classical
  have hv_ne : φ v ≠ c₀ := hv ▸ hi
  have hv_bi : v ∈ bicolorSet φ c₀ i := mem_bicolorSet_iff.mpr (Or.inr hv)
  rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree]
  refine Finset.card_bij (fun w hw ↦ ⟨w, mem_bicolorSet_iff.mpr (Or.inl (by
      have hadj : (bicolorUnionGraph φ c₀).Adj v w := (mem_neighborFinset _ v w).mp hw
      exact ((bicolorUnionGraph_adj_iff_or φ c₀ v w).mp hadj).2.resolve_left hv_ne))⟩) ?_ ?_ ?_
  · intro w hw
    have hadj : (bicolorUnionGraph φ c₀).Adj v w := (mem_neighborFinset _ v w).mp hw
    exact (mem_neighborFinset (bicolorSubgraph φ c₀ i) ⟨v, hv_bi⟩ _).mpr
      ((bicolorUnionGraph_adj φ c₀ v w).mp hadj).1
  · intro w₁ _ w₂ _ h
    exact congrArg Subtype.val h
  · intro ⟨w, hw_bi⟩ hw
    have hadj : G.Adj v w :=
      (bicolorSubgraph_adj φ c₀ i ⟨v, hv_bi⟩ ⟨w, hw_bi⟩).mp
        ((mem_neighborFinset (bicolorSubgraph φ c₀ i) ⟨v, hv_bi⟩ _).mp hw)
    have hw_c0 : φ w = c₀ :=
      (mem_bicolorSet_iff.mp hw_bi).resolve_right fun hwi ↦ φ.valid hadj (hv.trans hwi.symm)
    refine ⟨w, (mem_neighborFinset (bicolorUnionGraph φ c₀) v w).mpr ?_, Subtype.ext rfl⟩
    rw [bicolorUnionGraph_adj_iff_or]
    exact ⟨hadj, Or.inr hw_c0⟩

/-! ### Section 3: Planar Bipartite Edge Bound (Prop. 2) and Not-All-Connected (Prop. 3) -/

/-- Every $2$-colorable (bipartite) simple graph is triangle-free (`CliqueFree 3`). -/
theorem colorable_two_cliqueFree_three {V : Type*} {G : SimpleGraph V} (hbip : G.Colorable 2) :
    G.CliqueFree 3 := by
  classical
  obtain ⟨c⟩ := hbip
  intro s hs
  rcases Finset.card_eq_three.mp hs.2 with ⟨u, v, w, huv, huw, hvw, hEq⟩
  rw [hEq] at hs
  have h1 : c u ≠ c v := c.valid (hs.1 (by simp) (by simp) huv)
  have h2 : c u ≠ c w := c.valid (hs.1 (by simp) (by simp) huw)
  have h3 : c v ≠ c w := c.valid (hs.1 (by simp) (by simp) hvw)
  omega

private lemma twice_ncard_edgeSet_le {V : Type*} [Finite V] (G : SimpleGraph V) :
    2 * G.edgeSet.ncard ≤ Nat.card V * (Nat.card V - 1) := by
  classical
  cases nonempty_fintype V
  rw [← G.coe_edgeFinset, Set.ncard_coe_finset, ← G.sum_degrees_eq_twice_card_edges,
    Nat.card_eq_fintype_card]
  calc ∑ v : V, G.degree v
      ≤ ∑ _v : V, (Fintype.card V - 1) :=
        Finset.sum_le_sum fun v _ ↦ Nat.le_sub_one_of_lt (G.degree_lt_card_verts v)
    _ = Fintype.card V * (Fintype.card V - 1) := by
        rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]

private lemma ncard_edgeSet_le_two_of_card_eq_three_cliqueFree {V : Type*} [Finite V]
    {G : SimpleGraph V} (hV : Nat.card V = 3) (hcf : G.CliqueFree 3) :
    G.edgeSet.ncard ≤ 2 := by
  classical
  cases nonempty_fintype V
  have hcard : Fintype.card V = 3 := by rwa [← Nat.card_eq_fintype_card]
  by_contra hlt
  push Not at hlt
  have hsum : 6 ≤ ∑ v : V, G.degree v := by
    rw [G.sum_degrees_eq_twice_card_edges, ← Set.ncard_coe_finset, G.coe_edgeFinset]
    omega
  have hdeg_le : ∀ v : V, G.degree v ≤ 2 := fun v ↦ by
    have := G.degree_lt_card_verts v
    omega
  have hdeg_eq : ∀ v : V, G.degree v = 2 := by
    intro v
    by_contra hne
    have hlt2 : G.degree v ≤ 1 := by have := hdeg_le v; omega
    have hsplit := Finset.add_sum_erase Finset.univ (fun u : V ↦ G.degree u) (Finset.mem_univ v)
    have herase : ∑ u ∈ Finset.univ.erase v, G.degree u ≤ 4 := by
      calc ∑ u ∈ Finset.univ.erase v, G.degree u
          ≤ ∑ _u ∈ Finset.univ.erase v, 2 := Finset.sum_le_sum fun u _ ↦ hdeg_le u
        _ = (Finset.univ.erase v).card * 2 := by rw [Finset.sum_const, smul_eq_mul]
        _ = 4 := by
            rw [Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, hcard]
    omega
  have hadj : ∀ u v : V, u ≠ v → G.Adj u v := by
    intro u v huv
    have hsub : G.neighborFinset u ⊆ Finset.univ.erase u := by
      intro w hw
      exact Finset.mem_erase.mpr ⟨((mem_neighborFinset G u w).mp hw).ne', Finset.mem_univ w⟩
    have hcard_eq : (Finset.univ.erase u).card ≤ (G.neighborFinset u).card := by
      rw [card_neighborFinset_eq_degree, hdeg_eq u,
        Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ, hcard]
    have heq := Finset.eq_of_subset_of_card_le hsub hcard_eq
    have hv : v ∈ G.neighborFinset u := by
      rw [heq]
      exact Finset.mem_erase.mpr ⟨huv.symm, Finset.mem_univ v⟩
    exact (mem_neighborFinset G u v).mp hv
  exact hcf Finset.univ ⟨fun u _ v _ huv ↦ hadj u v huv, by rw [Finset.card_univ, hcard]⟩

private lemma ncard_edgeSet_eq_add_induce {V : Type*} [Finite V] (G : SimpleGraph V)
    {A B : Set V} (hAB : (A ∩ B).Subsingleton)
    (hedge : ∀ u v : V, G.Adj u v → (u ∈ A ∧ v ∈ A) ∨ (u ∈ B ∧ v ∈ B)) :
    G.edgeSet.ncard = (G.induce A).edgeSet.ncard + (G.induce B).edgeSet.ncard := by
  let EA : Set (Sym2 V) := Sym2.map (Subtype.val : A → V) '' (G.induce A).edgeSet
  let EB : Set (Sym2 V) := Sym2.map (Subtype.val : B → V) '' (G.induce B).edgeSet
  have hEA : EA.ncard = (G.induce A).edgeSet.ncard :=
    Set.ncard_image_of_injective _ (Sym2.map.injective Subtype.val_injective)
  have hEB : EB.ncard = (G.induce B).edgeSet.ncard :=
    Set.ncard_image_of_injective _ (Sym2.map.injective Subtype.val_injective)
  have hdisj : Disjoint EA EB := by
    rw [Set.disjoint_left]
    rintro e ⟨eA, heA, rfl⟩ ⟨eB, heB, hEq⟩
    induction eA using Sym2.ind with
    | _ x y =>
      induction eB using Sym2.ind with
      | _ a b =>
        change s(a.1, b.1) = s(x.1, y.1) at hEq
        have hadj : G.Adj x.1 y.1 := heA
        have hxB : x.1 ∈ B := by
          have : x.1 ∈ s(a.1, b.1) := by rw [hEq]; exact Sym2.mem_mk_left x.1 y.1
          rcases Sym2.mem_iff.mp this with h | h
          · exact h ▸ a.2
          · exact h ▸ b.2
        have hyB : y.1 ∈ B := by
          have : y.1 ∈ s(a.1, b.1) := by rw [hEq]; exact Sym2.mem_mk_right x.1 y.1
          rcases Sym2.mem_iff.mp this with h | h
          · exact h ▸ a.2
          · exact h ▸ b.2
        exact hadj.ne (hAB ⟨x.2, hxB⟩ ⟨y.2, hyB⟩)
  have hunion : EA ∪ EB = G.edgeSet := by
    ext e
    constructor
    · rintro (⟨eA, heA, rfl⟩ | ⟨eB, heB, rfl⟩)
      · induction eA using Sym2.ind with
        | _ x y => exact heA
      · induction eB using Sym2.ind with
        | _ x y => exact heB
    · intro he
      induction e using Sym2.ind with
      | _ u v =>
        rcases hedge u v he with ⟨hu, hv⟩ | ⟨hu, hv⟩
        · exact Or.inl ⟨s(⟨u, hu⟩, ⟨v, hv⟩), he, rfl⟩
        · exact Or.inr ⟨s(⟨u, hu⟩, ⟨v, hv⟩), he, rfl⟩
  rw [← hunion, Set.ncard_union_eq hdisj, hEA, hEB]

private lemma cliqueFree_induce {V : Type*} {G : SimpleGraph V} (hcf : G.CliqueFree 3)
    (S : Set V) : (G.induce S).CliqueFree 3 := by
  classical
  intro s hs
  refine hcf (s.map ⟨Subtype.val, Subtype.val_injective⟩) ⟨?_, ?_⟩
  · intro u hu v hv huv
    rcases Finset.mem_map.mp hu with ⟨x, hx, rfl⟩
    rcases Finset.mem_map.mp hv with ⟨y, hy, rfl⟩
    exact hs.1 hx hy (fun hxy ↦ huv (congrArg Subtype.val hxy))
  · rw [Finset.card_map, hs.2]

private lemma isVertexConnected_two_of_preconnected {V : Type*} [Finite V] {G : SimpleGraph V}
    (hV : 3 ≤ Nat.card V) (hconn : G.Preconnected)
    (hcut : ∀ v : V, (G.induce ({v}ᶜ : Set V)).Preconnected) :
    G.IsVertexConnected 2 := by
  rw [SimpleGraph.isVertexConnected_iff]
  refine ⟨?_, ?_⟩
  · rw [ENat.card_eq_coe_natCard]
    exact_mod_cast hV
  · intro s hs
    have hle : s.encard ≤ 1 := by
      have h2 : s.encard < (2 : ℕ) := hs
      simpa using h2
    rcases (Set.encard_le_one_iff_subsingleton.mp hle).eq_empty_or_singleton with rfl | ⟨v, rfl⟩
    · intro x y
      obtain ⟨p⟩ := hconn x.1 y.1
      exact ⟨p.induce (∅ᶜ : Set V) (fun _ _ ↦ Set.notMem_empty _)⟩
    · exact hcut v

private lemma exists_two_adj_of_preconnected {V : Type*} [Finite V] {G : SimpleGraph V}
    (hV : 3 ≤ Nat.card V) (hconn : G.Preconnected)
    (hcut : ∀ v : V, (G.induce ({v}ᶜ : Set V)).Preconnected) (v : V) :
    ∃ w₁ w₂ : V, w₁ ≠ w₂ ∧ G.Adj v w₁ ∧ G.Adj v w₂ := by
  have hx : ∃ x : V, x ≠ v := by
    by_contra! hall
    cases nonempty_fintype V
    have : Fintype.card V ≤ 1 := Fintype.card_le_one_iff.mpr fun a b ↦ (hall a).trans (hall b).symm
    rw [Nat.card_eq_fintype_card] at hV
    omega
  rcases hx with ⟨x, hxv⟩
  obtain ⟨p⟩ := hconn v x
  cases p with
  | nil => exact (hxv rfl).elim
  | @cons _ w₁ _ hadj₁ _ =>
    have hz : ∃ z : V, z ≠ v ∧ z ≠ w₁ := by
      by_contra! hall
      have huniv : (Set.univ : Set V) ⊆ {v, w₁} := fun z _ ↦ by
        by_cases hzv : z = v
        · exact Or.inl hzv
        · exact Or.inr (hall z hzv)
      have hle : Nat.card V ≤ ({v, w₁} : Set V).ncard := by
        rw [← Set.ncard_univ]
        exact Set.ncard_le_ncard huniv
      have hpair : ({v, w₁} : Set V).ncard ≤ 2 := by
        have h1 := Set.ncard_insert_le v ({w₁} : Set V)
        rw [Set.ncard_singleton] at h1
        exact h1
      omega
    rcases hz with ⟨z, hzv, hzw₁⟩
    obtain ⟨q⟩ := hcut w₁ ⟨v, hadj₁.ne⟩ ⟨z, hzw₁⟩
    cases q with
    | nil => exact (hzv rfl).elim
    | @cons _ w₂ _ hadj₂ _ =>
      exact ⟨w₁, w₂.1, Ne.symm w₂.2, hadj₁, hadj₂⟩

private theorem ncard_edgeSet_le_two_mul_card_sub_four_of_cliqueFree.{u} :
    ∀ n : ℕ, ∀ {V : Type u} [Finite V] {G : SimpleGraph V},
      Nat.card V = n → G.IsWagnerPlanar → G.CliqueFree 3 → 3 ≤ n →
      (G.edgeSet.ncard : ℤ) ≤ 2 * (n : ℤ) - 4 := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro V _ G hcard hplan hcf h3
    by_cases hn3 : n = 3
    · subst hn3
      have hle := ncard_edgeSet_le_two_of_card_eq_three_cliqueFree hcard hcf
      omega
    have hbound1 : ∀ {W : Type u} [Finite W] {H : SimpleGraph W},
        1 ≤ Nat.card W → Nat.card W < n → H.IsWagnerPlanar → H.CliqueFree 3 →
        (H.edgeSet.ncard : ℤ) ≤ 2 * (Nat.card W : ℤ) - 2 := by
      intro W _ H h1 hlt hWp hHcf
      by_cases h3W : 3 ≤ Nat.card W
      · have := ih (Nat.card W) hlt rfl hWp hHcf h3W
        omega
      · have htw := twice_ncard_edgeSet_le H
        have hW2 : Nat.card W = 1 ∨ Nat.card W = 2 := by omega
        rcases hW2 with hW1 | hW2
        · rw [hW1] at htw ⊢; omega
        · rw [hW2] at htw ⊢; omega
    have hbound2 : ∀ {W : Type u} [Finite W] {H : SimpleGraph W},
        2 ≤ Nat.card W → Nat.card W < n → H.IsWagnerPlanar → H.CliqueFree 3 →
        (H.edgeSet.ncard : ℤ) ≤ 2 * (Nat.card W : ℤ) - 3 := by
      intro W _ H h2 hlt hWp hHcf
      by_cases h3W : 3 ≤ Nat.card W
      · have := ih (Nat.card W) hlt rfl hWp hHcf h3W
        omega
      · have htw := twice_ncard_edgeSet_le H
        have hW2 : Nat.card W = 2 := by omega
        rw [hW2] at htw ⊢
        omega
    by_cases hconn : G.Preconnected
    · by_cases hcut : ∀ v : V, (G.induce ({v}ᶜ : Set V)).Preconnected
      · have h2 : G.IsVertexConnected 2 :=
          isVertexConnected_two_of_preconnected (hcard ▸ h3) hconn hcut
        obtain ⟨P⟩ := hplan.hasPlanarRotation_of_isVertexConnected_two h2
        have hdeg : ∀ v : V, ∃ w₁ w₂ : V, w₁ ≠ w₂ ∧ G.Adj v w₁ ∧ G.Adj v w₂ :=
          exists_two_adj_of_preconnected (hcard ▸ h3) hconn hcut
        have hnoiso : ∀ v : V, ∃ w : V, G.Adj v w := fun v ↦ by
          rcases hdeg v with ⟨w₁, _, _, hadj, _⟩
          exact ⟨w₁, hadj⟩
        cases nonempty_fintype V
        have hflen : ∀ d : G.Dart, 4 ≤ Function.minimalPeriod P.facePerm d :=
          P.four_le_faceLen_of_cliqueFree hcf hdeg
        have hfbound := P.face_bound_of_min_len 4 hflen
        have heuler := P.euler_formula hnoiso
        rw [← Nat.card_eq_fintype_card, hcard] at heuler
        omega
      · push Not at hcut
        rcases hcut with ⟨v, hv_not⟩
        unfold SimpleGraph.Preconnected at hv_not
        push Not at hv_not
        rcases hv_not with ⟨u, w, hnr⟩
        let A : Set V := {x : V | ∃ hx : x ≠ v, (G.induce ({v}ᶜ : Set V)).Reachable u ⟨x, hx⟩}
        let B : Set V := ({v}ᶜ : Set V) \ A
        let A' : Set V := insert v A
        let B' : Set V := insert v B
        have hvA : v ∉ A := fun ⟨hv, _⟩ ↦ hv rfl
        have hvB : v ∉ B := fun h ↦ h.1 rfl
        have hdisjAB : Disjoint A B := Set.disjoint_sdiff_right
        have hAB_inter : A' ∩ B' = {v} := by
          ext x
          simp only [A', B', Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
          constructor
          · rintro ⟨h1 | hxA, h2 | hxB⟩
            · exact h1
            · exact h1
            · exact h2
            · exact (Set.disjoint_left.mp hdisjAB hxA hxB).elim
          · rintro rfl
            exact ⟨Or.inl rfl, Or.inl rfl⟩
        have hAB_union : A' ∪ B' = Set.univ := by
          ext x
          simp only [A', B', Set.mem_union, Set.mem_insert_iff, Set.mem_univ, iff_true]
          by_cases hxv : x = v
          · exact Or.inl (Or.inl hxv)
          · by_cases hxA : x ∈ A
            · exact Or.inl (Or.inr hxA)
            · exact Or.inr (Or.inr ⟨hxv, hxA⟩)
        have hA_ne : A.Nonempty := ⟨u.1, u.2, SimpleGraph.Reachable.refl u⟩
        have hB_ne : B.Nonempty := ⟨w.1, w.2, fun ⟨_, hr⟩ ↦ hnr hr⟩
        have hA'_ge : 2 ≤ A'.ncard := by
          rw [Set.ncard_insert_of_notMem hvA]
          have := (Set.ncard_pos (s := A)).mpr hA_ne
          omega
        have hB'_ge : 2 ≤ B'.ncard := by
          rw [Set.ncard_insert_of_notMem hvB]
          have := (Set.ncard_pos (s := B)).mpr hB_ne
          omega
        have hsum_card : A'.ncard + B'.ncard = n + 1 := by
          have := Set.ncard_union_add_ncard_inter A' B'
          rw [hAB_union, hAB_inter, Set.ncard_univ, Set.ncard_singleton, hcard] at this
          omega
        have hsplit := ncard_edgeSet_eq_add_induce G (A := A') (B := B')
          (by rw [hAB_inter]; exact Set.subsingleton_singleton) (by
            intro x y hadj
            by_cases hxv : x = v
            · subst hxv
              have hyv : y ≠ x := hadj.ne'
              by_cases hyA : y ∈ A
              · exact Or.inl ⟨Set.mem_insert _ _, Set.mem_insert_of_mem _ hyA⟩
              · exact Or.inr ⟨Set.mem_insert _ _, Set.mem_insert_of_mem _ ⟨hyv, hyA⟩⟩
            · by_cases hyv : y = v
              · subst hyv
                by_cases hxA : x ∈ A
                · exact Or.inl ⟨Set.mem_insert_of_mem _ hxA, Set.mem_insert _ _⟩
                · exact Or.inr ⟨Set.mem_insert_of_mem _ ⟨hxv, hxA⟩, Set.mem_insert _ _⟩
              · have hiff : x ∈ A ↔ y ∈ A := by
                  have hadj' : (G.induce ({v}ᶜ : Set V)).Adj ⟨x, hxv⟩ ⟨y, hyv⟩ := hadj
                  exact ⟨fun ⟨_, hr⟩ ↦ ⟨hyv, hr.trans hadj'.reachable⟩,
                    fun ⟨_, hr⟩ ↦ ⟨hxv, hr.trans hadj'.symm.reachable⟩⟩
                by_cases hxA : x ∈ A
                · exact Or.inl ⟨Set.mem_insert_of_mem _ hxA,
                    Set.mem_insert_of_mem _ (hiff.mp hxA)⟩
                · exact Or.inr ⟨Set.mem_insert_of_mem _ ⟨hxv, hxA⟩,
                    Set.mem_insert_of_mem _ ⟨hyv, mt hiff.mpr hxA⟩⟩)
        have hA'_bound := hbound2 (W := A') (H := G.induce A')
          (by rw [Nat.card_coe_set_eq]; omega) (by rw [Nat.card_coe_set_eq]; omega)
          (hplan.of_isMinor (isMinor_induce G A')) (cliqueFree_induce hcf A')
        have hB'_bound := hbound2 (W := B') (H := G.induce B')
          (by rw [Nat.card_coe_set_eq]; omega) (by rw [Nat.card_coe_set_eq]; omega)
          (hplan.of_isMinor (isMinor_induce G B')) (cliqueFree_induce hcf B')
        rw [Nat.card_coe_set_eq] at hA'_bound hB'_bound
        omega
    · unfold SimpleGraph.Preconnected at hconn
      push Not at hconn
      rcases hconn with ⟨u, v, hnr⟩
      let A : Set V := {x : V | G.Reachable u x}
      let B : Set V := Aᶜ
      have hA_ne : A.Nonempty := ⟨u, SimpleGraph.Reachable.refl u⟩
      have hB_ne : B.Nonempty := ⟨v, hnr⟩
      have hA_pos : 1 ≤ A.ncard := (Set.ncard_pos (s := A)).mpr hA_ne
      have hB_pos : 1 ≤ B.ncard := (Set.ncard_pos (s := B)).mpr hB_ne
      have hsum_card : A.ncard + B.ncard = n := by
        have h := Set.ncard_union_eq (s := A) (t := B) disjoint_compl_right
        rw [Set.union_compl_self, Set.ncard_univ, hcard] at h
        omega
      have hsplit := ncard_edgeSet_eq_add_induce G (A := A) (B := B)
        (by rw [Set.inter_compl_self]; exact Set.subsingleton_empty) (by
          intro x y hadj
          by_cases hx : G.Reachable u x
          · exact Or.inl ⟨hx, hx.trans hadj.reachable⟩
          · exact Or.inr ⟨hx, fun hy ↦ hx (hy.trans hadj.symm.reachable)⟩)
      have hA_bound := hbound1 (W := A) (H := G.induce A)
        (by rw [Nat.card_coe_set_eq]; omega) (by rw [Nat.card_coe_set_eq]; omega)
        (hplan.of_isMinor (isMinor_induce G A)) (cliqueFree_induce hcf A)
      have hB_bound := hbound1 (W := B) (H := G.induce B)
        (by rw [Nat.card_coe_set_eq]; omega) (by rw [Nat.card_coe_set_eq]; omega)
        (hplan.of_isMinor (isMinor_induce G B)) (cliqueFree_induce hcf B)
      rw [Nat.card_coe_set_eq] at hA_bound hB_bound
      omega

/-- **Proposition 2** (`\label{prop:bipartite-max}`, Wagner planarity version): every finite
bipartite Wagner-planar simple graph on $n \ge 3$ vertices has at most $2n - 4$ edges. -/
theorem ncard_edgeSet_le_two_mul_card_sub_four_of_isWagnerPlanar {V : Type*} [Finite V]
    {G : SimpleGraph V} (hplan : G.IsWagnerPlanar) (hbip : G.Colorable 2)
    (hV : 3 ≤ Nat.card V) :
    (G.edgeSet.ncard : ℤ) ≤ 2 * (Nat.card V : ℤ) - 4 :=
  ncard_edgeSet_le_two_mul_card_sub_four_of_cliqueFree (Nat.card V) rfl hplan
    (colorable_two_cliqueFree_three hbip) hV

/-- Every connected finite simple graph `G` satisfies `Nat.card V ≤ G.edgeSet.ncard + 1`. -/
theorem connected_card_le_ncard_edgeSet_add_one {V : Type*} [Finite V] {G : SimpleGraph V}
    (hconn : G.Connected) :
    Nat.card V ≤ G.edgeSet.ncard + 1 := by
  obtain ⟨T, hT_le, hT_tree⟩ := hconn.exists_isTree_le
  have h1 : T.edgeSet.ncard + 1 = Nat.card V := hT_tree.ncard_edgeSet_add_one
  have h2 : T.edgeSet.ncard ≤ G.edgeSet.ncard := Set.ncard_le_ncard (SimpleGraph.edgeSet_mono hT_le)
  omega

/-- The edge count of `bicolorUnionGraph φ c₀` equals the sum over `i ≠ c₀` of the edge counts of
`bicolorSubgraph φ c₀ i`. -/
theorem sum_ncard_edgeSet_bicolorSubgraph {V C : Type*} [Finite V] [Fintype C] [DecidableEq C]
    {G : SimpleGraph V} (φ : G.Coloring C) (c₀ : C) :
    ∑ i ∈ Finset.univ.erase c₀, (bicolorSubgraph φ c₀ i).edgeSet.ncard =
      (bicolorUnionGraph φ c₀).edgeSet.ncard := by
  classical
  cases nonempty_fintype V
  let H := bicolorUnionGraph φ c₀
  have hH_bip : H.IsBipartiteWith
      ((colorClass φ c₀).toFinset : Set V) ({v : V | φ v ≠ c₀}.toFinset : Set V) := by
    simpa [Set.coe_toFinset] using isBipartiteWith_bicolorUnionGraph φ c₀
  have hH_edges : H.edgeSet.ncard = ∑ v ∈ {v : V | φ v ≠ c₀}.toFinset, H.degree v := by
    rw [← H.coe_edgeFinset, Set.ncard_coe_finset,
      ← H.isBipartiteWith_sum_degrees_eq_card_edges' hH_bip]
  have hHi_edges : ∀ i ∈ Finset.univ.erase c₀,
      (bicolorSubgraph φ c₀ i).edgeSet.ncard =
        ∑ v ∈ (colorClass φ i).toFinset, H.degree v := by
    intro i hi
    have hi_ne : i ≠ c₀ := (Finset.mem_erase.mp hi).1
    let H_i := bicolorSubgraph φ c₀ i
    let _ : Fintype (bicolorSet φ c₀ i) := Fintype.ofFinite _
    have hHi_bip : H_i.IsBipartiteWith
        ({x : bicolorSet φ c₀ i | φ x.1 = c₀}.toFinset : Set (bicolorSet φ c₀ i))
        ({x : bicolorSet φ c₀ i | φ x.1 = i}.toFinset : Set (bicolorSet φ c₀ i)) := by
      simpa [Set.coe_toFinset] using isBipartiteWith_bicolorSubgraph φ hi_ne
    rw [← H_i.coe_edgeFinset, Set.ncard_coe_finset,
      ← H_i.isBipartiteWith_sum_degrees_eq_card_edges' hHi_bip]
    refine Finset.sum_bij (fun x _ ↦ x.1) ?_ ?_ ?_ ?_
    · intro x hx
      rw [Set.mem_toFinset] at hx
      exact Set.mem_toFinset.mpr (mem_colorClass_iff.mpr hx)
    · intro x₁ _ x₂ _ h; exact Subtype.ext h
    · intro v hv
      have hvi : φ v = i := mem_colorClass_iff.mp (Set.mem_toFinset.mp hv)
      exact ⟨⟨v, mem_bicolorSet_iff.mpr (Or.inr hvi)⟩, Set.mem_toFinset.mpr hvi, rfl⟩
    · intro x hx
      have hxi : φ x.1 = i := Set.mem_toFinset.mp hx
      exact (degree_bicolorUnionGraph_eq_bicolorSubgraph φ hi_ne hxi).symm
  rw [Finset.sum_congr rfl hHi_edges, hH_edges]
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun v : V ↦ φ v)
    (s := {v : V | φ v ≠ c₀}.toFinset) (t := Finset.univ.erase c₀)
    (fun v hv ↦ Finset.mem_erase.mpr ⟨Set.mem_toFinset.mp hv, Finset.mem_univ _⟩)]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hi_ne : i ≠ c₀ := (Finset.mem_erase.mp hi).1
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext v
  simp only [Set.mem_toFinset, mem_colorClass_iff, Finset.mem_filter, Set.mem_ofPred_eq]
  exact ⟨fun h ↦ ⟨h ▸ hi_ne, h⟩, fun h ↦ h.2⟩

/-- **Proposition 3** (`\label{prop:not-all-connected}`): in a $4$-colored graph on $n \ge 3$
vertices whose spanning bipartite subgraph $H = H_2 \cup H_3 \cup H_4$ satisfies
$|E(H)| \le 2n - 4$, if $|V_1| \ge n / 2$ (i.e. $n \le 2 |V_1|$), then at least one of the three
bicolored induced subgraphs $H_2, H_3, H_4$ is not connected. -/
theorem exists_not_connected_bicolorSubgraph_of_half_le {V : Type*} [Finite V]
    {G : SimpleGraph V} (φ : G.Coloring (Fin 4)) (c₀ : Fin 4)
    (hedge : ((bicolorUnionGraph φ c₀).edgeSet.ncard : ℤ) ≤ 2 * (Nat.card V : ℤ) - 4)
    (hhalf : Nat.card V ≤ 2 * (colorClass φ c₀).ncard) :
    ∃ i : Fin 4, i ≠ c₀ ∧ ¬ (bicolorSubgraph φ c₀ i).Connected := by
  by_contra! hall
  have hbound : ∀ i ∈ (Finset.univ.erase c₀ : Finset (Fin 4)),
      (colorClass φ c₀).ncard + (colorClass φ i).ncard ≤
        (bicolorSubgraph φ c₀ i).edgeSet.ncard + 1 := by
    intro i hi
    have hi_ne : i ≠ c₀ := (Finset.mem_erase.mp hi).1
    have hconn := hall i hi_ne
    have h1 := connected_card_le_ncard_edgeSet_add_one hconn
    rwa [Nat.card_coe_set_eq, ncard_bicolorSet φ hi_ne] at h1
  have hsum_le := Finset.sum_le_sum hbound
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.sum_const,
    sum_ncard_edgeSet_bicolorSubgraph φ c₀] at hsum_le
  have hcard_erase : ((Finset.univ.erase c₀ : Finset (Fin 4)).card) = 3 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ c₀), Finset.card_fin]
  have hsum_colors : (colorClass φ c₀).ncard +
      ∑ i ∈ Finset.univ.erase c₀, (colorClass φ i).ncard = Nat.card V := by
    have := Finset.add_sum_erase (Finset.univ : Finset (Fin 4))
      (fun i : Fin 4 ↦ (colorClass φ i).ncard) (Finset.mem_univ c₀)
    exact this.trans (sum_ncard_colorClass φ)
  rw [hcard_erase, smul_eq_mul, smul_eq_mul] at hsum_le
  omega

/-- **Proposition 3** for Wagner-planar graphs (`\label{prop:not-all-connected}`): for any finite
Wagner-planar graph $G$ on $n \ge 3$ vertices and $4$-coloring $\varphi$ with $n \le 2 |V_{c_0}|$,
at least one of the three bicolored induced subgraphs $H_i$ ($i \ne c_0$) is not connected. -/
theorem exists_not_connected_bicolorSubgraph_of_isWagnerPlanar {V : Type*} [Finite V]
    {G : SimpleGraph V} (hplan : G.IsWagnerPlanar) (φ : G.Coloring (Fin 4)) (c₀ : Fin 4)
    (hV : 3 ≤ Nat.card V) (hhalf : Nat.card V ≤ 2 * (colorClass φ c₀).ncard) :
    ∃ i : Fin 4, i ≠ c₀ ∧ ¬ (bicolorSubgraph φ c₀ i).Connected := by
  have hH_plan : (bicolorUnionGraph φ c₀).IsWagnerPlanar :=
    hplan.of_isMinor (IsMinor.of_le (bicolorUnionGraph_le φ c₀))
  exact exists_not_connected_bicolorSubgraph_of_half_le φ c₀
    (ncard_edgeSet_le_two_mul_card_sub_four_of_isWagnerPlanar hH_plan
      (colorable_two_bicolorUnionGraph φ c₀) hV) hhalf

/-! ### Section 4.1: Component Variables (Table 1) and Penalty Inequalities (Lemmas 4–8) -/

/-- The vertex set $C_{i,j} \subseteq V$ of a connected component `K` of
$H_i = G[V_{c_0} \cup V_i]$. -/
def compVertexSet {V C : Type*} {G : SimpleGraph V} {φ : G.Coloring C} {c₀ i : C}
    (K : (bicolorSubgraph φ c₀ i).ConnectedComponent) : Set V :=
  Subtype.val '' K.supp

/-- Definitional expansion of `compVertexSet`. -/
theorem compVertexSet_def {V C : Type*} {G : SimpleGraph V} {φ : G.Coloring C} {c₀ i : C}
    (K : (bicolorSubgraph φ c₀ i).ConnectedComponent) :
    compVertexSet K = Subtype.val '' K.supp := by
  unfold compVertexSet
  rfl

@[simp, grind =]
theorem mem_compVertexSet_iff {V C : Type*} {G : SimpleGraph V} {φ : G.Coloring C} {c₀ i : C}
    {K : (bicolorSubgraph φ c₀ i).ConnectedComponent} {v : V} :
    v ∈ compVertexSet K ↔ ∃ hv : v ∈ bicolorSet φ c₀ i, ⟨v, hv⟩ ∈ K.supp := by
  rw [compVertexSet_def]
  simp

/-- Table 1 variable $a_{i,j} := |C_{i,j} \cap V_1|$: the number of vertices of color $c_0$ in
component `K`. -/
noncomputable def compColorOneCard {V C : Type*} {G : SimpleGraph V} {φ : G.Coloring C}
    {c₀ i : C} (K : (bicolorSubgraph φ c₀ i).ConnectedComponent) : ℕ :=
  (compVertexSet K ∩ colorClass φ c₀).ncard

/-- Definitional expansion of `compColorOneCard`. -/
theorem compColorOneCard_def {V C : Type*} {G : SimpleGraph V} {φ : G.Coloring C} {c₀ i : C}
    (K : (bicolorSubgraph φ c₀ i).ConnectedComponent) :
    compColorOneCard K = (compVertexSet K ∩ colorClass φ c₀).ncard := rfl

/-- Table 1 variable $b_{i,j} := |C_{i,j} \cap V_i|$: the number of vertices of color $i$ in
component `K`. -/
noncomputable def compColorOtherCard {V C : Type*} {G : SimpleGraph V} {φ : G.Coloring C}
    {c₀ i : C} (K : (bicolorSubgraph φ c₀ i).ConnectedComponent) : ℕ :=
  (compVertexSet K ∩ colorClass φ i).ncard

/-- Definitional expansion of `compColorOtherCard`. -/
theorem compColorOtherCard_def {V C : Type*} {G : SimpleGraph V} {φ : G.Coloring C} {c₀ i : C}
    (K : (bicolorSubgraph φ c₀ i).ConnectedComponent) :
    compColorOtherCard K = (compVertexSet K ∩ colorClass φ i).ncard := rfl

/-- Table 1 variable $e_{i,j} := |E(G[C_{i,j}])|$: the number of edges in component `K`. -/
noncomputable def compEdgeCard {V C : Type*} {G : SimpleGraph V} {φ : G.Coloring C}
    {c₀ i : C} (K : (bicolorSubgraph φ c₀ i).ConnectedComponent) : ℕ :=
  K.toSimpleGraph.edgeSet.ncard

/-- Definitional expansion of `compEdgeCard`. -/
theorem compEdgeCard_def {V C : Type*} {G : SimpleGraph V} {φ : G.Coloring C} {c₀ i : C}
    (K : (bicolorSubgraph φ c₀ i).ConnectedComponent) :
    compEdgeCard K = K.toSimpleGraph.edgeSet.ncard := rfl

/-- `compEdgeCard K` equals the edge count of the induced subgraph `G.induce (compVertexSet K)`. -/
theorem compEdgeCard_eq_induce {V C : Type*} {G : SimpleGraph V} {φ : G.Coloring C} {c₀ i : C}
    (K : (bicolorSubgraph φ c₀ i).ConnectedComponent) :
    compEdgeCard K = (G.induce (compVertexSet K)).edgeSet.ncard := by
  let e : K.supp ≃ compVertexSet K :=
    Equiv.Set.image Subtype.val K.supp Subtype.val_injective
  let iso : K.toSimpleGraph ≃g G.induce (compVertexSet K) :=
    { toEquiv := e
      map_rel_iff' := Iff.rfl }
  rw [compEdgeCard_def, ← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
  exact Nat.card_congr iso.mapEdgeSet

/-- The low-degree vertex penalty $\max(2 - d_H(v), 0)$ at vertex `v` in
$H = \text{bicolorUnionGraph}$, expressed via the neighbor-set cardinality
`((bicolorUnionGraph φ c₀).neighborSet v).ncard`. -/
noncomputable def vertexPenalty {V C : Type*} {G : SimpleGraph V}
    (φ : G.Coloring C) (c₀ : C) (v : V) : ℕ :=
  2 - ((bicolorUnionGraph φ c₀).neighborSet v).ncard

/-- Definitional expansion of `vertexPenalty`. -/
theorem vertexPenalty_def {V C : Type*} {G : SimpleGraph V}
    (φ : G.Coloring C) (c₀ : C) (v : V) :
    vertexPenalty φ c₀ v = 2 - ((bicolorUnionGraph φ c₀).neighborSet v).ncard := by
  unfold vertexPenalty
  rfl

/-- On finite graphs, `vertexPenalty φ c₀ v` equals `2 - (bicolorUnionGraph φ c₀).degree v`. -/
theorem vertexPenalty_eq_sub_degree {V C : Type*} [Fintype V] {G : SimpleGraph V}
    (φ : G.Coloring C) (c₀ : C) [DecidableRel (bicolorUnionGraph φ c₀).Adj] (v : V) :
    vertexPenalty φ c₀ v = 2 - (bicolorUnionGraph φ c₀).degree v := by
  rw [vertexPenalty_def, ← card_neighborFinset_eq_degree, neighborFinset_def,
    Set.ncard_eq_toFinset_card']

/-- Cast of `vertexPenalty φ c₀ v` to `ℤ` equals $\max(2 - d_H(v), 0)$. -/
theorem vertexPenalty_cast_int {V C : Type*} [Fintype V] {G : SimpleGraph V}
    (φ : G.Coloring C) (c₀ : C) [DecidableRel (bicolorUnionGraph φ c₀).Adj] (v : V) :
    (vertexPenalty φ c₀ v : ℤ) = max (2 - ((bicolorUnionGraph φ c₀).degree v : ℤ)) 0 := by
  rw [vertexPenalty_eq_sub_degree]
  omega

/-- Table 1 variable $p_{i,j} := \sum_{v \in C_{i,j} \cap V_i} \max(2 - d_{H_i}(v), 0)$:
the low-degree penalty for color-$i$ vertices in component `K`. -/
noncomputable def compPenalty {V C : Type*} {G : SimpleGraph V}
    {φ : G.Coloring C} {c₀ i : C}
    (K : (bicolorSubgraph φ c₀ i).ConnectedComponent) : ℕ :=
  ∑ᶠ x ∈ {x : bicolorSet φ c₀ i | x ∈ K.supp ∧ φ x.1 = i},
    (2 - ((bicolorSubgraph φ c₀ i).neighborSet x).ncard)

/-- Definitional expansion of `compPenalty`. -/
theorem compPenalty_def {V C : Type*} {G : SimpleGraph V}
    {φ : G.Coloring C} {c₀ i : C}
    (K : (bicolorSubgraph φ c₀ i).ConnectedComponent) :
    compPenalty K =
      ∑ᶠ x ∈ {x : bicolorSet φ c₀ i | x ∈ K.supp ∧ φ x.1 = i},
        (2 - ((bicolorSubgraph φ c₀ i).neighborSet x).ncard) := by
  unfold compPenalty
  rfl

/-- On finite graphs, `compPenalty K` equals the `Finset.sum` of `2 - d_{H_i}(x)` over color-$i$
vertices `x ∈ K.supp`. -/
theorem compPenalty_eq_sum_degree {V C : Type*} {G : SimpleGraph V}
    (φ : G.Coloring C) (c₀ i : C) (K : (bicolorSubgraph φ c₀ i).ConnectedComponent)
    [Fintype (bicolorSet φ c₀ i)]
    [DecidablePred (fun x : bicolorSet φ c₀ i ↦ x ∈ K.supp ∧ φ x.1 = i)]
    [DecidableRel (bicolorSubgraph φ c₀ i).Adj] :
    compPenalty K =
      ∑ x ∈ Finset.univ.filter (fun x : bicolorSet φ c₀ i ↦ x ∈ K.supp ∧ φ x.1 = i),
        (2 - (bicolorSubgraph φ c₀ i).degree x) := by
  rw [compPenalty_def, finsum_mem_eq_toFinset_sum]
  refine Finset.sum_congr (by ext x; simp) fun x _ ↦ ?_
  rw [← card_neighborFinset_eq_degree, neighborFinset_def, Set.ncard_eq_toFinset_card']

/-- **Lemma 4** (`\label{lem:bipartite-max-refine}`): if $|V_{c_0}| \ge 2$ (which holds whenever
$|V_{c_0}| > \left\lceil \frac{n + \alpha + 2}{k - 2} \right\rceil$ under $n \ge 3$, $k \ge 3$,
$\alpha \ge -4$) and every bipartite subgraph $H'$ of $G$ on a vertex subset $U$ with $|U| \ge 3$
satisfies $|E(H')| \le 2 |U| + \alpha$, then the spanning bipartite subgraph
$H = \text{bicolorUnionGraph}\, \varphi\, c_0$ satisfies
$|E(H)| \le (2n + \alpha) - \sum_{v \in V \setminus V_{c_0}} \max(2 - d_H(v), 0)$. -/
theorem ncard_edgeSet_bicolorUnionGraph_le_sub_sum_vertexPenalty {V C : Type*} [Finite V]
    {G : SimpleGraph V} (φ : G.Coloring C) (c₀ : C) {α : ℤ}
    (hα : -4 ≤ α) (hv1 : 2 ≤ (colorClass φ c₀).ncard)
    (hbip : ∀ (U : Set V) (H' : SimpleGraph U),
      H' ≤ G.induce U → H'.Colorable 2 → 3 ≤ U.ncard →
        (H'.edgeSet.ncard : ℤ) ≤ 2 * (U.ncard : ℤ) + α) :
    ((bicolorUnionGraph φ c₀).edgeSet.ncard : ℤ) +
      ((∑ᶠ v ∈ {v : V | φ v ≠ c₀}, vertexPenalty φ c₀ v : ℕ) : ℤ) ≤
        2 * (Nat.card V : ℤ) + α := by
  classical
  cases nonempty_fintype V
  let H := bicolorUnionGraph φ c₀
  let S : Set V := {v : V | φ v ≠ c₀ ∧ H.degree v < 2}
  let U : Set V := Sᶜ
  have hV1_sub_U : colorClass φ c₀ ⊆ U := fun v hv hS ↦ hS.1 (mem_colorClass_iff.mp hv)
  have hU_ge_2 : 2 ≤ U.ncard := le_trans hv1 (Set.ncard_le_ncard hV1_sub_U)
  have hHU_bound : ((H.induce U).edgeSet.ncard : ℤ) ≤ 2 * (U.ncard : ℤ) + α := by
    by_cases hU3 : 3 ≤ U.ncard
    · have hle : H.induce U ≤ G.induce U := fun _ _ h ↦
        ((bicolorUnionGraph_adj φ c₀ _ _).mp h).1
      obtain ⟨cH⟩ := colorable_two_bicolorUnionGraph φ c₀
      have hcol : (H.induce U).Colorable 2 :=
        ⟨Coloring.mk (fun x ↦ cH x.1) (fun hadj ↦ cH.valid hadj)⟩
      exact hbip U (H.induce U) hle hcol hU3
    · have hU2 : U.ncard = 2 := by omega
      have hV1_eq_U : colorClass φ c₀ = U :=
        Set.eq_of_subset_of_ncard_le hV1_sub_U (by omega)
      have hHU_empty : (H.induce U).edgeSet = ∅ := by
        ext e
        simp only [Set.mem_empty_iff_false, iff_false]
        induction e using Sym2.ind with
        | _ x y =>
          intro hadj
          have hx : φ x.1 = c₀ := mem_colorClass_iff.mp (hV1_eq_U.symm ▸ x.2)
          have hy : φ y.1 = c₀ := mem_colorClass_iff.mp (hV1_eq_U.symm ▸ y.2)
          exact φ.valid ((bicolorUnionGraph_adj φ c₀ x.1 y.1).mp hadj).1 (hx.trans hy.symm)
      rw [hHU_empty, Set.ncard_empty, hU2]
      omega
  have hH_bip : H.IsBipartiteWith
      ((colorClass φ c₀).toFinset : Set V) ({v : V | φ v ≠ c₀}.toFinset : Set V) := by
    simpa [Set.coe_toFinset] using isBipartiteWith_bicolorUnionGraph φ c₀
  have hH_edges : H.edgeSet.ncard = ∑ v ∈ {v : V | φ v ≠ c₀}.toFinset, H.degree v := by
    rw [← H.coe_edgeFinset, Set.ncard_coe_finset,
      ← H.isBipartiteWith_sum_degrees_eq_card_edges' hH_bip]
  have hHU_bip : (H.induce U).IsBipartiteWith
      ({x : U | φ x.1 = c₀}.toFinset : Set U) ({x : U | φ x.1 ≠ c₀}.toFinset : Set U) := by
    simp only [Set.coe_toFinset]
    refine ⟨Set.disjoint_left.mpr fun _ h1 h2 ↦ h2 h1, fun x y hadj ↦ ?_⟩
    rcases (bicolorUnionGraph_adj_iff_or φ c₀ x.1 y.1).mp hadj with ⟨hadjG, hx | hy⟩
    · exact Or.inl ⟨hx, fun hy ↦ φ.valid hadjG (hx.trans hy.symm)⟩
    · exact Or.inr ⟨fun hx ↦ φ.valid hadjG (hx.trans hy.symm), hy⟩
  have hHU_deg : ∀ x : U, φ x.1 ≠ c₀ → (H.induce U).degree x = H.degree x.1 := by
    intro x hx
    rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree]
    refine Finset.card_bij (fun y _ ↦ y.1) ?_ ?_ ?_
    · intro y hy
      exact (mem_neighborFinset H x.1 y.1).mpr ((mem_neighborFinset (H.induce U) x y).mp hy)
    · intro y₁ _ y₂ _ h; exact Subtype.ext h
    · intro w hw
      have hadj : H.Adj x.1 w := (mem_neighborFinset H x.1 w).mp hw
      have hw_c0 : φ w = c₀ :=
        ((bicolorUnionGraph_adj_iff_or φ c₀ x.1 w).mp hadj).2.resolve_left hx
      have hw_U : w ∈ U := hV1_sub_U (mem_colorClass_iff.mpr hw_c0)
      exact ⟨⟨w, hw_U⟩, (mem_neighborFinset (H.induce U) x ⟨w, hw_U⟩).mpr hadj, rfl⟩
  have hHU_edges : (H.induce U).edgeSet.ncard =
      ∑ v ∈ ({v : V | φ v ≠ c₀} \ S).toFinset, H.degree v := by
    rw [← (H.induce U).coe_edgeFinset, Set.ncard_coe_finset,
      ← (H.induce U).isBipartiteWith_sum_degrees_eq_card_edges' hHU_bip]
    refine Finset.sum_bij (fun x _ ↦ x.1) ?_ ?_ ?_ ?_
    · intro x hx
      rw [Set.mem_toFinset] at hx ⊢
      exact ⟨hx, x.2⟩
    · intro x₁ _ x₂ _ h; exact Subtype.ext h
    · intro v hv
      rcases Set.mem_toFinset.mp hv with ⟨hv_ne, hvU⟩
      exact ⟨⟨v, hvU⟩, Set.mem_toFinset.mpr hv_ne, rfl⟩
    · intro x hx
      exact hHU_deg x (Set.mem_toFinset.mp hx)
  have hedge_split :
      H.edgeSet.ncard = (H.induce U).edgeSet.ncard + ∑ v ∈ S.toFinset, H.degree v := by
    rw [hH_edges, hHU_edges]
    have hsub : S.toFinset ⊆ {v : V | φ v ≠ c₀}.toFinset := fun v hv ↦
      Set.mem_toFinset.mpr (Set.mem_toFinset.mp hv).1
    have hsdiff : ({v : V | φ v ≠ c₀} \ S).toFinset = {v : V | φ v ≠ c₀}.toFinset \ S.toFinset := by
      ext v; simp
    rw [hsdiff, Finset.sum_sdiff hsub]
  have hpen_sum :
      (∑ᶠ v ∈ {v : V | φ v ≠ c₀}, vertexPenalty φ c₀ v) =
        ∑ v ∈ S.toFinset, (2 - H.degree v) := by
    rw [finsum_mem_eq_toFinset_sum]
    simp_rw [vertexPenalty_eq_sub_degree]
    have hsub : S.toFinset ⊆ {v : V | φ v ≠ c₀}.toFinset := fun v hv ↦
      Set.mem_toFinset.mpr (Set.mem_toFinset.mp hv).1
    refine (Finset.sum_subset hsub ?_).symm
    intro v hv hnotS
    have hv' : φ v ≠ c₀ := Set.mem_toFinset.mp hv
    have hnotS' : ¬ (φ v ≠ c₀ ∧ H.degree v < 2) := Set.mem_toFinset.not.mp hnotS
    have hge : 2 ≤ H.degree v := not_lt.mp (not_and.mp hnotS' hv')
    dsimp only [H] at hge
    omega
  have hdeg_add_pen :
      (∑ v ∈ S.toFinset, H.degree v) + (∑ v ∈ S.toFinset, (2 - H.degree v)) =
        2 * S.ncard := by
    rw [← Finset.sum_add_distrib]
    have h2 : ∀ v ∈ S.toFinset, H.degree v + (2 - H.degree v) = 2 := fun v hv ↦ by
      have hlt : H.degree v < 2 := (Set.mem_toFinset.mp hv).2
      omega
    rw [Finset.sum_congr rfl h2, Finset.sum_const, smul_eq_mul, mul_comm,
      Set.ncard_eq_toFinset_card' S]
  have hUS_card : U.ncard + S.ncard = Nat.card V := by
    have hdisj : Disjoint U S := disjoint_compl_left
    have hunion : U ∪ S = Set.univ := Set.compl_union_self S
    have h := Set.ncard_union_eq hdisj
    rw [hunion, Set.ncard_univ] at h
    omega
  rw [hpen_sum]
  change (H.edgeSet.ncard : ℤ) + ((∑ v ∈ S.toFinset, (2 - H.degree v) : ℕ) : ℤ) ≤
    2 * (Nat.card V : ℤ) + α
  rw [hedge_split]
  omega

/-- Each connected component `K` of `bicolorSubgraph φ c₀ i` ($i \ne c_0$) satisfies
`K.supp.ncard = compColorOneCard K + compColorOtherCard K`. -/
theorem ncard_supp_eq_compColorOneCard_add_compColorOtherCard {V C : Type*} [Finite V]
    {G : SimpleGraph V} {φ : G.Coloring C} {c₀ i : C} (hi : i ≠ c₀)
    (K : (bicolorSubgraph φ c₀ i).ConnectedComponent) :
    K.supp.ncard = compColorOneCard K + compColorOtherCard K := by
  have himg : (compVertexSet K).ncard = K.supp.ncard := by
    rw [compVertexSet_def]
    exact Set.ncard_image_of_injective K.supp Subtype.val_injective
  have hsub : compVertexSet K ⊆ colorClass φ c₀ ∪ colorClass φ i := by
    rintro v hv
    rcases mem_compVertexSet_iff.mp hv with ⟨hv_bi, _⟩
    rwa [← bicolorSet_def]
  have hunion :
      (compVertexSet K ∩ colorClass φ c₀) ∪ (compVertexSet K ∩ colorClass φ i) =
        compVertexSet K := by
    rw [← Set.inter_union_distrib_left, Set.inter_eq_left.mpr hsub]
  have hdisj :
      Disjoint (compVertexSet K ∩ colorClass φ c₀) (compVertexSet K ∩ colorClass φ i) :=
    (disjoint_colorClass φ hi.symm).mono Set.inter_subset_right Set.inter_subset_right
  rw [← himg, ← hunion, Set.ncard_union_eq hdisj, compColorOneCard_def, compColorOtherCard_def]

/-- For fixed `i ≠ c₀`, summing `compColorOneCard K` over all connected components `K` of
`bicolorSubgraph φ c₀ i` yields `(colorClass φ c₀).ncard`. -/
theorem sum_compColorOneCard {V C : Type*} [Finite V] {G : SimpleGraph V}
    (φ : G.Coloring C) (c₀ i : C)
    [Fintype (bicolorSubgraph φ c₀ i).ConnectedComponent] :
    ∑ K : (bicolorSubgraph φ c₀ i).ConnectedComponent, compColorOneCard K =
      (colorClass φ c₀).ncard := by
  classical
  cases nonempty_fintype V
  let V1 := (colorClass φ c₀).toFinset
  have hV1 : (colorClass φ c₀).ncard = V1.card := Set.ncard_eq_toFinset_card' _
  let compOf : V1 → (bicolorSubgraph φ c₀ i).ConnectedComponent := fun v ↦
    (bicolorSubgraph φ c₀ i).connectedComponentMk
      ⟨v.1, mem_bicolorSet_iff.mpr (Or.inl (mem_colorClass_iff.mp (Set.mem_toFinset.mp v.2)))⟩
  have hcard_K : ∀ K : (bicolorSubgraph φ c₀ i).ConnectedComponent,
      compColorOneCard K = (Finset.univ.filter (fun v : V1 ↦ compOf v = K)).card := by
    intro K
    rw [compColorOneCard_def, Set.ncard_eq_toFinset_card']
    refine Finset.card_bij
      (fun v hv ↦ ⟨v, Set.mem_toFinset.mpr (Set.mem_toFinset.mp hv).2⟩) ?_ ?_ ?_
    · intro v hv
      rcases Set.mem_toFinset.mp hv with ⟨hv_comp, hv_c0⟩
      rcases mem_compVertexSet_iff.mp hv_comp with ⟨_, hvK⟩
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ _, hvK⟩
    · intro u _ v _ h; exact congrArg Subtype.val h
    · intro ⟨v, hv⟩ hmem
      have hK : compOf ⟨v, hv⟩ = K := (Finset.mem_filter.mp hmem).2
      have hv_c0 : v ∈ colorClass φ c₀ := Set.mem_toFinset.mp hv
      have hv_bi : v ∈ bicolorSet φ c₀ i :=
        mem_bicolorSet_iff.mpr (Or.inl (mem_colorClass_iff.mp hv_c0))
      refine ⟨v, Set.mem_toFinset.mpr ⟨mem_compVertexSet_iff.mpr ⟨hv_bi, hK⟩, hv_c0⟩, rfl⟩
  simp_rw [hcard_K, hV1]
  have hsum := (Finset.card_eq_sum_card_fiberwise
    (f := compOf) (s := (Finset.univ : Finset V1))
    (t := (Finset.univ : Finset (bicolorSubgraph φ c₀ i).ConnectedComponent))
    (fun _ _ ↦ Finset.mem_univ _)).symm
  rwa [Finset.card_univ, Fintype.card_coe] at hsum

/-- For fixed `i ≠ c₀`, summing `compColorOtherCard K` over all connected components `K` of
`bicolorSubgraph φ c₀ i` yields `(colorClass φ i).ncard`. -/
theorem sum_compColorOtherCard {V C : Type*} [Finite V] {G : SimpleGraph V}
    (φ : G.Coloring C) (c₀ i : C)
    [Fintype (bicolorSubgraph φ c₀ i).ConnectedComponent] :
    ∑ K : (bicolorSubgraph φ c₀ i).ConnectedComponent, compColorOtherCard K =
      (colorClass φ i).ncard := by
  classical
  cases nonempty_fintype V
  let Vi := (colorClass φ i).toFinset
  have hVi : (colorClass φ i).ncard = Vi.card := Set.ncard_eq_toFinset_card' _
  let compOf : Vi → (bicolorSubgraph φ c₀ i).ConnectedComponent := fun v ↦
    (bicolorSubgraph φ c₀ i).connectedComponentMk
      ⟨v.1, mem_bicolorSet_iff.mpr (Or.inr (mem_colorClass_iff.mp (Set.mem_toFinset.mp v.2)))⟩
  have hcard_K : ∀ K : (bicolorSubgraph φ c₀ i).ConnectedComponent,
      compColorOtherCard K = (Finset.univ.filter (fun v : Vi ↦ compOf v = K)).card := by
    intro K
    rw [compColorOtherCard_def, Set.ncard_eq_toFinset_card']
    refine Finset.card_bij
      (fun v hv ↦ ⟨v, Set.mem_toFinset.mpr (Set.mem_toFinset.mp hv).2⟩) ?_ ?_ ?_
    · intro v hv
      rcases Set.mem_toFinset.mp hv with ⟨hv_comp, hv_i⟩
      rcases mem_compVertexSet_iff.mp hv_comp with ⟨_, hvK⟩
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ _, hvK⟩
    · intro u _ v _ h; exact congrArg Subtype.val h
    · intro ⟨v, hv⟩ hmem
      have hK : compOf ⟨v, hv⟩ = K := (Finset.mem_filter.mp hmem).2
      have hv_i : v ∈ colorClass φ i := Set.mem_toFinset.mp hv
      have hv_bi : v ∈ bicolorSet φ c₀ i :=
        mem_bicolorSet_iff.mpr (Or.inr (mem_colorClass_iff.mp hv_i))
      refine ⟨v, Set.mem_toFinset.mpr ⟨mem_compVertexSet_iff.mpr ⟨hv_bi, hK⟩, hv_i⟩, rfl⟩
  simp_rw [hcard_K, hVi]
  have hsum := (Finset.card_eq_sum_card_fiberwise
    (f := compOf) (s := (Finset.univ : Finset Vi))
    (t := (Finset.univ : Finset (bicolorSubgraph φ c₀ i).ConnectedComponent))
    (fun _ _ ↦ Finset.mem_univ _)).symm
  rwa [Finset.card_univ, Fintype.card_coe] at hsum

/-- **Lemma 5** (`\label{lem:exy2}`): under the hypotheses of Lemma 4,
$\sum_{i=2}^k \sum_{j=1}^{q_i} (e_{i,j} + p_{i,j}) \le 2n + \alpha$. -/
theorem sum_compEdgeCard_add_compPenalty_le {V C : Type*} [Finite V] [Fintype C] [DecidableEq C]
    {G : SimpleGraph V} (φ : G.Coloring C) (c₀ : C) {α : ℤ}
    [∀ i : C, Fintype (bicolorSubgraph φ c₀ i).ConnectedComponent]
    (hα : -4 ≤ α) (hv1 : 2 ≤ (colorClass φ c₀).ncard)
    (hbip : ∀ (U : Set V) (H' : SimpleGraph U),
      H' ≤ G.induce U → H'.Colorable 2 → 3 ≤ U.ncard →
        (H'.edgeSet.ncard : ℤ) ≤ 2 * (U.ncard : ℤ) + α) :
    (∑ i ∈ Finset.univ.erase c₀,
      ∑ K : (bicolorSubgraph φ c₀ i).ConnectedComponent,
        ((compEdgeCard K : ℤ) + (compPenalty K : ℤ))) ≤
      2 * (Nat.card V : ℤ) + α := by
  classical
  cases nonempty_fintype V
  have hsum_e :
      (∑ i ∈ Finset.univ.erase c₀,
        ∑ K : (bicolorSubgraph φ c₀ i).ConnectedComponent, compEdgeCard K) =
        (bicolorUnionGraph φ c₀).edgeSet.ncard := by
    rw [← sum_ncard_edgeSet_bicolorSubgraph φ c₀]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp_rw [compEdgeCard_def]
    exact (bicolorSubgraph φ c₀ i).sum_connectedComponent_ncard_edgeSet
  have hsum_p_i : ∀ i ∈ Finset.univ.erase c₀,
      (∑ K : (bicolorSubgraph φ c₀ i).ConnectedComponent, compPenalty K) =
        ∑ v ∈ (colorClass φ i).toFinset, vertexPenalty φ c₀ v := by
    intro i hi
    have hi_ne : i ≠ c₀ := (Finset.mem_erase.mp hi).1
    let _ : Fintype (bicolorSet φ c₀ i) := Fintype.ofFinite _
    simp_rw [compPenalty_eq_sum_degree φ c₀ i]
    let S_i := Finset.univ.filter (fun x : bicolorSet φ c₀ i ↦ φ x.1 = i)
    have hpart :
        (∑ K : (bicolorSubgraph φ c₀ i).ConnectedComponent,
          ∑ x ∈ Finset.univ.filter (fun x : bicolorSet φ c₀ i ↦ x ∈ K.supp ∧ φ x.1 = i),
            (2 - (bicolorSubgraph φ c₀ i).degree x)) =
          ∑ x ∈ S_i, (2 - (bicolorSubgraph φ c₀ i).degree x) := by
      rw [← Finset.sum_fiberwise_of_maps_to
        (g := (bicolorSubgraph φ c₀ i).connectedComponentMk)
        (s := S_i) (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)]
      refine Finset.sum_congr rfl fun K _ ↦ ?_
      refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, ConnectedComponent.mem_supp_iff,
        and_comm, S_i]
    rw [hpart]
    refine Finset.sum_bij (fun x _ ↦ x.1) ?_ ?_ ?_ ?_
    · intro x hx
      rw [Set.mem_toFinset, mem_colorClass_iff]
      exact (Finset.mem_filter.mp hx).2
    · intro x₁ _ x₂ _ h; exact Subtype.ext h
    · intro v hv
      have hv_i : φ v = i := mem_colorClass_iff.mp (Set.mem_toFinset.mp hv)
      exact ⟨⟨v, mem_bicolorSet_iff.mpr (Or.inr hv_i)⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv_i⟩, rfl⟩
    · intro x hx
      have hx_i : φ x.1 = i := (Finset.mem_filter.mp hx).2
      rw [vertexPenalty_eq_sub_degree, degree_bicolorUnionGraph_eq_bicolorSubgraph φ hi_ne hx_i]
  have hsum_p :
      (∑ i ∈ Finset.univ.erase c₀,
        ∑ K : (bicolorSubgraph φ c₀ i).ConnectedComponent, compPenalty K) =
        ∑ᶠ v ∈ {v : V | φ v ≠ c₀}, vertexPenalty φ c₀ v := by
    rw [Finset.sum_congr rfl hsum_p_i, finsum_mem_eq_toFinset_sum]
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun v : V ↦ φ v)
      (s := {v : V | φ v ≠ c₀}.toFinset) (t := Finset.univ.erase c₀)
      (fun v hv ↦ Finset.mem_erase.mpr ⟨Set.mem_toFinset.mp hv, Finset.mem_univ _⟩)]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hi_ne : i ≠ c₀ := (Finset.mem_erase.mp hi).1
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext v
    simp only [Set.mem_toFinset, mem_colorClass_iff, Finset.mem_filter, Set.mem_ofPred_eq]
    exact ⟨fun h ↦ ⟨h ▸ hi_ne, h⟩, fun h ↦ h.2⟩
  have hlem4 := ncard_edgeSet_bicolorUnionGraph_le_sub_sum_vertexPenalty φ c₀ hα hv1 hbip
  have htot :
      (∑ i ∈ Finset.univ.erase c₀,
        ∑ K : (bicolorSubgraph φ c₀ i).ConnectedComponent,
          ((compEdgeCard K : ℤ) + (compPenalty K : ℤ))) =
        ((bicolorUnionGraph φ c₀).edgeSet.ncard : ℤ) +
          ((∑ᶠ v ∈ {v : V | φ v ≠ c₀}, vertexPenalty φ c₀ v : ℕ) : ℤ) := by
    simp_rw [Finset.sum_add_distrib]
    exact_mod_cast congrArg₂ (· + ·) hsum_e hsum_p
  linarith

/-- In any connected component `K` of `bicolorSubgraph φ c₀ i` ($i \ne c_0$), the number of edges
`compEdgeCard K` equals the sum of `(bicolorSubgraph φ c₀ i).degree x` over color-$i$ vertices
`x ∈ K.supp`. -/
private lemma compEdgeCard_eq_sum_degree_color_i {V C : Type*}
    {G : SimpleGraph V} (φ : G.Coloring C) {c₀ i : C} (hi : i ≠ c₀)
    (K : (bicolorSubgraph φ c₀ i).ConnectedComponent)
    [Fintype (bicolorSet φ c₀ i)]
    [DecidablePred (fun x : bicolorSet φ c₀ i ↦ x ∈ K.supp ∧ φ x.1 = i)]
    [DecidableRel (bicolorSubgraph φ c₀ i).Adj] :
    compEdgeCard K =
      ∑ x ∈ Finset.univ.filter (fun x : bicolorSet φ c₀ i ↦ x ∈ K.supp ∧ φ x.1 = i),
        (bicolorSubgraph φ c₀ i).degree x := by
  classical
  let sK : Finset ↥K := Finset.univ.filter (fun u : ↥K ↦ φ u.1.1 = c₀)
  let tK : Finset ↥K := Finset.univ.filter (fun u : ↥K ↦ φ u.1.1 = i)
  have hK_bip : K.toSimpleGraph.IsBipartiteWith (sK : Set ↥K) (tK : Set ↥K) := by
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, sK, tK]
    refine ⟨Set.disjoint_left.mpr fun _ h1 h2 ↦ hi (h2.symm.trans h1), fun u v hadj ↦ ?_⟩
    have hadjG : G.Adj u.1.1 v.1.1 := (bicolorSubgraph_adj φ c₀ i u.1 v.1).mp hadj
    have hne : φ u.1.1 ≠ φ v.1.1 := φ.valid hadjG
    rcases mem_bicolorSet_iff.mp u.1.2 with hu | hu <;>
      rcases mem_bicolorSet_iff.mp v.1.2 with hv | hv
    · exact (hne (hu.trans hv.symm)).elim
    · exact Or.inl ⟨hu, hv⟩
    · exact Or.inr ⟨hu, hv⟩
    · exact (hne (hu.trans hv.symm)).elim
  have hK_deg : ∀ u : ↥K, K.toSimpleGraph.degree u = (bicolorSubgraph φ c₀ i).degree u.1 := by
    intro u
    rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree]
    refine Finset.card_bij (fun v _ ↦ v.1) ?_ ?_ ?_
    · intro v hv
      exact (mem_neighborFinset (bicolorSubgraph φ c₀ i) u.1 v.1).mpr
        ((mem_neighborFinset K.toSimpleGraph u v).mp hv)
    · intro v₁ _ v₂ _ h; exact Subtype.ext h
    · intro y hy
      have hadj : (bicolorSubgraph φ c₀ i).Adj u.1 y :=
        (mem_neighborFinset (bicolorSubgraph φ c₀ i) u.1 y).mp hy
      have hyK : y ∈ K := K.mem_supp_of_adj_mem_supp u.2 hadj
      exact ⟨⟨y, hyK⟩, (mem_neighborFinset K.toSimpleGraph u ⟨y, hyK⟩).mpr hadj, rfl⟩
  rw [compEdgeCard_def, ← K.toSimpleGraph.coe_edgeFinset, Set.ncard_coe_finset,
    ← K.toSimpleGraph.isBipartiteWith_sum_degrees_eq_card_edges' hK_bip]
  refine Finset.sum_bij (fun u _ ↦ u.1) ?_ ?_ ?_ ?_
  · intro u hu
    rw [Finset.mem_filter] at hu ⊢
    exact ⟨Finset.mem_univ _, u.2, hu.2⟩
  · intro u₁ _ u₂ _ h; exact Subtype.ext h
  · intro x hx
    rcases (Finset.mem_filter.mp hx).2 with ⟨hxK, hxi⟩
    exact ⟨⟨x, hxK⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxi⟩, rfl⟩
  · intro u _
    exact hK_deg u

/-- **Lemma 6** (`\label{lem:exy3}`): for every color $i \ne c_0$ and connected component `K` of
$H_i = G[V_{c_0} \cup V_i]$,
$e_{i,j} + p_{i,j} \ge \max(a_{i,j} + b_{i,j} - 1, 2 b_{i,j})$. -/
theorem max_le_compEdgeCard_add_compPenalty {V C : Type*} [Finite V]
    {G : SimpleGraph V} (φ : G.Coloring C) {c₀ i : C} (hi : i ≠ c₀)
    (K : (bicolorSubgraph φ c₀ i).ConnectedComponent) :
    max ((compColorOneCard K : ℤ) + (compColorOtherCard K : ℤ) - 1)
      (2 * (compColorOtherCard K : ℤ)) ≤
      (compEdgeCard K : ℤ) + (compPenalty K : ℤ) := by
  classical
  cases nonempty_fintype V
  let _ : Fintype (bicolorSet φ c₀ i) := Fintype.ofFinite _
  refine max_le ?_ ?_
  · have hconn : K.toSimpleGraph.Connected := K.connected_toSimpleGraph
    have htree := connected_card_le_ncard_edgeSet_add_one hconn
    rw [← K.ncard_supp, ncard_supp_eq_compColorOneCard_add_compColorOtherCard hi K,
      ← compEdgeCard_def] at htree
    omega
  · have hedge := compEdgeCard_eq_sum_degree_color_i φ hi K
    have hpen := compPenalty_eq_sum_degree φ c₀ i K
    let B_i := Finset.univ.filter (fun x : bicolorSet φ c₀ i ↦ x ∈ K.supp ∧ φ x.1 = i)
    have hcard_Bi : B_i.card = compColorOtherCard K := by
      rw [compColorOtherCard_def, Set.ncard_eq_toFinset_card']
      refine Finset.card_bij (fun x _ ↦ x.1) ?_ ?_ ?_
      · intro x hx
        rcases (Finset.mem_filter.mp hx).2 with ⟨hxK, hxi⟩
        exact Set.mem_toFinset.mpr
          ⟨mem_compVertexSet_iff.mpr ⟨x.2, hxK⟩, mem_colorClass_iff.mpr hxi⟩
      · intro x₁ _ x₂ _ h; exact Subtype.ext h
      · intro v hv
        rcases Set.mem_toFinset.mp hv with ⟨hv_comp, hvi⟩
        rcases mem_compVertexSet_iff.mp hv_comp with ⟨hv_bi, hvK⟩
        exact ⟨⟨v, hv_bi⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvK, mem_colorClass_iff.mp hvi⟩, rfl⟩
    have hge_nat : 2 * compColorOtherCard K ≤ compEdgeCard K + compPenalty K := by
      rw [hedge, hpen, ← Finset.sum_add_distrib, ← hcard_Bi]
      calc 2 * B_i.card = ∑ _x ∈ B_i, 2 := by
            rw [Finset.sum_const, smul_eq_mul, mul_comm]
        _ ≤ ∑ x ∈ B_i, ((bicolorSubgraph φ c₀ i).degree x +
              (2 - (bicolorSubgraph φ c₀ i).degree x)) :=
            Finset.sum_le_sum fun x _ ↦ by omega
    omega

/-- **Lemma 7** (`\label{lem:sum-ab}`): for a $k$-coloring
$\varphi : G.\mathrm{Coloring}\, (\mathrm{Fin}\, k)$ with $k \ge 2$,
$\sum_{i \ne c_0} \sum_{j=1}^{q_i} (a_{i,j} + b_{i,j}) = (k - 2)|V_{c_0}| + n$. -/
theorem sum_compColorOneCard_add_compColorOtherCard {V : Type*} [Finite V] {k : ℕ}
    (hk : 2 ≤ k) {G : SimpleGraph V} (φ : G.Coloring (Fin k)) (c₀ : Fin k)
    [∀ i : Fin k, Fintype (bicolorSubgraph φ c₀ i).ConnectedComponent] :
    (∑ i ∈ Finset.univ.erase c₀,
      ∑ K : (bicolorSubgraph φ c₀ i).ConnectedComponent,
        (compColorOneCard K + compColorOtherCard K)) =
      (k - 2) * (colorClass φ c₀).ncard + Nat.card V := by
  have hinner : ∀ i ∈ (Finset.univ.erase c₀ : Finset (Fin k)),
      (∑ K : (bicolorSubgraph φ c₀ i).ConnectedComponent,
        (compColorOneCard K + compColorOtherCard K)) =
        (colorClass φ c₀).ncard + (colorClass φ i).ncard := fun i _ ↦ by
    rw [Finset.sum_add_distrib, sum_compColorOneCard φ c₀ i, sum_compColorOtherCard φ c₀ i]
  rw [Finset.sum_congr rfl hinner, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_erase_of_mem (Finset.mem_univ c₀), Finset.card_fin, smul_eq_mul]
  have htot : (colorClass φ c₀).ncard +
      ∑ i ∈ Finset.univ.erase c₀, (colorClass φ i).ncard = Nat.card V := by
    have := Finset.add_sum_erase (Finset.univ : Finset (Fin k))
      (fun i : Fin k ↦ (colorClass φ i).ncard) (Finset.mem_univ c₀)
    exact this.trans (sum_ncard_colorClass φ)
  have hmul : (k - 1) * (colorClass φ c₀).ncard =
      (k - 2) * (colorClass φ c₀).ncard + (colorClass φ c₀).ncard := by
    have : k - 1 = (k - 2) + 1 := by omega
    rw [this, Nat.add_mul, Nat.one_mul]
  omega

/-- **Lemma 8** (`\label{lem:penalty1}`, integer version): under the hypotheses of Lemma 4 with
$k \ge 3$,
$\sum_{i \ne c_0} \sum_{j=1}^{q_i} \max(b_{i,j} - a_{i,j}, -1) \le
-(k - 2)|V_{c_0}| + (n + \alpha)$. -/
theorem sum_max_compColorOtherCard_sub_compColorOneCard_le {V : Type*} [Finite V] {k : ℕ}
    (hk : 3 ≤ k) {G : SimpleGraph V} (φ : G.Coloring (Fin k)) (c₀ : Fin k) {α : ℤ}
    [∀ i : Fin k, Fintype (bicolorSubgraph φ c₀ i).ConnectedComponent]
    (hα : -4 ≤ α) (hv1 : 2 ≤ (colorClass φ c₀).ncard)
    (hbip : ∀ (U : Set V) (H' : SimpleGraph U),
      H' ≤ G.induce U → H'.Colorable 2 → 3 ≤ U.ncard →
        (H'.edgeSet.ncard : ℤ) ≤ 2 * (U.ncard : ℤ) + α) :
    (∑ i ∈ Finset.univ.erase c₀,
      ∑ K : (bicolorSubgraph φ c₀ i).ConnectedComponent,
        max ((compColorOtherCard K : ℤ) - (compColorOneCard K : ℤ)) (-1)) ≤
      -((k : ℤ) - 2) * ((colorClass φ c₀).ncard : ℤ) + ((Nat.card V : ℤ) + α) := by
  have hpt : ∀ i ∈ (Finset.univ.erase c₀ : Finset (Fin k)),
      ∀ K : (bicolorSubgraph φ c₀ i).ConnectedComponent,
        max ((compColorOtherCard K : ℤ) - (compColorOneCard K : ℤ)) (-1) ≤
          ((compEdgeCard K : ℤ) + (compPenalty K : ℤ)) -
            ((compColorOneCard K : ℤ) + (compColorOtherCard K : ℤ)) := by
    intro i hi K
    have hi_ne : i ≠ c₀ := (Finset.mem_erase.mp hi).1
    have h6 := max_le_compEdgeCard_add_compPenalty φ hi_ne K
    omega
  have hsum_pt :
      (∑ i ∈ Finset.univ.erase c₀,
        ∑ K : (bicolorSubgraph φ c₀ i).ConnectedComponent,
          max ((compColorOtherCard K : ℤ) - (compColorOneCard K : ℤ)) (-1)) ≤
        (∑ i ∈ Finset.univ.erase c₀,
          ∑ K : (bicolorSubgraph φ c₀ i).ConnectedComponent,
            ((compEdgeCard K : ℤ) + (compPenalty K : ℤ))) -
          (∑ i ∈ Finset.univ.erase c₀,
            ∑ K : (bicolorSubgraph φ c₀ i).ConnectedComponent,
              ((compColorOneCard K : ℤ) + (compColorOtherCard K : ℤ))) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun i hi ↦ ?_
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_le_sum fun K _ ↦ hpt i hi K
  have h5 := sum_compEdgeCard_add_compPenalty_le φ c₀ hα hv1 hbip
  have h7 := sum_compColorOneCard_add_compColorOtherCard (by omega : 2 ≤ k) φ c₀
  have h7_int :
      (∑ i ∈ Finset.univ.erase c₀,
        ∑ K : (bicolorSubgraph φ c₀ i).ConnectedComponent,
          ((compColorOneCard K : ℤ) + (compColorOtherCard K : ℤ))) =
        ((k : ℤ) - 2) * ((colorClass φ c₀).ncard : ℤ) + (Nat.card V : ℤ) := by
    have hcast : ((k - 2 : ℕ) : ℤ) = (k : ℤ) - 2 := by omega
    rw [← hcast]
    exact_mod_cast h7
  linarith

/-- **Lemma 8** (`\label{lem:penalty1}`, real-valued version): under the hypotheses of Lemma 4 with
$k \ge 3$,
$\sum_{i \ne c_0} \sum_{j=1}^{q_i} \max(b_{i,j} - a_{i,j}, -1) \le
-(k - 2)|V_{c_0}| + (n + \alpha)$ in `ℝ`. -/
theorem sum_max_compColorOtherCard_sub_compColorOneCard_le_real {V : Type*} [Finite V] {k : ℕ}
    (hk : 3 ≤ k) {G : SimpleGraph V} (φ : G.Coloring (Fin k)) (c₀ : Fin k) {α : ℤ}
    [∀ i : Fin k, Fintype (bicolorSubgraph φ c₀ i).ConnectedComponent]
    (hα : -4 ≤ α) (hv1 : 2 ≤ (colorClass φ c₀).ncard)
    (hbip : ∀ (U : Set V) (H' : SimpleGraph U),
      H' ≤ G.induce U → H'.Colorable 2 → 3 ≤ U.ncard →
        (H'.edgeSet.ncard : ℤ) ≤ 2 * (U.ncard : ℤ) + α) :
    (∑ i ∈ Finset.univ.erase c₀,
      ∑ K : (bicolorSubgraph φ c₀ i).ConnectedComponent,
        max ((compColorOtherCard K : ℝ) - (compColorOneCard K : ℝ)) (-1)) ≤
      -((k : ℝ) - 2) * ((colorClass φ c₀).ncard : ℝ) + ((Nat.card V : ℝ) + (α : ℝ)) := by
  have hint := sum_max_compColorOtherCard_sub_compColorOneCard_le hk φ c₀ hα hv1 hbip
  exact_mod_cast hint

/-- Consequence of **Lemma 8** (`\label{lem:penalty1}`, line 309): when
$|V_{c_0}| > \left\lceil \frac{n + \alpha + 2}{k - 2} \right\rceil$ (with $n \ge 3$, $k \ge 3$,
$\alpha \ge -4$), the total penalty sum is at most $-k$, and there exists a color $i \ne c_0$ for
which $\sum_{j=1}^{q_i} \max(b_{i,j} - a_{i,j}, -1) \le -2$ and $H_i$ has at least $2$ connected
components. -/
theorem exists_color_sum_penalty_le_neg_two_and_two_le_components {V : Type*} [Finite V] {k : ℕ}
    (hk : 3 ≤ k) {G : SimpleGraph V} (φ : G.Coloring (Fin k)) (c₀ : Fin k) {α : ℤ}
    [∀ i : Fin k, Fintype (bicolorSubgraph φ c₀ i).ConnectedComponent]
    (hV : 3 ≤ Nat.card V) (hα : -4 ≤ α)
    (hgt : balancedThreshold (Nat.card V) k α < (colorClass φ c₀).ncard)
    (hbip : ∀ (U : Set V) (H' : SimpleGraph U),
      H' ≤ G.induce U → H'.Colorable 2 → 3 ≤ U.ncard →
        (H'.edgeSet.ncard : ℤ) ≤ 2 * (U.ncard : ℤ) + α) :
    (∑ i ∈ Finset.univ.erase c₀,
      ∑ K : (bicolorSubgraph φ c₀ i).ConnectedComponent,
        max ((compColorOtherCard K : ℤ) - (compColorOneCard K : ℤ)) (-1)) ≤ -(k : ℤ) ∧
      ∃ i ∈ Finset.univ.erase c₀,
        (∑ K : (bicolorSubgraph φ c₀ i).ConnectedComponent,
          max ((compColorOtherCard K : ℤ) - (compColorOneCard K : ℤ)) (-1)) ≤ -2 ∧
          2 ≤ Fintype.card (bicolorSubgraph φ c₀ i).ConnectedComponent := by
  have hv1 : 2 ≤ (colorClass φ c₀).ncard :=
    two_le_of_balancedThreshold_lt hV hk hα hgt
  have h8 := sum_max_compColorOtherCard_sub_compColorOneCard_le hk φ c₀ hα hv1 hbip
  have hneg_k := penalty_bound_le_neg_k_of_balancedThreshold_lt hV hk hα hgt
  have htot_le :
      (∑ i ∈ Finset.univ.erase c₀,
        ∑ K : (bicolorSubgraph φ c₀ i).ConnectedComponent,
          max ((compColorOtherCard K : ℤ) - (compColorOneCard K : ℤ)) (-1)) ≤ -(k : ℤ) :=
    le_trans h8 hneg_k
  refine ⟨htot_le, ?_⟩
  have hex_i : ∃ i ∈ Finset.univ.erase c₀,
      (∑ K : (bicolorSubgraph φ c₀ i).ConnectedComponent,
        max ((compColorOtherCard K : ℤ) - (compColorOneCard K : ℤ)) (-1)) ≤ -2 := by
    by_contra! hgt_neg1
    have hge_neg1 : ∀ i ∈ Finset.univ.erase c₀,
        (-1 : ℤ) ≤ ∑ K : (bicolorSubgraph φ c₀ i).ConnectedComponent,
          max ((compColorOtherCard K : ℤ) - (compColorOneCard K : ℤ)) (-1) :=
      fun i hi ↦ by have := hgt_neg1 i hi; omega
    have hsum_ge := Finset.sum_le_sum hge_neg1
    rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ c₀),
      Finset.card_fin, nsmul_eq_mul] at hsum_ge
    omega
  rcases hex_i with ⟨i, hi, hi_le⟩
  refine ⟨i, hi, hi_le, ?_⟩
  by_contra! hlt2
  have hge_each :
      ∀ K : (bicolorSubgraph φ c₀ i).ConnectedComponent,
        (-1 : ℤ) ≤ max ((compColorOtherCard K : ℤ) - (compColorOneCard K : ℤ)) (-1) :=
    fun _ ↦ le_max_right _ _
  have hsum_ge :
      -(Fintype.card (bicolorSubgraph φ c₀ i).ConnectedComponent : ℤ) ≤
        ∑ K : (bicolorSubgraph φ c₀ i).ConnectedComponent,
          max ((compColorOtherCard K : ℤ) - (compColorOneCard K : ℤ)) (-1) := by
    calc -(Fintype.card (bicolorSubgraph φ c₀ i).ConnectedComponent : ℤ)
        = ∑ _K : (bicolorSubgraph φ c₀ i).ConnectedComponent, (-1 : ℤ) := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
      _ ≤ ∑ K : (bicolorSubgraph φ c₀ i).ConnectedComponent,
            max ((compColorOtherCard K : ℤ) - (compColorOneCard K : ℤ)) (-1) :=
            Finset.sum_le_sum fun K _ ↦ hge_each K
  omega

end Papers.arxiv_2607_13025

end
