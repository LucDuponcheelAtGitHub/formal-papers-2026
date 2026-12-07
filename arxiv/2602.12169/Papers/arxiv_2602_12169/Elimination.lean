module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ton That Quoc Tan, "Independence
   Polynomials of graphs and degree of $h$-polynomials of edge ideals", arXiv:2602.12169v2,
   https://arxiv.org/abs/2602.12169. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_12169.HilbertSeries
public import Mathlib.Combinatorics.SimpleGraph.Metric

import Mathlib.Data.Fintype.Card
import PaperLib.Combinatorics.SimpleGraph.IndependenceRecurrence

/-!
# Section 3: The Elimination Process and General Degree Criterion (`arXiv:2602.12169v2`)

Formalizes the Section 3 elimination process and degree criterion on top of `IsStarGraph`,
`SimpleGraph.IsLeaf`, and `SimpleGraph.IsIsolated`.

## Source correspondence

`h-polynomialV5.tex:305-712`:
- `Lemma \ref{cennected}` (`L309-317`): `independencePolynomial_eval_neg_one_disjointUnion`,
  `natDegree_hPoly_disjointSum_eq_indepNum_iff`,
  `natDegree_hPoly_disjointUnion_eq_indepNum_iff`,
  `natDegree_hPoly_eq_indepNum_iff_forall_connectedComponent`.
- `Lemma \ref{star}` (`L320-333`): `independencePolynomial_starGraph_eval_neg_one`,
  `independencePolynomial_eval_neg_one_of_isStarGraph`,
  `natDegree_hPoly_eq_indepNum_of_isStarGraph`.
- `Lemma \ref{distance3}` (`L337-353`): `natDegree_hPoly_lt_indepNum_of_isIsolated`,
  `independencePolynomial_eval_neg_one_of_leaves_dist_three`,
  `natDegree_hPoly_lt_indepNum_of_leaves_dist_three`,
  `natDegree_hPoly_lt_indepNum_of_leaves_dist_three_or_isolated`.
- `Proposition \ref{generalfactor}` (`L356-381`): `IsElimVertex`, `HasBadLeafConfig`,
  `elimVerts_stabilizes`, `elimination_case_one`, `elimination_case_two`, `generalfactor`.
- `Theorem \ref{general}` (`L687-711`): `natDegree_hPoly_eq_indepNum_iff_of_elim`,
  `natDegree_hPoly_eq_indepNum_iff_of_elim_decomp`, `natDegree_hPoly_eq_indepNum_of_elim_stars`.
- Elimination `Example` (`L435-684`): `elimExampleGraph`, `elimExampleGraph_property`.
-/

public section

namespace Papers.arxiv_2602_12169

open SimpleGraph

/-! ### Disjoint Unions -/

section DisjointUnions

/-- On an empty vertex type, `G.independencePolynomial = 1`. -/
theorem independencePolynomial_of_isEmpty {V : Type*} [IsEmpty V] [Fintype V]
    (G : SimpleGraph V) :
    G.independencePolynomial = 1 := by
  classical
  rw [independencePolynomial_def]
  have hind : G.indepFinsets = {∅} := by
    ext I
    simp only [mem_indepFinsets, Finset.mem_singleton]
    refine ⟨fun _ ↦ Finset.eq_empty_of_forall_notMem fun x _ ↦ isEmptyElim x, fun h ↦ ?_⟩
    subst h
    simp [IsIndepSet]
  rw [hind, Finset.sum_singleton, Finset.card_empty, pow_zero]

/-- On an edgeless graph `⊥ : SimpleGraph V`, `I(⊥, t) = (1 + t) ^ |V|`. -/
theorem independencePolynomial_bot {V : Type*} [Fintype V] :
    (⊥ : SimpleGraph V).independencePolynomial = (1 + Polynomial.X) ^ Fintype.card V := by
  ext k
  rw [coeff_independencePolynomial, PaperLib.SimpleGraph.indepSetCount_bot,
    Nat.card_eq_fintype_card]
  have h1 : (1 + Polynomial.X : Polynomial ℤ) = Polynomial.X + Polynomial.C (1 : ℤ) := by
    simp [add_comm]
  rw [h1, Polynomial.coeff_X_add_C_pow, one_pow, one_mul]

private def sumDisjointUnionInsertIso {ι : Type*} [DecidableEq ι] {W : ι → Type*}
    (G : ∀ i, SimpleGraph (W i)) (i₀ : ι) {s : Finset ι} (hi₀ : i₀ ∉ s) :
    (G i₀ ⊕g SimpleGraph.disjointUnion (fun i : s ↦ G i.1)) ≃g
      SimpleGraph.disjointUnion (fun i : (insert i₀ s : Finset ι) ↦ G i.1) where
  toFun
    | Sum.inl w => ⟨⟨i₀, Finset.mem_insert_self i₀ s⟩, w⟩
    | Sum.inr ⟨⟨j, hj⟩, w⟩ => ⟨⟨j, Finset.mem_insert_of_mem hj⟩, w⟩
  invFun := fun ⟨⟨j, hj⟩, w⟩ ↦
    if h : j = i₀ then Sum.inl (h ▸ w)
    else Sum.inr ⟨⟨j, (Finset.mem_insert.mp hj).resolve_left h⟩, w⟩
  left_inv
    | Sum.inl w => by simp
    | Sum.inr ⟨⟨j, hj⟩, w⟩ => by
      have hne : j ≠ i₀ := fun h ↦ hi₀ (h ▸ hj)
      simp [hne]
  right_inv := fun ⟨⟨j, hj⟩, w⟩ ↦ by
    by_cases h : j = i₀
    · subst h; simp
    · simp [h]
  map_rel_iff' := by
    rintro (w₁ | ⟨⟨j₁, hj₁⟩, w₁⟩) (w₂ | ⟨⟨j₂, hj₂⟩, w₂⟩)
    · simp [SimpleGraph.disjointUnion_adj]
    · have hne : i₀ ≠ j₂ := fun h ↦ hi₀ (h ▸ hj₂)
      simp [SimpleGraph.disjointUnion_adj, hne]
    · have hne : j₁ ≠ i₀ := fun h ↦ hi₀ (h ▸ hj₁)
      simp [SimpleGraph.disjointUnion_adj, hne]
    · simp only [Equiv.coe_fn_mk, SimpleGraph.sum_adj_inr, SimpleGraph.disjointUnion_adj]
      constructor
      · rintro ⟨h, hadj⟩
        have hj : j₁ = j₂ := congrArg Subtype.val h
        subst hj
        exact ⟨rfl, hadj⟩
      · rintro ⟨h, hadj⟩
        have hj : j₁ = j₂ := congrArg Subtype.val h
        subst hj
        exact ⟨rfl, hadj⟩

private def disjointUnionUnivIso {ι : Type*} [Fintype ι] {W : ι → Type*}
    (G : ∀ i, SimpleGraph (W i)) :
    SimpleGraph.disjointUnion (fun i : (Finset.univ : Finset ι) ↦ G i.1) ≃g
      SimpleGraph.disjointUnion G where
  toFun p := ⟨p.1.1, p.2⟩
  invFun p := ⟨⟨p.1, Finset.mem_univ p.1⟩, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := by
    rintro ⟨⟨i₁, _⟩, w₁⟩ ⟨⟨i₂, _⟩, w₂⟩
    simp only [Equiv.coe_fn_mk, SimpleGraph.disjointUnion_adj]
    constructor
    · rintro ⟨rfl, hadj⟩
      exact ⟨rfl, hadj⟩
    · rintro ⟨h, hadj⟩
      obtain rfl : i₁ = i₂ := congrArg Subtype.val h
      exact ⟨rfl, hadj⟩

/-- Independence polynomial of a finite indexed disjoint union is the product of component
independence polynomials. -/
theorem independencePolynomial_disjointUnion {ι : Type*} [Fintype ι] {W : ι → Type*}
    [∀ i, Fintype (W i)] (G : ∀ i, SimpleGraph (W i)) :
    (SimpleGraph.disjointUnion G).independencePolynomial =
      ∏ i : ι, (G i).independencePolynomial := by
  classical
  have hfin : ∀ s : Finset ι,
      (SimpleGraph.disjointUnion (fun i : s ↦ G i.1)).independencePolynomial =
        ∏ i ∈ s, (G i).independencePolynomial := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      have : IsEmpty (Σ i : (∅ : Finset ι), W i.1) := ⟨fun p ↦ Finset.notMem_empty _ p.1.2⟩
      rw [independencePolynomial_of_isEmpty, Finset.prod_empty]
    | @insert i₀ s hi₀ ih =>
      rw [Finset.prod_insert hi₀, ← ih, ← independencePolynomial_disjointSum]
      exact (sumDisjointUnionInsertIso G i₀ hi₀).symm.independencePolynomial_eq
  rw [← (disjointUnionUnivIso G).independencePolynomial_eq, hfin Finset.univ]

/-- Evaluation at `-1` commutes with indexed disjoint union. -/
lemma independencePolynomial_eval_neg_one_disjointUnion {ι : Type*} [Fintype ι] {W : ι → Type*}
    [∀ i, Fintype (W i)] (G : ∀ i, SimpleGraph (W i)) :
    (SimpleGraph.disjointUnion G).independencePolynomial.eval (-1) =
      ∏ i : ι, (G i).independencePolynomial.eval (-1) := by
  rw [independencePolynomial_disjointUnion, Polynomial.eval_prod]

/-- For finite graphs `G` and `H`, `deg h_{R/I(G ⊕g H)} = α(G ⊕g H)` iff both summands
achieve equality. -/
theorem natDegree_hPoly_disjointSum_eq_indepNum_iff {V W : Type*} [Finite V] [Finite W]
    (G : SimpleGraph V) (H : SimpleGraph W) :
    (hPoly (G ⊕g H)).natDegree = (G ⊕g H).indepNum ↔
      (hPoly G).natDegree = G.indepNum ∧ (hPoly H).natDegree = H.indepNum := by
  let : Fintype V := Fintype.ofFinite V
  let : Fintype W := Fintype.ofFinite W
  rw [natDegree_hPoly_eq_indepNum_iff, natDegree_hPoly_eq_indepNum_iff,
    natDegree_hPoly_eq_indepNum_iff, independencePolynomial_disjointSum, Polynomial.eval_mul,
    mul_ne_zero_iff]

/-- For a finite disjoint union `G = ⊔_i G_i`, `deg h_{R/I(G)}(t) = α(G)` iff
`deg h_{R/I(G_i)}(t) = α(G_i)` for all `i`. -/
theorem natDegree_hPoly_disjointUnion_eq_indepNum_iff {ι : Type*} [Finite ι] {W : ι → Type*}
    [∀ i, Finite (W i)] (G : ∀ i, SimpleGraph (W i)) :
    (hPoly (SimpleGraph.disjointUnion G)).natDegree = (SimpleGraph.disjointUnion G).indepNum ↔
      ∀ i : ι, (hPoly (G i)).natDegree = (G i).indepNum := by
  let : Fintype ι := Fintype.ofFinite ι
  let : ∀ i, Fintype (W i) := fun i ↦ Fintype.ofFinite (W i)
  simp only [natDegree_hPoly_eq_indepNum_iff, independencePolynomial_eval_neg_one_disjointUnion,
    Finset.prod_ne_zero_iff, Finset.mem_univ, forall_true_left]

/-- Canonical graph isomorphism between `G` and the disjoint union of its connected components. -/
def isoDisjointUnionConnectedComponent {V : Type*} (G : SimpleGraph V) :
    G ≃g SimpleGraph.disjointUnion (fun c : G.ConnectedComponent ↦ c.toSimpleGraph) where
  toEquiv := G.verticesEquivSigmaConnectedComponent
  map_rel_iff' {u v} := by
    change (SimpleGraph.disjointUnion (fun c : G.ConnectedComponent ↦ c.toSimpleGraph)).Adj
      ⟨G.connectedComponentMk u, ⟨u, rfl⟩⟩ ⟨G.connectedComponentMk v, ⟨v, rfl⟩⟩ ↔ G.Adj u v
    rw [SimpleGraph.disjointUnion_adj]
    dsimp only [SimpleGraph.ConnectedComponent.toSimpleGraph, SimpleGraph.induce]
    simp only [SimpleGraph.comap_adj, Function.Embedding.coe_subtype]
    have hval : ∀ {c₁ c₂ : G.ConnectedComponent} (h : c₁ = c₂) (y : c₂),
        (h ▸ y : c₁).1 = y.1 := by rintro c _ rfl y; rfl
    constructor
    · rintro ⟨h, hadj⟩
      rwa [hval h ⟨v, rfl⟩] at hadj
    · intro hadj
      refine ⟨ConnectedComponent.sound hadj.reachable, ?_⟩
      rwa [hval (ConnectedComponent.sound hadj.reachable) ⟨v, rfl⟩]

/-- For a finite graph `G`, `deg h_{R/I(G)}(t) = α(G)` iff every connected component `c` of `G`
satisfies `deg h_{R/I(c)}(t) = α(c)`. -/
theorem natDegree_hPoly_eq_indepNum_iff_forall_connectedComponent {V : Type*} [Finite V]
    (G : SimpleGraph V) :
    (hPoly G).natDegree = G.indepNum ↔
      ∀ c : G.ConnectedComponent, (hPoly c.toSimpleGraph).natDegree = c.toSimpleGraph.indepNum := by
  classical
  let : Fintype V := Fintype.ofFinite V
  let e := isoDisjointUnionConnectedComponent G
  rw [natDegree_hPoly_eq_indepNum_iff, iso_independencePolynomial_eval_neg_one e,
    independencePolynomial_eval_neg_one_disjointUnion, Finset.prod_ne_zero_iff]
  simp [natDegree_hPoly_eq_indepNum_iff]

end DisjointUnions

/-! ### Star Graphs -/

section StarGraphs

/-- Explicit independence polynomial of a star graph `SimpleGraph.starGraph r`:
`I(S_n, t) = (1 + t)^n + t` where `n = Fintype.card V - 1`. -/
theorem independencePolynomial_starGraph {V : Type*} [Fintype V] (r : V) :
    (SimpleGraph.starGraph r).independencePolynomial =
      (1 + Polynomial.X) ^ (Fintype.card V - 1) + Polynomial.X := by
  classical
  have hdel := independencePolynomial_vertex_deletion (SimpleGraph.starGraph r) r
  have hbot : (SimpleGraph.starGraph r).deleteVertex r = ⊥ := by
    ext ⟨a, ha⟩ ⟨b, hb⟩
    simp [SimpleGraph.deleteVertex_adj, SimpleGraph.starGraph_adj, ha, hb]
  have hemp : IsEmpty {x : V // x ∉ (SimpleGraph.starGraph r).closedNeighborSet r} := by
    refine ⟨fun ⟨x, hx⟩ ↦ hx ?_⟩
    rw [SimpleGraph.mem_closedNeighborSet]
    by_cases hxr : x = r
    · exact Or.inl hxr
    · exact Or.inr (SimpleGraph.starGraph_center_adj (Ne.symm hxr))
  have hcard : Fintype.card {x : V // x ≠ r} = Fintype.card V - 1 := by
    simp [Fintype.card_subtype_compl]
  have hclos : ((SimpleGraph.starGraph r).deleteClosedNeighborhood r).independencePolynomial = 1 :=
    independencePolynomial_of_isEmpty _
  rw [hbot, independencePolynomial_bot, hcard, hclos, mul_one] at hdel
  exact hdel

/-- `I(starGraph r, -1) = -1` whenever `starGraph r` has at least one leaf (`Nontrivial V`). -/
theorem independencePolynomial_starGraph_eval_neg_one {V : Type*} [Fintype V] [Nontrivial V]
    (r : V) :
    (SimpleGraph.starGraph r).independencePolynomial.eval (-1) = -1 := by
  have hpos : 0 < Fintype.card V - 1 := by
    have h2 : 2 ≤ Fintype.card V := Fintype.one_lt_card
    omega
  rw [independencePolynomial_starGraph, Polynomial.eval_add, Polynomial.eval_pow,
    Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_X, add_neg_cancel,
    zero_pow hpos.ne', zero_add]

/-- For any nontrivial star graph `G` (`n ≥ 1` leaves), `I(G, -1) = -1`. -/
theorem independencePolynomial_eval_neg_one_of_isStarGraph {V : Type*} [Fintype V] [Nontrivial V]
    {G : SimpleGraph V} (hG : IsStarGraph G) :
    G.independencePolynomial.eval (-1) = -1 := by
  obtain ⟨r, rfl⟩ := isStarGraph_iff.mp hG
  exact independencePolynomial_starGraph_eval_neg_one r

/-- For any nontrivial star graph `G` (`n ≥ 1` leaves), `deg h_{R/I(G)}(t) = α(G)`. -/
theorem natDegree_hPoly_eq_indepNum_of_isStarGraph {V : Type*} [Finite V] [Nontrivial V]
    {G : SimpleGraph V} (hG : IsStarGraph G) :
    (hPoly G).natDegree = G.indepNum := by
  let : Fintype V := Fintype.ofFinite V
  rw [natDegree_hPoly_eq_indepNum_iff, independencePolynomial_eval_neg_one_of_isStarGraph hG]
  norm_num

end StarGraphs

/-! ### Isolated Vertices and Leaves at Distance 3 -/

section DistanceThreeLeaves

/-- If `G` has an isolated vertex, then `deg h_{R/I(G)}(t) < α(G)`. -/
theorem natDegree_hPoly_lt_indepNum_of_isIsolated {V : Type*} [Finite V] {G : SimpleGraph V}
    {v : V} (hv : G.IsIsolated v) :
    (hPoly G).natDegree < G.indepNum := by
  let : Fintype V := Fintype.ofFinite V
  exact (natDegree_hPoly_lt_indepNum_iff G).mpr
    (independencePolynomial_eval_neg_one_of_isIsolated hv)

/-- If `u` and `v` are leaves of `G` with `G.dist u v = 3`, then `I(G, -1) = 0`. -/
theorem independencePolynomial_eval_neg_one_of_leaves_dist_three {V : Type*} [Fintype V]
    {G : SimpleGraph V} {u v : V} (hu : G.IsLeaf u) (hv : G.IsLeaf v) (hdist : G.dist u v = 3) :
    G.independencePolynomial.eval (-1) = 0 := by
  classical
  have hreach : G.Reachable u v := Reachable.of_dist_ne_zero (by omega)
  obtain ⟨p, _, hp_len⟩ := hreach.exists_path_of_dist
  have hp3_len : p.length = 3 := hp_len.trans hdist
  rw [SimpleGraph.isLeaf_def] at hu hv
  obtain ⟨w, hw_adj, hw_uniq⟩ := hu
  obtain ⟨y₀, hy₀_adj, hy₀_uniq⟩ := hv
  have hp1_adj : G.Adj u (p.getVert 1) := by
    have h0 := p.adj_getVert_succ (i := 0) (by rw [hp3_len]; decide)
    simpa [Walk.getVert_zero] using h0
  have hp1 : p.getVert 1 = w := hw_uniq _ hp1_adj
  let y := p.getVert 2
  have hwy : G.Adj w y := by
    rw [← hp1]
    exact p.adj_getVert_succ (i := 1) (by rw [hp3_len]; decide)
  have hyv : G.Adj y v := by
    have h2 := p.adj_getVert_succ (i := 2) (by rw [hp3_len]; decide)
    have hp3 : p.getVert 3 = v := (congrArg p.getVert hp3_len.symm).trans p.getVert_length
    rwa [hp3] at h2
  have hy_eq : y = y₀ := hy₀_uniq y hyv.symm
  have hne_uw : u ≠ w := hw_adj.ne
  have hv_not : v ∉ G.closedNeighborSet w := by
    rw [SimpleGraph.mem_closedNeighborSet]
    rintro (rfl | hwv)
    · have hd1 : G.dist u v = 1 := dist_eq_one_iff_adj.mpr hw_adj
      omega
    · have hle : G.dist u v ≤ 2 :=
        dist_le (Walk.cons hw_adj (Walk.cons hwv Walk.nil))
      omega
  have hu_iso : (G.deleteVertex w).IsIsolated ⟨u, hne_uw⟩ := by
    intro ⟨z, hz⟩ hadj
    rw [SimpleGraph.deleteVertex_adj] at hadj
    exact hz (hw_uniq z hadj)
  have hv_iso : (G.deleteClosedNeighborhood w).IsIsolated ⟨v, hv_not⟩ := by
    intro ⟨z, hz⟩ hadj
    rw [SimpleGraph.deleteClosedNeighborhood_adj] at hadj
    have hzy : z = y₀ := hy₀_uniq z hadj
    have hyw : y₀ ∈ G.closedNeighborSet w := by
      rw [SimpleGraph.mem_closedNeighborSet, ← hy_eq]
      exact Or.inr hwy
    exact hz (hzy ▸ hyw)
  have hdel := independencePolynomial_vertex_deletion G w
  have h1 := independencePolynomial_eval_neg_one_of_isIsolated hu_iso
  have h2 := independencePolynomial_eval_neg_one_of_isIsolated hv_iso
  rw [hdel, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, h1, h2, mul_zero,
    add_zero]

/-- If `u` and `v` are leaves of `G` with `G.dist u v = 3`, then `deg h_{R/I(G)}(t) < α(G)`. -/
theorem natDegree_hPoly_lt_indepNum_of_leaves_dist_three {V : Type*} [Finite V]
    {G : SimpleGraph V} {u v : V} (hu : G.IsLeaf u) (hv : G.IsLeaf v) (hdist : G.dist u v = 3) :
    (hPoly G).natDegree < G.indepNum := by
  let : Fintype V := Fintype.ofFinite V
  exact (natDegree_hPoly_lt_indepNum_iff G).mpr
    (independencePolynomial_eval_neg_one_of_leaves_dist_three hu hv hdist)

/-- If `G` has two leaves at distance `3` or at least one isolated vertex, then `I(G, -1) = 0`
and `deg h_{R/I(G)}(t) < α(G)`. -/
theorem natDegree_hPoly_lt_indepNum_of_leaves_dist_three_or_isolated {V : Type*} [Fintype V]
    {G : SimpleGraph V}
    (h : (∃ u v, G.IsLeaf u ∧ G.IsLeaf v ∧ G.dist u v = 3) ∨ ∃ v, G.IsIsolated v) :
    G.independencePolynomial.eval (-1) = 0 ∧ (hPoly G).natDegree < G.indepNum := by
  have hev : G.independencePolynomial.eval (-1) = 0 := by
    rcases h with ⟨u, v, hu, hv, hdist⟩ | ⟨v, hv⟩
    · exact independencePolynomial_eval_neg_one_of_leaves_dist_three hu hv hdist
    · exact independencePolynomial_eval_neg_one_of_isIsolated hv
  exact ⟨hev, (natDegree_hPoly_lt_indepNum_iff G).mpr hev⟩

end DistanceThreeLeaves

/-! ### Elimination Process -/

section EliminationProcess

/-- `IsElimVertex H v` characterizes membership in `U_2(H)`: vertex `v` has degree `≥ 2`, is
adjacent to no leaf of `H`, and has extended distance `2` to some leaf of `H`. -/
def IsElimVertex {V : Type*} (H : SimpleGraph V) (v : V) : Prop :=
  (∃ a b, a ≠ b ∧ H.Adj v a ∧ H.Adj v b) ∧
    (∀ u, H.IsLeaf u → ¬ H.Adj v u) ∧
    (∃ u, H.IsLeaf u ∧ H.edist v u = 2)

/-- Definitional expansion of `IsElimVertex`. -/
lemma isElimVertex_def {V : Type*} (H : SimpleGraph V) (v : V) :
    IsElimVertex H v =
      ((∃ a b, a ≠ b ∧ H.Adj v a ∧ H.Adj v b) ∧
        (∀ u, H.IsLeaf u → ¬ H.Adj v u) ∧
        (∃ u, H.IsLeaf u ∧ H.edist v u = 2)) := by
  rfl

/-- Obstruction configuration at a stage `H`: `H` contains an isolated vertex or two leaves at
distance `3`. -/
def HasBadLeafConfig {V : Type*} (H : SimpleGraph V) : Prop :=
  (∃ v, H.IsIsolated v) ∨ (∃ u v, H.IsLeaf u ∧ H.IsLeaf v ∧ H.dist u v = 3)

/-- Definitional expansion of `HasBadLeafConfig`. -/
lemma hasBadLeafConfig_def {V : Type*} (H : SimpleGraph V) :
    HasBadLeafConfig H =
      ((∃ v, H.IsIsolated v) ∨ (∃ u v, H.IsLeaf u ∧ H.IsLeaf v ∧ H.dist u v = 3)) := by
  rfl

private noncomputable def elimStep {V : Type*} (G : SimpleGraph V) (s : Finset V) : Finset V := by
  classical
  exact s.filter fun v ↦ ¬ (∃ hv : v ∈ s, IsElimVertex (G.induce (s : Set V)) ⟨v, hv⟩)

/-- `elimVerts G k` is the surviving vertex finset of `G^{(k)}` after `k` steps of the
elimination process. -/
noncomputable def elimVerts {V : Type*} [Fintype V] (G : SimpleGraph V) : ℕ → Finset V
  | 0 => Finset.univ
  | k + 1 => elimStep G (elimVerts G k)

/-- Base step `elimVerts G 0 = Finset.univ`. -/
@[simp]
lemma elimVerts_zero {V : Type*} [Fintype V] (G : SimpleGraph V) :
    elimVerts G 0 = Finset.univ := by
  rw [elimVerts]

/-- Membership criterion for `elimVerts G (k + 1)`. -/
@[simp]
lemma mem_elimVerts_succ {V : Type*} [Fintype V] (G : SimpleGraph V) (k : ℕ) (v : V) :
    v ∈ elimVerts G (k + 1) ↔
      ∃ hv : v ∈ elimVerts G k, ¬ IsElimVertex (G.induce (elimVerts G k : Set V)) ⟨v, hv⟩ := by
  classical
  change v ∈ elimStep G (elimVerts G k) ↔ _
  simp only [elimStep, Finset.mem_filter]
  refine ⟨fun ⟨hv, hnot⟩ ↦ ⟨hv, fun he ↦ hnot ⟨hv, he⟩⟩, fun ⟨hv, hnot⟩ ↦ ⟨hv, ?_⟩⟩
  rintro ⟨hv', he⟩
  exact hnot he

/-- Each step `elimVerts G (k + 1)` is a subset of `elimVerts G k`. -/
lemma elimVerts_succ_subset {V : Type*} [Fintype V] (G : SimpleGraph V) (k : ℕ) :
    elimVerts G (k + 1) ⊆ elimVerts G k := fun v hv ↦ (mem_elimVerts_succ G k v).mp hv |>.1

/-- The graph `G^{(k)}` at step `k` of the elimination process. -/
noncomputable abbrev elimGraph {V : Type*} [Fintype V] (G : SimpleGraph V) (k : ℕ) :
    SimpleGraph (elimVerts G k) :=
  G.induce (elimVerts G k : Set V)

/-- Base isomorphism `G ≃g elimGraph G 0`. -/
noncomputable def isoElimGraphZero {V : Type*} [Fintype V] (G : SimpleGraph V) :
    G ≃g elimGraph G 0 where
  toFun v := ⟨v, Finset.mem_univ v⟩
  invFun x := x.1
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

private def deleteVerticesInsertIso {W : Type*} [DecidableEq W] (H : SimpleGraph W) (u₀ : W)
    {S : Finset W} (hu₀ : u₀ ∉ S) :
    deleteVertices H ((insert u₀ S : Finset W) : Set W) ≃g
      (deleteVertices H (S : Set W)).deleteVertex ⟨u₀, hu₀⟩ where
  toFun x :=
    ⟨⟨x.1, fun hS ↦ x.2 (Finset.mem_coe.mpr (Finset.mem_insert_of_mem hS))⟩,
      fun heq ↦ x.2 (Finset.mem_coe.mpr (by
        rw [congrArg Subtype.val heq]
        exact Finset.mem_insert_self u₀ S))⟩
  invFun y := ⟨y.1.1, fun hmem ↦ by
    simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at hmem
    rcases hmem with h | hS
    · exact y.2 (Subtype.ext h)
    · exact y.1.2 hS⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' {a b} := by simp

/-- Deleting a finset `U` of elimination-eligible vertices (degree `≥ 2`, no adjacent leaves,
extended distance `2` to some leaf) preserves `I(H, -1)`. -/
theorem eval_neg_one_deleteVertices_of_elim {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) (U : Finset W) (hU : ∀ u ∈ U, IsElimVertex H u) :
    H.independencePolynomial.eval (-1) =
      (deleteVertices H (U : Set W)).independencePolynomial.eval (-1) := by
  classical
  induction U using Finset.induction_on with
  | empty =>
    let e : H ≃g deleteVertices H ((∅ : Finset W) : Set W) :=
      { toFun := fun v ↦ ⟨v, by simp⟩
        invFun := fun v ↦ v.1
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        map_rel_iff' := fun {a b} ↦ by simp }
    exact iso_independencePolynomial_eval_neg_one e
  | @insert u₀ S hu₀ ih =>
    have hS : ∀ u ∈ S, IsElimVertex H u := fun u hu ↦ hU u (Finset.mem_insert_of_mem hu)
    rw [ih hS]
    let H' := deleteVertices H (S : Set W)
    let u' : {x : W // x ∉ S} := ⟨u₀, hu₀⟩
    have hu₀_elim : IsElimVertex H u₀ := hU u₀ (Finset.mem_insert_self u₀ S)
    rw [isElimVertex_def] at hu₀_elim
    obtain ⟨_, hno_leaf_adj, ⟨v, hv_leaf, hv_edist⟩⟩ := hu₀_elim
    obtain ⟨p, hp_len⟩ := H.exists_walk_of_edist_eq_coe hv_edist
    have hv_ne_u₀ : v ≠ u₀ := by
      intro h
      subst h
      simp at hv_edist
    have hno_adj_u₀v : ¬ H.Adj u₀ v := by
      intro hadj
      have he1 : H.edist u₀ v = 1 := edist_eq_one_iff_adj.mpr hadj
      rw [hv_edist] at he1
      norm_num at he1
    let w := p.getVert 1
    have huw : H.Adj u₀ w := by
      have h0 := p.adj_getVert_succ (i := 0) (by rw [hp_len]; decide)
      simpa [Walk.getVert_zero] using h0
    have hwv : H.Adj w v := by
      have h1 := p.adj_getVert_succ (i := 1) (by rw [hp_len]; decide)
      have hp2 : p.getVert 2 = v := (congrArg p.getVert hp_len.symm).trans p.getVert_length
      rwa [hp2] at h1
    have hv_not_S : v ∉ S := by
      intro hvS
      have hve := hS v hvS
      rw [isElimVertex_def] at hve
      obtain ⟨⟨a, b, hab, hva, hvb⟩, _⟩ := hve
      have hv_leaf' := hv_leaf
      rw [SimpleGraph.isLeaf_def] at hv_leaf'
      obtain ⟨z, _, hz_uniq⟩ := hv_leaf'
      exact hab ((hz_uniq a hva).trans (hz_uniq b hvb).symm)
    have hw_not_S : w ∉ S := by
      intro hwS
      have hwe := hS w hwS
      rw [isElimVertex_def] at hwe
      exact hwe.2.1 v hv_leaf hwv
    have hv_not_cl : (⟨v, hv_not_S⟩ : {x : W // x ∉ S}) ∉ H'.closedNeighborSet u' := by
      rw [SimpleGraph.mem_closedNeighborSet]
      rintro (heq | hadj)
      · exact hv_ne_u₀ (congrArg Subtype.val heq)
      · rw [deleteVertices_adj] at hadj
        exact hno_adj_u₀v hadj
    have hv_iso : (H'.deleteClosedNeighborhood u').IsIsolated ⟨⟨v, hv_not_S⟩, hv_not_cl⟩ := by
      intro ⟨⟨z, hzS⟩, hz_cl⟩ hadj
      rw [SimpleGraph.deleteClosedNeighborhood_adj, deleteVertices_adj] at hadj
      have hv_leaf' := hv_leaf
      rw [SimpleGraph.isLeaf_def] at hv_leaf'
      obtain ⟨z₀, _, hz₀_uniq⟩ := hv_leaf'
      have hzw : z = w := (hz₀_uniq z hadj).trans (hz₀_uniq w hwv.symm).symm
      have hw_cl : (⟨w, hw_not_S⟩ : {x : W // x ∉ S}) ∈ H'.closedNeighborSet u' := by
        rw [SimpleGraph.mem_closedNeighborSet, deleteVertices_adj]
        exact Or.inr huw
      apply hz_cl
      convert hw_cl using 1
      exact Subtype.ext hzw
    have hdel := independencePolynomial_vertex_deletion H' u'
    have hiso0 := independencePolynomial_eval_neg_one_of_isIsolated hv_iso
    have hev : H'.independencePolynomial.eval (-1) =
        (H'.deleteVertex u').independencePolynomial.eval (-1) := by
      rw [hdel, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, hiso0, mul_zero,
        add_zero]
    rw [hev]
    exact iso_independencePolynomial_eval_neg_one (deleteVerticesInsertIso H u₀ hu₀).symm

/-- Each step of the elimination process preserves `I(G^{(k)}, -1)`. -/
lemma independencePolynomial_eval_neg_one_elimGraph_succ {V : Type*} [Fintype V]
    (G : SimpleGraph V) (k : ℕ) :
    (elimGraph G k).independencePolynomial.eval (-1) =
      (elimGraph G (k + 1)).independencePolynomial.eval (-1) := by
  classical
  let H := elimGraph G k
  let U : Finset (elimVerts G k) := Finset.univ.filter fun v ↦ IsElimVertex H v
  have hev := eval_neg_one_deleteVertices_of_elim H U (fun u hu ↦ (Finset.mem_filter.mp hu).2)
  let e : deleteVertices H (U : Set (elimVerts G k)) ≃g elimGraph G (k + 1) :=
    { toFun := fun ⟨⟨v, hv⟩, hnot⟩ ↦ ⟨v, (mem_elimVerts_succ G k v).mpr ⟨hv, by
        simpa [U] using hnot⟩⟩
      invFun := fun ⟨v, hv⟩ ↦
        have hv' := (mem_elimVerts_succ G k v).mp hv
        ⟨⟨v, hv'.1⟩, by simpa [U] using hv'.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_rel_iff' := fun {a b} ↦ by simp [H, elimGraph] }
  rw [hev]
  exact iso_independencePolynomial_eval_neg_one e

/-- `I(G, -1) = I(G^{(k)}, -1)` for every stage `k : ℕ`. -/
lemma independencePolynomial_eval_neg_one_elimGraph {V : Type*} [Fintype V] (G : SimpleGraph V)
    (k : ℕ) :
    G.independencePolynomial.eval (-1) =
      (elimGraph G k).independencePolynomial.eval (-1) := by
  induction k with
  | zero => exact iso_independencePolynomial_eval_neg_one (isoElimGraphZero G)
  | succ k ih => exact ih.trans (independencePolynomial_eval_neg_one_elimGraph_succ G k)

private lemma exists_elimVerts_stabilizes_from {V : Type*} [Fintype V] (G : SimpleGraph V) :
    ∀ n k : ℕ, (elimVerts G k).card ≤ n → ∃ m ≥ k, elimVerts G (m + 1) = elimVerts G m := by
  intro n
  induction n with
  | zero =>
    intro k hk
    refine ⟨k, le_rfl, Finset.eq_of_subset_of_card_le (elimVerts_succ_subset G k) ?_⟩
    omega
  | @succ n ih =>
    intro k hk
    by_cases hstab : elimVerts G (k + 1) = elimVerts G k
    · exact ⟨k, le_rfl, hstab⟩
    · have hlt : (elimVerts G (k + 1)).card < (elimVerts G k).card :=
        Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨elimVerts_succ_subset G k, hstab⟩)
      obtain ⟨m, hm_ge, hm_eq⟩ := ih (k + 1) (by omega)
      exact ⟨m, by omega, hm_eq⟩

/-- The elimination process terminates in at most `|V|` steps. -/
theorem elimVerts_stabilizes {V : Type*} [Fintype V] (G : SimpleGraph V) :
    ∃ m : ℕ, elimVerts G (m + 1) = elimVerts G m :=
  let ⟨m, _, hm⟩ := exists_elimVerts_stabilizes_from G (Fintype.card V) 0 (by simp)
  ⟨m, hm⟩

private lemma isLeaf_toSimpleGraph_of_isLeaf {W : Type*} {H : SimpleGraph W}
    {c : H.ConnectedComponent} {x : c} (hx : c.toSimpleGraph.IsLeaf x) :
    H.IsLeaf x.1 := by
  rw [SimpleGraph.isLeaf_def] at hx ⊢
  obtain ⟨w, hw, hw_uniq⟩ := hx
  refine ⟨w.1, hw, fun z hz ↦ ?_⟩
  have hzc : z ∈ c.supp := c.mem_supp_of_adj_mem_supp x.2 hz
  exact congrArg Subtype.val (hw_uniq ⟨z, hzc⟩ hz)

private lemma not_isIsolated_toSimpleGraph {W : Type*} {H : SimpleGraph W}
    (hno_iso : ¬ ∃ v, H.IsIsolated v) (c : H.ConnectedComponent) (x : c) :
    ¬ c.toSimpleGraph.IsIsolated x := by
  intro hx_iso
  apply hno_iso
  refine ⟨x.1, fun z hz ↦ ?_⟩
  have hzc : z ∈ c.supp := c.mem_supp_of_adj_mem_supp x.2 hz
  exact hx_iso ⟨z, hzc⟩ hz

private lemma ncard_neighborSet_eq_degree {W : Type*} [Fintype W] (H : SimpleGraph W)
    [DecidableRel H.Adj] (x : W) :
    (H.neighborSet x).ncard = H.degree x := by
  rw [Set.ncard_def, ← H.card_neighborSet_eq_degree]
  exact Nat.card_eq_fintype_card

private lemma component_dichotomy_of_stabilized {W : Type*} [Finite W] (H : SimpleGraph W)
    (hno_bad : ¬ HasBadLeafConfig H) (hstab : ∀ v : W, ¬ IsElimVertex H v)
    (c : H.ConnectedComponent) :
    (IsStarGraph c.toSimpleGraph ∧ Nontrivial c) ∨
      (∀ x : c, 2 ≤ (c.toSimpleGraph.neighborSet x).ncard) := by
  classical
  let : Fintype W := Fintype.ofFinite W
  have : Nonempty c := c.nonempty_supp.to_subtype
  simp only [ncard_neighborSet_eq_degree]
  have hno_iso : ¬ ∃ v, H.IsIsolated v := fun h ↦ hno_bad (Or.inl h)
  have hno_dist3 : ¬ ∃ u v, H.IsLeaf u ∧ H.IsLeaf v ∧ H.dist u v = 3 :=
    fun h ↦ hno_bad (Or.inr h)
  by_cases hdeg : ∀ x : c, 2 ≤ c.toSimpleGraph.degree x
  · exact Or.inr hdeg
  · push Not at hdeg
    obtain ⟨x, hx_lt⟩ := hdeg
    have hx_ne0 : c.toSimpleGraph.degree x ≠ 0 := fun h0 ↦
      not_isIsolated_toSimpleGraph hno_iso c x
        (((c.toSimpleGraph.degree_eq_zero_iff_notMem_support x).trans
          c.toSimpleGraph.notMem_support_iff_isIsolated).mp h0)
    have hx_deg1 : c.toSimpleGraph.degree x = 1 := by omega
    have hx_leaf_c : c.toSimpleGraph.IsLeaf x :=
      SimpleGraph.isLeaf_iff_degree_eq_one.mpr hx_deg1
    have hx_leaf : H.IsLeaf x.1 := isLeaf_toSimpleGraph_of_isLeaf hx_leaf_c
    rw [SimpleGraph.isLeaf_def] at hx_leaf_c
    obtain ⟨w, hxw, hw_uniq⟩ := hx_leaf_c
    have hc_nontriv : Nontrivial c := ⟨⟨x, w, hxw.ne⟩⟩
    have hw_nbr_leaf : ∀ z : c, c.toSimpleGraph.Adj w z → c.toSimpleGraph.IsLeaf z := by
      intro z hwz
      by_contra hz_not_leaf
      have hz_ne0 : c.toSimpleGraph.degree z ≠ 0 := by
        intro h0
        have hz_iso : c.toSimpleGraph.IsIsolated z :=
          ((c.toSimpleGraph.degree_eq_zero_iff_notMem_support z).trans
            c.toSimpleGraph.notMem_support_iff_isIsolated).mp h0
        exact hz_iso w hwz.symm
      have hz_ne1 : c.toSimpleGraph.degree z ≠ 1 :=
        fun h1 ↦ hz_not_leaf (SimpleGraph.isLeaf_iff_degree_eq_one.mpr h1)
      have hz_ge2 : 2 ≤ c.toSimpleGraph.degree z := by omega
      have hne_xz : x ≠ z :=
        fun h ↦ hz_not_leaf (h ▸ SimpleGraph.isLeaf_iff_degree_eq_one.mpr hx_deg1)
      have hnadj_xz : ¬ H.Adj z.1 x.1 := fun hadj ↦ by
        have heq : z = w := hw_uniq z hadj.symm
        subst heq
        exact hwz.ne rfl
      have hdeg_z_witness : ∃ a b : W, a ≠ b ∧ H.Adj z.1 a ∧ H.Adj z.1 b := by
        rw [← SimpleGraph.card_neighborFinset_eq_degree] at hz_ge2
        obtain ⟨a, ha, b, hb, hab⟩ :=
          Finset.one_lt_card.mp (by omega : 1 < (c.toSimpleGraph.neighborFinset z).card)
        refine ⟨a.1, b.1, fun heq ↦ hab (Subtype.ext heq), ?_, ?_⟩
        · exact (c.toSimpleGraph.mem_neighborFinset z a).mp ha
        · exact (c.toSimpleGraph.mem_neighborFinset z b).mp hb
      have hed_zx : H.edist z.1 x.1 = 2 := by
        let wWalk : H.Walk z.1 x.1 :=
          Walk.cons (hwz.symm : H.Adj z.1 w.1) (Walk.cons (hxw.symm : H.Adj w.1 x.1) Walk.nil)
        have hlen : wWalk.length = 2 := rfl
        have hle2 : H.edist z.1 x.1 ≤ 2 :=
          le_trans (H.edist_le wWalk) (by rw [hlen]; norm_num)
        rcases eq_or_lt_of_le hle2 with h2 | hlt2
        · exact h2
        · exfalso
          have h1 : H.edist z.1 x.1 ≤ 1 :=
            Order.le_of_lt_add_one (lt_of_lt_of_eq hlt2 (by decide))
          rcases edist_le_one_iff_adj_or_eq.mp h1 with hadj | heq
          · exact hnadj_xz hadj
          · exact hne_xz (Subtype.ext heq.symm)
      have hno_z_leaf : ∀ l : W, H.IsLeaf l → ¬ H.Adj z.1 l := by
        intro l hl_leaf hzl
        apply hno_dist3
        refine ⟨x.1, l, hx_leaf, hl_leaf, ?_⟩
        rw [SimpleGraph.isLeaf_def] at hl_leaf
        have hx_leaf' := hx_leaf
        rw [SimpleGraph.isLeaf_def] at hx_leaf'
        have hx_ne_l : x.1 ≠ l := by
          intro h
          subst h
          exact hnadj_xz hzl
        have hnadj_xl : ¬ H.Adj x.1 l := by
          intro hadj
          have hwl : l = w.1 :=
            congrArg Subtype.val (hw_uniq ⟨l, c.mem_supp_of_adj_mem_supp x.2 hadj⟩ hadj)
          subst hwl
          obtain ⟨m, _, hm_uniq⟩ := hl_leaf
          exact (Subtype.coe_inj.ne.mpr hne_xz)
            ((hm_uniq x.1 hxw.symm).trans (hm_uniq z.1 hzl.symm).symm)
        let wWalk : H.Walk x.1 l :=
          Walk.cons (hxw : H.Adj x.1 w.1)
            (Walk.cons (hwz : H.Adj w.1 z.1) (Walk.cons (hzl : H.Adj z.1 l) Walk.nil))
        have hlen3 : wWalk.length = 3 := rfl
        have hreach_xl : H.Reachable x.1 l := wWalk.reachable
        have hed_le3 : H.edist x.1 l ≤ 3 :=
          le_trans (H.edist_le wWalk) (by rw [hlen3]; norm_num)
        have hed_ne2 : H.edist x.1 l ≠ 2 := by
          intro he2
          rw [edist_eq_two_iff] at he2
          obtain ⟨m, hm1, hm2⟩ := he2.2.2
          have hm_eq : m = w.1 := by
            obtain ⟨q, _, hq_uniq⟩ := hx_leaf'
            exact (hq_uniq m hm1).trans (hq_uniq w.1 hxw).symm
          subst hm_eq
          obtain ⟨q, _, hq_uniq⟩ := hl_leaf
          exact (Subtype.coe_inj.ne.mpr hwz.ne)
            ((hq_uniq w.1 hm2).trans (hq_uniq z.1 hzl.symm).symm)
        have hed_ne0 : H.edist x.1 l ≠ 0 := by simp [edist_eq_zero_iff, hx_ne_l]
        have hed_ne1 : H.edist x.1 l ≠ 1 := by simp [hnadj_xl]
        have hed_eq3 : H.edist x.1 l = 3 := by
          have hdist_le : H.dist x.1 l ≤ 3 := by
            rw [SimpleGraph.dist]
            have hne_top : H.edist x.1 l ≠ ⊤ := edist_ne_top_iff_reachable.mpr hreach_xl
            obtain ⟨d, hd⟩ := ENat.ne_top_iff_exists.mp hne_top
            rw [← hd] at hed_le3 ⊢
            norm_cast at hed_le3 ⊢
          have hdist_gt : 2 < H.dist x.1 l := by
            by_contra hle2
            have hcoe : H.edist x.1 l = (H.dist x.1 l : ℕ∞) :=
              (hreach_xl.coe_dist_eq_edist).symm
            have : H.dist x.1 l ≤ 2 := by omega
            interval_cases hd : H.dist x.1 l
            · exact hed_ne0 (by simp [hcoe])
            · exact hed_ne1 (by simp [hcoe])
            · exact hed_ne2 (by simp [hcoe])
          have hd3 : H.dist x.1 l = 3 := by omega
          rw [← hreach_xl.coe_dist_eq_edist, hd3]
          simp
        rw [← hreach_xl.coe_dist_eq_edist] at hed_eq3
        exact_mod_cast hed_eq3
      exact hstab z.1 (by
        rw [isElimVertex_def]
        exact ⟨hdeg_z_witness, hno_z_leaf, ⟨x.1, hx_leaf, hed_zx⟩⟩)
    refine Or.inl ⟨?_, hc_nontriv⟩
    have hw_adj : ∀ u : c, u ≠ w → c.toSimpleGraph.Adj w u := by
      intro u hu
      obtain ⟨q, hq_path⟩ := (c.connected_toSimpleGraph).exists_isPath w u
      cases q with
      | nil => exact absurd rfl hu
      | @cons _ z _ hadj_wz q' =>
        have hz_leaf := hw_nbr_leaf z hadj_wz
        rw [SimpleGraph.isLeaf_def] at hz_leaf
        cases q' with
        | nil => exact hadj_wz
        | @cons _ y _ hadj_zy q'' =>
          exfalso
          obtain ⟨p₀, _, hp₀_uniq⟩ := hz_leaf
          have hyw : y = w := (hp₀_uniq y hadj_zy).trans (hp₀_uniq w hadj_wz.symm).symm
          have hnd := hq_path.support_nodup
          simp only [Walk.support_cons, List.nodup_cons] at hnd
          exact hnd.1 (hyw ▸ List.mem_cons_of_mem z (Walk.start_mem_support q''))
    have hw_inc : ∀ a b : c, c.toSimpleGraph.Adj a b → a = w ∨ b = w := by
      intro a b hab
      by_cases haw : a = w
      · exact Or.inl haw
      · have hwa : c.toSimpleGraph.Adj w a := hw_adj a haw
        have ha_leaf := hw_nbr_leaf a hwa
        rw [SimpleGraph.isLeaf_def] at ha_leaf
        obtain ⟨p₀, _, hp₀_uniq⟩ := ha_leaf
        exact Or.inr ((hp₀_uniq b hab).trans (hp₀_uniq w hwa.symm).symm)
    rw [isStarGraph_iff]
    refine ⟨w, ?_⟩
    ext a b
    rw [SimpleGraph.starGraph_adj]
    refine ⟨fun hadj ↦ ⟨hadj.ne, hw_inc a b hadj⟩, fun ⟨hne, hor⟩ ↦ ?_⟩
    rcases hor with rfl | rfl
    · exact hw_adj b hne.symm
    · exact (hw_adj a hne).symm

/-- Case 1 of the elimination process: if at some step `k`, `G^{(k)}` contains an isolated vertex
or two leaves at distance `3`, then `I(G, -1) = 0` and `deg h_{R/I(G)}(t) < α(G)`. -/
theorem elimination_case_one {V : Type*} [Fintype V] (G : SimpleGraph V) {k : ℕ}
    (hk : HasBadLeafConfig (elimGraph G k)) :
    G.independencePolynomial.eval (-1) = 0 ∧ (hPoly G).natDegree < G.indepNum := by
  rw [hasBadLeafConfig_def] at hk
  have hev0 : (elimGraph G k).independencePolynomial.eval (-1) = 0 := by
    rcases hk with ⟨v, hv⟩ | ⟨u, v, hu, hv, hdist⟩
    · exact independencePolynomial_eval_neg_one_of_isIsolated hv
    · exact independencePolynomial_eval_neg_one_of_leaves_dist_three hu hv hdist
  have hev : G.independencePolynomial.eval (-1) = 0 :=
    (independencePolynomial_eval_neg_one_elimGraph G k).trans hev0
  exact ⟨hev, (natDegree_hPoly_lt_indepNum_iff G).mpr hev⟩

private lemma not_forall_ncard_ge_two_of_isStarGraph {W : Type*} [Finite W] [Nonempty W]
    {H : SimpleGraph W} (hstar : IsStarGraph H) :
    ¬ ∀ x : W, 2 ≤ (H.neighborSet x).ncard := by
  classical
  let : Fintype W := Fintype.ofFinite W
  intro hdeg
  by_cases hnt : Nontrivial W
  · obtain ⟨w, rfl⟩ := isStarGraph_iff.mp hstar
    obtain ⟨u, huw⟩ := exists_ne w
    have hsub : (SimpleGraph.starGraph w).neighborSet u ⊆ {w} := by
      intro y hy
      rw [Set.mem_singleton_iff]
      rcases (SimpleGraph.starGraph_adj.mp hy).2 with rfl | rfl
      · exact absurd rfl huw
      · rfl
    have hle : ((SimpleGraph.starGraph w).neighborSet u).ncard ≤ 1 := by
      calc ((SimpleGraph.starGraph w).neighborSet u).ncard
          ≤ ({w} : Set W).ncard := Set.ncard_le_ncard hsub (Set.toFinite _)
        _ = 1 := Set.ncard_singleton w
    have := hdeg u
    omega
  · rw [not_nontrivial_iff_subsingleton] at hnt
    let x := Classical.arbitrary W
    have hlt : H.degree x < Fintype.card W := H.degree_lt_card_verts x
    have hc : Fintype.card W = 1 := Fintype.card_eq_one_iff.mpr ⟨x, fun y ↦ Subsingleton.elim y x⟩
    have := hdeg x
    rw [ncard_neighborSet_eq_degree] at this
    omega

universe u in
/-- If no elimination step hits a bad leaf configuration, then the process stabilizes at `m`
where every connected component of `G^{(m)}` is either a nontrivial star graph or a graph of
minimum degree `≥ 2`, decomposing `G^{(m)}` into stars `S_i` and degree-`≥ 2` graphs `H_j` with
`I(G, -1) = (∏ i, I(S_i, -1)) * (∏ j, I(H_j, -1))`. -/
theorem elimination_case_two {V : Type u} [Fintype V] (G : SimpleGraph V)
    (hno_bad : ∀ k : ℕ, ¬ HasBadLeafConfig (elimGraph G k)) :
    ∃ m : ℕ, elimVerts G (m + 1) = elimVerts G m ∧
      (∀ c : (elimGraph G m).ConnectedComponent,
        (IsStarGraph c.toSimpleGraph ∧ Nontrivial c) ∨
          (∀ x : c, 2 ≤ (c.toSimpleGraph.neighborSet x).ncard)) ∧
      ∃ (ι₁ ι₂ : Type u) (_ : Fintype ι₁) (_ : Fintype ι₂)
        (VS : ι₁ → Type u) (VG : ι₂ → Type u)
        (_ : ∀ i, Fintype (VS i)) (_ : ∀ j, Fintype (VG j))
        (S : ∀ i, SimpleGraph (VS i)) (H : ∀ j, SimpleGraph (VG j)),
        (∀ i, IsStarGraph (S i) ∧ Nontrivial (VS i)) ∧
        (∀ j, (H j).Connected ∧ ∀ x : VG j, 2 ≤ ((H j).neighborSet x).ncard) ∧
        Nonempty (elimGraph G m ≃g SimpleGraph.disjointUnion S ⊕g SimpleGraph.disjointUnion H) ∧
        G.independencePolynomial.eval (-1) =
          (∏ i : ι₁, (S i).independencePolynomial.eval (-1)) *
          (∏ j : ι₂, (H j).independencePolynomial.eval (-1)) := by
  classical
  obtain ⟨m, hm_stab⟩ := elimVerts_stabilizes G
  have hno_elim : ∀ v : elimVerts G m, ¬ IsElimVertex (elimGraph G m) v := by
    intro ⟨v, hv⟩ he
    have hmem : v ∈ elimVerts G m := hv
    rw [← hm_stab, mem_elimVerts_succ] at hmem
    exact hmem.2 he
  have hdich : ∀ c : (elimGraph G m).ConnectedComponent,
      (IsStarGraph c.toSimpleGraph ∧ Nontrivial c) ∨
        (∀ x : c, 2 ≤ (c.toSimpleGraph.neighborSet x).ncard) :=
    fun c ↦ component_dichotomy_of_stabilized (elimGraph G m) (hno_bad m) hno_elim c
  let P : (elimGraph G m).ConnectedComponent → Prop := fun c ↦ IsStarGraph c.toSimpleGraph
  let ι₁ : Type u := {c : (elimGraph G m).ConnectedComponent // P c}
  let ι₂ : Type u := {c : (elimGraph G m).ConnectedComponent // ¬ P c}
  let S : ∀ i : ι₁, SimpleGraph i.1 := fun i ↦ i.1.toSimpleGraph
  let H : ∀ j : ι₂, SimpleGraph j.1 := fun j ↦ j.1.toSimpleGraph
  let eSplit : SimpleGraph.disjointUnion (fun c : (elimGraph G m).ConnectedComponent ↦
      c.toSimpleGraph) ≃g SimpleGraph.disjointUnion S ⊕g SimpleGraph.disjointUnion H :=
    { toFun := fun ⟨c, x⟩ ↦
        if hc : P c then Sum.inl ⟨⟨c, hc⟩, x⟩ else Sum.inr ⟨⟨c, hc⟩, x⟩
      invFun := fun
        | Sum.inl ⟨i, x⟩ => ⟨i.1, x⟩
        | Sum.inr ⟨j, x⟩ => ⟨j.1, x⟩
      left_inv := fun ⟨c, x⟩ ↦ by by_cases hc : P c <;> simp [hc]
      right_inv := fun
        | Sum.inl ⟨⟨c, hc⟩, x⟩ => by simp [hc]
        | Sum.inr ⟨⟨c, hc⟩, x⟩ => by simp [hc]
      map_rel_iff' := by
        rintro ⟨c₁, x₁⟩ ⟨c₂, x₂⟩
        by_cases hc₁ : P c₁ <;> by_cases hc₂ : P c₂
        · simp only [hc₁, hc₂, ↓reduceDIte, Equiv.coe_fn_mk, SimpleGraph.sum_adj_inl,
            SimpleGraph.disjointUnion_adj]
          constructor <;> rintro ⟨h, hadj⟩
          · have hc : c₁ = c₂ := congrArg Subtype.val h
            subst hc
            exact ⟨rfl, hadj⟩
          · subst h
            exact ⟨rfl, hadj⟩
        · have hne : c₁ ≠ c₂ := fun h ↦ hc₂ (h ▸ hc₁)
          simp [hc₁, hc₂, SimpleGraph.disjointUnion_adj, hne]
        · have hne : c₁ ≠ c₂ := fun h ↦ hc₁ (h ▸ hc₂)
          simp [hc₁, hc₂, SimpleGraph.disjointUnion_adj, hne]
        · simp only [hc₁, hc₂, ↓reduceDIte, Equiv.coe_fn_mk, SimpleGraph.sum_adj_inr,
            SimpleGraph.disjointUnion_adj]
          constructor <;> rintro ⟨h, hadj⟩
          · have hc : c₁ = c₂ := congrArg Subtype.val h
            subst hc
            exact ⟨rfl, hadj⟩
          · subst h
            exact ⟨rfl, hadj⟩ }
  let eTot := (isoDisjointUnionConnectedComponent (elimGraph G m)).trans eSplit
  have hS_prop : ∀ i : ι₁, IsStarGraph (S i) ∧ Nontrivial i.1 := by
    intro i
    have : Nonempty i.1 := i.1.nonempty_supp.to_subtype
    rcases hdich i.1 with ⟨hstar, hnt⟩ | hdeg
    · exact ⟨hstar, hnt⟩
    · exact absurd hdeg (not_forall_ncard_ge_two_of_isStarGraph i.2)
  have hH_prop : ∀ j : ι₂, (H j).Connected ∧ ∀ x : j.1, 2 ≤ ((H j).neighborSet x).ncard := by
    intro j
    refine ⟨j.1.connected_toSimpleGraph, ?_⟩
    rcases hdich j.1 with ⟨hstar, _⟩ | hdeg
    · exact absurd hstar j.2
    · exact hdeg
  have heval : G.independencePolynomial.eval (-1) =
      (∏ i : ι₁, (S i).independencePolynomial.eval (-1)) *
      (∏ j : ι₂, (H j).independencePolynomial.eval (-1)) := by
    rw [independencePolynomial_eval_neg_one_elimGraph G m,
      iso_independencePolynomial_eval_neg_one eTot, independencePolynomial_disjointSum,
      Polynomial.eval_mul, independencePolynomial_eval_neg_one_disjointUnion,
      independencePolynomial_eval_neg_one_disjointUnion]
  exact ⟨m, hm_stab, hdich, ι₁, ι₂, inferInstance, inferInstance, fun i ↦ i.1, fun j ↦ j.1,
    fun i ↦ inferInstance, fun j ↦ inferInstance, S, H, hS_prop, hH_prop, ⟨eTot⟩, heval⟩

private lemma nonempty_elimVerts_of_nonempty {V : Type*} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) (k : ℕ) :
    (elimVerts G k).Nonempty := by
  classical
  induction k with
  | zero => exact ⟨Classical.arbitrary V, Finset.mem_univ _⟩
  | succ k ih =>
    by_cases hne : ∃ v ∈ elimVerts G k, ¬ (∃ hv : v ∈ elimVerts G k,
        IsElimVertex (elimGraph G k) ⟨v, hv⟩)
    · obtain ⟨v, hv, hnot⟩ := hne
      exact ⟨v, (mem_elimVerts_succ G k v).mpr ⟨hv, fun he ↦ hnot ⟨hv, he⟩⟩⟩
    · obtain ⟨u, hu⟩ := ih
      push Not at hne
      have hu_elim : IsElimVertex (elimGraph G k) ⟨u, hu⟩ := (hne u hu).2
      rw [isElimVertex_def] at hu_elim
      obtain ⟨_, _, ⟨v, hv_leaf, _⟩⟩ := hu_elim
      have hv_not : ¬ IsElimVertex (elimGraph G k) v := by
        intro hve
        rw [isElimVertex_def] at hve
        obtain ⟨⟨a, b, hab, hva, hvb⟩, _⟩ := hve
        rw [SimpleGraph.isLeaf_def] at hv_leaf
        obtain ⟨z, _, hz_uniq⟩ := hv_leaf
        exact hab ((hz_uniq a hva).trans (hz_uniq b hvb).symm)
      exact ⟨v.1, (mem_elimVerts_succ G k v.1).mpr ⟨v.2, hv_not⟩⟩

universe u in
/-- Full dichotomy of the elimination process on any finite connected simple graph `G`: either
some step hits an isolated vertex or two leaves at distance `3` (so `I(G, -1) = 0`), or the
process stabilizes with components that are nontrivial stars or have minimum degree `≥ 2`. -/
theorem generalfactor {V : Type u} [Fintype V] (G : SimpleGraph V) (hG : G.Connected) :
    (∃ k : ℕ, HasBadLeafConfig (elimGraph G k) ∧ G.independencePolynomial.eval (-1) = 0) ∨
      ((∀ k : ℕ, ¬ HasBadLeafConfig (elimGraph G k)) ∧
        ∃ m : ℕ, (elimVerts G m).Nonempty ∧ elimVerts G (m + 1) = elimVerts G m ∧
          (∀ c : (elimGraph G m).ConnectedComponent,
            (IsStarGraph c.toSimpleGraph ∧ Nontrivial c) ∨
              (∀ x : c, 2 ≤ (c.toSimpleGraph.neighborSet x).ncard)) ∧
          ∃ (ι₁ ι₂ : Type u) (_ : Fintype ι₁) (_ : Fintype ι₂)
            (VS : ι₁ → Type u) (VG : ι₂ → Type u)
            (_ : ∀ i, Fintype (VS i)) (_ : ∀ j, Fintype (VG j))
            (S : ∀ i, SimpleGraph (VS i)) (H : ∀ j, SimpleGraph (VG j)),
            (∀ i, IsStarGraph (S i) ∧ Nontrivial (VS i)) ∧
            (∀ j, (H j).Connected ∧ ∀ x : VG j, 2 ≤ ((H j).neighborSet x).ncard) ∧
            Nonempty (elimGraph G m ≃g SimpleGraph.disjointUnion S ⊕g SimpleGraph.disjointUnion H) ∧
            G.independencePolynomial.eval (-1) =
              (∏ i : ι₁, (S i).independencePolynomial.eval (-1)) *
              (∏ j : ι₂, (H j).independencePolynomial.eval (-1))) := by
  classical
  have : Nonempty V := hG.nonempty
  by_cases hbad : ∃ k : ℕ, HasBadLeafConfig (elimGraph G k)
  · obtain ⟨k, hk⟩ := hbad
    exact Or.inl ⟨k, hk, (elimination_case_one G hk).1⟩
  · push Not at hbad
    obtain ⟨m, hm_stab, hdich, decomp⟩ := elimination_case_two G hbad
    exact Or.inr ⟨hbad, m, nonempty_elimVerts_of_nonempty G m, hm_stab, hdich, decomp⟩

/-- Canonical elimination-process degree criterion: if the elimination process does not reach a bad
leaf configuration, then `deg h_{R/I(G)}(t) = α(G)` iff `I(c, -1) ≠ 0` for every
minimum-degree-`≥ 2` connected component `c` of the stabilized graph `G^{(m)}`. -/
theorem natDegree_hPoly_eq_indepNum_iff_of_elim {V : Type*} [Fintype V] (G : SimpleGraph V)
    (hno_bad : ∀ k : ℕ, ¬ HasBadLeafConfig (elimGraph G k)) :
    ∃ m : ℕ, elimVerts G (m + 1) = elimVerts G m ∧
      ((hPoly G).natDegree = G.indepNum ↔
        ∀ c : (elimGraph G m).ConnectedComponent,
          (∀ x : c, 2 ≤ (c.toSimpleGraph.neighborSet x).ncard) →
            ∀ [Fintype c], c.toSimpleGraph.independencePolynomial.eval (-1) ≠ 0) := by
  classical
  obtain ⟨m, hm_stab, hdich, ι₁, ι₂, _, _, VS, VG, _, _, S, H, hS, hH, ⟨e⟩, _⟩ :=
    elimination_case_two G hno_bad
  refine ⟨m, hm_stab, ?_⟩
  rw [natDegree_hPoly_eq_indepNum_iff, independencePolynomial_eval_neg_one_elimGraph G m,
    iso_independencePolynomial_eval_neg_one (isoDisjointUnionConnectedComponent (elimGraph G m)),
    independencePolynomial_eval_neg_one_disjointUnion,
    ← Finset.prod_filter_mul_prod_filter_not Finset.univ
      (fun c : (elimGraph G m).ConnectedComponent ↦ IsStarGraph c.toSimpleGraph)
      (fun c : (elimGraph G m).ConnectedComponent ↦
        c.toSimpleGraph.independencePolynomial.eval (-1)),
    mul_ne_zero_iff]
  have hstars :
      (∏ c ∈ Finset.univ.filter
          (fun c : (elimGraph G m).ConnectedComponent ↦ IsStarGraph c.toSimpleGraph),
        c.toSimpleGraph.independencePolynomial.eval (-1)) ≠ 0 := by
    rw [Finset.prod_ne_zero_iff]
    intro c hc
    have : Nonempty c := c.nonempty_supp.to_subtype
    have hstar : IsStarGraph c.toSimpleGraph := (Finset.mem_filter.mp hc).2
    have hnt : Nontrivial c := by
      rcases hdich c with ⟨_, hnt⟩ | hdeg
      · exact hnt
      · exact absurd hdeg (not_forall_ncard_ge_two_of_isStarGraph hstar)
    rw [independencePolynomial_eval_neg_one_of_isStarGraph hstar]
    norm_num
  rw [and_iff_right hstars, Finset.prod_ne_zero_iff]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro h c hdeg inst
    have : Nonempty c := c.nonempty_supp.to_subtype
    by_cases hstar : IsStarGraph c.toSimpleGraph
    · exact absurd hdeg (not_forall_ncard_ge_two_of_isStarGraph hstar)
    · convert h c hstar
  · intro h c hnot_star
    rcases hdich c with ⟨hstar, _⟩ | hdeg
    · exact absurd hstar hnot_star
    · exact h c hdeg

/-- Explicit decomposition degree criterion: whenever `G^{(m)}` at stage `m` is isomorphic to a
disjoint union of nontrivial star graphs `S_i` and graphs `H_j`, `deg h_{R/I(G)}(t) = α(G)` iff
`I(H_j, -1) ≠ 0` for all `j`. -/
theorem natDegree_hPoly_eq_indepNum_iff_of_elim_decomp {V : Type*} [Fintype V] (G : SimpleGraph V)
    {m : ℕ} {ι₁ ι₂ : Type*} [Finite ι₁] [Finite ι₂]
    {VS : ι₁ → Type*} {VG : ι₂ → Type*} [∀ i, Finite (VS i)] [∀ j, Fintype (VG j)]
    (S : ∀ i, SimpleGraph (VS i)) (H : ∀ j, SimpleGraph (VG j))
    (hS_star : ∀ i, IsStarGraph (S i)) (hS_nt : ∀ i, Nontrivial (VS i))
    (e : elimGraph G m ≃g SimpleGraph.disjointUnion S ⊕g SimpleGraph.disjointUnion H) :
    (hPoly G).natDegree = G.indepNum ↔
      ∀ j : ι₂, (H j).independencePolynomial.eval (-1) ≠ 0 := by
  let : Fintype ι₁ := Fintype.ofFinite ι₁
  let : Fintype ι₂ := Fintype.ofFinite ι₂
  let : ∀ i, Fintype (VS i) := fun i ↦ Fintype.ofFinite (VS i)
  rw [natDegree_hPoly_eq_indepNum_iff, independencePolynomial_eval_neg_one_elimGraph G m,
    iso_independencePolynomial_eval_neg_one e, independencePolynomial_disjointSum,
    Polynomial.eval_mul, mul_ne_zero_iff, independencePolynomial_eval_neg_one_disjointUnion,
    independencePolynomial_eval_neg_one_disjointUnion]
  have hstars : (∏ i : ι₁, (S i).independencePolynomial.eval (-1)) ≠ 0 := by
    rw [Finset.prod_ne_zero_iff]
    intro i _
    have : Nontrivial (VS i) := hS_nt i
    rw [independencePolynomial_eval_neg_one_of_isStarGraph (hS_star i)]
    norm_num
  rw [and_iff_right hstars, Finset.prod_ne_zero_iff]
  simp only [Finset.mem_univ, true_implies]

/-- Pure-star elimination criterion: if `G^{(m)}` is isomorphic to a disjoint union of nontrivial
stars, then `deg h_{R/I(G)}(t) = α(G)`. -/
theorem natDegree_hPoly_eq_indepNum_of_elim_stars {V : Type*} [Fintype V] (G : SimpleGraph V)
    {m : ℕ} {ι : Type*} [Finite ι] {VS : ι → Type*} [∀ i, Finite (VS i)]
    (S : ∀ i, SimpleGraph (VS i)) (hS_star : ∀ i, IsStarGraph (S i))
    (hS_nt : ∀ i, Nontrivial (VS i))
    (e : elimGraph G m ≃g SimpleGraph.disjointUnion S) :
    (hPoly G).natDegree = G.indepNum := by
  let e' : elimGraph G m ≃g SimpleGraph.disjointUnion S ⊕g
      SimpleGraph.disjointUnion (fun _ : Empty ↦ (⊥ : SimpleGraph Empty)) :=
    e.trans
      { toFun := Sum.inl
        invFun := fun
          | Sum.inl x => x
          | Sum.inr y => isEmptyElim y.1
        left_inv := fun _ ↦ rfl
        right_inv := fun
          | Sum.inl _ => rfl
          | Sum.inr y => isEmptyElim y.1
        map_rel_iff' := Iff.rfl }
  exact (natDegree_hPoly_eq_indepNum_iff_of_elim_decomp G S
    (fun _ : Empty ↦ (⊥ : SimpleGraph Empty)) hS_star hS_nt e').mpr fun j ↦ isEmptyElim j

/-- Independence polynomial of a complete graph `⊤ : SimpleGraph V` is `1 + |V| * t`. -/
theorem independencePolynomial_top {V : Type*} [Fintype V] :
    (⊤ : SimpleGraph V).independencePolynomial =
      1 + (Fintype.card V : Polynomial ℤ) * Polynomial.X := by
  classical
  rw [independencePolynomial_def]
  have hind : (⊤ : SimpleGraph V).indepFinsets =
      insert ∅ (Finset.univ.image fun v : V ↦ ({v} : Finset V)) := by
    ext σ
    simp only [mem_indepFinsets, Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · intro hσ
      by_cases h0 : σ = ∅
      · exact Or.inl h0
      · obtain ⟨v, hv⟩ := Finset.nonempty_iff_ne_empty.mpr h0
        refine Or.inr ⟨v, ?_⟩
        ext w
        simp only [Finset.mem_singleton]
        constructor
        · rintro rfl
          exact hv
        · intro hw
          by_contra hne
          exact hσ hw hv hne (by simp [hne])
    · rintro (rfl | ⟨v, rfl⟩)
      · simp [IsIndepSet]
      · simp [IsIndepSet]
  have hnot : (∅ : Finset V) ∉ Finset.univ.image (fun v : V ↦ ({v} : Finset V)) := by
    simp [Finset.singleton_ne_empty]
  rw [hind, Finset.sum_insert hnot, Finset.card_empty, pow_zero,
    Finset.sum_image (fun a _ b _ h ↦ Finset.singleton_injective h)]
  simp [Finset.sum_const, nsmul_eq_mul]

/-! ### Concrete Elimination Witness -/

/-- Concrete 9-vertex graph on `Fin 9` realizing an elimination reduction to two `K_2` stars
(`{5, 7}` and `{6, 8}`) and a triangle `K_3` (`{2, 3, 4}`), with elimination vertices `{0, 1}`. -/
def elimExampleGraph : SimpleGraph (Fin 9) :=
  SimpleGraph.fromRel fun a b ↦
    (a = 0 ∧ (b = 2 ∨ b = 3 ∨ b = 5)) ∨
    (a = 1 ∧ (b = 3 ∨ b = 4 ∨ b = 5 ∨ b = 6)) ∨
    (a = 2 ∧ b = 3) ∨ (a = 3 ∧ b = 4) ∨ (a = 2 ∧ b = 4) ∨
    (a = 5 ∧ b = 7) ∨ (a = 6 ∧ b = 8)

private instance : DecidableRel elimExampleGraph.Adj := by
  dsimp only [elimExampleGraph]
  infer_instance

private def elimExampleAfterIso :
    deleteVertices elimExampleGraph (({0, 1} : Finset (Fin 9)) : Set (Fin 9)) ≃g
      (SimpleGraph.starGraph (0 : Fin 2) ⊕g SimpleGraph.starGraph (0 : Fin 2)) ⊕g
        (⊤ : SimpleGraph (Fin 3)) where
  toFun x := match x.1 with
    | 5 => Sum.inl (Sum.inl 0)
    | 7 => Sum.inl (Sum.inl 1)
    | 6 => Sum.inl (Sum.inr 0)
    | 8 => Sum.inl (Sum.inr 1)
    | 2 => Sum.inr 0
    | 3 => Sum.inr 1
    | _ => Sum.inr 2
  invFun
    | Sum.inl (Sum.inl 0) => ⟨5, by decide⟩
    | Sum.inl (Sum.inl 1) => ⟨7, by decide⟩
    | Sum.inl (Sum.inr 0) => ⟨6, by decide⟩
    | Sum.inl (Sum.inr 1) => ⟨8, by decide⟩
    | Sum.inr 0 => ⟨2, by decide⟩
    | Sum.inr 1 => ⟨3, by decide⟩
    | Sum.inr 2 => ⟨4, by decide⟩
  left_inv x := by
    rcases x with ⟨x, hx⟩
    fin_cases x <;> first | exact absurd (by decide) hx | rfl
  right_inv
    | Sum.inl (Sum.inl a) => by fin_cases a <;> rfl
    | Sum.inl (Sum.inr a) => by fin_cases a <;> rfl
    | Sum.inr b => by fin_cases b <;> rfl
  map_rel_iff' {x y} := by
    rcases x with ⟨x, hx⟩
    rcases y with ⟨y, hy⟩
    simp only [deleteVertices_adj, Equiv.coe_fn_mk]
    fin_cases x <;> fin_cases y <;>
      first
      | exact absurd (by decide) hx
      | exact absurd (by decide) hy
      | decide

/-- In `elimExampleGraph`, vertices `0` and `1` belong to `U_2`, whereas `{2, 3, 4, 5, 6, 7, 8}`
remain in `elimVerts elimExampleGraph 1`, decomposing into two stars `{5, 7}`, `{6, 8}` and
the `K_3` on `{2, 3, 4}`. -/
theorem elimExampleGraph_property :
    IsElimVertex elimExampleGraph 0 ∧ IsElimVertex elimExampleGraph 1 ∧
      (hPoly elimExampleGraph).natDegree = elimExampleGraph.indepNum := by
  have hleaf7 : elimExampleGraph.IsLeaf 7 := by
    rw [SimpleGraph.isLeaf_def]
    exact ⟨5, by decide, fun w hw ↦ by fin_cases w <;> simp_all [elimExampleGraph]⟩
  have hleaf8 : elimExampleGraph.IsLeaf 8 := by
    rw [SimpleGraph.isLeaf_def]
    exact ⟨6, by decide, fun w hw ↦ by fin_cases w <;> simp_all [elimExampleGraph]⟩
  have hno_leaf : ∀ x : Fin 9, (x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 5 ∨ x = 6) →
      ¬ elimExampleGraph.IsLeaf x := by
    intro x hx hl
    rw [SimpleGraph.isLeaf_def] at hl
    obtain ⟨w, _, hw_uniq⟩ := hl
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      · fin_cases w
        all_goals
          first
          | exact absurd (hw_uniq 5 (by decide)) (by decide)
          | exact absurd (hw_uniq 2 (by decide)) (by decide)
          | exact absurd (hw_uniq 3 (by decide)) (by decide)
          | exact absurd (hw_uniq 0 (by decide)) (by decide)
          | exact absurd (hw_uniq 1 (by decide)) (by decide)
          | exact absurd (hw_uniq 8 (by decide)) (by decide)
  have hed07 : elimExampleGraph.edist 0 7 = 2 := by
    refine le_antisymm ?_ ?_
    · let wWalk : elimExampleGraph.Walk 0 7 :=
        Walk.cons (by decide : elimExampleGraph.Adj 0 5)
          (Walk.cons (by decide : elimExampleGraph.Adj 5 7) Walk.nil)
      have hlen : wWalk.length = 2 := rfl
      exact le_trans (elimExampleGraph.edist_le wWalk) (by rw [hlen]; norm_num)
    · rw [← one_add_one_eq_two, ENat.add_one_le_iff (by simp)]
      have hne : (0 : Fin 9) ≠ 7 := by decide
      have hnadj : ¬ elimExampleGraph.Adj 0 7 := by decide
      have h1 : elimExampleGraph.edist 0 7 ≠ 1 := by simp [hnadj]
      have hpos : 0 < elimExampleGraph.edist 0 7 := edist_pos_of_ne hne
      exact lt_of_le_of_ne (Order.one_le_iff_pos.mpr hpos) (Ne.symm h1)
  have hed18 : elimExampleGraph.edist 1 8 = 2 := by
    refine le_antisymm ?_ ?_
    · let wWalk : elimExampleGraph.Walk 1 8 :=
        Walk.cons (by decide : elimExampleGraph.Adj 1 6)
          (Walk.cons (by decide : elimExampleGraph.Adj 6 8) Walk.nil)
      have hlen : wWalk.length = 2 := rfl
      exact le_trans (elimExampleGraph.edist_le wWalk) (by rw [hlen]; norm_num)
    · rw [← one_add_one_eq_two, ENat.add_one_le_iff (by simp)]
      have hne : (1 : Fin 9) ≠ 8 := by decide
      have hnadj : ¬ elimExampleGraph.Adj 1 8 := by decide
      have h1 : elimExampleGraph.edist 1 8 ≠ 1 := by simp [hnadj]
      exact lt_of_le_of_ne (Order.one_le_iff_pos.mpr (edist_pos_of_ne hne)) (Ne.symm h1)
  have he0 : IsElimVertex elimExampleGraph 0 := by
    rw [isElimVertex_def]
    refine ⟨⟨2, 3, by decide, by decide, by decide⟩, fun u hu hadj ↦ ?_, ⟨7, hleaf7, hed07⟩⟩
    fin_cases u
    all_goals
      first
      | exact (by decide : ¬ elimExampleGraph.Adj 0 _) hadj
      | exact hno_leaf _ (by simp) hu
  have he1 : IsElimVertex elimExampleGraph 1 := by
    rw [isElimVertex_def]
    refine ⟨⟨3, 4, by decide, by decide, by decide⟩, fun u hu hadj ↦ ?_, ⟨8, hleaf8, hed18⟩⟩
    fin_cases u
    all_goals
      first
      | exact (by decide : ¬ elimExampleGraph.Adj 1 _) hadj
      | exact hno_leaf _ (by simp) hu
  refine ⟨he0, he1, ?_⟩
  rw [natDegree_hPoly_eq_indepNum_iff]
  have hdel := eval_neg_one_deleteVertices_of_elim elimExampleGraph ({0, 1} : Finset (Fin 9))
    fun u hu ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl
      · exact he0
      · exact he1
  rw [hdel, iso_independencePolynomial_eval_neg_one elimExampleAfterIso,
    independencePolynomial_disjointSum, independencePolynomial_disjointSum,
    Polynomial.eval_mul, Polynomial.eval_mul, independencePolynomial_starGraph_eval_neg_one,
    independencePolynomial_top]
  simp

end EliminationProcess

end Papers.arxiv_2602_12169
