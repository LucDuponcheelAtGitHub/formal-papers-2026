module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fan Chung, Sawyer Jack Robertson, "Optimal
   Transport on Graphs and Stochastically Evolving Trees", arXiv:2608.14839,
   https://arxiv.org/abs/2608.14839. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.PolyhedralBanach.PolytopeSkeleton
public import Papers.arxiv_2608_14839.FlowPolytope

import PaperLib.Combinatorics.SimpleGraph.CoTreeBridge

/-!
# Spanning Tree State Graph, Connected Forest Fibers, and Cycle-Free Skew Flows

This module formalizes the spanning tree state graph $\mathbb{T}(G)$ associated with Glauber
edge-exchange dynamics on a finite connected simple graph $G$, proves bounded-length connectedness
of forest-constrained fibers $\mathbb{T}[\mathcal{T}[F]]$ (with walk length
$|S \setminus T| \le |V| - 1$), and establishes that every conserved skew-symmetric edge flow
without strictly positive directed cycles induces a positive dart flow inside the tree polytope
$\mathcal{K}(\mu, \nu)$.

## Main declarations

- `Papers.arxiv_2608_14839.stateGraph`: the spanning tree state graph $\mathbb{T}(G)$ on
  `SpanningTree G`.
- `Papers.arxiv_2608_14839.treesContaining`,
  `Papers.arxiv_2608_14839.exists_spanningTree_superset_of_isAcyclic`,
  `Papers.arxiv_2608_14839.exists_walk_stateGraph_induce_treesContaining`,
  `Papers.arxiv_2608_14839.preconnected_stateGraph_induce_treesContaining`,
  `Papers.arxiv_2608_14839.connected_stateGraph_induce_treesContaining`: bounded-length walks
  and connectedness of forest-constrained fibers $\mathbb{T}[\mathcal{T}[F]]$.
- `Papers.arxiv_2608_14839.IsSkewFlow`, `Papers.arxiv_2608_14839.posDartFlow`,
  `Papers.arxiv_2608_14839.netDartFlow`, `Papers.arxiv_2608_14839.skewSupportEdges`,
  `Papers.arxiv_2608_14839.posDartFlow_mem_flowPolytope_of_no_directedCycle`: skew-symmetric
  edge flows and cycle-peeling membership in $\mathcal{K}(\mu, \nu)$.

## Source correspondence

- `version_05.tex` (`arXiv:2608.14839v1`):
  - Section 1 (`\stategraph`): `stateGraph`, `stateGraph_adj_iff`.
  - `\label{prop:connected-fibers}`, `\label{prop:intro-connected-fibers}`:
    `treesContaining`, `exists_walk_stateGraph_induce_treesContaining`,
    `preconnected_stateGraph_induce_treesContaining`,
    `connected_stateGraph_induce_treesContaining`.

## Formalization Notes

None.
-/

@[expose] public section

open Convex Filter MeasureTheory Set SimpleGraph
open scoped BigOperators

namespace Papers.arxiv_2608_14839

/-! ### 1. Spanning Tree State Graph and Connected Fibers -/

section StateGraphDefs

variable {V : Type*} (G : SimpleGraph V)

/-- Two spanning trees `S, T : SpanningTree G` are adjacent in the **spanning tree state graph**
`stateGraph G` (`\mathbb{T}(G)`) if `T` is obtained from `S` by deleting one edge `e ∈ S \ T`
and inserting one edge `f ∈ T \ S`. -/
def stateGraph : SimpleGraph (SpanningTree G) where
  Adj S T := ∃ e ∈ S.1, ∃ f ∈ T.1, e ∉ T.1 ∧ f ∉ S.1 ∧
    (T.1 : Set (Sym2 V)) = insert f ((S.1 : Set (Sym2 V)) \ {e})
  symm := ⟨by
    rintro S T ⟨e, heS, f, hfT, heT, hfS, hEq⟩
    refine ⟨f, hfT, e, heS, hfS, heT, ?_⟩
    ext g
    have hg : g ∈ (T.1 : Set (Sym2 V)) ↔ g = f ∨ (g ∈ (S.1 : Set (Sym2 V)) ∧ g ≠ e) := by
      rw [hEq, Set.mem_insert_iff, Set.mem_sdiff, Set.mem_singleton_iff]
    simp only [Finset.mem_coe, Set.mem_insert_iff, Set.mem_sdiff, Set.mem_singleton_iff] at hg ⊢
    constructor
    · intro hgS
      by_cases hge : g = e
      · exact Or.inl hge
      · exact Or.inr ⟨hg.mpr (Or.inr ⟨hgS, hge⟩), fun hgf ↦ hfS (hgf ▸ hgS)⟩
    · rintro (rfl | ⟨hgT, hgf⟩)
      · exact heS
      · rcases hg.mp hgT with rfl | ⟨hgS, _⟩
        · exact False.elim (hgf rfl)
        · exact hgS⟩
  loopless := ⟨fun T ⟨e, heT, _, _, heNotT, _⟩ ↦ heNotT heT⟩

/-- Definitional equation for adjacency in `stateGraph G`. -/
theorem stateGraph_def (S T : SpanningTree G) :
    (stateGraph G).Adj S T ↔ ∃ e ∈ S.1, ∃ f ∈ T.1, e ∉ T.1 ∧ f ∉ S.1 ∧
      (T.1 : Set (Sym2 V)) = insert f ((S.1 : Set (Sym2 V)) \ {e}) :=
  Iff.rfl

/-- Characterization of adjacency in `stateGraph G`. -/
@[simp, grind =]
theorem stateGraph_adj_iff {S T : SpanningTree G} :
    (stateGraph G).Adj S T ↔ ∃ e ∈ S.1, ∃ f ∈ T.1, e ∉ T.1 ∧ f ∉ S.1 ∧
      (T.1 : Set (Sym2 V)) = insert f ((S.1 : Set (Sym2 V)) \ {e}) :=
  Iff.rfl

/-- Deleting `e ∈ S.1` and inserting `f ∉ S.1` produces a neighbor of `S` in `stateGraph G`. -/
theorem stateGraph_adj_of_sdiff_union [DecidableEq V] {S T : SpanningTree G}
    {e f : Sym2 V} (heS : e ∈ S.1) (hfS : f ∉ S.1)
    (hT : T.1 = (S.1 \ {e}) ∪ {f}) :
    (stateGraph G).Adj S T := by
  have he_ne_f : e ≠ f := fun h ↦ hfS (h ▸ heS)
  have hfT : f ∈ T.1 := by simp [hT]
  have heT : e ∉ T.1 := by simp [hT, he_ne_f]
  refine ⟨e, heS, f, hfT, heT, hfS, ?_⟩
  ext g
  simp [hT]

/-- The fiber `T[F]` of all spanning trees of `G` containing a given edge set `F`. -/
def treesContaining (F : Finset (Sym2 V)) : Set (SpanningTree G) :=
  {T | F ⊆ T.1}

/-- Definitional equation for `treesContaining`. -/
theorem treesContaining_def (F : Finset (Sym2 V)) :
    treesContaining G F = {T : SpanningTree G | F ⊆ T.1} :=
  rfl

/-- Membership characterization for `treesContaining`. -/
@[simp, grind =]
theorem mem_treesContaining_iff {F : Finset (Sym2 V)} {T : SpanningTree G} :
    T ∈ treesContaining G F ↔ F ⊆ T.1 :=
  Iff.rfl

/-- On a finite connected graph `G`, every forest `F ⊆ G.edgeSet` extends to a spanning tree of `G`.
-/
theorem exists_spanningTree_superset_of_isAcyclic [Finite V] (hconn : G.Connected)
    {F : Finset (Sym2 V)} (hFG : (F : Set (Sym2 V)) ⊆ G.edgeSet)
    (hF : (fromEdgeSet (F : Set (Sym2 V))).IsAcyclic) :
    ∃ T : SpanningTree G, F ⊆ T.1 := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  have hind : G.graphicMatroid.Indep (F : Set (Sym2 V)) :=
    (G.graphicMatroid_indep_iff).mpr ⟨hFG, hF⟩
  obtain ⟨B, hB, hFB⟩ := hind.exists_isBase_superset
  have hST : G.IsSpanningTree B :=
    (hconn.graphicMatroid_isBase_iff_isSpanningTree).mp hB
  have hBfin : B.Finite := Set.toFinite B
  let Tfin : Finset (Sym2 V) := hBfin.toFinset
  have hTcoe : (Tfin : Set (Sym2 V)) = B := hBfin.coe_toFinset
  refine ⟨⟨Tfin, hTcoe.symm ▸ hST⟩, fun e he ↦ ?_⟩
  exact hBfin.mem_toFinset.mpr (hFB (Finset.mem_coe.mpr he))

/-- **Bounded-length fiber walks**: for any edge set `F` and
any two spanning trees `S, T ∈ treesContaining G F`, there exists a walk in
`(stateGraph G).induce (treesContaining G F)` from `S` to `T` of length
`(S.1.1 \ T.1.1).card ≤ Fintype.card V - 1`. -/
theorem exists_walk_stateGraph_induce_treesContaining [Fintype V] [DecidableEq V]
    (F : Finset (Sym2 V)) (S T : ↥(treesContaining G F)) :
    ∃ w : ((stateGraph G).induce (treesContaining G F)).Walk S T,
      w.length = (S.1.1 \ T.1.1).card ∧ w.length ≤ Fintype.card V - 1 := by
  have hex : ∀ (k : ℕ) (A B : ↥(treesContaining G F)),
      (A.1.1 \ B.1.1).card = k →
      ∃ w : ((stateGraph G).induce (treesContaining G F)).Walk A B, w.length = k := by
    intro k
    induction k with
    | zero =>
      intro A B hcard
      have hsdiff : A.1.1 \ B.1.1 = ∅ := Finset.card_eq_zero.mp hcard
      have hsub : A.1.1 ⊆ B.1.1 := Finset.sdiff_eq_empty_iff_subset.mp hsdiff
      have hAcard : A.1.1.card + 1 = Fintype.card V := A.1.2.card_add_one
      have hBcard : B.1.1.card + 1 = Fintype.card V := B.1.2.card_add_one
      have heq : A = B := Subtype.ext (Subtype.ext (Finset.eq_of_subset_of_card_le hsub (by omega)))
      subst heq
      exact ⟨Walk.nil, rfl⟩
    | succ k ih =>
      intro A B hcard
      have hpos : 0 < (A.1.1 \ B.1.1).card := by omega
      obtain ⟨e, heAB⟩ := Finset.card_pos.mp hpos
      obtain ⟨heA, heB⟩ := Finset.mem_sdiff.mp heAB
      have heNotF : e ∉ F := fun heF ↦ heB (B.2 heF)
      induction e using Sym2.inductionOn with
      | _ x y =>
        have hadjA : (treeGraph G A.1).Adj x y := (treeGraph_adj_iff G).mpr heA
        have hbr : (treeGraph G A.1).IsBridge s(x, y) :=
          isAcyclic_iff_forall_adj_isBridge.mp (isTree_treeGraph G A.1).isAcyclic hadjA
        obtain ⟨q, -, -⟩ := (isTree_treeGraph G B.1).existsUnique_path x y
        obtain ⟨d, hdq, hd1, hd2⟩ := q.exists_boundary_dart
          ((treeGraph G A.1).edgeSide x y)
          (Finset.mem_coe.mpr (self_mem_edgeSide (treeGraph G A.1) x y))
          (fun hy ↦ hbr.notMem_edgeSide (Finset.mem_coe.mp hy))
        let f : Sym2 V := d.edge
        have hf_edges : f ∈ q.edges := List.mem_map_of_mem hdq
        have hfB : f ∈ B.1.1 := by
          have hmem : f ∈ (treeGraph G B.1).edgeSet := q.edges_subset_edgeSet hf_edges
          rwa [edgeSet_treeGraph, Finset.mem_coe] at hmem
        have hcr : f.Crosses ((treeGraph G A.1).edgeSide x y) :=
          Sym2.crosses_mk_iff.mpr (Or.inl ⟨hd1, hd2⟩)
        have hfA : f ∉ A.1.1 := by
          intro hfA'
          have hmem : f ∈ (treeGraph G A.1).edgeSet := by
            rw [edgeSet_treeGraph]; exact Finset.mem_coe.mpr hfA'
          have hfeq : f = s(x, y) :=
            ((isTree_treeGraph G A.1).mem_and_crosses_edgeSide_iff_eq hadjA hmem).mp hcr
          exact heB (hfeq ▸ hfB)
        have hA1_tree :
            G.IsSpanningTree (((A.1.1 \ {s(x, y)}) ∪ {f} : Finset (Sym2 V)) : Set _) :=
          A.1.2.sdiff_singleton_union_singleton_of_crosses_edgeSide heA (B.1.2.1 hfB) hfA hcr
        let A₁ : SpanningTree G := ⟨(A.1.1 \ {s(x, y)}) ∪ {f}, hA1_tree⟩
        have hFA₁ : F ⊆ A₁.1 := by
          intro g hgF
          have hgA : g ∈ A.1.1 := A.2 hgF
          have hg_ne : g ≠ s(x, y) := fun h ↦ heNotF (h ▸ hgF)
          simp [A₁, hgA, hg_ne]
        have hadj_ind : ((stateGraph G).induce (treesContaining G F)).Adj A ⟨A₁, hFA₁⟩ :=
          stateGraph_adj_of_sdiff_union G heA hfA rfl
        have hsdiff_eq : A₁.1 \ B.1.1 = (A.1.1 \ B.1.1).erase s(x, y) := by
          ext g
          simp only [A₁, Finset.mem_sdiff, Finset.mem_union, Finset.mem_singleton, Finset.mem_erase]
          constructor
          · rintro ⟨(⟨hgA, hgne⟩ | rfl), hgB⟩
            · exact ⟨hgne, hgA, hgB⟩
            · exact False.elim (hgB hfB)
          · rintro ⟨hgne, hgA, hgB⟩
            exact ⟨Or.inl ⟨hgA, hgne⟩, hgB⟩
        have hcard₁ : (A₁.1 \ B.1.1).card = k := by
          rw [hsdiff_eq, Finset.card_erase_of_mem heAB, hcard]; rfl
        obtain ⟨w_rest, hw_rest⟩ := ih ⟨A₁, hFA₁⟩ B hcard₁
        exact ⟨Walk.cons hadj_ind w_rest, by simp [hw_rest]⟩
  obtain ⟨w, hw_len⟩ := hex (S.1.1 \ T.1.1).card S T rfl
  have hsub : (S.1.1 \ T.1.1).card ≤ S.1.1.card := Finset.card_le_card Finset.sdiff_subset
  have hScard : S.1.1.card + 1 = Fintype.card V := S.1.2.card_add_one
  exact ⟨w, hw_len, by omega⟩

/-- **Preconnectedness of forest fibers**: for any edge set `F`,
the induced subgraph of `stateGraph G` on `treesContaining G F` is preconnected. -/
theorem preconnected_stateGraph_induce_treesContaining [Finite V] (F : Finset (Sym2 V)) :
    ((stateGraph G).induce (treesContaining G F)).Preconnected := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  intro S T
  obtain ⟨w, -, -⟩ := exists_walk_stateGraph_induce_treesContaining G F S T
  exact w.reachable

/-- **Connected fibers**:
for a finite connected graph `G` and any forest `F ⊆ G.edgeSet`, the induced subgraph
`stateGraph G` on `treesContaining G F` is connected. -/
theorem connected_stateGraph_induce_treesContaining [Finite V] (hconn : G.Connected)
    {F : Finset (Sym2 V)} (hFG : (F : Set (Sym2 V)) ⊆ G.edgeSet)
    (hF : (fromEdgeSet (F : Set (Sym2 V))).IsAcyclic) :
    ((stateGraph G).induce (treesContaining G F)).Connected := by
  obtain ⟨T, hFT⟩ := exists_spanningTree_superset_of_isAcyclic G hconn hFG hF
  have : Nonempty ↥(treesContaining G F) := ⟨⟨T, hFT⟩⟩
  exact ⟨preconnected_stateGraph_induce_treesContaining G F⟩

end StateGraphDefs

/-! ### 2. Lifting Polytope Edges to State Graph Adjacency -/

section EdgeLifting

variable {V : Type*} (G : SimpleGraph V)

/-- A skew-symmetric edge-weight function `X : V → V → ℝ` supported on edges of `G`. -/
def IsSkewFlow (X : V → V → ℝ) : Prop :=
  (∀ u v : V, X u v = -X v u) ∧ (∀ u v : V, ¬ G.Adj u v → X u v = 0)

/-- The nonnegative dart flow `max (X u v) 0` induced by a skew-symmetric function `X`. -/
def posDartFlow (X : V → V → ℝ) (e : G.Dart) : ℝ :=
  max (X e.fst e.snd) 0

/-- Evaluation of `posDartFlow`. -/
@[simp]
theorem posDartFlow_apply (X : V → V → ℝ) (e : G.Dart) :
    posDartFlow G X e = max (X e.fst e.snd) 0 :=
  rfl

private lemma posDartFlow_nonneg (X : V → V → ℝ) (e : G.Dart) :
    0 ≤ posDartFlow G X e :=
  le_max_right _ _

private lemma posDartFlow_sub_symm {X : V → V → ℝ} (hX : IsSkewFlow G X) (e : G.Dart) :
    posDartFlow G X e - posDartFlow G X e.symm = X e.fst e.snd := by
  change max (X e.fst e.snd) 0 - max (X e.snd e.fst) 0 = X e.fst e.snd
  rw [hX.1 e.snd e.fst]
  rcases le_total 0 (X e.fst e.snd) with hs | hs
  · rw [max_eq_left hs, max_eq_right (neg_nonpos.mpr hs), sub_zero]
  · rw [max_eq_right hs, max_eq_left (neg_nonneg.mpr hs), zero_sub, neg_neg]

private lemma posDartFlow_eq_zero_or_symm_eq_zero {X : V → V → ℝ} (hX : IsSkewFlow G X)
    (e : G.Dart) :
    posDartFlow G X e = 0 ∨ posDartFlow G X e.symm = 0 := by
  change max (X e.fst e.snd) 0 = 0 ∨ max (X e.snd e.fst) 0 = 0
  rw [hX.1 e.snd e.fst]
  rcases le_total 0 (X e.fst e.snd) with hs | hs
  · right; exact max_eq_right (neg_nonpos.mpr hs)
  · left; exact max_eq_right hs

/-- Net signed flow `K(u, v) - K(v, u)` induced by a dart vector `K : G.Dart → ℝ`. -/
noncomputable def netDartFlow (K : G.Dart → ℝ) (u v : V) : ℝ := by
  classical
  exact if h : G.Adj u v then K ⟨(u, v), h⟩ - K ⟨(v, u), h.symm⟩ else 0

/-- Evaluation of `netDartFlow`. -/
@[simp]
theorem netDartFlow_apply [DecidableRel G.Adj] (K : G.Dart → ℝ) (u v : V) :
    netDartFlow G K u v = if h : G.Adj u v then K ⟨(u, v), h⟩ - K ⟨(v, u), h.symm⟩ else 0 := by
  classical
  unfold netDartFlow
  congr!

private lemma isSkewFlow_netDartFlow (K : G.Dart → ℝ) : IsSkewFlow G (netDartFlow G K) := by
  classical
  refine ⟨fun u v ↦ ?_, fun u v h ↦ dite_eq_right fun hadj ↦ False.elim (h hadj)⟩
  by_cases h : G.Adj u v
  · simp [netDartFlow_apply, dite_eq_left h, dite_eq_left h.symm]
  · have h' : ¬ G.Adj v u := fun hvu ↦ h hvu.symm
    simp [netDartFlow_apply, dite_eq_right fun hadj ↦ False.elim (h hadj),
      dite_eq_right fun hadj ↦ False.elim (h' hadj)]

private lemma sum_netDartFlow_eq_biOrientedIncidence [Fintype V]
    (K : G.Dart → ℝ) (v : V) :
    ∑ w : V, netDartFlow G K v w = biOrientedIncidence G K v := by
  classical
  let _ : Fintype G.Dart := finDart G
  rw [biOrientedIncidence_apply]
  let pair : V → Finset G.Dart := fun w ↦
    if h : G.Adj v w then {⟨(v, w), h⟩, ⟨(w, v), h.symm⟩} else ∅
  have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset V) pair := by
    intro w₁ _ w₂ _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro d hd₁ hd₂
    by_cases h₁ : G.Adj v w₁ <;> by_cases h₂ : G.Adj v w₂
    · simp only [pair, dite_eq_left h₁, dite_eq_left h₂, Finset.mem_insert,
        Finset.mem_singleton] at hd₁ hd₂
      have hvne₁ : v ≠ w₁ := G.ne_of_adj h₁
      have hvne₂ : v ≠ w₂ := G.ne_of_adj h₂
      rcases hd₁ with rfl | rfl <;> rcases hd₂ with h | h
      · exact hne (congrArg (fun x : G.Dart ↦ x.snd) h)
      · exact hvne₂ (congrArg (fun x : G.Dart ↦ x.fst) h)
      · exact hvne₁ (congrArg (fun x : G.Dart ↦ x.fst) h).symm
      · exact hne (congrArg (fun x : G.Dart ↦ x.fst) h)
    · simp [pair, dite_eq_right fun h ↦ False.elim (h₂ h)] at hd₂
    · simp [pair, dite_eq_right fun h ↦ False.elim (h₁ h)] at hd₁
    · simp [pair, dite_eq_right fun h ↦ False.elim (h₁ h)] at hd₁
  let S : Finset G.Dart := Finset.univ.biUnion pair
  have hsub :
      ∑ e : G.Dart, (if e.fst = v then (1 : ℝ) else if e.snd = v then -1 else 0) * K e =
      ∑ e ∈ S, (if e.fst = v then (1 : ℝ) else if e.snd = v then -1 else 0) * K e := by
    symm
    refine Finset.sum_subset (Finset.subset_univ _) fun e _ he ↦ ?_
    by_cases h1 : e.fst = v
    · exfalso; apply he
      refine Finset.mem_biUnion.mpr ⟨e.snd, Finset.mem_univ _, ?_⟩
      have hadj : G.Adj v e.snd := h1 ▸ e.adj
      simp only [pair, dite_eq_left hadj, Finset.mem_insert, Finset.mem_singleton]
      left; cases e; cases h1; rfl
    · by_cases h2 : e.snd = v
      · exfalso; apply he
        refine Finset.mem_biUnion.mpr ⟨e.fst, Finset.mem_univ _, ?_⟩
        have hadj : G.Adj v e.fst := (h2 ▸ e.adj).symm
        simp only [pair, dite_eq_left hadj, Finset.mem_insert, Finset.mem_singleton]
        right; cases e; cases h2; rfl
      · simp [h1, h2]
  rw [hsub, Finset.sum_biUnion hdisj]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  by_cases h : G.Adj v w
  · simp only [pair, dite_eq_left h]
    have hne_d : (⟨(v, w), h⟩ : G.Dart) ≠ ⟨(w, v), h.symm⟩ := fun eq ↦
      G.ne_of_adj h (congrArg (fun d : G.Dart ↦ d.fst) eq)
    rw [Finset.sum_pair hne_d]
    have hvw_ne : v ≠ w := G.ne_of_adj h
    simp only [netDartFlow_apply, dite_eq_left h, ite_true, Ne.symm hvw_ne, ite_false,
      one_mul, neg_one_mul]
    ring
  · simp [pair, dite_eq_right fun ha ↦ False.elim (h ha), netDartFlow_apply]

private lemma netDartFlow_posDartFlow {X : V → V → ℝ} (hX : IsSkewFlow G X) :
    netDartFlow G (posDartFlow G X) = X := by
  classical
  ext u v
  by_cases h : G.Adj u v
  · simp only [netDartFlow_apply, dite_eq_left h]
    have hsym_eq : (⟨(v, u), h.symm⟩ : G.Dart) = (⟨(u, v), h⟩ : G.Dart).symm := rfl
    rw [hsym_eq, posDartFlow_sub_symm G hX ⟨(u, v), h⟩]
  · simp [netDartFlow_apply, dite_eq_right fun ha ↦ False.elim (h ha), hX.2 u v h]

private lemma biOrientedIncidence_posDartFlow [Fintype V] {X : V → V → ℝ}
    (hX : IsSkewFlow G X) (v : V) :
    biOrientedIncidence G (posDartFlow G X) v = ∑ w : V, X v w := by
  rw [← sum_netDartFlow_eq_biOrientedIncidence G (posDartFlow G X) v, netDartFlow_posDartFlow G hX]

/-- Recovering `canonicalTreeFlow G μ ν T` from its skew-symmetric net edge flow. -/
theorem posDartFlow_netDartFlow_canonicalTreeFlow [Fintype V] {μ ν : V → ℝ}
    (hμ : IsWeightVec μ) (hν : IsWeightVec ν) (T : SpanningTree G) :
    posDartFlow G (netDartFlow G (canonicalTreeFlow G μ ν T)) = canonicalTreeFlow G μ ν T := by
  classical
  ext e
  simp only [posDartFlow_apply, netDartFlow_apply, dite_eq_left e.adj]
  have hsym_eq : (⟨(e.snd, e.fst), e.adj.symm⟩ : G.Dart) = e.symm := by cases e; rfl
  rw [hsym_eq]
  by_cases heT : s(e.fst, e.snd) ∈ T.1
  · rw [canonicalTreeFlow_sub_symm G hμ hν T e heT, canonicalTreeFlow_apply_of_mem G heT]
  · have heT' : s(e.symm.fst, e.symm.snd) ∉ T.1 := by simpa [Sym2.eq_swap] using heT
    rw [canonicalTreeFlow_apply_of_notMem G heT, canonicalTreeFlow_apply_of_notMem G heT',
      sub_zero, max_eq_right le_rfl]

/-- Undirected support edges `{s(u, v) | X u v ≠ 0}` of a skew-symmetric flow `X`. -/
noncomputable def skewSupportEdges [Fintype V] (X : V → V → ℝ) : Finset (Sym2 V) := by
  classical
  exact (Finset.univ.filter (fun p : V × V ↦ X p.1 p.2 ≠ 0)).image (fun p ↦ s(p.1, p.2))

private lemma mem_skewSupportEdges_iff [Fintype V] {X : V → V → ℝ} {e : Sym2 V} :
    e ∈ skewSupportEdges X ↔ ∃ u v : V, X u v ≠ 0 ∧ s(u, v) = e := by
  classical
  simp [skewSupportEdges]

private lemma skewSupportEdges_subset_edgeSet [Fintype V] {X : V → V → ℝ} (hX : IsSkewFlow G X) :
    (skewSupportEdges X : Set (Sym2 V)) ⊆ G.edgeSet := by
  intro e he
  obtain ⟨u, v, huv, rfl⟩ := (mem_skewSupportEdges_iff).mp (Finset.mem_coe.mp he)
  exact G.mem_edgeSet.mpr (by_contra fun hn ↦ huv (hX.2 u v hn))

/-- The undirected support of `netDartFlow G (canonicalTreeFlow G μ ν T)` coincides with
`flowSupportEdges G (canonicalTreeFlow G μ ν T)`. -/
theorem skewSupportEdges_netDartFlow_canonicalTreeFlow [Fintype V] {μ ν : V → ℝ}
    (hμ : IsWeightVec μ) (hν : IsWeightVec ν) (T : SpanningTree G) :
    skewSupportEdges (netDartFlow G (canonicalTreeFlow G μ ν T)) =
      flowSupportEdges G (canonicalTreeFlow G μ ν T) := by
  classical
  ext e
  rw [mem_skewSupportEdges_iff, mem_flowSupportEdges_iff]
  constructor
  · rintro ⟨u, v, huv, rfl⟩
    by_cases hadj : G.Adj u v
    · simp only [netDartFlow_apply, dite_eq_left hadj] at huv
      let d : G.Dart := ⟨(u, v), hadj⟩
      have hsym_eq : (⟨(v, u), hadj.symm⟩ : G.Dart) = d.symm := rfl
      rw [hsym_eq] at huv
      by_cases hdpos : 0 < canonicalTreeFlow G μ ν T d
      · exact ⟨d, hdpos, rfl⟩
      · have hd0 : canonicalTreeFlow G μ ν T d = 0 :=
          le_antisymm (not_lt.mp hdpos) (canonicalTreeFlow_nonneg G μ ν T d)
        rw [hd0, zero_sub, neg_ne_zero] at huv
        refine ⟨d.symm, lt_of_le_of_ne (canonicalTreeFlow_nonneg G μ ν T d.symm)
          (Ne.symm huv), ?_⟩
        exact Sym2.eq_swap
    · exact False.elim
        (huv (by simp [netDartFlow_apply, dite_eq_right fun h ↦ False.elim (hadj h)]))
  · rintro ⟨d, hdpos, rfl⟩
    refine ⟨d.fst, d.snd, ?_, rfl⟩
    simp only [netDartFlow_apply, dite_eq_left d.adj]
    have hsym_eq : (⟨(d.snd, d.fst), d.adj.symm⟩ : G.Dart) = d.symm := by cases d; rfl
    rw [hsym_eq]
    by_cases heT : s(d.fst, d.snd) ∈ T.1
    · have hadd := canonicalTreeFlow_add_symm G hμ hν T d heT
      have hsub := canonicalTreeFlow_sub_symm G hμ hν T d heT
      rcases le_total 0 (∑ z ∈ (treeGraph G T).edgeSide d.fst d.snd, (μ z - ν z)) with hs | hs
      · rw [abs_of_nonneg hs] at hadd; linarith
      · rw [abs_of_nonpos hs] at hadd; linarith
    · rw [canonicalTreeFlow_apply_of_notMem G heT] at hdpos
      exact False.elim (lt_irrefl 0 hdpos)

private lemma posDartFlow_mem_flowPolytope_of_isAcyclic [Fintype V] (hconn : G.Connected)
    {μ ν : V → ℝ}
    {X : V → V → ℝ} (hX : IsSkewFlow G X)
    (hcons : ∀ v : V, ∑ w : V, X v w = μ v - ν v)
    (hacyc : (fromEdgeSet (skewSupportEdges X : Set (Sym2 V))).IsAcyclic) :
    posDartFlow G X ∈ flowPolytope G μ ν := by
  let _ : Fintype G.Dart := finDart G
  obtain ⟨T, hFT⟩ := exists_spanningTree_superset_of_isAcyclic G hconn
    (skewSupportEdges_subset_edgeSet G hX) hacyc
  have hfeas : IsFeasibleFlow G μ ν (posDartFlow G X) := by
    refine ⟨posDartFlow_nonneg G X, ?_⟩
    ext v
    rw [biOrientedIncidence_posDartFlow G hX v, hcons v, Pi.sub_apply]
  have hsupp : ∀ e : G.Dart, posDartFlow G X e ≠ 0 → s(e.fst, e.snd) ∈ T.1 := by
    intro e hnz
    refine hFT (mem_skewSupportEdges_iff.mpr ⟨e.fst, e.snd, ?_, rfl⟩)
    intro hX0
    apply hnz
    simp [posDartFlow_apply, hX0]
  have heq : posDartFlow G X = canonicalTreeFlow G μ ν T :=
    eq_canonicalTreeFlow_of_isFeasibleFlow_of_support_subset G hfeas hsupp
      (posDartFlow_eq_zero_or_symm_eq_zero G hX)
  rw [heq]
  exact canonicalTreeFlow_mem_flowPolytope G μ ν T

private noncomputable def walkCirculation {u : V} (p : G.Walk u u) (a b : V) : ℝ := by
  classical
  exact (if ∃ d ∈ p.darts, d.fst = a ∧ d.snd = b then (1 : ℝ) else 0) -
    (if ∃ d ∈ p.darts, d.fst = b ∧ d.snd = a then 1 else 0)

private lemma isSkewFlow_walkCirculation {u : V} (p : G.Walk u u) :
    IsSkewFlow G (walkCirculation G p) := by
  classical
  refine ⟨fun a b ↦ by simp [walkCirculation], fun a b h ↦ ?_⟩
  have hn1 : ¬ ∃ d ∈ p.darts, d.fst = a ∧ d.snd = b := by
    rintro ⟨d, _, rfl, rfl⟩; exact h d.adj
  have hn2 : ¬ ∃ d ∈ p.darts, d.fst = b ∧ d.snd = a := by
    rintro ⟨d, _, rfl, rfl⟩; exact h d.adj.symm
  simp [walkCirculation, hn1, hn2]

private lemma walkCirculation_of_mem_darts {u : V} {p : G.Walk u u} (hp : p.IsCycle)
    {d : G.Dart} (hd : d ∈ p.darts) :
    walkCirculation G p d.fst d.snd = 1 := by
  classical
  have h1 : ∃ d' ∈ p.darts, d'.fst = d.fst ∧ d'.snd = d.snd := ⟨d, hd, rfl, rfl⟩
  have h2 : ¬ ∃ d' ∈ p.darts, d'.fst = d.snd ∧ d'.snd = d.fst := by
    rintro ⟨d', hd', hfst, hsnd⟩
    have hedge_eq : d'.edge = d.edge := by
      change s(d'.fst, d'.snd) = s(d.fst, d.snd)
      rw [hfst, hsnd, Sym2.eq_swap]
    have hd_ne : d' ≠ d := fun h ↦ G.ne_of_adj d.adj (by rw [← hfst, h])
    obtain ⟨l₁, l₂, hsplit⟩ := List.append_of_mem hd
    have hmem_other : d' ∈ l₁ ++ l₂ := by
      rw [hsplit, List.mem_append, List.mem_cons] at hd'
      rcases hd' with h | rfl | h
      · exact List.mem_append_left _ h
      · exact False.elim (hd_ne rfl)
      · exact List.mem_append_right _ h
    have hedges_nodup : ((l₁ ++ d :: l₂).map Dart.edge).Nodup := by
      have heq : (l₁ ++ d :: l₂).map Dart.edge = p.edges := by rw [← hsplit]; rfl
      rw [heq]; exact hp.isTrail.edges_nodup
    rw [List.map_append, List.map_cons, List.nodup_append] at hedges_nodup
    rcases hedges_nodup with ⟨hl₁, hl₂, hdisj⟩
    rw [List.nodup_cons] at hl₂
    rw [List.mem_append] at hmem_other
    rcases hmem_other with hl | hl
    · exact hdisj d'.edge (List.mem_map_of_mem hl) d.edge List.mem_cons_self hedge_eq
    · exact hl₂.1 (hedge_eq ▸ List.mem_map_of_mem hl)
  simp [walkCirculation, h1, h2]

private lemma walkCirculation_eq_zero_of_notMem_edges {u : V} (p : G.Walk u u)
    {a b : V} (hab : s(a, b) ∉ p.edges) :
    walkCirculation G p a b = 0 := by
  classical
  have hn1 : ¬ ∃ d ∈ p.darts, d.fst = a ∧ d.snd = b := by
    rintro ⟨d, hd, rfl, rfl⟩
    exact hab (List.mem_map_of_mem hd)
  have hn2 : ¬ ∃ d ∈ p.darts, d.fst = b ∧ d.snd = a := by
    rintro ⟨d, hd, rfl, rfl⟩
    have hm : s(d.fst, d.snd) ∈ p.edges := List.mem_map_of_mem hd
    rw [Sym2.eq_swap] at hm
    exact hab hm
  simp [walkCirculation, hn1, hn2]

private lemma sum_walk_darts_indicator [DecidableEq V] {a b v : V} (q : G.Walk a b) :
    (q.darts.map fun d : G.Dart ↦
      (if d.fst = v then (1 : ℝ) else 0) - (if d.snd = v then 1 else 0)).sum =
      (if a = v then (1 : ℝ) else 0) - (if b = v then 1 else 0) := by
  induction q with
  | nil => simp
  | @cons x y z hxy r ih =>
    simp only [Walk.darts_cons, List.map_cons, List.sum_cons, ih]
    ring

private lemma sum_walkCirculation_eq_zero [Fintype V] {u : V} {p : G.Walk u u} (hp : p.IsCycle)
    (v : V) :
    ∑ w : V, walkCirculation G p v w = 0 := by
  classical
  have hnodup : p.darts.Nodup := hp.isTrail.edges_nodup.of_map Dart.edge
  have hterm : ∀ w : V, walkCirculation G p v w =
      ∑ d ∈ p.darts.toFinset,
        ((if d.fst = v ∧ d.snd = w then (1 : ℝ) else 0) -
          (if d.snd = v ∧ d.fst = w then 1 else 0)) := fun w ↦ by
    simp only [walkCirculation, Finset.sum_sub_distrib]
    congr 1
    · by_cases hex : ∃ d ∈ p.darts, d.fst = v ∧ d.snd = w
      · obtain ⟨d₀, hd₀, h1, h2⟩ := hex
        have hif : (if ∃ d ∈ p.darts, d.fst = v ∧ d.snd = w then (1 : ℝ) else 0) = 1 :=
          ite_eq_left_iff.mpr fun hn ↦ False.elim (hn ⟨d₀, hd₀, h1, h2⟩)
        rw [hif]
        symm
        refine (Finset.sum_eq_single d₀ (fun d _ hne ↦ ?_)
          (fun h ↦ False.elim (h (List.mem_toFinset.mpr hd₀)))).trans ?_
        · have hnot : ¬ (d.fst = v ∧ d.snd = w) := fun ⟨hf, hs⟩ ↦
            hne (Dart.ext d d₀ (Prod.ext (hf.trans h1.symm) (hs.trans h2.symm)))
          simp [hnot]
        · simp [h1, h2]
      · have hif : (if ∃ d ∈ p.darts, d.fst = v ∧ d.snd = w then (1 : ℝ) else 0) = 0 :=
          ite_eq_right_iff.mpr fun hm ↦ False.elim (hex hm)
        rw [hif]
        symm
        refine Finset.sum_eq_zero fun d hd ↦ ?_
        have hnot : ¬ (d.fst = v ∧ d.snd = w) := fun h ↦
          hex ⟨d, List.mem_toFinset.mp hd, h⟩
        simp [hnot]
    · by_cases hex : ∃ d ∈ p.darts, d.fst = w ∧ d.snd = v
      · obtain ⟨d₀, hd₀, h1, h2⟩ := hex
        have hif : (if ∃ d ∈ p.darts, d.fst = w ∧ d.snd = v then (1 : ℝ) else 0) = 1 :=
          ite_eq_left_iff.mpr fun hn ↦ False.elim (hn ⟨d₀, hd₀, h1, h2⟩)
        rw [hif]
        symm
        refine (Finset.sum_eq_single d₀ (fun d _ hne ↦ ?_)
          (fun h ↦ False.elim (h (List.mem_toFinset.mpr hd₀)))).trans ?_
        · have hnot : ¬ (d.snd = v ∧ d.fst = w) := fun ⟨hs, hf⟩ ↦
            hne (Dart.ext d d₀ (Prod.ext (hf.trans h1.symm) (hs.trans h2.symm)))
          simp [hnot]
        · simp [h1, h2]
      · have hif : (if ∃ d ∈ p.darts, d.fst = w ∧ d.snd = v then (1 : ℝ) else 0) = 0 :=
          ite_eq_right_iff.mpr fun hm ↦ False.elim (hex hm)
        rw [hif]
        symm
        refine Finset.sum_eq_zero fun d hd ↦ ?_
        have hnot : ¬ (d.snd = v ∧ d.fst = w) := fun ⟨hs, hf⟩ ↦
          hex ⟨d, List.mem_toFinset.mp hd, hf, hs⟩
        simp [hnot]
  simp_rw [hterm]
  rw [Finset.sum_comm]
  have hinner : ∀ d ∈ p.darts.toFinset,
      ∑ w : V, ((if d.fst = v ∧ d.snd = w then (1 : ℝ) else 0) -
        (if d.snd = v ∧ d.fst = w then 1 else 0)) =
      (if d.fst = v then (1 : ℝ) else 0) - (if d.snd = v then 1 else 0) := fun d _ ↦ by
    rw [Finset.sum_sub_distrib]
    congr 1
    · by_cases hf : d.fst = v
      · simp [hf]
      · simp [hf]
    · by_cases hs : d.snd = v
      · simp [hs]
      · simp [hs]
  rw [Finset.sum_congr rfl hinner, List.sum_toFinset _ hnodup]
  simpa using sum_walk_darts_indicator G p (v := v)

private lemma support_mapLe {H G' : SimpleGraph V} (hle : H ≤ G') {a b : V} (q : H.Walk a b) :
    (q.mapLe hle).support = q.support := by
  induction q with
  | nil => rfl
  | cons _ _ ih => simp [Walk.mapLe, ih]

private lemma edges_mapLe {H G' : SimpleGraph V} (hle : H ≤ G') {a b : V} (q : H.Walk a b) :
    (q.mapLe hle).edges = q.edges := by
  induction q with
  | nil => rfl
  | cons _ _ ih => simp [Walk.mapLe, ih]

private lemma isCycle_mapLe {H G' : SimpleGraph V} (hle : H ≤ G') {u : V} {q : H.Walk u u}
    (hq : q.IsCycle) : (q.mapLe hle).IsCycle := by
  rw [Walk.isCycle_def, Walk.isTrail_def] at hq ⊢
  refine ⟨?_, fun hnil ↦ hq.2.1 (by cases q <;> simp [Walk.mapLe] at hnil ⊢), ?_⟩
  · rw [edges_mapLe]; exact hq.1
  · rw [support_mapLe]; exact hq.2.2

/-- Any skew-symmetric flow `X` satisfying flow conservation `∑ w, X v w = μ v - ν v` and
having no strictly positive directed cycle induces a positive dart flow `posDartFlow G X` in
`flowPolytope G μ ν`. -/
theorem posDartFlow_mem_flowPolytope_of_no_directedCycle [Fintype V] (hconn : G.Connected)
    {μ ν : V → ℝ} (hμ : IsWeightVec μ) (hν : IsWeightVec ν) :
    ∀ (n : ℕ) {X : V → V → ℝ}, (skewSupportEdges X).card = n → IsSkewFlow G X →
      (∀ v : V, ∑ w : V, X v w = μ v - ν v) →
      (∀ (u : V) (p : G.Walk u u), p.IsCycle → ¬ ∀ d ∈ p.darts, 0 < X d.fst d.snd) →
      posDartFlow G X ∈ flowPolytope G μ ν
  | n, X, hcard, hX, hcons, hnodir => by
    classical
    by_cases hacyc : (fromEdgeSet (skewSupportEdges X : Set (Sym2 V))).IsAcyclic
    · exact posDartFlow_mem_flowPolytope_of_isAcyclic G hconn hX hcons hacyc
    · have hex_cyc : ∃ (u : V) (p : (fromEdgeSet (skewSupportEdges X : Set (Sym2 V))).Walk u u),
          p.IsCycle := by
        unfold SimpleGraph.IsAcyclic at hacyc
        push Not at hacyc
        exact hacyc
      obtain ⟨u, p₀, hp₀⟩ := hex_cyc
      have hle : fromEdgeSet (skewSupportEdges X : Set (Sym2 V)) ≤ G :=
        G.fromEdgeSet_le.mpr (Set.sdiff_subset.trans (skewSupportEdges_subset_edgeSet G hX))
      let p : G.Walk u u := p₀.mapLe hle
      have hp : p.IsCycle := isCycle_mapLe hle hp₀
      have hdart_nz : ∀ d ∈ p.darts, X d.fst d.snd ≠ 0 := by
        intro d hd
        have he_mem : s(d.fst, d.snd) ∈ p.edges := List.mem_map_of_mem hd
        have he_p0 : s(d.fst, d.snd) ∈ p₀.edges := by
          simpa [p, edges_mapLe] using he_mem
        have he_supp : s(d.fst, d.snd) ∈ skewSupportEdges X := by
          have hmem := p₀.edges_subset_edgeSet he_p0
          rw [edgeSet_fromEdgeSet] at hmem
          exact Finset.mem_coe.mp hmem.1
        obtain ⟨a, b, hab, heq⟩ := mem_skewSupportEdges_iff.mp he_supp
        rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hab
        · rw [hX.1]; exact neg_ne_zero.mpr hab
      let Dfin : Finset G.Dart := p.darts.toFinset
      let Dneg : Finset G.Dart := Dfin.filter (fun d ↦ X d.fst d.snd < 0)
      let Dpos : Finset G.Dart := Dfin.filter (fun d ↦ 0 < X d.fst d.snd)
      have hDneg_ne : Dneg.Nonempty := by
        by_contra hemp
        rw [Finset.not_nonempty_iff_eq_empty] at hemp
        refine hnodir u p hp fun d hd ↦ ?_
        have hnot : d ∉ Dneg := by simp [hemp]
        have hge : 0 ≤ X d.fst d.snd := not_lt.mp fun hlt ↦
          hnot (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hd, hlt⟩)
        exact lt_of_le_of_ne hge (Ne.symm (hdart_nz d hd))
      have hDpos_ne : Dpos.Nonempty := by
        by_contra hemp
        rw [Finset.not_nonempty_iff_eq_empty] at hemp
        refine hnodir u p.reverse hp.reverse fun d hd ↦ ?_
        rw [Walk.darts_reverse, List.mem_reverse, List.mem_map] at hd
        obtain ⟨d', hd', rfl⟩ := hd
        have hnot : d' ∉ Dpos := by simp [hemp]
        have hle0 : X d'.fst d'.snd ≤ 0 := not_lt.mp fun hgt ↦
          hnot (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hd', hgt⟩)
        have hlt0 : X d'.fst d'.snd < 0 := lt_of_le_of_ne hle0 (hdart_nz d' hd')
        change 0 < X d'.snd d'.fst
        rw [hX.1]; linarith
      let tPlus : ℝ := Dneg.inf' hDneg_ne (fun d ↦ -X d.fst d.snd)
      let tMinus : ℝ := Dpos.inf' hDpos_ne (fun d ↦ X d.fst d.snd)
      have htPlus_pos : 0 < tPlus := by
        rw [Finset.lt_inf'_iff]
        intro d hd
        have hlt := (Finset.mem_filter.mp hd).2
        linarith
      have htMinus_pos : 0 < tMinus := by
        rw [Finset.lt_inf'_iff]
        intro d hd
        exact (Finset.mem_filter.mp hd).2
      let Z := walkCirculation G p
      let XPlus : V → V → ℝ := fun a b ↦ X a b + tPlus * Z a b
      let XMinus : V → V → ℝ := fun a b ↦ X a b - tMinus * Z a b
      have hZ_skew : IsSkewFlow G Z := isSkewFlow_walkCirculation G p
      have hZ_sum : ∀ v : V, ∑ w : V, Z v w = 0 := sum_walkCirculation_eq_zero G hp
      have hZ_dart : ∀ d ∈ p.darts, Z d.fst d.snd = 1 :=
        fun d hd ↦ walkCirculation_of_mem_darts G hp hd
      have hZ_not : ∀ a b : V, s(a, b) ∉ p.edges → Z a b = 0 :=
        fun a b hab ↦ walkCirculation_eq_zero_of_notMem_edges G p hab
      have hXPlus_skew : IsSkewFlow G XPlus := ⟨fun a b ↦ by
        simp only [XPlus]; rw [hX.1 a b, hZ_skew.1 a b]; ring,
        fun a b h ↦ by simp only [XPlus]; rw [hX.2 a b h, hZ_skew.2 a b h]; ring⟩
      have hXMinus_skew : IsSkewFlow G XMinus := ⟨fun a b ↦ by
        simp only [XMinus]; rw [hX.1 a b, hZ_skew.1 a b]; ring,
        fun a b h ↦ by simp only [XMinus]; rw [hX.2 a b h, hZ_skew.2 a b h]; ring⟩
      have hXPlus_cons : ∀ v : V, ∑ w : V, XPlus v w = μ v - ν v := fun v ↦ by
        simp only [XPlus, Finset.sum_add_distrib, ← Finset.mul_sum]
        rw [hZ_sum v, mul_zero, add_zero, hcons v]
      have hXMinus_cons : ∀ v : V, ∑ w : V, XMinus v w = μ v - ν v := fun v ↦ by
        simp only [XMinus, Finset.sum_sub_distrib, ← Finset.mul_sum]
        rw [hZ_sum v, mul_zero, sub_zero, hcons v]
      have hsignPlus : ∀ a b : V, (0 < XPlus a b → 0 < X a b) ∧ (XPlus a b < 0 → X a b < 0) := by
        intro a b
        by_cases hab : s(a, b) ∈ p.edges
        · have hex_d : ∃ d ∈ p.darts, (d.fst = a ∧ d.snd = b) ∨ (d.fst = b ∧ d.snd = a) := by
            rw [Walk.edges, List.mem_map] at hab
            obtain ⟨d, hd, hdeq⟩ := hab
            rcases Sym2.eq_iff.mp hdeq with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · exact ⟨d, hd, Or.inl ⟨h1, h2⟩⟩
            · exact ⟨d, hd, Or.inr ⟨h1, h2⟩⟩
          obtain ⟨d, hd, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := hex_d
          · have hZd : Z d.fst d.snd = 1 := hZ_dart d hd
            simp only [XPlus, hZd, mul_one]
            constructor
            · intro hgt
              by_contra hle0
              have hlt : X d.fst d.snd < 0 := lt_of_le_of_ne (not_lt.mp hle0) (hdart_nz d hd)
              have hd_neg : d ∈ Dneg := Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hd, hlt⟩
              have ht_le : tPlus ≤ -X d.fst d.snd := Finset.inf'_le _ hd_neg
              linarith
            · intro hlt; linarith
          · have hZd : Z d.fst d.snd = 1 := hZ_dart d hd
            have hZd' : Z d.snd d.fst = -1 := by rw [hZ_skew.1, hZd]
            simp only [XPlus, hZd', mul_neg, mul_one]
            constructor
            · intro hgt; linarith
            · intro hlt
              by_contra hge0
              have hgt : 0 < X d.snd d.fst := lt_of_le_of_ne (not_lt.mp hge0)
                (fun h0 ↦ hdart_nz d hd (by rw [hX.1, ← h0, neg_zero]))
              have hlt_neg : X d.fst d.snd < 0 := by rw [hX.1]; linarith
              have hd_neg : d ∈ Dneg := Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hd, hlt_neg⟩
              have ht_le : tPlus ≤ -X d.fst d.snd := Finset.inf'_le _ hd_neg
              rw [hX.1] at ht_le
              linarith
        · have hZ0 : Z a b = 0 := hZ_not a b hab
          simp [XPlus, hZ0]
      have hsignMinus : ∀ a b : V, (0 < XMinus a b → 0 < X a b) ∧ (XMinus a b < 0 → X a b < 0) := by
        intro a b
        by_cases hab : s(a, b) ∈ p.edges
        · have hex_d : ∃ d ∈ p.darts, (d.fst = a ∧ d.snd = b) ∨ (d.fst = b ∧ d.snd = a) := by
            rw [Walk.edges, List.mem_map] at hab
            obtain ⟨d, hd, hdeq⟩ := hab
            rcases Sym2.eq_iff.mp hdeq with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · exact ⟨d, hd, Or.inl ⟨h1, h2⟩⟩
            · exact ⟨d, hd, Or.inr ⟨h1, h2⟩⟩
          obtain ⟨d, hd, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := hex_d
          · have hZd : Z d.fst d.snd = 1 := hZ_dart d hd
            simp only [XMinus, hZd, mul_one]
            constructor
            · intro hgt; linarith
            · intro hlt
              by_contra hge0
              have hgt : 0 < X d.fst d.snd :=
                lt_of_le_of_ne (not_lt.mp hge0) (Ne.symm (hdart_nz d hd))
              have hd_pos : d ∈ Dpos := Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hd, hgt⟩
              have ht_le : tMinus ≤ X d.fst d.snd := Finset.inf'_le _ hd_pos
              linarith
          · have hZd : Z d.fst d.snd = 1 := hZ_dart d hd
            have hZd' : Z d.snd d.fst = -1 := by rw [hZ_skew.1, hZd]
            simp only [XMinus, hZd', mul_neg, mul_one]
            constructor
            · intro hgt
              by_contra hle0
              have hlt : X d.snd d.fst < 0 := lt_of_le_of_ne (not_lt.mp hle0)
                (fun h0 ↦ hdart_nz d hd (by rw [hX.1, h0, neg_zero]))
              have hgt_pos : 0 < X d.fst d.snd := by rw [hX.1]; linarith
              have hd_pos : d ∈ Dpos := Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hd, hgt_pos⟩
              have ht_le : tMinus ≤ X d.fst d.snd := Finset.inf'_le _ hd_pos
              rw [hX.1] at ht_le
              linarith
            · intro hlt; linarith
        · have hZ0 : Z a b = 0 := hZ_not a b hab
          simp [XMinus, hZ0]
      have hsuppPlus : skewSupportEdges XPlus ⊂ skewSupportEdges X := by
        obtain ⟨d₁, hd₁_mem, hd₁_eq⟩ := Finset.exists_mem_eq_inf' hDneg_ne (fun d ↦ -X d.fst d.snd)
        have hd₁_dart : d₁ ∈ p.darts := List.mem_toFinset.mp (Finset.mem_filter.mp hd₁_mem).1
        refine Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩
        · intro e he
          obtain ⟨a, b, hab, rfl⟩ := mem_skewSupportEdges_iff.mp he
          refine mem_skewSupportEdges_iff.mpr ⟨a, b, fun hX0 ↦ hab ?_, rfl⟩
          have h1 : ¬ 0 < XPlus a b := fun hgt ↦ by linarith [(hsignPlus a b).1 hgt]
          have h2 : ¬ XPlus a b < 0 := fun hlt ↦ by linarith [(hsignPlus a b).2 hlt]
          linarith
        · intro heq
          have he₁ : s(d₁.fst, d₁.snd) ∈ skewSupportEdges XPlus := by
            rw [heq]
            exact mem_skewSupportEdges_iff.mpr ⟨d₁.fst, d₁.snd, hdart_nz d₁ hd₁_dart, rfl⟩
          obtain ⟨a, b, hab, hsym_eq⟩ := mem_skewSupportEdges_iff.mp he₁
          have hZ1 : Z d₁.fst d₁.snd = 1 := hZ_dart d₁ hd₁_dart
          have hzero1 : XPlus d₁.fst d₁.snd = 0 := by
            change X d₁.fst d₁.snd + tPlus * Z d₁.fst d₁.snd = 0
            rw [hZ1, mul_one]
            dsimp [tPlus]
            rw [hd₁_eq]
            ring
          rcases Sym2.eq_iff.mp hsym_eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact hab hzero1
          · exact hab (by rw [hXPlus_skew.1, hzero1, neg_zero])
      have hsuppMinus : skewSupportEdges XMinus ⊂ skewSupportEdges X := by
        obtain ⟨d₂, hd₂_mem, hd₂_eq⟩ := Finset.exists_mem_eq_inf' hDpos_ne (fun d ↦ X d.fst d.snd)
        have hd₂_dart : d₂ ∈ p.darts := List.mem_toFinset.mp (Finset.mem_filter.mp hd₂_mem).1
        refine Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩
        · intro e he
          obtain ⟨a, b, hab, rfl⟩ := mem_skewSupportEdges_iff.mp he
          refine mem_skewSupportEdges_iff.mpr ⟨a, b, fun hX0 ↦ hab ?_, rfl⟩
          have h1 : ¬ 0 < XMinus a b := fun hgt ↦ by linarith [(hsignMinus a b).1 hgt]
          have h2 : ¬ XMinus a b < 0 := fun hlt ↦ by linarith [(hsignMinus a b).2 hlt]
          linarith
        · intro heq
          have he₂ : s(d₂.fst, d₂.snd) ∈ skewSupportEdges XMinus := by
            rw [heq]
            exact mem_skewSupportEdges_iff.mpr ⟨d₂.fst, d₂.snd, hdart_nz d₂ hd₂_dart, rfl⟩
          obtain ⟨a, b, hab, hsym_eq⟩ := mem_skewSupportEdges_iff.mp he₂
          have hZ2 : Z d₂.fst d₂.snd = 1 := hZ_dart d₂ hd₂_dart
          have hzero2 : XMinus d₂.fst d₂.snd = 0 := by
            change X d₂.fst d₂.snd - tMinus * Z d₂.fst d₂.snd = 0
            rw [hZ2, mul_one]
            dsimp [tMinus]
            rw [hd₂_eq]
            ring
          rcases Sym2.eq_iff.mp hsym_eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact hab hzero2
          · exact hab (by rw [hXMinus_skew.1, hzero2, neg_zero])
      have hmemPlus : posDartFlow G XPlus ∈ flowPolytope G μ ν :=
        posDartFlow_mem_flowPolytope_of_no_directedCycle hconn hμ hν
          (skewSupportEdges XPlus).card rfl hXPlus_skew hXPlus_cons
          fun u' q hq hall ↦ hnodir u' q hq fun d hd ↦ (hsignPlus d.fst d.snd).1 (hall d hd)
      have hmemMinus : posDartFlow G XMinus ∈ flowPolytope G μ ν :=
        posDartFlow_mem_flowPolytope_of_no_directedCycle hconn hμ hν
          (skewSupportEdges XMinus).card rfl hXMinus_skew hXMinus_cons
          fun u' q hq hall ↦ hnodir u' q hq fun d hd ↦ (hsignMinus d.fst d.snd).1 (hall d hd)
      have hden : 0 < tPlus + tMinus := by linarith
      let α : ℝ := tMinus / (tPlus + tMinus)
      let β : ℝ := tPlus / (tPlus + tMinus)
      have hα_nn : 0 ≤ α := div_nonneg htMinus_pos.le hden.le
      have hβ_nn : 0 ≤ β := div_nonneg htPlus_pos.le hden.le
      have hαβ : α + β = 1 := by
        dsimp [α, β]; rw [← add_div, add_comm, div_self hden.ne']
      have hcombo : posDartFlow G X = α • posDartFlow G XPlus + β • posDartFlow G XMinus := by
        ext e
        simp only [posDartFlow, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        rcases le_total 0 (X e.fst e.snd) with hs | hs
        · have h1 : 0 ≤ XPlus e.fst e.snd := by
            by_contra hlt; push Not at hlt; linarith [(hsignPlus e.fst e.snd).2 hlt]
          have h2 : 0 ≤ XMinus e.fst e.snd := by
            by_contra hlt; push Not at hlt; linarith [(hsignMinus e.fst e.snd).2 hlt]
          rw [max_eq_left hs, max_eq_left h1, max_eq_left h2]
          dsimp [α, β, XPlus, XMinus]
          field_simp [hden.ne']
          ring
        · have h1 : XPlus e.fst e.snd ≤ 0 := by
            by_contra hgt; push Not at hgt; linarith [(hsignPlus e.fst e.snd).1 hgt]
          have h2 : XMinus e.fst e.snd ≤ 0 := by
            by_contra hgt; push Not at hgt; linarith [(hsignMinus e.fst e.snd).1 hgt]
          rw [max_eq_right hs, max_eq_right h1, max_eq_right h2]
          ring
      rw [hcombo]
      exact (convex_flowPolytope G μ ν) hmemPlus hmemMinus hα_nn hβ_nn hαβ
termination_by n => n
decreasing_by
  · rw [← hcard]; exact Finset.card_lt_card hsuppPlus
  · rw [← hcard]; exact Finset.card_lt_card hsuppMinus

end EdgeLifting

end Papers.arxiv_2608_14839


