module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Valentin Féray, Lucas Teyssier,
"The Aldous chain on cladograms mixes in order n^2 steps", arXiv:2609.16955 (v2),
https://arxiv.org/abs/2609.16955. Original paper copyright (c) 2026 Valentin Féray,
Lucas Teyssier, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2609_16955.AldousChain
import PaperLib.Combinatorics.SimpleGraph.RootedTree

/-!
# Edge Minor Split Sizes and One-Step Lipschitz Sensitivity on Cladograms

This module formalizes the edge minor split size `edgeMinorSplitSize` and the maximum minor split
statistic $S(x) = \max_{e \in E(x)} \min(|L_1(e)|, |L_2(e)|)$ (`maxMinorSplit`) on unrooted
cladograms, establishing $1 \le S(x) \le \lfloor n / 2 \rfloor$ and the $1$-Lipschitz bound
$|S(x) - S(y)| \le 1$ across every single-step transition of Aldous' Markov chain
(`[Aldous2000MixingCladograms, Section 2]`, cited in `main.tex`
lines 721–722 and 2363) under standard Lean axioms.

## Main declarations

- `graphSideLeaves`, `graphEdgeSplitSize`, `graphEdgeSplitSize_mapEdge`: leaves on either side of
  a tree edge and invariance of edge minor split size under leaf-fixing isomorphisms.
- `edgeMinorSplitSize`, `maxMinorSplit`, `one_le_edgeMinorSplitSize`, `edgeMinorSplitSize_le_half`,
  `one_le_maxMinorSplit`, `maxMinorSplit_le_half`: edge and maximum minor split statistics on
  cladograms and their range bounds $1 \le S(x) \le \lfloor |L| / 2 \rfloor$.
- `maxMinorSplit_insertLeaf_bounds`, `abs_sub_maxMinorSplit_le_one`: stability of $S(x)$ under
  leaf insertion and removal, and $1$-Lipschitz sensitivity across single Aldous transitions.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2609.16955v2`), Section 1.3
(lines 721–722) and Section 3.4 (line 2363), developing the split-size sensitivity ingredient for
the cited lower bound from `[Aldous2000MixingCladograms, Section 2]`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped BigOperators Finset Matrix Nat Topology
open Finset Filter PhylogeneticTree ProbabilityTheory SimpleGraph

namespace Papers.arxiv_2609_16955

/-! ### 1. Edge Minor Split Size and One-Step Lipschitz Sensitivity -/

section SplitSize

/-- Leaves of `G` strictly closer to `u` than to `v`. -/
noncomputable def graphSideLeaves {L : Finset ℕ}
    (G : SimpleGraph (CladogramVert L)) (u v : CladogramVert L) :
    Finset {a : ℕ // a ∈ L} := by
  classical
  exact Finset.univ.filter fun x ↦ G.dist (.inl x) u < G.dist (.inl x) v

private lemma mem_graphSideLeaves_iff {L : Finset ℕ}
    (G : SimpleGraph (CladogramVert L)) (u v : CladogramVert L) (x : {a : ℕ // a ∈ L}) :
    x ∈ graphSideLeaves G u v ↔ G.dist (.inl x) u < G.dist (.inl x) v := by
  classical
  simp [graphSideLeaves]

private lemma mem_graphSideLeaves_iff_notMem_uniquePath {L : Finset ℕ}
    {G : SimpleGraph (CladogramVert L)} (hT : G.IsTree) {u v : CladogramVert L}
    (hadj : G.Adj u v) (x : {a : ℕ // a ∈ L}) :
    x ∈ graphSideLeaves G u v ↔ v ∉ (hT.uniquePath u (.inl x)).support := by
  have hd : G.dist u v = 1 := dist_eq_one_iff_adj.mpr hadj
  have h1 : G.dist v (.inl x) = G.dist (.inl x) v := SimpleGraph.dist_comm
  have h2 : G.dist u (.inl x) = G.dist (.inl x) u := SimpleGraph.dist_comm
  rw [mem_graphSideLeaves_iff, ← hT.isAncestor_def, hT.isAncestor_iff_dist_add_dist_eq]
  simp only [hd, h1, h2]
  rcases hT.dist_eq_dist_add_one_of_adj (.inl x) hadj with h | h <;> omega

private lemma disjoint_graphSideLeaves {L : Finset ℕ}
    (G : SimpleGraph (CladogramVert L)) (u v : CladogramVert L) :
    Disjoint (graphSideLeaves G u v) (graphSideLeaves G v u) := by
  rw [Finset.disjoint_left]
  intro x h1 h2
  rw [mem_graphSideLeaves_iff] at h1 h2
  exact lt_asymm h1 h2

private lemma union_graphSideLeaves {L : Finset ℕ}
    {G : SimpleGraph (CladogramVert L)} (hT : G.IsTree) {u v : CladogramVert L}
    (hadj : G.Adj u v) :
    graphSideLeaves G u v ∪ graphSideLeaves G v u = Finset.univ := by
  ext x
  simp only [Finset.mem_union, mem_graphSideLeaves_iff, Finset.mem_univ, iff_true]
  rcases hT.dist_eq_dist_add_one_of_adj (.inl x) hadj with h | h <;> omega

private lemma card_graphSideLeaves_add_symm {L : Finset ℕ}
    {G : SimpleGraph (CladogramVert L)} (hT : G.IsTree) {u v : CladogramVert L}
    (hadj : G.Adj u v) :
    #(graphSideLeaves G u v) + #(graphSideLeaves G v u) = #L := by
  rw [← Finset.card_union_of_disjoint (disjoint_graphSideLeaves G u v),
    union_graphSideLeaves hT hadj, Finset.card_univ, Fintype.card_coe]

private lemma one_le_card_graphSideLeaves {L : Finset ℕ}
    {G : SimpleGraph (CladogramVert L)} (hG : IsCladogramGraph L G)
    {u v : CladogramVert L} (hadj : G.Adj u v) :
    1 ≤ #(graphSideLeaves G u v) := by
  classical
  by_contra! hlt
  have hemp : graphSideLeaves G u v = ∅ := Finset.card_eq_zero.mp (by omega)
  let S : Finset (CladogramVert L) :=
    Finset.univ.filter fun w : CladogramVert L ↦ G.dist w u < G.dist w v
  have huS : u ∈ S := by simp [S, dist_eq_one_iff_adj.mpr hadj]
  obtain ⟨w, hwS, hw_max⟩ := Finset.exists_max_image S (fun z ↦ G.dist v z) ⟨u, huS⟩
  have hw_lt : G.dist w u < G.dist w v := (Finset.mem_filter.mp hwS).2
  have hwv : w ≠ v := fun h ↦ by subst h; simp at hw_lt
  have hw_anc : hG.isTree.IsAncestor v u w := by
    rw [hG.isTree.isAncestor_iff_dist_add_dist_eq, dist_eq_one_iff_adj.mpr hadj.symm,
      G.dist_comm (u := v) (v := w), G.dist_comm (u := u) (v := w)]
    rcases hG.isTree.dist_eq_dist_add_one_of_adj w hadj with h | h <;> omega
  let p := hG.isTree.uniquePath v w
  have hp : p.IsPath := hG.isTree.uniquePath_isPath v w
  have hnil : ¬p.Nil := Walk.not_nil_of_ne (Ne.symm hwv)
  let z := p.penultimate
  have hzw : G.Adj z w := p.adj_penultimate hnil
  have hneigh : G.neighborSet w = {z} := by
    ext z'
    rw [mem_neighborSet, Set.mem_singleton_iff]
    refine ⟨fun hwz' ↦ ?_, fun h ↦ h ▸ hzw.symm⟩
    by_cases hz'_mem : z' ∈ p.support
    · exact hG.isTree.isAcyclic.eq_penultimate_of_adj_end hp hwz' hz'_mem
    · exfalso
      have hp' : (p.concat hwz').IsPath := hp.concat hz'_mem hwz'
      have hdist_z' : G.dist v z' = G.dist v w + 1 := by
        rw [← hG.isTree.uniquePath_length_eq_dist, ← hG.isTree.uniquePath_eq_of_isPath hp',
          Walk.length_concat, hG.isTree.uniquePath_length_eq_dist]
      have hz'_anc : hG.isTree.IsAncestor v u z' := by
        rw [hG.isTree.isAncestor_def, ← hG.isTree.uniquePath_eq_of_isPath hp',
          Walk.support_concat, List.mem_append]
        exact Or.inl hw_anc
      have hz'_S : z' ∈ S := by
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
        have hadd := hG.isTree.isAncestor_iff_dist_add_dist_eq.mp hz'_anc
        rw [dist_eq_one_iff_adj.mpr hadj.symm, G.dist_comm (u := v) (v := z'),
          G.dist_comm (u := u) (v := z')] at hadd
        omega
      have := hw_max z' hz'_S
      omega
  have hncard : (G.neighborSet w).ncard = 1 := by rw [hneigh, Set.ncard_singleton]
  cases w with
  | inl x =>
    have hx : x ∈ graphSideLeaves G u v := by
      rw [mem_graphSideLeaves_iff]; exact hw_lt
    rw [hemp] at hx
    exact absurd hx (Finset.notMem_empty x)
  | inr j =>
    rw [hG.ncard_neighborSet_inr j] at hncard
    omega

private lemma card_graphSideLeaves_leaf {L : Finset ℕ}
    {G : SimpleGraph (CladogramVert L)} (hG : IsCladogramGraph L G)
    {x : {a : ℕ // a ∈ L}} {v : CladogramVert L} (hadj : G.Adj (.inl x) v) :
    #(graphSideLeaves G (.inl x) v) = 1 := by
  have hset : graphSideLeaves G (.inl x) v = {x} := by
    ext y
    rw [mem_graphSideLeaves_iff_notMem_uniquePath hG.isTree hadj, Finset.mem_singleton]
    rcases eq_or_ne y x with rfl | hyx
    · simp [Ne.symm hadj.ne]
    · simp only [hyx, iff_false, not_not]
      let p := hG.isTree.uniquePath (.inl x) (.inl y)
      have hnil : ¬p.Nil := Walk.not_nil_of_ne (fun h ↦ hyx (Sum.inl.inj h).symm)
      cases hp : p with
      | nil => exact absurd (hp ▸ Walk.Nil.nil) hnil
      | @cons _ w _ hadj' q =>
        have hwv : w = v := by
          by_contra hwv
          have h2 : 1 < (G.neighborSet (.inl x)).ncard :=
            (Set.one_lt_ncard (Set.toFinite _)).mpr ⟨w, hadj', v, hadj, hwv⟩
          have := hG.ncard_neighborSet_inl x
          omega
        have hv_mem : v ∈ p.support := by
          rw [hp, Walk.support_cons, List.mem_cons]
          exact Or.inr (hwv ▸ Walk.start_mem_support q)
        exact hv_mem
  rw [hset, Finset.card_singleton]

/-- Minor split size of a concrete edge `e` of a cladogram graph `G`. -/
noncomputable def graphEdgeSplitSize {L : Finset ℕ}
    (G : SimpleGraph (CladogramVert L)) (e : G.edgeSet) : ℕ :=
  Sym2.lift ⟨fun u v ↦ min #(graphSideLeaves G u v) #(graphSideLeaves G v u),
    fun _ _ ↦ Nat.min_comm _ _⟩ e.1

private lemma graphEdgeSplitSize_mk {L : Finset ℕ}
    (G : SimpleGraph (CladogramVert L)) {u v : CladogramVert L} (h : s(u, v) ∈ G.edgeSet) :
    graphEdgeSplitSize G ⟨s(u, v), h⟩ =
      min #(graphSideLeaves G u v) #(graphSideLeaves G v u) := rfl

private lemma graphSideLeaves_mapEdge {L : Finset ℕ}
    {G₁ G₂ : SimpleGraph (CladogramVert L)} (iso : LeafFixingIso G₁ G₂)
    (u v : CladogramVert L) :
    graphSideLeaves G₂ (iso u) (iso v) = graphSideLeaves G₁ u v := by
  ext x
  simp only [mem_graphSideLeaves_iff]
  conv_lhs => rw [← iso.map_inl x]
  change G₂.dist (iso.1 (.inl x)) (iso.1 u) < G₂.dist (iso.1 (.inl x)) (iso.1 v) ↔ _
  rw [iso.1.dist_eq, iso.1.dist_eq]

/-- Invariance of `graphEdgeSplitSize` under leaf-fixing graph isomorphisms. -/
theorem graphEdgeSplitSize_mapEdge {L : Finset ℕ}
    {G₁ G₂ : SimpleGraph (CladogramVert L)} (iso : LeafFixingIso G₁ G₂) (e : G₁.edgeSet) :
    graphEdgeSplitSize G₂ (iso.mapEdge e) = graphEdgeSplitSize G₁ e := by
  rcases e with ⟨e₀, he₀⟩
  induction e₀ using Sym2.ind with
  | h u v =>
    have he₂ : s(iso u, iso v) ∈ G₂.edgeSet := (iso.map_adj_iff u v).mpr he₀
    have hmap : iso.mapEdge ⟨s(u, v), he₀⟩ = ⟨s(iso u, iso v), he₂⟩ := rfl
    rw [hmap, graphEdgeSplitSize_mk, graphEdgeSplitSize_mk,
      graphSideLeaves_mapEdge, graphSideLeaves_mapEdge]

/-- The minor split size of an edge `e` of a cladogram `X : Cladogram L`, defined as the
minimum of the two leaf-set cardinalities obtained by deleting `e` from any representative
of `X`. -/
noncomputable def edgeMinorSplitSize {L : Finset ℕ} (X : Cladogram L) (e : X.Edge) : ℕ :=
  Quotient.lift (s := Cladogram.edgeRepSetoid X)
    (fun p : Cladogram.EdgeRep X ↦ graphEdgeSplitSize p.1.1.1 p.1.2)
    (fun _ _ ⟨iso, hiso⟩ ↦ hiso ▸ (graphEdgeSplitSize_mapEdge iso _).symm) e

@[simp]
theorem edgeMinorSplitSize_edgeEquivOfMk {L : Finset ℕ}
    {G : SimpleGraph (CladogramVert L)} {hG : IsCladogramGraph L G}
    {X : Cladogram L} (h : Cladogram.mk G hG = X) (e : G.edgeSet) :
    edgeMinorSplitSize X (Cladogram.edgeEquivOfMk h e) = graphEdgeSplitSize G e := rfl

/-- The maximum minor split statistic $S(X) = \max_{e \in E(X)} \mathrm{split}(X, e)$ of a
cladogram `X : Cladogram L`. -/
noncomputable def maxMinorSplit {L : Finset ℕ} (X : Cladogram L) : ℕ :=
  Finset.univ.sup (edgeMinorSplitSize X)

/-- Definitional unfolding of `maxMinorSplit`. -/
theorem maxMinorSplit_def {L : Finset ℕ} (X : Cladogram L) :
    maxMinorSplit X = Finset.univ.sup (edgeMinorSplitSize X) := rfl

private lemma one_le_graphEdgeSplitSize {L : Finset ℕ}
    {G : SimpleGraph (CladogramVert L)} (hG : IsCladogramGraph L G) (e : G.edgeSet) :
    1 ≤ graphEdgeSplitSize G e := by
  rcases e with ⟨e₀, he₀⟩
  induction e₀ using Sym2.ind with
  | h u v =>
    rw [graphEdgeSplitSize_mk]
    exact le_min (one_le_card_graphSideLeaves hG he₀) (one_le_card_graphSideLeaves hG he₀.symm)

private lemma graphEdgeSplitSize_le_half {L : Finset ℕ}
    {G : SimpleGraph (CladogramVert L)} (hG : IsCladogramGraph L G) (e : G.edgeSet) :
    graphEdgeSplitSize G e ≤ #L / 2 := by
  rcases e with ⟨e₀, he₀⟩
  induction e₀ using Sym2.ind with
  | h u v =>
    rw [graphEdgeSplitSize_mk]
    have hadj : G.Adj u v := he₀
    have hsum := card_graphSideLeaves_add_symm hG.isTree hadj
    omega

/-- Every edge of a cladogram `X : Cladogram L` has minor split size at least `1`. -/
theorem one_le_edgeMinorSplitSize {L : Finset ℕ} (X : Cladogram L) (e : X.Edge) :
    1 ≤ edgeMinorSplitSize X e := by
  induction e using Quotient.ind with
  | _ p => exact one_le_graphEdgeSplitSize p.1.1.2 p.1.2

/-- Every edge of a cladogram `X : Cladogram L` has minor split size at most `#L / 2`. -/
theorem edgeMinorSplitSize_le_half {L : Finset ℕ} (X : Cladogram L) (e : X.Edge) :
    edgeMinorSplitSize X e ≤ #L / 2 := by
  induction e using Quotient.ind with
  | _ p => exact graphEdgeSplitSize_le_half p.1.1.2 p.1.2

/-- For `#L ≥ 2`, `1 ≤ maxMinorSplit X`. -/
theorem one_le_maxMinorSplit {L : Finset ℕ} (hL : 2 ≤ #L) (X : Cladogram L) :
    1 ≤ maxMinorSplit X := by
  have hcard : 0 < Fintype.card X.Edge := by rw [Cladogram.card_edge]; omega
  obtain ⟨e⟩ := Fintype.card_pos_iff.mp hcard
  exact (one_le_edgeMinorSplitSize X e).trans
    (Finset.le_sup (f := edgeMinorSplitSize X) (Finset.mem_univ e))

/-- For every cladogram `X : Cladogram L`, `maxMinorSplit X ≤ #L / 2`. -/
theorem maxMinorSplit_le_half {L : Finset ℕ} (X : Cladogram L) :
    maxMinorSplit X ≤ #L / 2 :=
  Finset.sup_le fun e _ ↦ edgeMinorSplitSize_le_half X e

private noncomputable def liftAuxWalk {V : Type*} {G' : SimpleGraph V} (e₀ : G'.edgeSet) :
    ∀ {u v : V}, G'.Walk u v → (insertLeafAux G' e₀).Walk (.inl u) (.inl v)
  | _, _, .nil => .nil
  | u, _, @Walk.cons _ _ _ w _ hadj q => by
    classical
    exact if h : s(u, w) = e₀.1 then
      Walk.cons (show (insertLeafAux G' e₀).Adj (.inl u) (.inr false) from
        ⟨rfl, h ▸ Sym2.mem_mk_left u w⟩)
        (Walk.cons (show (insertLeafAux G' e₀).Adj (.inr false) (.inl w) from
          ⟨rfl, h ▸ Sym2.mem_mk_right u w⟩) (liftAuxWalk e₀ q))
    else
      Walk.cons (show (insertLeafAux G' e₀).Adj (.inl u) (.inl w) from ⟨hadj, h⟩)
        (liftAuxWalk e₀ q)

private lemma mem_support_liftAuxWalk_inl {V : Type*} {G' : SimpleGraph V} (e₀ : G'.edgeSet) :
    ∀ {u v : V} (p : G'.Walk u v) (z : V),
      (.inl z : V ⊕ Bool) ∈ (liftAuxWalk e₀ p).support ↔ z ∈ p.support
  | _, _, .nil, z => by simp [liftAuxWalk]
  | u, _, @Walk.cons _ _ _ w _ hadj q, z => by
    classical
    simp only [liftAuxWalk]
    split_ifs with h
    · simp [mem_support_liftAuxWalk_inl e₀ q z]
    · simp [mem_support_liftAuxWalk_inl e₀ q z]

private lemma mem_support_liftAuxWalk_inr_false {V : Type*} {G' : SimpleGraph V} (e₀ : G'.edgeSet) :
    ∀ {u v : V} (p : G'.Walk u v),
      (.inr false : V ⊕ Bool) ∈ (liftAuxWalk e₀ p).support ↔ e₀.1 ∈ p.edges
  | _, _, .nil => by simp [liftAuxWalk]
  | u, _, @Walk.cons _ _ _ w _ hadj q => by
    classical
    simp only [liftAuxWalk]
    split_ifs with h
    · simp [h]
    · simp [Ne.symm h, mem_support_liftAuxWalk_inr_false e₀ q]

private lemma isPath_liftAuxWalk {V : Type*} {G' : SimpleGraph V} (e₀ : G'.edgeSet) :
    ∀ {u v : V} {p : G'.Walk u v}, p.IsPath → (liftAuxWalk e₀ p).IsPath
  | _, _, .nil, _ => by simp [liftAuxWalk]
  | u, _, @Walk.cons _ _ _ w _ hadj q, hp => by
    classical
    rw [Walk.cons_isPath_iff] at hp
    simp only [liftAuxWalk]
    split_ifs with h
    · refine ((isPath_liftAuxWalk e₀ hp.1).cons ?_).cons ?_
      · rw [mem_support_liftAuxWalk_inr_false]
        intro he
        have hu_mem : u ∈ e₀.1 := h ▸ Sym2.mem_mk_left u w
        rcases he₀ : e₀.1 with ⟨a', b'⟩
        rw [he₀] at he hu_mem
        have hfst := Walk.fst_mem_support_of_mem_edges _ he
        have hsnd := Walk.snd_mem_support_of_mem_edges _ he
        rw [Sym2.mem_iff] at hu_mem
        rcases hu_mem with rfl | rfl
        · exact hp.2 hfst
        · exact hp.2 hsnd
      · simp [mem_support_liftAuxWalk_inl, hp.2]
    · exact (isPath_liftAuxWalk e₀ hp.1).cons (by simp [mem_support_liftAuxWalk_inl, hp.2])

/-- Inserting a single leaf onto any edge of a cladogram changes `maxMinorSplit` by at most `1`. -/
theorem maxMinorSplit_insertLeaf_bounds {L' : Finset ℕ} (hL' : 2 ≤ #L')
    (z : Cladogram L') {ℓ : ℕ} (hℓ : ℓ ∉ L') (e : z.Edge) :
    maxMinorSplit z ≤ maxMinorSplit (z.insertLeaf hℓ e) ∧
      maxMinorSplit (z.insertLeaf hℓ e) ≤ maxMinorSplit z + 1 := by
  classical
  induction z using Cladogram.ind with
  | h G' hG' =>
    obtain ⟨e₀, rfl⟩ := (Cladogram.edgeEquivOfMk (rfl : Cladogram.mk G' hG' = _)).surjective e
    rw [Cladogram.insertLeaf_edgeEquivOfMk]
    let G := insertLeafGraph G' hℓ e₀
    have hG : IsCladogramGraph (insert ℓ L') G := isCladogramGraph_insertLeafGraph hG' hℓ e₀
    let eqv := insertLeafVertEquiv (two_le_card_of_mem_edgeSet e₀) hℓ
    let iso : insertLeafAux G' e₀ ≃g G :=
      (Iso.comap eqv.symm (insertLeafAux G' e₀)).symm
    have hpath_inl : ∀ (w₁ w₂ : CladogramVert L'),
        hG.isTree.uniquePath (insertLeafOldVert hℓ w₁) (insertLeafOldVert hℓ w₂) =
          (liftAuxWalk e₀ (hG'.isTree.uniquePath w₁ w₂)).map iso.toHom := fun w₁ w₂ ↦ by
      symm
      exact hG.isTree.uniquePath_eq_of_isPath
        ((isPath_liftAuxWalk e₀ (hG'.isTree.uniquePath_isPath w₁ w₂)).map iso.injective)
    let embL : {a : ℕ // a ∈ L'} ↪ {a : ℕ // a ∈ insert ℓ L'} :=
      ⟨fun x ↦ ⟨x.1, Finset.mem_insert_of_mem x.2⟩, fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h)⟩
    let ℓ_leaf : {a : ℕ // a ∈ insert ℓ L'} := ⟨ℓ, Finset.mem_insert_self ℓ L'⟩
    have hside_old : ∀ {u v : CladogramVert L'} (hadj : G'.Adj u v) (hne : s(u, v) ≠ e₀.1)
        (x : {a : ℕ // a ∈ L'}),
        embL x ∈ graphSideLeaves G (insertLeafOldVert hℓ u) (insertLeafOldVert hℓ v) ↔
          x ∈ graphSideLeaves G' u v := fun {u v} hadj hne x ↦ by
      have hadjG : G.Adj (insertLeafOldVert hℓ u) (insertLeafOldVert hℓ v) :=
        (insertLeafGraph_adj_old_old G' hℓ e₀ u v).mpr ⟨hadj, hne⟩
      rw [mem_graphSideLeaves_iff_notMem_uniquePath hG.isTree hadjG,
        mem_graphSideLeaves_iff_notMem_uniquePath hG'.isTree hadj]
      have hsup : (hG.isTree.uniquePath (insertLeafOldVert hℓ u)
          (insertLeafOldVert hℓ (.inl x))).support =
          (liftAuxWalk e₀ (hG'.isTree.uniquePath u (.inl x))).support.map iso.toHom :=
        (congrArg Walk.support (hpath_inl u (.inl x))).trans (Walk.support_map _ _)
      change insertLeafOldVert hℓ v ∉ (hG.isTree.uniquePath (insertLeafOldVert hℓ u)
        (insertLeafOldVert hℓ (.inl x))).support ↔ _
      rw [hsup, List.mem_map]
      constructor
      · intro hnot hv
        exact hnot ⟨.inl v, (mem_support_liftAuxWalk_inl e₀ _ v).mpr hv, rfl⟩
      · rintro hnot ⟨w, hw, hw_eq⟩
        have hwv : w = .inl v := iso.injective hw_eq
        subst hwv
        exact hnot ((mem_support_liftAuxWalk_inl e₀ _ v).mp hw)
    have hsplit_old : ∀ {u v : CladogramVert L'} (hadj : G'.Adj u v) (hne : s(u, v) ≠ e₀.1),
        let f₀ : G'.edgeSet := ⟨s(u, v), G'.mem_edgeSet.mpr hadj⟩
        let fG : G.edgeSet := ⟨s(insertLeafOldVert hℓ u, insertLeafOldVert hℓ v),
          G.mem_edgeSet.mpr ((insertLeafGraph_adj_old_old G' hℓ e₀ u v).mpr ⟨hadj, hne⟩)⟩
        graphEdgeSplitSize G' f₀ ≤ graphEdgeSplitSize G fG ∧
          graphEdgeSplitSize G fG ≤ graphEdgeSplitSize G' f₀ + 1 := by
      intro u v hadj hne f₀ fG
      dsimp only [f₀, fG]
      rw [graphEdgeSplitSize_mk, graphEdgeSplitSize_mk]
      have hsub1 : (graphSideLeaves G' u v).map embL ⊆
          graphSideLeaves G (insertLeafOldVert hℓ u) (insertLeafOldVert hℓ v) := by
        intro y hy
        obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp hy
        exact (hside_old hadj hne x).mpr hx
      have hsub2 : (graphSideLeaves G' v u).map embL ⊆
          graphSideLeaves G (insertLeafOldVert hℓ v) (insertLeafOldVert hℓ u) := by
        intro y hy
        obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp hy
        exact (hside_old hadj.symm (by rwa [Sym2.eq_swap]) x).mpr hx
      have hc1 : #(graphSideLeaves G' u v) ≤
          #(graphSideLeaves G (insertLeafOldVert hℓ u) (insertLeafOldVert hℓ v)) := by
        simpa using Finset.card_le_card hsub1
      have hc2 : #(graphSideLeaves G' v u) ≤
          #(graphSideLeaves G (insertLeafOldVert hℓ v) (insertLeafOldVert hℓ u)) := by
        simpa using Finset.card_le_card hsub2
      have hG_e : G.Adj (insertLeafOldVert hℓ u) (insertLeafOldVert hℓ v) :=
        (insertLeafGraph_adj_old_old G' hℓ e₀ u v).mpr ⟨hadj, hne⟩
      have hsumG := card_graphSideLeaves_add_symm hG.isTree hG_e
      have hsumG' := card_graphSideLeaves_add_symm hG'.isTree hadj
      have hcard_ins : #(insert ℓ L') = #L' + 1 := Finset.card_insert_of_notMem hℓ
      omega
    rcases he₀ : e₀.1 with ⟨a, b⟩
    have hab : G'.Adj a b := by
      have hm := e₀.2; rw [he₀] at hm; exact hm
    let m := insertLeafNewInternal (two_le_card_of_mem_edgeSet e₀) hℓ
    have hside_sub : ∀ {u v : CladogramVert L'} (hadj : G'.Adj u v) (huv : s(u, v) = e₀.1),
        #(graphSideLeaves G (insertLeafOldVert hℓ u) m) = #(graphSideLeaves G' u v) ∧
          #(graphSideLeaves G m (insertLeafOldVert hℓ u)) = #(graphSideLeaves G' v u) + 1 := by
      intro u v hadj huv
      have hG_m : G.Adj (insertLeafOldVert hℓ u) m :=
        (insertLeafGraph_adj_old_newInternal _ G' hℓ e₀ u).mpr (huv ▸ Sym2.mem_mk_left u v)
      have hset : graphSideLeaves G (insertLeafOldVert hℓ u) m =
          (graphSideLeaves G' u v).map embL := by
        ext y
        simp only [Finset.mem_map]
        rcases eq_or_ne y ℓ_leaf with hy_eq | hyℓ
        · rw [hy_eq]
          refine ⟨fun hmem ↦ ?_, fun ⟨x, _, hx⟩ ↦ False.elim ?_⟩
          · exfalso
            rw [mem_graphSideLeaves_iff_notMem_uniquePath hG.isTree hG_m] at hmem
            have hadj_l : G.Adj (.inl ℓ_leaf) m :=
              (insertLeafGraph_adj_newLeaf_right _ G' hℓ e₀ _).mpr rfl
            have hne_ul : insertLeafOldVert hℓ u ≠ .inl ℓ_leaf := by
              intro h
              cases u with
              | inl x =>
                simp only [insertLeafOldVert_inl, ℓ_leaf, Sum.inl.injEq, Subtype.mk.injEq] at h
                exact hℓ (h ▸ x.2)
              | inr _ => cases h
            have hp2 : (Walk.cons hG_m (Walk.cons hadj_l.symm .nil)).IsPath :=
              (Walk.IsPath.nil.cons (by simp [hadj_l.ne.symm])).cons (by simp [hG_m.ne, hne_ul])
            rw [← hG.isTree.uniquePath_eq_of_isPath hp2] at hmem
            exact hmem (by simp)
          · have hval : x.1 = ℓ := congrArg Subtype.val hx
            exact hℓ (hval ▸ x.2)
        · obtain ⟨x, rfl⟩ : ∃ x : {a : ℕ // a ∈ L'}, embL x = y := by
            obtain ⟨y_val, hy_in⟩ := y
            have hy_ne : y_val ≠ ℓ := fun h ↦ hyℓ (Subtype.ext h)
            exact ⟨⟨y_val, (Finset.mem_insert.mp hy_in).resolve_left hy_ne⟩, Subtype.ext rfl⟩
          refine ⟨fun hmem ↦ ⟨x, ?_, rfl⟩, fun ⟨x', hx', hxx'⟩ ↦ ?_⟩
          · rw [mem_graphSideLeaves_iff_notMem_uniquePath hG.isTree hG_m] at hmem
            rw [mem_graphSideLeaves_iff_notMem_uniquePath hG'.isTree hadj]
            intro hv
            apply hmem
            have hsup : (hG.isTree.uniquePath (insertLeafOldVert hℓ u)
                (insertLeafOldVert hℓ (.inl x))).support =
                (liftAuxWalk e₀ (hG'.isTree.uniquePath u (.inl x))).support.map iso.toHom :=
              (congrArg Walk.support (hpath_inl u (.inl x))).trans (Walk.support_map _ _)
            change m ∈ (hG.isTree.uniquePath (insertLeafOldVert hℓ u)
              (insertLeafOldVert hℓ (.inl x))).support
            rw [hsup, List.mem_map]
            refine ⟨.inr false, (mem_support_liftAuxWalk_inr_false e₀ _).mpr ?_, rfl⟩
            rw [← huv, ← hG'.isTree.uniquePath_append_of_mem_support hv, Walk.edges_append,
              List.mem_append]
            have huv_path : hG'.isTree.uniquePath u v = Walk.cons hadj .nil :=
              (hG'.isTree.uniquePath_eq_of_isPath (Walk.IsPath.nil.cons (by simp [hadj.ne]))).symm
            rw [huv_path, Walk.edges_cons, Walk.edges_nil]
            exact Or.inl (List.mem_singleton.mpr rfl)
          · obtain rfl := embL.injective hxx'.symm
            rw [mem_graphSideLeaves_iff_notMem_uniquePath hG'.isTree hadj] at hx'
            rw [mem_graphSideLeaves_iff_notMem_uniquePath hG.isTree hG_m]
            have hsup : (hG.isTree.uniquePath (insertLeafOldVert hℓ u)
                (insertLeafOldVert hℓ (.inl x))).support =
                (liftAuxWalk e₀ (hG'.isTree.uniquePath u (.inl x))).support.map iso.toHom :=
              (congrArg Walk.support (hpath_inl u (.inl x))).trans (Walk.support_map _ _)
            change m ∉ (hG.isTree.uniquePath (insertLeafOldVert hℓ u)
              (insertLeafOldVert hℓ (.inl x))).support
            rw [hsup, List.mem_map]
            rintro ⟨w, hw, hw_eq⟩
            have hwf : w = .inr false := iso.injective hw_eq
            subst hwf
            have he_mem := (mem_support_liftAuxWalk_inr_false e₀ _).mp hw
            rw [← huv] at he_mem
            exact hx' (Walk.snd_mem_support_of_mem_edges _ he_mem)
      have hc1 : #(graphSideLeaves G (insertLeafOldVert hℓ u) m) = #(graphSideLeaves G' u v) := by
        rw [hset, Finset.card_map]
      have hsumG := card_graphSideLeaves_add_symm hG.isTree hG_m
      have hsumG' := card_graphSideLeaves_add_symm hG'.isTree hadj
      have hcard_ins : #(insert ℓ L') = #L' + 1 := Finset.card_insert_of_notMem hℓ
      exact ⟨hc1, by omega⟩
    have hsplit_a := hside_sub hab he₀.symm
    have hsplit_b := hside_sub hab.symm (by rw [Sym2.eq_swap]; exact he₀.symm)
    have hmax_le : maxMinorSplit (Cladogram.mk G' hG') ≤ maxMinorSplit (Cladogram.mk G hG) := by
      rw [maxMinorSplit_def, Finset.sup_le_iff]
      intro f _
      obtain ⟨f₀, rfl⟩ := (Cladogram.edgeEquivOfMk rfl).surjective f
      rw [edgeMinorSplitSize_edgeEquivOfMk]
      rcases f₀ with ⟨f₁, hf₁⟩
      induction f₁ using Sym2.ind with
      | h u v =>
        by_cases hfe : s(u, v) = e₀.1
        · have he_val : e₀ = ⟨s(u, v), hf₁⟩ := Subtype.ext hfe.symm
          rw [← he_val]
          have hGe : graphEdgeSplitSize G' e₀ =
              min #(graphSideLeaves G' a b) #(graphSideLeaves G' b a) := by
            have he_ab : e₀ = ⟨s(a, b), G'.mem_edgeSet.mpr hab⟩ := Subtype.ext he₀
            rw [he_ab, graphEdgeSplitSize_mk]
          rw [hGe]
          have ha_mem : s(insertLeafOldVert hℓ a, m) ∈ G.edgeSet :=
            (insertLeafGraph_adj_old_newInternal hL' G' hℓ e₀ a).mpr (he₀ ▸ Sym2.mem_mk_left a b)
          have hb_mem : s(insertLeafOldVert hℓ b, m) ∈ G.edgeSet :=
            (insertLeafGraph_adj_old_newInternal hL' G' hℓ e₀ b).mpr (he₀ ▸ Sym2.mem_mk_right a b)
          have h1 : edgeMinorSplitSize (Cladogram.mk G hG)
              (Cladogram.edgeEquivOfMk rfl ⟨s(insertLeafOldVert hℓ a, m), ha_mem⟩) ≤
              maxMinorSplit (Cladogram.mk G hG) := Finset.le_sup (Finset.mem_univ _)
          have h2 : edgeMinorSplitSize (Cladogram.mk G hG)
              (Cladogram.edgeEquivOfMk rfl ⟨s(insertLeafOldVert hℓ b, m), hb_mem⟩) ≤
              maxMinorSplit (Cladogram.mk G hG) := Finset.le_sup (Finset.mem_univ _)
          rw [edgeMinorSplitSize_edgeEquivOfMk, graphEdgeSplitSize_mk,
            hsplit_a.1, hsplit_a.2] at h1
          rw [edgeMinorSplitSize_edgeEquivOfMk, graphEdgeSplitSize_mk,
            hsplit_b.1, hsplit_b.2] at h2
          omega
        · have hle := (hsplit_old hf₁ hfe).1
          exact hle.trans ((edgeMinorSplitSize_edgeEquivOfMk rfl _).symm.trans_le
            (Finset.le_sup (Finset.mem_univ _)))
    have hle_succ :
        maxMinorSplit (Cladogram.mk G hG) ≤ maxMinorSplit (Cladogram.mk G' hG') + 1 := by
      rw [maxMinorSplit_def, Finset.sup_le_iff]
      intro f _
      obtain ⟨f₀, rfl⟩ := (Cladogram.edgeEquivOfMk rfl).surjective f
      rw [edgeMinorSplitSize_edgeEquivOfMk]
      rcases f₀ with ⟨f₁, hf₁⟩
      induction f₁ using Sym2.ind with
      | h w₁ w₂ =>
        have he_le : graphEdgeSplitSize G' e₀ ≤ maxMinorSplit (Cladogram.mk G' hG') :=
          (edgeMinorSplitSize_edgeEquivOfMk rfl e₀).symm.trans_le
            (Finset.le_sup (Finset.mem_univ _))
        have hGe : graphEdgeSplitSize G' e₀ =
            min #(graphSideLeaves G' a b) #(graphSideLeaves G' b a) := by
          have he_ab : e₀ = ⟨s(a, b), G'.mem_edgeSet.mpr hab⟩ := Subtype.ext he₀
          rw [he_ab, graphEdgeSplitSize_mk]
        obtain ⟨u | (_ | _), rfl⟩ := eqv.surjective w₁ <;>
          obtain ⟨v | (_ | _), rfl⟩ := eqv.surjective w₂ <;>
          dsimp only [eqv] at hf₁ ⊢ <;>
          simp only [insertLeafVertEquiv_inl, insertLeafVertEquiv_inr_false,
            insertLeafVertEquiv_inr_true] at hf₁ ⊢
        · have hadjG : G.Adj (insertLeafOldVert hℓ u) (insertLeafOldVert hℓ v) := hf₁
          obtain ⟨hadj', hne⟩ := (insertLeafGraph_adj_old_old G' hℓ e₀ u v).mp hadjG
          have hup := (hsplit_old hadj' hne).2
          have hf_le : graphEdgeSplitSize G' ⟨s(u, v), G'.mem_edgeSet.mpr hadj'⟩ ≤
              maxMinorSplit (Cladogram.mk G' hG') :=
            (edgeMinorSplitSize_edgeEquivOfMk rfl _).symm.trans_le
              (Finset.le_sup (Finset.mem_univ _))
          exact hup.trans (Nat.add_le_add_right hf_le 1)
        · have hum : u ∈ e₀.1 :=
            (insertLeafGraph_adj_old_newInternal hL' G' hℓ e₀ u).mp hf₁
          rw [he₀] at hum
          rw [graphEdgeSplitSize_mk]
          rcases Sym2.mem_iff.mp hum with rfl | rfl
          · exact (by rw [hsplit_a.1, hsplit_a.2]; omega)
          · exact (by rw [hsplit_b.1, hsplit_b.2]; omega)
        · exfalso
          have hadjG : G.Adj (insertLeafOldVert hℓ u) (insertLeafNewLeaf L' ℓ) := hf₁
          rw [insertLeafGraph_adj_newLeaf_left hL'] at hadjG
          cases u with
          | inl _ => cases hadjG
          | inr val =>
            have hval : val.1 = #L' - 2 := Fin.mk.inj (Sum.inr.inj hadjG)
            have := val.2; omega
        · have hvm : v ∈ e₀.1 :=
            (insertLeafGraph_adj_newInternal_old hL' G' hℓ e₀ v).mp hf₁
          rw [he₀] at hvm
          rw [graphEdgeSplitSize_mk]
          rcases Sym2.mem_iff.mp hvm with rfl | rfl
          · exact (by rw [hsplit_a.1, hsplit_a.2]; omega)
          · exact (by rw [hsplit_b.1, hsplit_b.2]; omega)
        · exfalso; exact G.loopless.irrefl _ hf₁
        · rw [graphEdgeSplitSize_mk]
          have h1 := card_graphSideLeaves_leaf hG (x := ⟨ℓ, Finset.mem_insert_self ℓ L'⟩) hf₁.symm
          have h1_le : 1 ≤ maxMinorSplit (Cladogram.mk G' hG') := one_le_maxMinorSplit hL' _
          change #(graphSideLeaves G (insertLeafNewLeaf L' ℓ)
            (insertLeafNewInternal hL' hℓ)) = 1 at h1
          omega
        · exfalso
          have hadjG : G.Adj (insertLeafNewLeaf L' ℓ) (insertLeafOldVert hℓ v) := hf₁
          rw [insertLeafGraph_adj_newLeaf_right hL'] at hadjG
          cases v with
          | inl _ => cases hadjG
          | inr val =>
            have hval : val.1 = #L' - 2 := Fin.mk.inj (Sum.inr.inj hadjG)
            have := val.2; omega
        · rw [graphEdgeSplitSize_mk]
          have h1 := card_graphSideLeaves_leaf hG (x := ⟨ℓ, Finset.mem_insert_self ℓ L'⟩) hf₁
          have h1_le : 1 ≤ maxMinorSplit (Cladogram.mk G' hG') := one_le_maxMinorSplit hL' _
          change #(graphSideLeaves G (insertLeafNewLeaf L' ℓ)
            (insertLeafNewInternal hL' hℓ)) = 1 at h1
          omega
        · exfalso; exact G.loopless.irrefl _ hf₁
    exact ⟨hmax_le, hle_succ⟩

private lemma maxMinorSplit_sub_reinsert_le_one {L : Finset ℕ} (hL : 3 ≤ #L)
    (ℓ : {a : ℕ // a ∈ L}) (x : Cladogram L) :
    maxMinorSplit (x.removeLeaf hL ℓ) ≤ maxMinorSplit x ∧
      maxMinorSplit x ≤ maxMinorSplit (x.removeLeaf hL ℓ) + 1 := by
  have hL' : 2 ≤ #(L.erase ℓ.1) := by rw [Finset.card_erase_of_mem ℓ.2]; omega
  have h := maxMinorSplit_insertLeaf_bounds hL' (x.removeLeaf hL ℓ)
    (Finset.notMem_erase ℓ.1 _) (x.removedEdge hL ℓ)
  have hx : x = ((x.removeLeaf hL ℓ).insertLeaf (Finset.notMem_erase ℓ.1 _)
      (x.removedEdge hL ℓ)).cast (Finset.insert_erase ℓ.2) :=
    (Cladogram.reinsertLeaf_removeLeaf_removedEdge x hL ℓ).symm
  have hcast : ∀ {L₁ L₂ : Finset ℕ} (heq : L₁ = L₂) (W : Cladogram L₁),
      maxMinorSplit (W.cast heq) = maxMinorSplit W := by intro _ _ heq W; subst heq; rfl
  refine ⟨?_, ?_⟩
  · conv_rhs => rw [hx, hcast]
    exact h.1
  · conv_lhs => rw [hx, hcast]
    exact h.2

/-- Single-step Lipschitz bound: whenever `0 < aldousMatrix n x y` (`3 ≤ n`), the maximum minor
split sizes of `x` and `y` differ by at most `1`. -/
theorem abs_sub_maxMinorSplit_le_one {n : ℕ} (hn : 3 ≤ n) {x y : CladogramN n}
    (hxy : 0 < aldousMatrix n x y) :
    |(maxMinorSplit x : ℝ) - (maxMinorSplit y : ℝ)| ≤ 1 := by
  obtain ⟨ℓ, ha_eq⟩ := (aldousMatrix_pos_iff hn).mp hxy
  have hLn : 3 ≤ #(Finset.Icc 1 n) := by simp; omega
  have hbx := maxMinorSplit_sub_reinsert_le_one hLn ℓ x
  have hby := maxMinorSplit_sub_reinsert_le_one hLn ℓ y
  have hmz : maxMinorSplit (x.removeLeaf hLn ℓ) = maxMinorSplit (y.removeLeaf hLn ℓ) :=
    congrArg maxMinorSplit ha_eq
  have hle1 : (maxMinorSplit x : ℝ) ≤ (maxMinorSplit y : ℝ) + 1 := by
    exact_mod_cast (show maxMinorSplit x ≤ maxMinorSplit y + 1 by omega)
  have hle2 : (maxMinorSplit y : ℝ) ≤ (maxMinorSplit x : ℝ) + 1 := by
    exact_mod_cast (show maxMinorSplit y ≤ maxMinorSplit x + 1 by omega)
  rw [abs_le]
  exact ⟨by linarith, by linarith⟩

end SplitSize

end Papers.arxiv_2609_16955
