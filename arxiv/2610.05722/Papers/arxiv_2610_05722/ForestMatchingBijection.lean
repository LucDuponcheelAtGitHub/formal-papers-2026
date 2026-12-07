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

public import PaperLib.Combinatorics.MatchingEnumeration.Basic
public import Papers.arxiv_2610_05722.SpanningForest

/-!
# Matching-Forest Bijection and Component-Product Factorization

This module formalizes the combinatorial bijection between pairs `(N, F)` consisting of a matching
`N` in `G` and a spanning forest `F` having at most one vertex of `V(N)` in each component, and
pairs `(F', N)` consisting of a spanning forest `F'` of `G` and a subset `N ⊆ E(F')` having at
most one edge in each component of `F'`, together with the resulting componentwise product
factorization (`arXiv:2610.05722`).

## Main declarations

- **Forest-matching insertion & deletion**:
  `Papers.«arxiv-2610.05722».addMatchingForest`,
  `Papers.«arxiv-2610.05722».addMatchingForest_toSimpleGraph`,
  `Papers.«arxiv-2610.05722».deleteEdges_addMatchingForest`,
  `Papers.«arxiv-2610.05722».addMatchingForest_card_filter_le_one`,
  `Papers.«arxiv-2610.05722».deleteMatchingForest`,
  `Papers.«arxiv-2610.05722».deleteMatchingForest_toSimpleGraph`,
  `Papers.«arxiv-2610.05722».deleteMatchingForest_valid`.
- **Componentwise product factorizations**:
  `Papers.«arxiv-2610.05722».prod_deleteMatchingForest_eq`,
  `Papers.«arxiv-2610.05722».prod_component_choices`.

## Source correspondence

Corresponds to the matching-forest marking bijection in Section 2 (`lem:forest-identity`) of
`arXiv:2610.05722`
(`A_sharp_upper_bound_on_the_number_of_spanning_forests_of_regular_graphs.tex`,
`arXiv:2610.05722`).

-/

public section

namespace Papers.arxiv_2610_05722

open SimpleGraph
open scoped BigOperators
open scoped _root_.Papers.arxiv_2610_05722

/-! ### 1. Reachability and Acyclicity for Adding a Matching to a Spanning Forest -/

section MatchingForestBijection

private lemma adj_matching_of_reachable {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {N : Finset (Sym2 V)} (hN : G.IsMatchingSet (N : Set (Sym2 V)))
    (F : SpanningForest G) (hNF : ∀ C : F.toSimpleGraph.ConnectedComponent,
      ((N.biUnion Sym2.toFinset).filter fun v ↦ v ∈ F.componentFinset C).card ≤ 1)
    {M : Finset (Sym2 V)} (hMN : M ⊆ N) {u₁ u₂ a b : V} (he : s(u₁, u₂) ∈ N)
    (ha : F.toSimpleGraph.Reachable u₁ a) (hab : (fromEdgeSet (M : Set (Sym2 V))).Adj a b) :
    a = u₁ ∧ s(u₁, b) = s(u₁, u₂) ∧ s(u₁, b) ∈ M := by
  let C := F.toSimpleGraph.connectedComponentMk u₁
  have hau : a = u₁ := Finset.card_le_one.mp (hNF C) a
    (Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨s(a, b), hMN hab.1, by simp⟩,
      (F.mem_componentFinset C a).mpr (ConnectedComponent.sound ha.symm)⟩)
    u₁ (Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨s(u₁, u₂), he, by simp⟩,
      (F.mem_componentFinset C u₁).mpr rfl⟩)
  subst hau; refine ⟨rfl, ?_, hab.1⟩; by_contra hne; rw [isMatchingSet_iff] at hN
  exact Set.disjoint_left.mp (hN.2 (hMN hab.1) he hne)
    (Sym2.mem_mk_left a b) (Sym2.mem_mk_left a u₂)

private lemma reachable_sup_matching_or {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {N : Finset (Sym2 V)} (hN : G.IsMatchingSet (N : Set (Sym2 V)))
    (F : SpanningForest G) (hNF : ∀ C : F.toSimpleGraph.ConnectedComponent,
      ((N.biUnion Sym2.toFinset).filter fun v ↦ v ∈ F.componentFinset C).card ≤ 1)
    {M : Finset (Sym2 V)} (hMN : M ⊆ N) {u₁ u₂ w : V} (he : s(u₁, u₂) ∈ N)
    (hw : (F.toSimpleGraph ⊔ fromEdgeSet (M : Set (Sym2 V))).Reachable u₁ w) :
    F.toSimpleGraph.Reachable u₁ w ∨ (s(u₁, u₂) ∈ M ∧ F.toSimpleGraph.Reachable u₂ w) := by
  obtain ⟨p⟩ := hw
  have hwalk : ∀ {x y : V} (q : (F.toSimpleGraph ⊔ fromEdgeSet (M : Set (Sym2 V))).Walk x y),
      (F.toSimpleGraph.Reachable u₁ x ∨ (s(u₁, u₂) ∈ M ∧ F.toSimpleGraph.Reachable u₂ x)) →
      (F.toSimpleGraph.Reachable u₁ y ∨
        (s(u₁, u₂) ∈ M ∧ F.toSimpleGraph.Reachable u₂ y)) := by
    intro x y q hx; induction q with | nil => exact hx | @cons a b _ hab _ ih =>
      refine ih ?_; rcases hab with hF | hM
      · exact hx.elim (fun h ↦ Or.inl (h.trans hF.reachable))
          (fun ⟨hm, h⟩ ↦ Or.inr ⟨hm, h.trans hF.reachable⟩)
      · have hne_u : u₁ ≠ u₂ := by
          rw [isMatchingSet_iff] at hN; exact (G.mem_edgeSet.mp (hN.1 he)).ne
        rcases hx with h₁ | ⟨_, h₂⟩
        · obtain ⟨_, hEq, hMem⟩ := adj_matching_of_reachable hN F hNF hMN he h₁ hM
          rcases Sym2.eq_iff.mp hEq with ⟨_, rfl⟩ | ⟨h', _⟩
          · exact Or.inr ⟨hEq ▸ hMem, Reachable.rfl⟩
          · exact (hne_u h').elim
        · obtain ⟨_, hEq, _⟩ :=
            adj_matching_of_reachable hN F hNF hMN (Sym2.eq_swap ▸ he) h₂ hM
          rcases Sym2.eq_iff.mp hEq with ⟨_, rfl⟩ | ⟨h', _⟩
          · exact Or.inl Reachable.rfl
          · exact (hne_u h'.symm).elim
  exact hwalk p (Or.inl Reachable.rfl)

private lemma isAcyclic_sup_fromEdgeSet_of_matching {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {N : Finset (Sym2 V)} (hN : G.IsMatchingSet (N : Set (Sym2 V)))
    (F : SpanningForest G) (hNF : ∀ C : F.toSimpleGraph.ConnectedComponent,
      ((N.biUnion Sym2.toFinset).filter fun v ↦ v ∈ F.componentFinset C).card ≤ 1) :
    (F.toSimpleGraph ⊔ fromEdgeSet (N : Set (Sym2 V))).IsAcyclic := by
  have hind : ∀ M : Finset (Sym2 V), M ⊆ N →
      (F.toSimpleGraph ⊔ fromEdgeSet (M : Set (Sym2 V))).IsAcyclic := fun M ↦ by
    induction M using Finset.induction_on with
    | empty => intro _; simpa using F.isAcyclic
    | @insert e M heM ih =>
      intro hMN; have hM := Finset.Subset.trans (Finset.subset_insert e M) hMN
      have heN := hMN (Finset.mem_insert_self e M); induction e using Sym2.ind with | _ u v =>
      have huv : u ≠ v := by rw [isMatchingSet_iff] at hN; exact (G.mem_edgeSet.mp (hN.1 heN)).ne
      have hnot_reach : ¬ (F.toSimpleGraph ⊔ fromEdgeSet (M : Set (Sym2 V))).Reachable u v := by
        intro hr; rcases reachable_sup_matching_or hN F hNF hM heN hr with hFr | ⟨hm, _⟩
        · let C := F.toSimpleGraph.connectedComponentMk u
          exact huv (Finset.card_le_one.mp (hNF C) u
            (Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨s(u, v), heN, by simp⟩,
              (F.mem_componentFinset C u).mpr rfl⟩)
            v (Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨s(u, v), heN, by simp⟩,
              (F.mem_componentFinset C v).mpr (ConnectedComponent.sound hFr.symm)⟩))
        · exact heM hm
      have hsup_eq : F.toSimpleGraph ⊔ fromEdgeSet ((insert s(u, v) M : Finset (Sym2 V)) :
            Set (Sym2 V)) = (F.toSimpleGraph ⊔ fromEdgeSet (M : Set (Sym2 V))) ⊔ edge u v := by
        ext a b; simp only [sup_adj, fromEdgeSet_adj, Finset.coe_insert, Set.mem_insert_iff,
          Finset.mem_coe, edge_adj, Sym2.eq_iff]; tauto
      rw [hsup_eq]; exact (ih hM).sup_edge_of_not_reachable hnot_reach
  exact hind N Finset.Subset.rfl

/-! ### 2. Matching Addition and Deletion on Spanning Forests -/

/-- Add the edges of a matching `N` to a spanning forest `F` in which every connected component
contains at most one vertex incident to `N`, producing a spanning forest of `G`. -/
noncomputable def addMatchingForest {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (N : Finset (Sym2 V)) (hN : G.IsMatchingSet (N : Set (Sym2 V)))
    (F : SpanningForest G) (hNF : ∀ C : F.toSimpleGraph.ConnectedComponent,
      ((N.biUnion Sym2.toFinset).filter fun v ↦ v ∈ F.componentFinset C).card ≤ 1) :
    SpanningForest G where
  toSimpleGraph := F.toSimpleGraph ⊔ fromEdgeSet (N : Set (Sym2 V))
  le := sup_le F.le fun _ _ ⟨he, _⟩ ↦ by rw [isMatchingSet_iff] at hN; exact hN.1 he
  isAcyclic := isAcyclic_sup_fromEdgeSet_of_matching hN F hNF

/-- The underlying simple graph of `addMatchingForest N hN F hNF` is
`F.toSimpleGraph ⊔ fromEdgeSet (N : Set (Sym2 V))`. -/
@[simp]
theorem addMatchingForest_toSimpleGraph {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (N : Finset (Sym2 V)) (hN : G.IsMatchingSet (N : Set (Sym2 V)))
    (F : SpanningForest G) (hNF : ∀ C : F.toSimpleGraph.ConnectedComponent,
      ((N.biUnion Sym2.toFinset).filter fun v ↦ v ∈ F.componentFinset C).card ≤ 1) :
    (addMatchingForest N hN F hNF).toSimpleGraph =
      F.toSimpleGraph ⊔ fromEdgeSet (N : Set (Sym2 V)) := by
  rfl

/-- Deleting the matching edges `N` from `addMatchingForest N hN F hNF` recovers the underlying
simple graph of `F`. -/
theorem deleteEdges_addMatchingForest {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (N : Finset (Sym2 V)) (hN : G.IsMatchingSet (N : Set (Sym2 V)))
    (F : SpanningForest G) (hNF : ∀ C : F.toSimpleGraph.ConnectedComponent,
      ((N.biUnion Sym2.toFinset).filter fun v ↦ v ∈ F.componentFinset C).card ≤ 1) :
    (addMatchingForest N hN F hNF).toSimpleGraph.deleteEdges (N : Set (Sym2 V)) =
      F.toSimpleGraph := by
  ext u v
  simp only [addMatchingForest_toSimpleGraph, deleteEdges_adj, sup_adj, fromEdgeSet_adj,
    Finset.mem_coe]
  refine ⟨fun ⟨h, hn⟩ ↦ h.resolve_right (fun hm ↦ hn hm.1), fun huv ↦ ⟨Or.inl huv, fun he ↦ ?_⟩⟩
  let C := F.toSimpleGraph.connectedComponentMk u
  exact huv.ne (Finset.card_le_one.mp (hNF C) u
    (Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨s(u, v), he, by simp⟩,
      (F.mem_componentFinset C u).mpr rfl⟩)
    v (Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨s(u, v), he, by simp⟩,
      (F.mem_componentFinset C v).mpr
        (ConnectedComponent.connectedComponentMk_eq_of_adj huv).symm⟩))

/-- Every connected component of `addMatchingForest N hN F hNF` contains at most one edge of
`N`. -/
theorem addMatchingForest_card_filter_le_one {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {N : Finset (Sym2 V)} (hN : G.IsMatchingSet (N : Set (Sym2 V)))
    (F : SpanningForest G)
    (hNF : ∀ C : F.toSimpleGraph.ConnectedComponent,
      ((N.biUnion Sym2.toFinset).filter fun v ↦ v ∈ F.componentFinset C).card ≤ 1)
    (C' : (addMatchingForest N hN F hNF).toSimpleGraph.ConnectedComponent) :
    (N.filter fun e ↦ e ∈ (addMatchingForest N hN F hNF).componentEdgeFinset C').card ≤ 1 := by
  rw [Finset.card_le_one]; intro e₁ he₁ e₂ he₂
  rw [Finset.mem_filter, SpanningForest.mem_componentEdgeFinset] at he₁ he₂; by_contra hne
  induction e₁ using Sym2.ind with | _ u₁ v₁ =>
  induction e₂ using Sym2.ind with | _ u₂ v₂ =>
  have hreach : (addMatchingForest N hN F hNF).toSimpleGraph.Reachable u₁ u₂ :=
    ConnectedComponent.exact (((addMatchingForest N hN F hNF).mem_componentFinset C' u₁).mp
      (he₁.2.2 u₁ (by simp)) |>.trans
        (((addMatchingForest N hN F hNF).mem_componentFinset C' u₂).mp
          (he₂.2.2 u₂ (by simp))).symm)
  have hno : ∀ z ∈ (N.biUnion Sym2.toFinset), z = u₁ ∨ z = v₁ →
      F.toSimpleGraph.Reachable z u₂ → False := fun z hz hzu hrz ↦ by
    let C := F.toSimpleGraph.connectedComponentMk z
    have heq : u₂ = z := Finset.card_le_one.mp (hNF C) u₂
      (Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨s(u₂, v₂), he₂.1, by simp⟩,
        (F.mem_componentFinset C u₂).mpr (ConnectedComponent.sound hrz.symm)⟩)
      z (Finset.mem_filter.mpr ⟨hz, (F.mem_componentFinset C z).mpr rfl⟩)
    rw [isMatchingSet_iff] at hN; subst heq
    refine Set.disjoint_left.mp (hN.2 he₁.1 he₂.1 hne) ?_ (Sym2.mem_mk_left u₂ v₂)
    rcases hzu with rfl | rfl <;> simp
  rcases reachable_sup_matching_or hN F hNF Finset.Subset.rfl he₁.1 hreach with h1 | ⟨_, h2⟩
  · exact hno u₁ (Finset.mem_biUnion.mpr ⟨s(u₁, v₁), he₁.1, by simp⟩) (Or.inl rfl) h1
  · exact hno v₁ (Finset.mem_biUnion.mpr ⟨s(u₁, v₁), he₁.1, by simp⟩) (Or.inr rfl) h2

/-- Delete the edge set `N` from a spanning forest `F'`, producing a spanning forest of `G`. -/
def deleteMatchingForest {V : Type*}
    {G : SimpleGraph V} (F' : SpanningForest G) (N : Finset (Sym2 V)) : SpanningForest G where
  toSimpleGraph := F'.toSimpleGraph.deleteEdges (N : Set (Sym2 V))
  le := (deleteEdges_le (N : Set (Sym2 V))).trans F'.le
  isAcyclic := F'.isAcyclic.anti (deleteEdges_le (N : Set (Sym2 V)))

/-- The underlying simple graph of `deleteMatchingForest F' N` is
`F'.toSimpleGraph.deleteEdges (N : Set (Sym2 V))`. -/
@[simp]
theorem deleteMatchingForest_toSimpleGraph {V : Type*}
    {G : SimpleGraph V} (F' : SpanningForest G) (N : Finset (Sym2 V)) :
    (deleteMatchingForest F' N).toSimpleGraph =
      F'.toSimpleGraph.deleteEdges (N : Set (Sym2 V)) := by
  rfl

/-- If `N ⊆ F'.edgeFinsetClassical` contains at most one edge in each connected component of `F'`,
then `N` is a matching in `G` and every component of `deleteMatchingForest F' N` contains at most
one vertex covered by `N`. -/
theorem deleteMatchingForest_valid {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (F' : SpanningForest G) {N : Finset (Sym2 V)}
    (hNsub : N ⊆ F'.edgeFinsetClassical) (hNcomp : ∀ C' : F'.toSimpleGraph.ConnectedComponent,
      (N.filter fun e ↦ e ∈ F'.componentEdgeFinset C').card ≤ 1) :
    G.IsMatchingSet (N : Set (Sym2 V)) ∧
      ∀ C : (deleteMatchingForest F' N).toSimpleGraph.ConnectedComponent,
        ((N.biUnion Sym2.toFinset).filter fun v ↦
          v ∈ (deleteMatchingForest F' N).componentFinset C).card ≤ 1 := by
  have hmemC : ∀ {C' : F'.toSimpleGraph.ConnectedComponent} {e : Sym2 V} {w : V},
      e ∈ N → w ∈ e → F'.toSimpleGraph.connectedComponentMk w = C' →
      e ∈ N.filter fun e' ↦ e' ∈ F'.componentEdgeFinset C' := fun {C' e w} heN hw hC' ↦ by
    refine Finset.mem_filter.mpr ⟨heN, (F'.mem_componentEdgeFinset C' e).mpr
      ⟨F'.edgeFinsetClassical_def ▸ hNsub heN, fun z hz ↦ ?_⟩⟩
    rw [F'.mem_componentFinset]; induction e using Sym2.ind with | _ a b =>
    have hadj : F'.toSimpleGraph.Adj a b := (F'.mem_edgeFinsetClassical _).mp (hNsub heN)
    rcases Sym2.mem_iff.mp hw with rfl | rfl <;> rcases Sym2.mem_iff.mp hz with rfl | rfl
    · exact hC'
    · exact (ConnectedComponent.connectedComponentMk_eq_of_adj hadj).symm.trans hC'
    · exact (ConnectedComponent.connectedComponentMk_eq_of_adj hadj).trans hC'
    · exact hC'
  refine ⟨?_, fun C ↦ ?_⟩
  · rw [isMatchingSet_iff]
    refine ⟨fun e he ↦ edgeSet_mono F'.le ((F'.mem_edgeFinsetClassical e).mp (hNsub he)),
      fun e₁ he₁ e₂ he₂ hne ↦ Set.disjoint_left.mpr fun w hw₁ hw₂ ↦
        hne (Finset.card_le_one.mp (hNcomp (F'.toSimpleGraph.connectedComponentMk w)) _
          (hmemC he₁ hw₁ rfl) _ (hmemC he₂ hw₂ rfl))⟩
  · rw [Finset.card_le_one]; intro x hx y hy
    rw [Finset.mem_filter, Finset.mem_biUnion, SpanningForest.mem_componentFinset] at hx hy
    obtain ⟨⟨e₁, he₁, hx₁⟩, hxC⟩ := hx; obtain ⟨⟨e₂, he₂, hy₂⟩, hyC⟩ := hy
    have hF_reach := ConnectedComponent.exact (hxC.trans hyC.symm)
    have hF'_reach := hF_reach.mono (deleteEdges_le (N : Set (Sym2 V)))
    have heq : e₁ = e₂ := Finset.card_le_one.mp (hNcomp (F'.toSimpleGraph.connectedComponentMk x))
      e₁ (hmemC he₁ (Sym2.mem_toFinset.mp hx₁) rfl)
      e₂ (hmemC he₂ (Sym2.mem_toFinset.mp hy₂) (ConnectedComponent.sound hF'_reach.symm))
    subst heq; induction e₁ using Sym2.ind with | _ u v =>
    have hbridge := isAcyclic_iff_forall_isBridge.mp F'.isAcyclic
      ((F'.mem_edgeFinsetClassical _).mp (hNsub he₁))
    rw [isBridge_iff] at hbridge
    have hnot : ¬ (deleteMatchingForest F' N).toSimpleGraph.Reachable u v := fun h ↦
      hbridge (h.mono (show (deleteMatchingForest F' N).toSimpleGraph ≤
        F'.toSimpleGraph.deleteEdges {s(u, v)} from fun _ _ ⟨hadj, hn⟩ ↦
          ⟨hadj, fun hm ↦ hn ⟨show s(_, _) ∈ (N : Set (Sym2 V)) from
            (Set.mem_singleton_iff.mp hm.1).symm ▸ he₁, hm.2⟩⟩))
    by_contra hxy; rw [Sym2.mem_toFinset, Sym2.mem_iff] at hx₁ hy₂
    rcases hx₁ with rfl | rfl <;> rcases hy₂ with rfl | rfl
    · exact hxy rfl
    · exact hnot hF_reach
    · exact hnot hF_reach.symm
    · exact hxy rfl

/-! ### 3. Component Preservation and Choice Product Factorizations -/

private lemma deleteMatchingForest_component_eq_of_disjoint
    {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (F' : SpanningForest G) {N : Finset (Sym2 V)}
    {C : (deleteMatchingForest F' N).toSimpleGraph.ConnectedComponent}
    (hdisj : Disjoint (N.biUnion Sym2.toFinset) ((deleteMatchingForest F' N).componentFinset C)) :
    let hle : (deleteMatchingForest F' N).toSimpleGraph ≤ F'.toSimpleGraph := deleteEdges_le _
    let C' := C.map (Hom.ofLE hle)
    (deleteMatchingForest F' N).componentFinset C = F'.componentFinset C' ∧
      Disjoint N (F'.componentEdgeFinset C') := by
  let F := deleteMatchingForest F' N
  let hle : F.toSimpleGraph ≤ F'.toSimpleGraph := deleteEdges_le _
  let C' := C.map (Hom.ofLE hle)
  obtain ⟨v₀, hv₀⟩ := F.nonempty_componentFinset C; rw [F.mem_componentFinset] at hv₀
  have hv₀' : F'.toSimpleGraph.connectedComponentMk v₀ = C' := by dsimp only [C']; rw [← hv₀]; rfl
  have hwalk : ∀ {x y : V} (p : F'.toSimpleGraph.Walk x y),
      x ∈ F.componentFinset C → F.toSimpleGraph.Reachable x y := fun p hx ↦ by
    induction p with | nil => exact Reachable.rfl | @cons a b _ hab _ ih =>
      have hFab : F.toSimpleGraph.Adj a b := ⟨hab, fun ⟨heN, _⟩ ↦
        Finset.disjoint_left.mp hdisj (Finset.mem_biUnion.mpr ⟨_, heN, by simp⟩) hx⟩
      have hb : b ∈ F.componentFinset C := by
        rw [F.mem_componentFinset] at hx ⊢
        exact (ConnectedComponent.connectedComponentMk_eq_of_adj hFab).symm.trans hx
      exact hFab.reachable.trans (ih hb)
  have hcomp_eq : F.componentFinset C = F'.componentFinset C' := by
    ext w; rw [F.mem_componentFinset, F'.mem_componentFinset]
    refine ⟨fun hw ↦ ?_, fun hw ↦ ?_⟩
    · have hr := (ConnectedComponent.exact (hv₀.trans hw.symm)).mono
        (deleteEdges_le (N : Set (Sym2 V)))
      exact (ConnectedComponent.sound hr.symm).trans hv₀'
    · obtain ⟨p⟩ := ConnectedComponent.exact (hv₀'.trans hw.symm)
      exact (ConnectedComponent.sound
        (hwalk p ((F.mem_componentFinset C v₀).mpr hv₀)).symm).trans hv₀
  refine ⟨hcomp_eq, Finset.disjoint_left.mpr fun e heN heC' ↦ ?_⟩
  rw [F'.mem_componentEdgeFinset] at heC'; induction e using Sym2.ind with | _ a b =>
  exact Finset.disjoint_left.mp hdisj (Finset.mem_biUnion.mpr ⟨_, heN, by simp⟩)
    (hcomp_eq ▸ heC'.2 a (by simp))

/-- The product of component vertex sums over components of `deleteMatchingForest F' N` disjoint
from `V(N)` equals the product over components of `F'` disjoint from `N`. -/
theorem prod_deleteMatchingForest_eq {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (F' : SpanningForest G) {N : Finset (Sym2 V)}
    (hNsub : N ⊆ F'.edgeFinsetClassical) (c : V → ℝ) :
    (∏ C ∈ Finset.univ.filter
        (fun C : (deleteMatchingForest F' N).toSimpleGraph.ConnectedComponent ↦
          Disjoint (N.biUnion Sym2.toFinset) ((deleteMatchingForest F' N).componentFinset C)),
      ∑ v ∈ (deleteMatchingForest F' N).componentFinset C, c v) =
    ∏ C' ∈ Finset.univ.filter (fun C' : F'.toSimpleGraph.ConnectedComponent ↦
        Disjoint N (F'.componentEdgeFinset C')), ∑ v ∈ F'.componentFinset C', c v := by
  let hle : (deleteMatchingForest F' N).toSimpleGraph ≤ F'.toSimpleGraph := deleteEdges_le _
  let φ : (deleteMatchingForest F' N).toSimpleGraph.ConnectedComponent →
      F'.toSimpleGraph.ConnectedComponent := ConnectedComponent.map (Hom.ofLE hle)
  refine Finset.prod_bij (fun C _ ↦ φ C)
    (fun C hC ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (deleteMatchingForest_component_eq_of_disjoint F' (Finset.mem_filter.mp hC).2).2⟩)
    (fun C₁ hC₁ C₂ hC₂ hEq ↦ by
      have heq1 :=
        (deleteMatchingForest_component_eq_of_disjoint F' (Finset.mem_filter.mp hC₁).2).1
      have heq2 :=
        (deleteMatchingForest_component_eq_of_disjoint F' (Finset.mem_filter.mp hC₂).2).1
      have hcomp_eq : (deleteMatchingForest F' N).componentFinset C₁ =
          (deleteMatchingForest F' N).componentFinset C₂ := by
        rw [heq1, heq2]; exact congrArg F'.componentFinset hEq
      obtain ⟨v, hv⟩ := (deleteMatchingForest F' N).nonempty_componentFinset C₁
      have hv2 : v ∈ (deleteMatchingForest F' N).componentFinset C₂ := hcomp_eq ▸ hv
      rw [SpanningForest.mem_componentFinset] at hv hv2; exact hv.symm.trans hv2)
    (fun C' hC' ↦ ?_)
    (fun C hC ↦ by
      rw [← (deleteMatchingForest_component_eq_of_disjoint F' (Finset.mem_filter.mp hC).2).1])
  have hC'd := (Finset.mem_filter.mp hC').2
  obtain ⟨v₀, hv₀⟩ := F'.nonempty_componentFinset C'; rw [F'.mem_componentFinset] at hv₀
  let C₀ := (deleteMatchingForest F' N).toSimpleGraph.connectedComponentMk v₀
  have hdisj₀ : Disjoint (N.biUnion Sym2.toFinset)
      ((deleteMatchingForest F' N).componentFinset C₀) := by
    rw [Finset.disjoint_left]; intro w hwN hwC₀
    obtain ⟨e, heN, hwe⟩ := Finset.mem_biUnion.mp hwN
    rw [SpanningForest.mem_componentFinset] at hwC₀
    have hwC' : F'.toSimpleGraph.connectedComponentMk w = C' :=
      (ConnectedComponent.sound ((ConnectedComponent.exact hwC₀.symm).mono
        (deleteEdges_le _)).symm).trans hv₀
    refine Finset.disjoint_left.mp hC'd heN ((F'.mem_componentEdgeFinset C' e).mpr
      ⟨F'.edgeFinsetClassical_def ▸ hNsub heN, fun z hz ↦ ?_⟩)
    rw [F'.mem_componentFinset]; induction e using Sym2.ind with | _ a b =>
    have hadj := (F'.mem_edgeFinsetClassical _).mp (hNsub heN)
    rw [Sym2.mem_toFinset, Sym2.mem_iff] at hwe
    rcases hwe with rfl | rfl <;> rcases Sym2.mem_iff.mp hz with rfl | rfl
    · exact hwC'
    · exact (ConnectedComponent.connectedComponentMk_eq_of_adj hadj).symm.trans hwC'
    · exact (ConnectedComponent.connectedComponentMk_eq_of_adj hadj).trans hwC'
    · exact hwC'
  exact ⟨C₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdisj₀⟩, hv₀⟩

/-- Componentwise choice factorization for a fixed spanning forest `F'`: summing over subsets
`N ⊆ E(F')` having at most one edge in each component of `F'` factors as the product over
components `C'` of `1 + ∑ v ∈ V(C'), (x - 1 - G.degree v)`. -/
theorem prod_component_choices {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (F' : SpanningForest G) (x : ℝ) :
    (∑ N ∈ Finset.univ.filter (fun N : Finset (Sym2 V) ↦
        N ⊆ F'.edgeFinsetClassical ∧
          ∀ C' : F'.toSimpleGraph.ConnectedComponent,
            (N.filter fun e ↦ e ∈ F'.componentEdgeFinset C').card ≤ 1),
      (∏ C' : F'.toSimpleGraph.ConnectedComponent,
        if Disjoint N (F'.componentEdgeFinset C') then
          ∑ v ∈ F'.componentFinset C', (x - (G.degree v : ℝ))
        else (-1 : ℝ))) =
    ∏ C' : F'.toSimpleGraph.ConnectedComponent,
      (1 + ∑ v ∈ F'.componentFinset C', (x - 1 - (G.degree v : ℝ))) := by
  let choices : F'.toSimpleGraph.ConnectedComponent → Finset (Option (Sym2 V)) :=
    fun C' ↦ insert none ((F'.componentEdgeFinset C').image Option.some)
  let w : F'.toSimpleGraph.ConnectedComponent → Option (Sym2 V) → ℝ := fun C' o ↦ match o with
    | none => ∑ v ∈ F'.componentFinset C', (x - (G.degree v : ℝ)) | some _ => -1
  have hrhs_eq : (∏ C' : F'.toSimpleGraph.ConnectedComponent, ∑ o ∈ choices C', w C' o) =
      ∏ C' : F'.toSimpleGraph.ConnectedComponent,
        (1 + ∑ v ∈ F'.componentFinset C', (x - 1 - (G.degree v : ℝ))) := by
    refine Finset.prod_congr rfl fun C' _ ↦ ?_
    rw [Finset.sum_insert (by simp), Finset.sum_image (fun _ _ _ _ h ↦ Option.some.inj h)]
    simp only [w, Finset.sum_const, nsmul_eq_mul, mul_neg, mul_one]
    have hcast : ((F'.componentEdgeFinset C').card : ℝ) + 1 =
        ∑ _v ∈ F'.componentFinset C', 1 := by
      rw [Finset.sum_const, nsmul_eq_mul, mul_one]
      exact_mod_cast F'.card_componentEdgeFinset_add_one C'
    have hsub : ∑ v ∈ F'.componentFinset C', (x - 1 - (G.degree v : ℝ)) =
        ∑ v ∈ F'.componentFinset C', (x - (G.degree v : ℝ)) -
          ∑ _v ∈ F'.componentFinset C', 1 := by
      rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun v _ ↦ by ring
    linarith
  rw [← hrhs_eq, Finset.prod_univ_sum choices w]; symm
  let buildN : (F'.toSimpleGraph.ConnectedComponent → Option (Sym2 V)) → Finset (Sym2 V) :=
    fun f ↦ Finset.univ.biUnion fun C' ↦ match f C' with | none => ∅ | some e => {e}
  have hfilt_eq : ∀ f ∈ Fintype.piFinset choices, ∀ C', (buildN f).filter
      (· ∈ F'.componentEdgeFinset C') = match f C' with | none => ∅ | some e => {e} := by
    intro f hf C'; rw [Fintype.mem_piFinset] at hf; ext e
    simp only [Finset.mem_filter, buildN, Finset.mem_biUnion, Finset.mem_univ, true_and]
    have hfC' := hf C'; simp only [choices, Finset.mem_insert, Finset.mem_image] at hfC'
    refine ⟨?_, fun he ↦ ⟨⟨C', he⟩, ?_⟩⟩
    · rintro ⟨⟨C'', he''⟩, heC'⟩; by_cases hEq : C'' = C'
      · exact hEq ▸ he''
      · have hfC'' := hf C''; simp only [choices, Finset.mem_insert, Finset.mem_image] at hfC''
        rcases hfC'' with hnone | ⟨e'', he_mem, hfe''⟩
        · rw [hnone] at he''; simp at he''
        · rw [← hfe''] at he''; rw [Finset.mem_singleton.mp he''] at heC'
          exact (Finset.disjoint_left.mp
            (F'.pairwise_disjoint_componentEdgeFinset hEq) he_mem heC').elim
    · rcases hfC' with hnone | ⟨e', he', hfe'⟩
      · rw [hnone] at he; simp at he
      · rw [← hfe'] at he; rw [Finset.mem_singleton.mp he]; exact he'
  refine Finset.sum_bij (fun f _ ↦ buildN f) ?_ ?_ ?_ ?_
  · intro f hf; have hhf := hf; rw [Fintype.mem_piFinset] at hf
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun e he ↦ ?_, fun C' ↦ ?_⟩
    · obtain ⟨C', _, heC'⟩ := Finset.mem_biUnion.mp he
      have hfC' := hf C'; simp only [choices, Finset.mem_insert, Finset.mem_image] at hfC'
      rcases hfC' with hnone | ⟨e', he', hfe'⟩
      · rw [hnone] at heC'; simp at heC'
      · rw [← hfe'] at heC'; rw [Finset.mem_singleton.mp heC']
        exact F'.edgeFinsetClassical_def.symm ▸ ((F'.mem_componentEdgeFinset C' e').mp he').1
    · rw [hfilt_eq f hhf C']; cases f C' <;> simp
  · intro f₁ hf₁ f₂ hf₂ heq; ext C'
    have hC' : (match f₁ C' with | none => (∅ : Finset (Sym2 V)) | some e => {e}) =
        match f₂ C' with | none => ∅ | some e => {e} := by
      rw [← hfilt_eq f₁ hf₁ C', ← hfilt_eq f₂ hf₂ C', heq]
    cases h1 : f₁ C' <;> cases h2 : f₂ C' <;> simp only [h1, h2] at hC'
    · rfl
    · simp at hC'
    · simp at hC'
    · simp only [Finset.singleton_inj] at hC'; rw [hC']
  · intro N hN; obtain ⟨_, hNsub, hNcomp⟩ := Finset.mem_filter.mp hN
    let f : F'.toSimpleGraph.ConnectedComponent → Option (Sym2 V) := fun C' ↦
      if hne : (N.filter fun e ↦ e ∈ F'.componentEdgeFinset C').Nonempty then some hne.choose
      else none
    refine ⟨f, Fintype.mem_piFinset.mpr fun C' ↦ by
        dsimp only [f]; split_ifs with hne
        · exact Finset.mem_insert_of_mem
            (Finset.mem_image_of_mem _ (Finset.mem_filter.mp hne.choose_spec).2)
        · exact Finset.mem_insert_self _ _, ?_⟩
    ext e; simp only [buildN, Finset.mem_biUnion, Finset.mem_univ, true_and]
    refine ⟨fun ⟨C', he⟩ ↦ ?_, fun heN ↦ ?_⟩
    · dsimp only [f] at he; split_ifs at he with hne
      · rw [Finset.mem_singleton.mp he]; exact (Finset.mem_filter.mp hne.choose_spec).1
      · simp at he
    · have heF' := hNsub heN
      rw [← F'.disjiUnion_componentEdgeFinset_eq, Finset.mem_disjiUnion] at heF'
      obtain ⟨C', _, heC'⟩ := heF'
      have hne : (N.filter fun e' ↦ e' ∈ F'.componentEdgeFinset C').Nonempty :=
        ⟨e, Finset.mem_filter.mpr ⟨heN, heC'⟩⟩
      have huniq := Finset.card_le_one.mp (hNcomp C') _ hne.choose_spec
        _ (Finset.mem_filter.mpr ⟨heN, heC'⟩)
      exact ⟨C', by simp only [f, hne, ↓reduceDIte, huniq, Finset.mem_singleton]⟩
  · intro f hf; have hhf := hf; rw [Fintype.mem_piFinset] at hf
    refine Finset.prod_congr rfl fun C' _ ↦ ?_
    have hfC' := hf C'; simp only [choices, Finset.mem_insert, Finset.mem_image] at hfC'
    rcases hfC' with hnone | ⟨e, he, hfe⟩
    · have hdisj : Disjoint (buildN f) (F'.componentEdgeFinset C') :=
          Finset.disjoint_left.mpr fun x hx hxC' ↦ by
        have hx' : x ∈ (buildN f).filter (· ∈ F'.componentEdgeFinset C') :=
          Finset.mem_filter.mpr ⟨hx, hxC'⟩
        rw [hfilt_eq f hhf C', hnone] at hx'; simp at hx'
      rw [hnone, ite_eq_left_iff.mpr fun h ↦ absurd hdisj h]
    · have hnot_disj : ¬ Disjoint (buildN f) (F'.componentEdgeFinset C') :=
          Finset.not_disjoint_iff.mpr ⟨e, Finset.mem_biUnion.mpr
            ⟨C', Finset.mem_univ _, by rw [← hfe]; exact Finset.mem_singleton_self e⟩, he⟩
      rw [← hfe, ite_eq_right_iff.mpr fun h ↦ absurd h hnot_disj]

end MatchingForestBijection

end Papers.arxiv_2610_05722
