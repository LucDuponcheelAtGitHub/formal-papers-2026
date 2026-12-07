module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergey Ivanov, "The Class
   Edge-Reconstruction Number of a Maximal Planar Graph Is One or Two", arXiv:2609.02389 (v1),
   https://arxiv.org/abs/2609.02389. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.FrameworkGlobalRigidity.SphereTriangulation
public import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
public import Mathlib.Data.Multiset.Basic
public import Mathlib.Data.Multiset.Count
public import Mathlib.Data.Multiset.Filter
public import Mathlib.Order.Lattice.Nat
public import Mathlib.SetTheory.Cardinal.NatCard

import Mathlib.Data.Fintype.Card
import Mathlib.Logic.Equiv.Basic

/-!
# Edge Decks, Class Edge-Reconstruction Number, One-Card Test, and Small Orders

This module sets up the foundational definitions for edge-reconstruction within the class
$\mathcal{M}$ of finite simple maximal planar graphs (`SimpleGraph.IsMaximalPlanarGraph`),
proves the exact one-card test, classifies maximal planar graphs on $3$, $4$, and $5$ vertices, and
computes their class edge-reconstruction number (`1`) under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2609_02389.UnlabeledGraph`, `Papers.arxiv_2609_02389.unlabeledClass`:
  graph isomorphism classes of finite simple graphs, with `unlabeledClass_eq_iff` and
  `card_eq_of_unlabeledClass_eq`.
* `Papers.arxiv_2609_02389.edgeDeck`: the multiset of unlabeled single-edge-deleted cards of a
  finite simple graph, with cardinality, membership, multiplicity, isomorphism-invariance, and
  subdeck characterizations (`card_edgeDeck`, `mem_edgeDeck_iff`, `count_edgeDeck_eq_card`,
  `edgeDeck_eq_of_iso`, `subdeck_le_edgeDeck_iff`).
* `Papers.arxiv_2609_02389.IdentifiesWithinM`, `Papers.arxiv_2609_02389.cernM`:
  subdeck identification within maximal planar graphs and the class edge-reconstruction number
  $\mathrm{Cern}_{\mathcal{M}}(G)$, together with positivity (`one_le_cernM`), one-card and
  two-card characterizations (`cernM_eq_one_iff`, `cernM_le_two_of_exists_subdeck`), and
  isomorphism invariance (`cernM_eq_of_iso`).
* `Papers.arxiv_2609_02389.IsMaximalPlanarParent`, `Papers.arxiv_2609_02389.one_card_test`:
  maximal-planar parents of an unlabeled card and the exact one-card reconstruction criterion.
* `Papers.arxiv_2609_02389.small_orders_unique_and_cernM_one`,
  `Papers.arxiv_2609_02389.cernM_triangularDipyramidGraph`:
  uniqueness up to isomorphism of maximal planar graphs on $3$, $4$, and $5$ vertices ($K_3$, $K_4$,
  and $K_5 - e$) and proof that each has class edge-reconstruction number $1$.

## Source correspondence

Citing `maximal_planar_edge_reconstruction_v2.tex`
(`arXiv:2609.02389v1`):
* Section 2 (definitions of edge deck, $\mathcal{M}$-identification, $\mathrm{Cern}_{\mathcal{M}}$,
  and maximal-planar parent): `UnlabeledGraph`, `unlabeledClass`, `edgeDeck`, `IdentifiesWithinM`,
  `cernM`, `IsMaximalPlanarParent`.
* : `one_card_test`.
* : `isMaximalPlanarGraph_completeGraph_fin_three`,
  `iso_completeGraph_fin_three_of_card_three`, `iso_completeGraph_fin_four_of_card_four`,
  `iso_triangularDipyramidGraph_of_card_five`, `cernM_eq_one_of_card_le_five`,
  `small_orders_unique_and_cernM_one`.
* : `cernM_triangularDipyramidGraph`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_02389

/-! ### Unlabeled finite simple graphs -/

/-- Graph-isomorphism setoid on pairs `(n, G)` of a vertex count and a simple graph on `Fin n`. -/
@[expose] def graphIsoSetoid : Setoid (Σ n : ℕ, SimpleGraph (Fin n)) where
  r a b := Nonempty (a.2 ≃g b.2)
  iseqv :=
    ⟨fun _ ↦ ⟨SimpleGraph.Iso.refl⟩,
     fun ⟨e⟩ ↦ ⟨e.symm⟩,
     fun ⟨e₁⟩ ⟨e₂⟩ ↦ ⟨e₁.trans e₂⟩⟩

/-- Unfolding characterization of `graphIsoSetoid`. -/
@[simp, grind =]
theorem graphIsoSetoid_r (a b : Σ n : ℕ, SimpleGraph (Fin n)) :
    graphIsoSetoid.r a b ↔ Nonempty (a.2 ≃g b.2) := Iff.rfl

/-- Isomorphism classes of finite simple graphs. -/
@[expose] def UnlabeledGraph : Type :=
  Quotient graphIsoSetoid

/-- Definitional expansion of `UnlabeledGraph`. -/
theorem unlabeledGraph_def : UnlabeledGraph = Quotient graphIsoSetoid := rfl

/-- Classical decidable equality on `UnlabeledGraph`. -/
noncomputable instance instDecidableEqUnlabeledGraph : DecidableEq UnlabeledGraph :=
  Classical.decEq _

/-- The isomorphism class of a finite simple graph `G`, obtained by transporting `G` to
`Fin (Nat.card V)` along `(Finite.equivFin V).symm`. -/
noncomputable def unlabeledClass {V : Type*} [Finite V] (G : SimpleGraph V) : UnlabeledGraph :=
  Quotient.mk graphIsoSetoid ⟨Nat.card V, G.comap (Finite.equivFin V).symm⟩

/-- Definitional expansion of `unlabeledClass`. -/
theorem unlabeledClass_def {V : Type*} [Finite V] (G : SimpleGraph V) :
    unlabeledClass G =
      Quotient.mk graphIsoSetoid ⟨Nat.card V, G.comap (Finite.equivFin V).symm⟩ := by
  rfl

/-- Two finite simple graphs represent the same `UnlabeledGraph` if and only if they are
graph-isomorphic. -/
@[simp]
theorem unlabeledClass_eq_iff {V W : Type*} [Finite V] [Finite W]
    {G : SimpleGraph V} {H : SimpleGraph W} :
    unlabeledClass G = unlabeledClass H ↔ Nonempty (G ≃g H) := by
  rw [unlabeledClass_def, unlabeledClass_def]
  change (Quotient.mk graphIsoSetoid ⟨Nat.card V, G.comap (Finite.equivFin V).symm⟩ :
      Quotient graphIsoSetoid) =
    Quotient.mk graphIsoSetoid ⟨Nat.card W, H.comap (Finite.equivFin W).symm⟩ ↔
      Nonempty (G ≃g H)
  rw [Quotient.eq]
  change Nonempty ((G.comap (Finite.equivFin V).symm) ≃g (H.comap (Finite.equivFin W).symm)) ↔
    Nonempty (G ≃g H)
  let eV : G.comap (Finite.equivFin V).symm ≃g G :=
    SimpleGraph.Iso.comap (Finite.equivFin V).symm G
  let eW : H.comap (Finite.equivFin W).symm ≃g H :=
    SimpleGraph.Iso.comap (Finite.equivFin W).symm H
  exact ⟨fun ⟨e⟩ ↦ ⟨eV.symm.trans (e.trans eW)⟩, fun ⟨e⟩ ↦ ⟨eV.trans (e.trans eW.symm)⟩⟩

/-- Isomorphic finite simple graphs have the same unlabeled isomorphism class. -/
theorem unlabeledClass_of_iso {V W : Type*} [Finite V] [Finite W]
    {G : SimpleGraph V} {H : SimpleGraph W} (hiso : Nonempty (G ≃g H)) :
    unlabeledClass G = unlabeledClass H :=
  unlabeledClass_eq_iff.mpr hiso

/-- Equality of unlabeled graph classes implies equality of vertex cardinalities. -/
theorem card_eq_of_unlabeledClass_eq {V W : Type*} [Finite V] [Finite W]
    {G : SimpleGraph V} {H : SimpleGraph W} (h : unlabeledClass G = unlabeledClass H) :
    Nat.card V = Nat.card W := by
  obtain ⟨e⟩ := unlabeledClass_eq_iff.mp h
  exact Nat.card_congr e.toEquiv

/-- Every `X : UnlabeledGraph` is represented by a concrete graph on `Fin n`. -/
theorem exists_unlabeledClass (X : UnlabeledGraph) :
    ∃ (n : ℕ) (G : SimpleGraph (Fin n)), unlabeledClass G = X :=
  Quotient.inductionOn X fun ⟨n, G⟩ ↦
    ⟨n, G, by
      rw [unlabeledClass_def]
      change (Quotient.mk graphIsoSetoid ⟨Nat.card (Fin n),
          G.comap (Finite.equivFin (Fin n)).symm⟩ : Quotient graphIsoSetoid) =
        Quotient.mk graphIsoSetoid ⟨n, G⟩
      exact Quotient.eq.mpr ⟨SimpleGraph.Iso.comap (Finite.equivFin (Fin n)).symm G⟩⟩

/-! ### Edge decks and edge-deleted cards -/

/-- A graph isomorphism `φ : G ≃g H` restricts to a graph isomorphism between single-edge
deletions `G.deleteEdges {e}` and `H.deleteEdges {e.map φ}`. -/
def isoDeleteEdgesSingleton {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (φ : G ≃g H) (e : Sym2 V) :
    G.deleteEdges {e} ≃g H.deleteEdges {e.map φ} where
  toEquiv := φ.toEquiv
  map_rel_iff' {u v} := by
    simp only [SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff]
    have hadj : H.Adj (φ.toEquiv u) (φ.toEquiv v) ↔ G.Adj u v := φ.map_rel_iff
    have heq : s(φ.toEquiv u, φ.toEquiv v) = e.map φ ↔ s(u, v) = e := by
      change Sym2.map φ s(u, v) = e.map φ ↔ s(u, v) = e
      exact (Sym2.map.injective φ.injective).eq_iff
    rw [hadj, heq]

/-- Definitional action of `isoDeleteEdgesSingleton` on vertices. -/
@[simp]
theorem isoDeleteEdgesSingleton_apply {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (φ : G ≃g H) (e : Sym2 V) (v : V) :
    isoDeleteEdgesSingleton φ e v = φ v := by
  rfl

/-- The edge deck $\mathrm{ED}(G)$ of a finite simple graph $G$: the multiset of isomorphism
classes of all single-edge-deleted subgraphs `G.deleteEdges {e}` for `e ∈ G.edgeSet`. -/
noncomputable def edgeDeck {V : Type*} [Finite V] (G : SimpleGraph V) :
    Multiset UnlabeledGraph :=
  let _ : Fintype G.edgeSet := Fintype.ofFinite G.edgeSet
  (Finset.univ : Finset G.edgeSet).val.map fun e ↦ unlabeledClass (G.deleteEdges {e.1})

/-- Definitional expansion of `edgeDeck`. -/
theorem edgeDeck_def {V : Type*} [Finite V] (G : SimpleGraph V) :
    edgeDeck G =
      let _ : Fintype G.edgeSet := Fintype.ofFinite G.edgeSet
      (Finset.univ : Finset G.edgeSet).val.map fun e ↦ unlabeledClass (G.deleteEdges {e.1}) := by
  rfl

/-- Expansion of `edgeDeck` using any `[Fintype G.edgeSet]` instance. -/
theorem edgeDeck_eq_map_univ {V : Type*} [Finite V] (G : SimpleGraph V) [Fintype G.edgeSet] :
    edgeDeck G =
      (Finset.univ : Finset G.edgeSet).val.map fun e ↦ unlabeledClass (G.deleteEdges {e.1}) := by
  rw [edgeDeck_def, Subsingleton.elim (Fintype.ofFinite G.edgeSet) ‹Fintype G.edgeSet›]

/-- Expansion of `edgeDeck` over `G.edgeFinset`. -/
theorem edgeDeck_eq_map_edgeFinset {V : Type*} [Finite V] (G : SimpleGraph V)
    [Fintype G.edgeSet] :
    edgeDeck G = G.edgeFinset.val.map fun e ↦ unlabeledClass (G.deleteEdges {e}) := by
  rw [edgeDeck_eq_map_univ]
  have hfin : G.edgeFinset = (Finset.univ : Finset G.edgeSet).map
      ⟨Subtype.val, Subtype.val_injective⟩ := by
    ext e
    simp
  rw [hfin, Finset.map_val, Multiset.map_map]
  rfl

/-- The cardinality of the edge deck equals the number of edges of $G$. -/
theorem card_edgeDeck {V : Type*} [Finite V] (G : SimpleGraph V) :
    (edgeDeck G).card = G.edgeSet.ncard := by
  let _ : Fintype G.edgeSet := Fintype.ofFinite G.edgeSet
  rw [edgeDeck_eq_map_univ, Multiset.card_map, Finset.card_val, Finset.card_univ,
    ← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]

/-- The cardinality of the edge deck equals `Nat.card G.edgeSet`. -/
theorem card_edgeDeck_eq_natCard {V : Type*} [Finite V] (G : SimpleGraph V) :
    (edgeDeck G).card = Nat.card G.edgeSet := by
  rw [card_edgeDeck, Nat.card_coe_set_eq]

/-- Membership characterization for `edgeDeck`: an unlabeled graph lies in `edgeDeck G` if and
only if it is realized by deleting a single edge of $G$. -/
theorem mem_edgeDeck_iff {V : Type*} [Finite V] {G : SimpleGraph V} {X : UnlabeledGraph} :
    X ∈ edgeDeck G ↔ ∃ e ∈ G.edgeSet, unlabeledClass (G.deleteEdges {e}) = X := by
  let _ : Fintype G.edgeSet := Fintype.ofFinite G.edgeSet
  rw [edgeDeck_eq_map_univ, Multiset.mem_map]
  exact ⟨fun ⟨⟨e, he⟩, _, hX⟩ ↦ ⟨e, he, hX⟩,
    fun ⟨e, he, hX⟩ ↦ ⟨⟨e, he⟩, Finset.mem_univ _, hX⟩⟩

private theorem card_filter_univ_eq_natCard {α : Type*} [Fintype α] (p : α → Prop)
    [DecidablePred p] :
    (Finset.univ.filter p).card = Nat.card {x : α // p x} := by
  rw [Nat.card_eq_fintype_card]
  exact (Fintype.card_subtype p).symm

/-- Multiplicity of a card $X$ in `edgeDeck G` as the cardinality of matching edge deletions. -/
theorem count_edgeDeck_eq_card {V : Type*} [Finite V] [DecidableEq UnlabeledGraph]
    (G : SimpleGraph V) (X : UnlabeledGraph) :
    (edgeDeck G).count X =
      Nat.card {e : G.edgeSet // unlabeledClass (G.deleteEdges {e.1}) = X} := by
  classical
  let _ : Fintype G.edgeSet := Fintype.ofFinite G.edgeSet
  rw [edgeDeck_eq_map_univ, Multiset.count_map]
  have hflt :
      ((Finset.univ : Finset G.edgeSet).val.filter fun e : G.edgeSet ↦
        X = unlabeledClass (G.deleteEdges {e.1})) =
      (Finset.univ.filter fun e : G.edgeSet ↦
        unlabeledClass (G.deleteEdges {e.1}) = X).val := by
    rw [Finset.filter_val]
    congr 1
    ext e
    simp only [eq_comm]
  rw [hflt, Finset.card_val, card_filter_univ_eq_natCard]

/-- Multiplicity of a card $X$ in `edgeDeck G` expressed as `Set.ncard`. -/
theorem count_edgeDeck_eq_ncard {V : Type*} [Finite V] [DecidableEq UnlabeledGraph]
    (G : SimpleGraph V) (X : UnlabeledGraph) :
    (edgeDeck G).count X =
      {e ∈ G.edgeSet | unlabeledClass (G.deleteEdges {e}) = X}.ncard := by
  rw [count_edgeDeck_eq_card, ← Nat.card_coe_set_eq]
  refine Nat.card_congr ?_
  exact
    { toFun := fun ⟨⟨e, he⟩, h⟩ ↦ ⟨e, he, h⟩
      invFun := fun ⟨e, he, h⟩ ↦ ⟨⟨e, he⟩, h⟩
      left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
      right_inv := fun ⟨_, _, _⟩ ↦ rfl }

/-- Multiplicity of a card $X$ in `edgeDeck G` as a filtered `Finset.card`. -/
theorem count_edgeDeck_eq_finsetCard {V : Type*} [Finite V] [DecidableEq UnlabeledGraph]
    (G : SimpleGraph V) (X : UnlabeledGraph) [Fintype G.edgeSet]
    [DecidablePred fun e : G.edgeSet ↦ unlabeledClass (G.deleteEdges {e.1}) = X] :
    (edgeDeck G).count X =
      (Finset.univ.filter fun e : G.edgeSet ↦
        unlabeledClass (G.deleteEdges {e.1}) = X).card := by
  rw [count_edgeDeck_eq_card, card_filter_univ_eq_natCard]

/-- Isomorphic finite simple graphs have equal edge decks. -/
theorem edgeDeck_eq_of_iso {V W : Type*} [Finite V] [Finite W]
    {G : SimpleGraph V} {H : SimpleGraph W} (hiso : Nonempty (G ≃g H)) :
    edgeDeck G = edgeDeck H := by
  obtain ⟨φ⟩ := hiso
  let _ : Fintype G.edgeSet := Fintype.ofFinite G.edgeSet
  let _ : Fintype H.edgeSet := Fintype.ofFinite H.edgeSet
  rw [edgeDeck_eq_map_univ G, edgeDeck_eq_map_univ H]
  have huniv :
      (Finset.univ : Finset H.edgeSet) =
        (Finset.univ : Finset G.edgeSet).map φ.mapEdgeSet.toEmbedding := by
    exact (Finset.map_univ_equiv φ.mapEdgeSet).symm
  rw [huniv, Finset.map_val, Multiset.map_map]
  refine Multiset.map_congr rfl fun e _ ↦ ?_
  change unlabeledClass (G.deleteEdges {e.1}) = unlabeledClass (H.deleteEdges {(φ.mapEdgeSet e).1})
  exact unlabeledClass_of_iso ⟨isoDeleteEdgesSingleton φ e.1⟩

private lemma exists_le_map_of_le_map {α β : Type*} (f : α → β) {s : Multiset β}
    {t : Multiset α} (h : s ≤ t.map f) : ∃ u ≤ t, u.map f = s := by
  induction s using Multiset.induction_on generalizing t with
  | empty => exact ⟨0, Multiset.zero_le t, rfl⟩
  | cons b s ih =>
    have hb : b ∈ t.map f := Multiset.mem_of_le h (Multiset.mem_cons_self b s)
    obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.mp hb
    classical
    have hmap : t.map f = f a ::ₘ (t.erase a).map f := by
      conv_lhs => rw [← Multiset.cons_erase ha, Multiset.map_cons]
    rw [hmap, Multiset.cons_le_cons_iff] at h
    obtain ⟨u, hu, hus⟩ := ih h
    refine ⟨a ::ₘ u, ?_, ?_⟩
    · conv_rhs => rw [← Multiset.cons_erase ha]
      exact Multiset.cons_le_cons a hu
    · rw [Multiset.map_cons, hus]

/-- Subdeck characterization: `S ≤ edgeDeck G` if and only if `S` arises as the image of some
finset of physical edges of $G$. -/
theorem subdeck_le_edgeDeck_iff {V : Type*} [Finite V] {G : SimpleGraph V}
    {S : Multiset UnlabeledGraph} :
    S ≤ edgeDeck G ↔
      ∃ E : Finset G.edgeSet, S = E.val.map fun e ↦ unlabeledClass (G.deleteEdges {e.1}) := by
  let f : G.edgeSet → UnlabeledGraph := fun e ↦ unlabeledClass (G.deleteEdges {e.1})
  let _ : Fintype G.edgeSet := Fintype.ofFinite G.edgeSet
  constructor
  · intro hS
    rw [edgeDeck_eq_map_univ] at hS
    obtain ⟨u, hu_le, hu_map⟩ := exists_le_map_of_le_map f hS
    have hu_nodup : u.Nodup :=
      Multiset.nodup_of_le hu_le (Finset.univ : Finset G.edgeSet).nodup
    exact ⟨⟨u, hu_nodup⟩, hu_map.symm⟩
  · rintro ⟨E, rfl⟩
    rw [edgeDeck_eq_map_univ]
    exact Multiset.map_le_map (Finset.val_le_iff.mpr (Finset.subset_univ E))

/-- Count characterization of `S ≤ edgeDeck G`. -/
theorem subdeck_le_edgeDeck_iff_count {V : Type*} [Finite V] [DecidableEq UnlabeledGraph]
    {G : SimpleGraph V} {S : Multiset UnlabeledGraph} :
    S ≤ edgeDeck G ↔
      ∀ X : UnlabeledGraph,
        S.count X ≤ Nat.card {e : G.edgeSet // unlabeledClass (G.deleteEdges {e.1}) = X} := by
  simp_rw [Multiset.le_iff_count, count_edgeDeck_eq_card]

/-- Any two distinct edges of $G$ yield a two-card subdeck of `edgeDeck G`. -/
theorem pair_le_edgeDeck_of_ne {V : Type*} [Finite V] {G : SimpleGraph V}
    {e₁ e₂ : G.edgeSet} (hne : e₁ ≠ e₂) :
    ({unlabeledClass (G.deleteEdges {e₁.1}), unlabeledClass (G.deleteEdges {e₂.1})} :
        Multiset UnlabeledGraph) ≤ edgeDeck G := by
  classical
  refine subdeck_le_edgeDeck_iff.mpr ⟨{e₁, e₂}, ?_⟩
  have hval : ({e₁, e₂} : Finset G.edgeSet).val = e₁ ::ₘ {e₂} := by
    rw [Finset.insert_val_of_notMem (by simp [hne]), Finset.singleton_val]
  rw [hval, Multiset.map_cons, Multiset.map_singleton]
  rfl

/-! ### Identification within maximal planar graphs and $\mathrm{Cern}_{\mathcal{M}}$ -/

/-- A subdeck `S` identifies `G` within the class $\mathcal{M}$ of maximal planar graphs if
`S ≤ edgeDeck G` and every maximal planar graph on a finite `Fin n` whose edge deck contains `S`
is isomorphic to `G`. -/
def IdentifiesWithinM {V : Type*} [Finite V] (G : SimpleGraph V)
    (S : Multiset UnlabeledGraph) : Prop :=
  S ≤ edgeDeck G ∧
    ∀ (n : ℕ) (H : SimpleGraph (Fin n)),
      H.IsMaximalPlanarGraph → S ≤ edgeDeck H → Nonempty (H ≃g G)

/-- Definitional expansion of `IdentifiesWithinM`. -/
theorem identifiesWithinM_def {V : Type*} [Finite V] (G : SimpleGraph V)
    (S : Multiset UnlabeledGraph) :
    IdentifiesWithinM G S =
      (S ≤ edgeDeck G ∧
        ∀ (n : ℕ) (H : SimpleGraph (Fin n)),
          H.IsMaximalPlanarGraph → S ≤ edgeDeck H → Nonempty (H ≃g G)) := by
  rfl

/-- Unfolding characterization of `IdentifiesWithinM`. -/
theorem identifiesWithinM_iff {V : Type*} [Finite V] {G : SimpleGraph V}
    {S : Multiset UnlabeledGraph} :
    IdentifiesWithinM G S ↔
      S ≤ edgeDeck G ∧
        ∀ (n : ℕ) (H : SimpleGraph (Fin n)),
          H.IsMaximalPlanarGraph → S ≤ edgeDeck H → Nonempty (H ≃g G) := by
  rfl

/-- Universe-polymorphic elimination of `IdentifiesWithinM`: if `S` identifies `G` within
$\mathcal{M}$, then every maximal planar graph `H` on any finite vertex type `W` with
`S ≤ edgeDeck H` is isomorphic to `G`. -/
theorem IdentifiesWithinM.forall_iso {V : Type*} [Finite V] {G : SimpleGraph V}
    {S : Multiset UnlabeledGraph} (h : IdentifiesWithinM G S)
    {W : Type*} [Finite W] (H : SimpleGraph W)
    (hH : H.IsMaximalPlanarGraph) (hSH : S ≤ edgeDeck H) :
    Nonempty (H ≃g G) := by
  rw [identifiesWithinM_iff] at h
  let e : Fin (Nat.card W) ≃ W := (Finite.equivFin W).symm
  let H' : SimpleGraph (Fin (Nat.card W)) := H.comap e
  let φ : H' ≃g H := SimpleGraph.Iso.comap e H
  have hH' : H'.IsMaximalPlanarGraph := φ.isMaximalPlanarGraph_iff.mpr hH
  have hSH' : S ≤ edgeDeck H' := by
    rwa [edgeDeck_eq_of_iso ⟨φ⟩]
  obtain ⟨ψ⟩ := h.2 (Nat.card W) H' hH' hSH'
  exact ⟨φ.symm.trans ψ⟩

/-- Identification within $\mathcal{M}$ is preserved under graph isomorphism. -/
theorem IdentifiesWithinM.of_iso {V W : Type*} [Finite V] [Finite W]
    {G : SimpleGraph V} {H : SimpleGraph W} (hiso : Nonempty (G ≃g H))
    {S : Multiset UnlabeledGraph} (hG : IdentifiesWithinM G S) :
    IdentifiesWithinM H S := by
  rw [identifiesWithinM_iff] at hG ⊢
  obtain ⟨φ⟩ := hiso
  refine ⟨edgeDeck_eq_of_iso ⟨φ⟩ ▸ hG.1, fun n K hK hSK ↦ ?_⟩
  obtain ⟨ψ⟩ := hG.2 n K hK hSK
  exact ⟨ψ.trans φ⟩

/-- Equivalence of `IdentifiesWithinM` across isomorphic graphs. -/
theorem identifiesWithinM_iff_of_iso {V W : Type*} [Finite V] [Finite W]
    {G : SimpleGraph V} {H : SimpleGraph W} (hiso : Nonempty (G ≃g H))
    {S : Multiset UnlabeledGraph} :
    IdentifiesWithinM G S ↔ IdentifiesWithinM H S :=
  ⟨IdentifiesWithinM.of_iso hiso,
    IdentifiesWithinM.of_iso ⟨hiso.some.symm⟩⟩

/-- The complete graph $K_3$ on `Fin 3` is maximal planar. -/
theorem isMaximalPlanarGraph_completeGraph_fin_three :
    (SimpleGraph.completeGraph (Fin 3)).IsMaximalPlanarGraph := by
  rw [SimpleGraph.isMaximalPlanarGraph_iff, Nat.card_eq_fintype_card, Fintype.card_fin]
  refine ⟨by decide, SimpleGraph.isKuratowskiPlanar_of_card_le_four _ (by simp), ?_⟩
  rw [← SimpleGraph.coe_edgeFinset (SimpleGraph.completeGraph (Fin 3)), Set.ncard_coe_finset]
  decide

/-- The empty subdeck cannot identify any graph within $\mathcal{M}$, since both
$K_3$ and $K_4$ are maximal planar with non-isomorphic vertex cardinalities. -/
theorem not_identifiesWithinM_empty {V : Type*} [Finite V] {G : SimpleGraph V} :
    ¬ IdentifiesWithinM G 0 := by
  intro h0
  rw [identifiesWithinM_iff] at h0
  obtain ⟨e3⟩ :=
    h0.2 3 (SimpleGraph.completeGraph (Fin 3)) isMaximalPlanarGraph_completeGraph_fin_three
      (Multiset.zero_le _)
  obtain ⟨e4⟩ :=
    h0.2 4 (SimpleGraph.completeGraph (Fin 4))
      SimpleGraph.isMaximalPlanarGraph_completeGraph_fin_four (Multiset.zero_le _)
  have hc3 : 3 = Nat.card V := by
    simpa [Nat.card_eq_fintype_card] using Nat.card_congr e3.toEquiv
  have hc4 : 4 = Nat.card V := by
    simpa [Nat.card_eq_fintype_card] using Nat.card_congr e4.toEquiv
  omega

/-- The class edge-reconstruction number $\mathrm{Cern}_{\mathcal{M}}(G)$ of a finite simple
graph $G$ within the class $\mathcal{M}$ of maximal planar graphs: the minimum cardinality of a
subdeck of `edgeDeck G` that identifies $G$ within $\mathcal{M}$ (defaulting to `0` if no such
subdeck exists). -/
noncomputable def cernM {V : Type*} [Finite V] (G : SimpleGraph V) : ℕ :=
  sInf {k : ℕ | ∃ S : Multiset UnlabeledGraph, S.card = k ∧ IdentifiesWithinM G S}

/-- Definitional expansion of `cernM`. -/
theorem cernM_def {V : Type*} [Finite V] (G : SimpleGraph V) :
    cernM G =
      sInf {k : ℕ | ∃ S : Multiset UnlabeledGraph, S.card = k ∧ IdentifiesWithinM G S} := by
  rfl

/-- Any identifying subdeck `S` bounds `cernM G` from above by `S.card`. -/
theorem cernM_le_of_identifiesWithinM {V : Type*} [Finite V] {G : SimpleGraph V}
    {S : Multiset UnlabeledGraph} (hS : IdentifiesWithinM G S) :
    cernM G ≤ S.card := by
  rw [cernM_def]
  exact Nat.sInf_le ⟨S, rfl, hS⟩

/-- If `G` admits at least one identifying subdeck within $\mathcal{M}$, then the infimum `cernM G`
is attained by some identifying subdeck of cardinality `cernM G`. -/
theorem exists_subdeck_of_cernM {V : Type*} [Finite V] {G : SimpleGraph V}
    (hex : ∃ S : Multiset UnlabeledGraph, IdentifiesWithinM G S) :
    ∃ S : Multiset UnlabeledGraph, S.card = cernM G ∧ IdentifiesWithinM G S := by
  obtain ⟨S₀, hS₀⟩ := hex
  have hne : {k : ℕ | ∃ S : Multiset UnlabeledGraph, S.card = k ∧ IdentifiesWithinM G S}.Nonempty :=
    ⟨S₀.card, S₀, rfl, hS₀⟩
  rw [cernM_def]
  exact Nat.sInf_mem hne

/-- If `0 < cernM G`, then there exists an identifying subdeck of cardinality `cernM G`. -/
theorem exists_subdeck_of_pos_cernM {V : Type*} [Finite V] {G : SimpleGraph V}
    (hpos : 0 < cernM G) :
    ∃ S : Multiset UnlabeledGraph, S.card = cernM G ∧ IdentifiesWithinM G S := by
  rw [cernM_def] at hpos ⊢
  exact Nat.sInf_mem (Nat.nonempty_of_pos_sInf hpos)

/-- Any graph admitting an identifying subdeck within $\mathcal{M}$ has `1 ≤ cernM G`. -/
theorem one_le_cernM {V : Type*} [Finite V] {G : SimpleGraph V}
    (hex : ∃ S : Multiset UnlabeledGraph, IdentifiesWithinM G S) :
    1 ≤ cernM G := by
  obtain ⟨S, hScard, hSid⟩ := exists_subdeck_of_cernM hex
  by_contra hlt
  have hzero : cernM G = 0 := by omega
  rw [hzero, Multiset.card_eq_zero] at hScard
  rw [hScard] at hSid
  exact not_identifiesWithinM_empty hSid

/-- Characterization of `cernM G = 1`: a graph has class edge-reconstruction number `1` if and
only if some single card `X ∈ edgeDeck G` identifies `G` within $\mathcal{M}$. -/
theorem cernM_eq_one_iff {V : Type*} [Finite V] {G : SimpleGraph V} :
    cernM G = 1 ↔ ∃ X ∈ edgeDeck G, IdentifiesWithinM G {X} := by
  constructor
  · intro hc
    obtain ⟨S, hScard, hSid⟩ := exists_subdeck_of_pos_cernM (hc.symm ▸ Nat.one_pos)
    rw [hc, Multiset.card_eq_one] at hScard
    obtain ⟨X, rfl⟩ := hScard
    exact ⟨X, Multiset.singleton_le.mp (identifiesWithinM_iff.mp hSid).1, hSid⟩
  · rintro ⟨X, _, hSid⟩
    have hle : cernM G ≤ 1 :=
      (cernM_le_of_identifiesWithinM hSid).trans_eq (Multiset.card_singleton X)
    have hge : 1 ≤ cernM G := one_le_cernM ⟨{X}, hSid⟩
    omega

/-- Existence of an identifying subdeck of size at most `2` implies `cernM G ≤ 2`. -/
theorem cernM_le_two_of_exists_subdeck {V : Type*} [Finite V] {G : SimpleGraph V}
    (h : ∃ S : Multiset UnlabeledGraph, S.card ≤ 2 ∧ IdentifiesWithinM G S) :
    cernM G ≤ 2 := by
  obtain ⟨S, hcard, hS⟩ := h
  exact (cernM_le_of_identifiesWithinM hS).trans hcard

/-- The class edge-reconstruction number is invariant under graph isomorphism. -/
theorem cernM_eq_of_iso {V W : Type*} [Finite V] [Finite W]
    {G : SimpleGraph V} {H : SimpleGraph W} (hiso : Nonempty (G ≃g H)) :
    cernM G = cernM H := by
  simp only [cernM_def]
  congr 1
  ext k
  exact exists_congr fun S ↦
    and_congr_right fun _ ↦ identifiesWithinM_iff_of_iso hiso

/-! ### Maximal-planar parents and the one-card test -/

/-- A finite simple graph `H` is a *maximal-planar parent* of an unlabeled card `X` if `H` is
maximal planar and `X` appears in `edgeDeck H`. -/
def IsMaximalPlanarParent {W : Type*} [Finite W] (X : UnlabeledGraph)
    (H : SimpleGraph W) : Prop :=
  H.IsMaximalPlanarGraph ∧ X ∈ edgeDeck H

/-- Definitional expansion of `IsMaximalPlanarParent`. -/
theorem isMaximalPlanarParent_def {W : Type*} [Finite W] (X : UnlabeledGraph)
    (H : SimpleGraph W) :
    IsMaximalPlanarParent X H = (H.IsMaximalPlanarGraph ∧ X ∈ edgeDeck H) := by
  rfl

/-- Unfolding characterization of `IsMaximalPlanarParent`. -/
@[simp, grind =]
theorem isMaximalPlanarParent_iff {W : Type*} [Finite W] {X : UnlabeledGraph}
    {H : SimpleGraph W} :
    IsMaximalPlanarParent X H ↔ H.IsMaximalPlanarGraph ∧ X ∈ edgeDeck H := by
  rfl

/-- Being a maximal-planar parent of `X` is preserved under graph isomorphism. -/
theorem IsMaximalPlanarParent.of_iso {W W' : Type*} [Finite W] [Finite W']
    {X : UnlabeledGraph} {H : SimpleGraph W} {H' : SimpleGraph W'}
    (hH : IsMaximalPlanarParent X H) (hiso : Nonempty (H ≃g H')) :
    IsMaximalPlanarParent X H' := by
  rw [isMaximalPlanarParent_iff] at hH ⊢
  obtain ⟨φ⟩ := hiso
  exact ⟨φ.isMaximalPlanarGraph_iff.mp hH.1, edgeDeck_eq_of_iso ⟨φ⟩ ▸ hH.2⟩

/-- **One-card test**: a graph $G$ has class edge-reconstruction number one if and
only if some card $X \in \mathrm{ED}(G)$ has no nonisomorphic maximal-planar parent. -/
theorem one_card_test {V : Type*} [Finite V] {G : SimpleGraph V} :
    cernM G = 1 ↔
      ∃ X ∈ edgeDeck G,
        ∀ {W : Type*} [Finite W] (H : SimpleGraph W),
          IsMaximalPlanarParent X H → Nonempty (H ≃g G) := by
  constructor
  · intro hc
    obtain ⟨X, hX, hSid⟩ := cernM_eq_one_iff.mp hc
    exact ⟨X, hX, fun H hpar ↦ hSid.forall_iso H hpar.1 (Multiset.singleton_le.mpr hpar.2)⟩
  · rintro ⟨X, hX, hpar⟩
    have hSid : IdentifiesWithinM G {X} := by
      refine identifiesWithinM_iff.mpr ⟨Multiset.singleton_le.mpr hX, fun n H hH hSH ↦ ?_⟩
      let H' : SimpleGraph (ULift (Fin n)) := H.comap Equiv.ulift
      let φ : H' ≃g H := SimpleGraph.Iso.comap Equiv.ulift H
      have hpar' : IsMaximalPlanarParent X H' :=
        IsMaximalPlanarParent.of_iso
          (isMaximalPlanarParent_iff.mpr ⟨hH, Multiset.singleton_le.mp hSH⟩) ⟨φ.symm⟩
      obtain ⟨ψ⟩ := hpar H' hpar'
      exact ⟨φ.symm.trans ψ⟩
    exact cernM_eq_one_iff.mpr ⟨X, hX, hSid⟩

/-! ### Small orders ($n = 3, 4, 5$) and $K_5 - e$ -/

private lemma eq_completeGraph_of_card_edgeFinset_eq {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (hcard : G.edgeFinset.card = n.choose 2) :
    G = SimpleGraph.completeGraph (Fin n) := by
  apply SimpleGraph.edgeFinset_inj.mp
  apply Finset.eq_of_subset_of_card_le (SimpleGraph.edgeFinset_mono le_top)
  rw [SimpleGraph.card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin, hcard]

/-- Up to isomorphism, $K_3$ is the unique maximal planar graph on $3$ vertices. -/
theorem iso_completeGraph_fin_three_of_card_three {V : Type*} [Finite V] {G : SimpleGraph V}
    (hcard : Nat.card V = 3) (hG : G.IsMaximalPlanarGraph) :
    Nonempty (G ≃g SimpleGraph.completeGraph (Fin 3)) := by
  classical
  let e : V ≃ Fin 3 := Finite.equivFinOfCardEq hcard
  let G' : SimpleGraph (Fin 3) := G.comap e.symm
  let φ : G' ≃g G := SimpleGraph.Iso.comap e.symm G
  have hG' : G'.IsMaximalPlanarGraph := φ.isMaximalPlanarGraph_iff.mpr hG
  have hedge : G'.edgeFinset.card = Nat.choose 3 2 := by
    have hnc := hG'.2.2
    rw [← SimpleGraph.coe_edgeFinset G', Set.ncard_coe_finset, Nat.card_eq_fintype_card,
      Fintype.card_fin] at hnc
    rw [show Nat.choose 3 2 = 3 by decide]
    omega
  rw [eq_completeGraph_of_card_edgeFinset_eq G' hedge] at φ
  exact ⟨φ.symm⟩

/-- Up to isomorphism, $K_4$ is the unique maximal planar graph on $4$ vertices. -/
theorem iso_completeGraph_fin_four_of_card_four {V : Type*} [Finite V] {G : SimpleGraph V}
    (hcard : Nat.card V = 4) (hG : G.IsMaximalPlanarGraph) :
    Nonempty (G ≃g SimpleGraph.completeGraph (Fin 4)) := by
  classical
  let e : V ≃ Fin 4 := Finite.equivFinOfCardEq hcard
  let G' : SimpleGraph (Fin 4) := G.comap e.symm
  let φ : G' ≃g G := SimpleGraph.Iso.comap e.symm G
  have hG' : G'.IsMaximalPlanarGraph := φ.isMaximalPlanarGraph_iff.mpr hG
  have hedge : G'.edgeFinset.card = Nat.choose 4 2 := by
    have hnc := hG'.2.2
    rw [← SimpleGraph.coe_edgeFinset G', Set.ncard_coe_finset, Nat.card_eq_fintype_card,
      Fintype.card_fin] at hnc
    rw [show Nat.choose 4 2 = 6 by decide]
    omega
  rw [eq_completeGraph_of_card_edgeFinset_eq G' hedge] at φ
  exact ⟨φ.symm⟩

/-- Up to isomorphism, $K_5 - e$ (`SimpleGraph.triangularDipyramidGraph`) is the unique maximal
planar graph on $5$ vertices. -/
theorem iso_triangularDipyramidGraph_of_card_five {V : Type*} [Finite V] {G : SimpleGraph V}
    (hcard : Nat.card V = 5) (hG : G.IsMaximalPlanarGraph) :
    Nonempty (G ≃g SimpleGraph.triangularDipyramidGraph) := by
  classical
  let e : V ≃ Fin 5 := Finite.equivFinOfCardEq hcard
  let G' : SimpleGraph (Fin 5) := G.comap e.symm
  let φ : G' ≃g G := SimpleGraph.Iso.comap e.symm G
  have hG' : G'.IsMaximalPlanarGraph := φ.isMaximalPlanarGraph_iff.mpr hG
  have hcardG' : G'.edgeFinset.card = 9 := by
    have hnc := hG'.2.2
    rw [← SimpleGraph.coe_edgeFinset G', Set.ncard_coe_finset, Nat.card_eq_fintype_card,
      Fintype.card_fin] at hnc
    omega
  have hsub : G'.edgeFinset ⊆ (⊤ : SimpleGraph (Fin 5)).edgeFinset :=
    SimpleGraph.edgeFinset_mono le_top
  have hcardTop : (⊤ : SimpleGraph (Fin 5)).edgeFinset.card = 10 := by
    rw [SimpleGraph.card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin]
    decide
  have hsdiff : ((⊤ : SimpleGraph (Fin 5)).edgeFinset \ G'.edgeFinset).card = 1 := by
    rw [Finset.card_sdiff_of_subset hsub, hcardTop, hcardG']
  obtain ⟨e₀, he₀⟩ := Finset.card_eq_one.mp hsdiff
  have he₀_mem : e₀ ∈ (⊤ : SimpleGraph (Fin 5)).edgeFinset \ G'.edgeFinset := by
    rw [he₀]
    exact Finset.mem_singleton_self e₀
  induction e₀ using Sym2.ind with | _ u v =>
  rw [Finset.mem_sdiff, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at he₀_mem
  have huv : u ≠ v := he₀_mem.1
  let τ₁ : Equiv.Perm (Fin 5) := Equiv.swap u 3
  let τ₂ : Equiv.Perm (Fin 5) := Equiv.swap (τ₁ v) 4
  let σ : Equiv.Perm (Fin 5) := τ₁.trans τ₂
  have hτ₁v : τ₁ v ≠ 3 := by
    intro h
    apply huv
    rw [← Equiv.swap_apply_left u 3] at h
    exact (τ₁.injective h).symm
  have hσu : σ u = 3 := by
    dsimp [σ]
    change τ₂ (τ₁ u) = 3
    have h1 : τ₁ u = 3 := Equiv.swap_apply_left u 3
    rw [h1]
    exact Equiv.swap_apply_of_ne_of_ne hτ₁v.symm (by decide)
  have hσv : σ v = 4 := by
    dsimp [σ, τ₂]
    exact Equiv.swap_apply_left (τ₁ v) 4
  let ψ : G' ≃g SimpleGraph.triangularDipyramidGraph :=
    { toEquiv := σ
      map_rel_iff' := fun {a b} ↦ by
        simp only [SimpleGraph.triangularDipyramidGraph_adj, σ.injective.ne_iff]
        by_cases hab : a = b
        · subst hab
          simp
        · have hmem : s(a, b) ∈ (⊤ : SimpleGraph (Fin 5)).edgeFinset := by
            rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
            exact hab
          have hadj_iff : G'.Adj a b ↔ s(a, b) ≠ s(u, v) := by
            rw [← SimpleGraph.mem_edgeSet, ← SimpleGraph.mem_edgeFinset]
            constructor
            · intro ha heq
              exact he₀_mem.2 (heq ▸ ha)
            · intro hne
              by_contra hnot
              have hs : s(a, b) ∈ (⊤ : SimpleGraph (Fin 5)).edgeFinset \ G'.edgeFinset :=
                Finset.mem_sdiff.mpr ⟨hmem, hnot⟩
              rw [he₀, Finset.mem_singleton] at hs
              exact hne hs
          rw [hadj_iff]
          constructor
          · rintro ⟨_, hnot⟩ heq
            rw [Sym2.eq_iff] at heq
            rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact hnot (Or.inl ⟨hσu, hσv⟩)
            · exact hnot (Or.inr ⟨hσv, hσu⟩)
          · intro hne
            refine ⟨hab, ?_⟩
            rintro (⟨ha3, hb4⟩ | ⟨ha4, hb3⟩)
            · apply hne
              rw [Sym2.eq_iff]
              exact Or.inl ⟨σ.injective (ha3.trans hσu.symm), σ.injective (hb4.trans hσv.symm)⟩
            · apply hne
              rw [Sym2.eq_iff]
              exact Or.inr ⟨σ.injective (ha4.trans hσv.symm), σ.injective (hb3.trans hσu.symm)⟩ }
  exact ⟨φ.symm.trans ψ⟩

/-- Every maximal planar graph on at most `5` vertices has class edge-reconstruction number
`1`. -/
theorem cernM_eq_one_of_card_le_five {V : Type*} [Finite V] {G : SimpleGraph V}
    (hG : G.IsMaximalPlanarGraph) (hle : Nat.card V ≤ 5) : cernM G = 1 := by
  have hge3 : 3 ≤ Nat.card V := hG.1
  have hedge_pos : 0 < G.edgeSet.ncard := by
    have hnc := hG.2.2
    omega
  obtain ⟨e, he⟩ := Set.nonempty_of_ncard_ne_zero (Nat.ne_of_gt hedge_pos)
  refine one_card_test.{_, 0}.mpr ⟨unlabeledClass (G.deleteEdges {e}), ?_, ?_⟩
  · exact mem_edgeDeck_iff.mpr ⟨e, he, rfl⟩
  · intro W _ H hpar
    obtain ⟨f, _, hf⟩ := mem_edgeDeck_iff.mp (isMaximalPlanarParent_iff.mp hpar).2
    have hcard_eq : Nat.card W = Nat.card V := card_eq_of_unlabeledClass_eq hf
    have hcases : Nat.card V = 3 ∨ Nat.card V = 4 ∨ Nat.card V = 5 := by omega
    rcases hcases with h3 | h4 | h5
    · obtain ⟨φH⟩ :=
        iso_completeGraph_fin_three_of_card_three (hcard_eq.trans h3) hpar.1
      obtain ⟨φG⟩ := iso_completeGraph_fin_three_of_card_three h3 hG
      exact ⟨φH.trans φG.symm⟩
    · obtain ⟨φH⟩ :=
        iso_completeGraph_fin_four_of_card_four (hcard_eq.trans h4) hpar.1
      obtain ⟨φG⟩ := iso_completeGraph_fin_four_of_card_four h4 hG
      exact ⟨φH.trans φG.symm⟩
    · obtain ⟨φH⟩ :=
        iso_triangularDipyramidGraph_of_card_five (hcard_eq.trans h5) hpar.1
      obtain ⟨φG⟩ := iso_triangularDipyramidGraph_of_card_five h5 hG
      exact ⟨φH.trans φG.symm⟩

/-- Bundled uniqueness and one-card reconstruction for maximal planar graphs on `3`, `4`, and `5`
vertices. -/
theorem small_orders_unique_and_cernM_one :
    (∀ {V : Type*} [Finite V] {G : SimpleGraph V},
      Nat.card V = 3 → G.IsMaximalPlanarGraph →
        Nonempty (G ≃g SimpleGraph.completeGraph (Fin 3))) ∧
    (∀ {V : Type*} [Finite V] {G : SimpleGraph V},
      Nat.card V = 4 → G.IsMaximalPlanarGraph →
        Nonempty (G ≃g SimpleGraph.completeGraph (Fin 4))) ∧
    (∀ {V : Type*} [Finite V] {G : SimpleGraph V},
      Nat.card V = 5 → G.IsMaximalPlanarGraph →
        Nonempty (G ≃g SimpleGraph.triangularDipyramidGraph)) ∧
    (∀ {V : Type*} [Finite V] {G : SimpleGraph V},
      G.IsMaximalPlanarGraph → Nat.card V ≤ 5 → cernM G = 1) :=
  ⟨fun hcard hG ↦ iso_completeGraph_fin_three_of_card_three hcard hG,
   fun hcard hG ↦ iso_completeGraph_fin_four_of_card_four hcard hG,
   fun hcard hG ↦ iso_triangularDipyramidGraph_of_card_five hcard hG,
   fun hG hle ↦ cernM_eq_one_of_card_le_five hG hle⟩

/-- The unique five-vertex maximal planar graph $K_5 - e$ (`SimpleGraph.triangularDipyramidGraph`)
has class edge-reconstruction number `1`. -/
theorem cernM_triangularDipyramidGraph :
    cernM SimpleGraph.triangularDipyramidGraph = 1 :=
  cernM_eq_one_of_card_le_five
    SimpleGraph.isMaximalPlanarGraph_triangularDipyramidGraph
    (by rw [Nat.card_eq_fintype_card, Fintype.card_fin])

end Papers.arxiv_2609_02389
