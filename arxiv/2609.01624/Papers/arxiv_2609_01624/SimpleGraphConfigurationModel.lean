module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jason P. Smith, Celia Hacker, Jānis
   Lazovskis, Florian Unger, Keith M. Smith, Daniela Egas Santander, "Higher-order rich clubs
   and configuration models on general directed hypergraphs", arXiv:2609.01624 (v2),
   https://arxiv.org/abs/2609.01624v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.UniformOn
public import Papers.arxiv_2609_01624.ConfigurationModel
public import Papers.arxiv_2609_01624.GeneralConfigurationModel
public import Papers.arxiv_2609_01624.GeneralHypergraph
public import Papers.arxiv_2609_01624.RichClub
public import Papers.arxiv_2609_01624.SimplicialBridge

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.List.FinRange
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import TauCeti.Probability.Distributions.Uniform.Finite

/-!
# Simple Graph Configuration Model and General CM Specialization

This module formalizes the undirected simple-graph configuration model `G^{CM}` under standard
Lean axioms via random stub-pool pairing on the breadth-`1`, size-`2` representation
`(UndirectedHypergraph.ofSimpleGraph Finset.univ G).toGeneral`, establishes its exact sample-space
bijection and expectation equivalence with `GenCMShuffleSpace _ 0` and `genCMExpectation`,
expresses `finsetSimpleGraphDensity` in terms of `finsetSimpleGraphEdgeCount`, and proves exact
equality between `simpleGraphNormalizedRichClub G ℓ` and `simpleGraphEdgeCountRatio G ℓ` whenever
the filtration cardinality is at least `2` and constant across draws.

## Main declarations

- `Papers.arxiv_2609_01624.SimpleGraphCMShuffleSpace`,
  `Papers.arxiv_2609_01624.simpleGraphCMShuffleMeasure`,
  `Papers.arxiv_2609_01624.card_genPartPool_ofSimpleGraph`,
  `Papers.arxiv_2609_01624.count_genPartPool_ofSimpleGraph`,
  `Papers.arxiv_2609_01624.simpleGraphCMSample`,
  `Papers.arxiv_2609_01624.simpleGraphCMExpectation`: finite uniform stub-pool shuffle space,
  pool cardinality `2 * |E(G)|` and vertex multiplicity `G.degree v`, loop- and
  multi-edge-discarded sample `G^{CM}`, and expectation operator.
- `Papers.arxiv_2609_01624.bmax_ofSimpleGraph_toGeneral_le_one`,
  `Papers.arxiv_2609_01624.simpleGraphCMShuffleEquiv`,
  `Papers.arxiv_2609_01624.ofSimpleGraph_simpleGraphCMSample_eq_genCMSample`,
  `Papers.arxiv_2609_01624.simpleGraphCMExpectation_ofSimpleGraph_eq_genCMExpectation`:
  specialization bridge showing that `G^{CM}` coincides with the `r = 0` breadth-`1` general
  configuration model on `(UndirectedHypergraph.ofSimpleGraph Finset.univ G).toGeneral`.
- `Papers.arxiv_2609_01624.finsetSimpleGraphEdgeCount`,
  `Papers.arxiv_2609_01624.finsetSimpleGraphDensity_eq_edgeCount_div`,
  `Papers.arxiv_2609_01624.simpleGraphNormalizedRichClub`,
  `Papers.arxiv_2609_01624.simpleGraphEdgeCountRatio`,
  `Papers.arxiv_2609_01624.simpleGraphNormalizedRichClub_eq_edgeCountRatio`: undirected graph
  edge counts, density factorization `|E(W)| / choose(|W|, 2)`, normalized rich club curve, and
  exact reduction to the edge-count ratio under constant filtration cardinality.

## Source correspondence

- `arXiv:2609.01624v2`, Section 3 (`preliminaries.tex:256, 292-296, 322-326, 347-353`): undirected
  configuration model, graph density, normalized rich club curve, and edge-count ratio.
- `arXiv:2609.01624v2`, Section 5.1 (`generalized_richclub.tex:40, 126-127`): specialization of
  the breadth-`1` general configuration model to undirected simple graphs.
-/

public section

namespace Papers.arxiv_2609_01624

open MeasureTheory ProbabilityTheory
open scoped BigOperators

/-! ### 1. Undirected simple-graph edge counts and stub-pool statistics -/

section SimpleGraphEdgeCountAndPool

/-- Number of undirected edges `{u, v}` of `G` with both endpoints in `verts`. -/
noncomputable def finsetSimpleGraphEdgeCount {V : Type*} (verts : Finset V)
    (G : SimpleGraph V) : ℕ := by
  classical
  exact ((verts.powersetCard 2).filter fun e : Finset V ↦ G.IsClique (e : Set V)).card
/-- Definitional unfolding of `finsetSimpleGraphEdgeCount` given `[DecidableEq V]` and
`[DecidableRel G.Adj]`. -/
theorem finsetSimpleGraphEdgeCount_def {V : Type*} [DecidableEq V] (verts : Finset V)
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    finsetSimpleGraphEdgeCount verts G =
      ((verts.powersetCard 2).filter fun e ↦
        ∀ x ∈ e, ∀ y ∈ e, x ≠ y → G.Adj x y).card := by
  classical
  dsimp only [finsetSimpleGraphEdgeCount]
  congr 1; ext e
  simp only [Finset.mem_filter, Finset.mem_powersetCard, SimpleGraph.isClique_iff,
    Set.Pairwise, Finset.mem_coe]

private lemma finsetSimpleGraphEdgeCount_eq_card_ofSimpleGraph {V : Type*} (verts : Finset V)
    (G : SimpleGraph V) :
    finsetSimpleGraphEdgeCount verts G =
      (UndirectedHypergraph.ofSimpleGraph verts G).edges.card := by classical rfl

private lemma two_mul_finsetSimpleGraphEdgeCount {V : Type*} (verts : Finset V)
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    (verts.offDiag.filter fun p ↦ G.Adj p.1 p.2).card =
      2 * finsetSimpleGraphEdgeCount verts G := by
  classical
  rw [finsetSimpleGraphEdgeCount_def]
  let s := verts.offDiag.filter fun p ↦ G.Adj p.1 p.2
  let t := (verts.powersetCard 2).filter fun e ↦ ∀ x ∈ e, ∀ y ∈ e, x ≠ y → G.Adj x y
  let f : V × V → Finset V := fun p ↦ {p.1, p.2}
  have hmaps : Set.MapsTo f (s : Set (V × V)) (t : Set (Finset V)) := by
    intro p hp
    simp only [Finset.mem_coe, s, Finset.mem_filter, Finset.mem_offDiag] at hp
    simp only [Finset.mem_coe, t, Finset.mem_filter, Finset.mem_powersetCard, f]
    refine ⟨⟨Finset.insert_subset hp.1.1 (Finset.singleton_subset_iff.mpr hp.1.2.1),
      Finset.card_pair hp.1.2.2⟩, fun x hx y hy hxy ↦ ?_⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    exacts [False.elim (hxy rfl), hp.2, hp.2.symm, False.elim (hxy rfl)]
  have hfiber : ∀ e ∈ t, ({a ∈ s | f a = e}).card = 2 := by
    intro e he
    simp only [t, Finset.mem_filter, Finset.mem_powersetCard] at he
    obtain ⟨u, v, huv, rfl⟩ := Finset.card_eq_two.mp he.1.2
    have hset : ({a ∈ s | f a = {u, v}} : Finset (V × V)) = {(u, v), (v, u)} := by
      ext ⟨x, y⟩
      simp only [Finset.mem_filter, s, Finset.mem_offDiag, f, Finset.mem_insert,
        Finset.mem_singleton, Prod.mk.injEq]
      refine ⟨fun ⟨⟨⟨_, _, hxy⟩, _⟩, hpair⟩ ↦ ?_, fun h ↦ ?_⟩
      · have hx : x ∈ ({u, v} : Finset V) := hpair ▸ by simp
        have hy : y ∈ ({u, v} : Finset V) := hpair ▸ by simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
        rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
        exacts [False.elim (hxy rfl), Or.inl ⟨rfl, rfl⟩, Or.inr ⟨rfl, rfl⟩,
          False.elim (hxy rfl)]
      · have hadj : G.Adj u v := he.2 u (by simp) v (by simp) huv
        rcases h with ⟨hx, hy⟩ | ⟨hx, hy⟩ <;> rw [hx, hy]
        · exact ⟨⟨⟨he.1.1 (by simp), he.1.1 (by simp), huv⟩, hadj⟩, rfl⟩
        · exact ⟨⟨⟨he.1.1 (by simp), he.1.1 (by simp), huv.symm⟩, hadj.symm⟩,
            Finset.pair_comm v u⟩
    rw [hset, Finset.card_pair (fun h ↦ huv (congrArg Prod.fst h))]
  rw [Finset.card_eq_sum_card_fiberwise hmaps, Finset.sum_congr rfl hfiber, Finset.sum_const,
    smul_eq_mul, mul_comm]; convert rfl

private lemma card_univ_offDiag_filter_adj {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    (Finset.univ.offDiag.filter fun p ↦ G.Adj p.1 p.2).card = 2 * G.edgeFinset.card := by
  classical
  let s := Finset.univ.offDiag.filter fun p ↦ G.Adj p.1 p.2
  have hmaps : Set.MapsTo Prod.fst (s : Set (V × V)) ((Finset.univ : Finset V) : Set V) :=
    fun _ _ ↦ Finset.mem_coe.mpr (Finset.mem_univ _)
  have hfiber : ∀ v ∈ (Finset.univ : Finset V), ({p ∈ s | p.1 = v}).card = G.degree v := by
    intro v _
    rw [← G.card_neighborFinset_eq_degree]
    have himg : ({p ∈ s | p.1 = v} : Finset (V × V)) = (G.neighborFinset v).image (v, ·) := by
      ext ⟨x, y⟩
      simp only [Finset.mem_filter, s, Finset.mem_offDiag, Finset.mem_univ, true_and,
        Finset.mem_image, SimpleGraph.mem_neighborFinset, Prod.mk.injEq]
      refine ⟨fun ⟨⟨_, hadj⟩, hx⟩ ↦ ⟨y, hx ▸ hadj, hx.symm, rfl⟩, ?_⟩
      rintro ⟨w, hadj, rfl, rfl⟩; exact ⟨⟨G.ne_of_adj hadj, hadj⟩, rfl⟩
    rw [himg, Finset.card_image_of_injective _ fun _ _ h ↦ congrArg Prod.snd h]
  rw [show (Finset.univ.offDiag.filter fun p ↦ G.Adj p.1 p.2).card = s.card from rfl,
    Finset.card_eq_sum_card_fiberwise hmaps, Finset.sum_congr rfl hfiber,
    G.sum_degrees_eq_twice_card_edges]

private lemma card_ofSimpleGraph_edges_univ {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    (UndirectedHypergraph.ofSimpleGraph Finset.univ G).edges.card = G.edgeFinset.card := by
  classical
  have h1 := two_mul_finsetSimpleGraphEdgeCount Finset.univ G
  have h2 := card_univ_offDiag_filter_adj G
  rw [finsetSimpleGraphEdgeCount_eq_card_ofSimpleGraph] at h1
  obtain rfl := Subsingleton.elim (Classical.decRel G.Adj) ‹DecidableRel G.Adj›; omega

private lemma getElem_of_eq_list {α : Type*} {l₁ l₂ : List α} (h : l₁ = l₂) {j : ℕ}
    (hj₁ : j < l₁.length) (hj₂ : j < l₂.length) : l₁[j]'hj₁ = l₂[j]'hj₂ := by subst h; rfl

private lemma genPartSizes_ofSimpleGraph_eq {V : Type*} [Fintype V] (G : SimpleGraph V) :
    genPartSizes (genKEdgeRows (UndirectedHypergraph.ofSimpleGraph Finset.univ G).toGeneral 1) 1
      (genKEdgeRows_length (UndirectedHypergraph.ofSimpleGraph Finset.univ G).toGeneral 1) 0 =
      List.replicate
        (genKEdgeRows (UndirectedHypergraph.ofSimpleGraph Finset.univ G).toGeneral 1).length
        2 := by
  let U := UndirectedHypergraph.ofSimpleGraph Finset.univ G
  let H := U.toGeneral; let rows := genKEdgeRows H 1; let hreg := genKEdgeRows_length H 1
  refine List.ext_getElem (by simp) fun j hj₁ _ ↦ ?_
  have hj : j < rows.length := (length_genPartSizes rows 1 hreg 0).symm ▸ hj₁
  rw [getElem_genPartSizes, List.getElem_replicate]
  have hmem : rows[j]'hj ∈ H.edges := (GeneralDirectedHypergraph.mem_kEdges.mp
    (Multiset.mem_toList.mp (by rw [← genKEdgeRows_def H 1]; exact List.getElem_mem hj))).1
  rw [UndirectedHypergraph.toGeneral_edges] at hmem
  rcases Multiset.mem_map.mp hmem with ⟨s, hs, hse⟩
  have hcard : s.card = 2 := (UndirectedHypergraph.mem_ofSimpleGraph_edges.mp
    (Finset.mem_val.mp hs)).2.1
  have hlen : (rows[j]'hj).length = 1 := hreg _ (List.getElem_mem hj)
  have h0 : (rows[j]'hj)[0]'(by rw [hlen]; simp) = s :=
    (getElem_of_eq_list hse.symm (by rw [hlen]; simp) (by simp)).trans
      (List.getElem_singleton _)
  simp only [Fin.val_zero]; rw [h0, hcard]

/-- The stub pool for the breadth-`1` representation of a finite simple graph `G` has cardinality
`2 * G.edgeFinset.card`. -/
theorem card_genPartPool_ofSimpleGraph {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    (genPartPool (genKEdgeRows (UndirectedHypergraph.ofSimpleGraph Finset.univ G).toGeneral 1) 1
      (genKEdgeRows_length (UndirectedHypergraph.ofSimpleGraph Finset.univ G).toGeneral 1)
      0).card = 2 * G.edgeFinset.card := by
  let U := UndirectedHypergraph.ofSimpleGraph Finset.univ G; let H := U.toGeneral
  have hk1 : H.kEdges 1 = H.edges := by
    rw [GeneralDirectedHypergraph.kEdges_def, Multiset.filter_eq_self]
    exact U.isKBreadthRegular_one_toGeneral
  rw [card_genPartPool, genPartSizes_ofSimpleGraph_eq G, List.sum_replicate, smul_eq_mul,
    length_genKEdgeRows, hk1, UndirectedHypergraph.toGeneral_edges, Multiset.card_map,
    ← Finset.card_def, card_ofSimpleGraph_edges_univ G, mul_comm]

/-- The multiplicity of `v` in the stub pool for `G` equals the graph degree `G.degree v`. -/
theorem count_genPartPool_ofSimpleGraph {V : Type*} [DecidableEq V] [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    (genPartPool (genKEdgeRows (UndirectedHypergraph.ofSimpleGraph Finset.univ G).toGeneral 1) 1
      (genKEdgeRows_length (UndirectedHypergraph.ofSimpleGraph Finset.univ G).toGeneral 1)
      0).count v = G.degree v := by
  let U := UndirectedHypergraph.ofSimpleGraph Finset.univ G
  rw [count_genPartPool_eq_posDegree (coe_genKEdgeRows U.toGeneral 1)
    (genKEdgeRows_length U.toGeneral 1) 0 v]
  have hdeg := (U.degree_toGeneral v).1
  change U.toGeneral.posDegree 1 1 v = U.degree v at hdeg
  simp only [Fin.val_zero, zero_add]
  rw [hdeg, show U.degree v = (U.edges.filter fun e ↦ v ∈ e).card from rfl,
    ← G.card_neighborFinset_eq_degree]
  have himg : U.edges.filter (fun e ↦ v ∈ e) =
      (G.neighborFinset v).image (fun w ↦ ({v, w} : Finset V)) := by
    ext e
    simp only [U, Finset.mem_filter, UndirectedHypergraph.mem_ofSimpleGraph_edges,
      Finset.subset_univ, true_and, Finset.mem_image, SimpleGraph.mem_neighborFinset]
    refine ⟨fun ⟨⟨hcard, hcliq⟩, hve⟩ ↦ ?_, ?_⟩
    · obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hcard
      simp only [Finset.mem_insert, Finset.mem_singleton] at hve
      rcases hve with rfl | rfl
      · exact ⟨b, hcliq (by simp) (by simp) hab, rfl⟩
      · exact ⟨a, hcliq (by simp) (by simp) hab.symm, Finset.pair_comm v a⟩
    · rintro ⟨w, hadj, rfl⟩
      refine ⟨⟨Finset.card_pair (G.ne_of_adj hadj), fun x hx y hy hxy ↦ ?_⟩, by simp⟩
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hx hy
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
      exacts [False.elim (hxy rfl), hadj, hadj.symm, False.elim (hxy rfl)]
  rw [himg, Finset.card_image_of_injOn]
  intro w₁ hw₁ w₂ hw₂ heq
  rw [Finset.mem_coe, SimpleGraph.mem_neighborFinset] at hw₁ hw₂
  dsimp only at heq
  have hmem : w₁ ∈ ({v, w₂} : Finset V) := by rw [← heq]; simp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
  exact hmem.resolve_left (G.ne_of_adj hw₁).symm

end SimpleGraphEdgeCountAndPool

/-! ### 2. Simple graph configuration model sample space, measure, and expectation -/

section SimpleGraphCM

/-- Finite sample space of stub-pool permutations for the undirected simple-graph configuration
model `G^{CM}` on `G`. -/
@[ext]
structure SimpleGraphCMShuffleSpace {V : Type*} [Fintype V] (G : SimpleGraph V) : Type where
  /-- Permutation of the aggregated `2|E(G)|`-stub vertex multiset. -/
  perm : Equiv.Perm (Fin (genPartPool
    (genKEdgeRows (UndirectedHypergraph.ofSimpleGraph Finset.univ G).toGeneral 1) 1
    (genKEdgeRows_length (UndirectedHypergraph.ofSimpleGraph Finset.univ G).toGeneral 1)
      0).card)
/-- Equivalence between `SimpleGraphCMShuffleSpace G` and `Equiv.Perm` on the stub pool. -/
def SimpleGraphCMShuffleSpace.equivPerm {V : Type*} [Fintype V] (G : SimpleGraph V) :
    SimpleGraphCMShuffleSpace G ≃ Equiv.Perm (Fin (genPartPool
      (genKEdgeRows (UndirectedHypergraph.ofSimpleGraph Finset.univ G).toGeneral 1) 1
      (genKEdgeRows_length (UndirectedHypergraph.ofSimpleGraph Finset.univ G).toGeneral 1)
        0).card) :=
  ⟨fun π ↦ π.perm, fun σ ↦ ⟨σ⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
/-- `SimpleGraphCMShuffleSpace G` is finite. -/
noncomputable instance instFintypeSimpleGraphCMShuffleSpace {V : Type*} [Fintype V]
    (G : SimpleGraph V) : Fintype (SimpleGraphCMShuffleSpace G) := by
  classical exact Fintype.ofEquiv _ (SimpleGraphCMShuffleSpace.equivPerm G).symm
/-- `SimpleGraphCMShuffleSpace G` is inhabited by the identity permutation. -/
instance instInhabitedSimpleGraphCMShuffleSpace {V : Type*} [Fintype V] (G : SimpleGraph V) :
    Inhabited (SimpleGraphCMShuffleSpace G) := ⟨⟨Equiv.refl _⟩⟩
/-- Discrete measurable space on `SimpleGraphCMShuffleSpace G`. -/
instance instMeasurableSpaceSimpleGraphCMShuffleSpace {V : Type*} [Fintype V]
    (G : SimpleGraph V) : MeasurableSpace (SimpleGraphCMShuffleSpace G) := ⊤
/-- Singletons in `SimpleGraphCMShuffleSpace G` are measurable. -/
instance instMeasurableSingletonClassSimpleGraphCMShuffleSpace {V : Type*} [Fintype V]
    (G : SimpleGraph V) : MeasurableSingletonClass (SimpleGraphCMShuffleSpace G) :=
  ⟨fun _ ↦ trivial⟩
/-- Uniform probability measure on `SimpleGraphCMShuffleSpace G`. -/
noncomputable def simpleGraphCMShuffleMeasure {V : Type*} [Fintype V] (G : SimpleGraph V) :
    Measure (SimpleGraphCMShuffleSpace G) := uniformOn Set.univ
/-- Definitional unfolding of `simpleGraphCMShuffleMeasure`. -/
theorem simpleGraphCMShuffleMeasure_def {V : Type*} [Fintype V] (G : SimpleGraph V) :
    simpleGraphCMShuffleMeasure G = uniformOn Set.univ := by rfl
/-- `simpleGraphCMShuffleMeasure G` is a probability measure. -/
instance isProbabilityMeasure_simpleGraphCMShuffleMeasure {V : Type*} [Fintype V]
    (G : SimpleGraph V) : IsProbabilityMeasure (simpleGraphCMShuffleMeasure G) :=
  isProbabilityMeasure_uniformOn Set.finite_univ Set.univ_nonempty

/-- Undirected simple-graph configuration model sample `G^{CM}` generated by shuffling the
`2|E(G)|` stubs via `π.perm`, reslicing into pairs, and discarding loops and duplicate edges. -/
def simpleGraphCMSample {V : Type*} [Fintype V] (G : SimpleGraph V)
    (π : SimpleGraphCMShuffleSpace G) : SimpleGraph V where
  Adj u v := u ≠ v ∧ ∃ pair ∈ genRawPartColumn
      (genKEdgeRows (UndirectedHypergraph.ofSimpleGraph Finset.univ G).toGeneral 1) 1
      (genKEdgeRows_length (UndirectedHypergraph.ofSimpleGraph Finset.univ G).toGeneral 1)
      0 π.perm,
    let _ : DecidableEq V := Classical.decEq V
    pair.toFinset = {u, v}
  symm := ⟨fun _ _ h ↦
    ⟨h.1.symm, let ⟨pair, hp, hs⟩ := h.2; ⟨pair, hp, by
      let _ : DecidableEq V := Classical.decEq V
      dsimp only at hs ⊢; exact hs.trans (Finset.pair_comm _ _)⟩⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩
/-- Adjacency characterization for `simpleGraphCMSample G π`. -/
@[simp]
theorem simpleGraphCMSample_adj {V : Type*} [Fintype V] (G : SimpleGraph V)
    (π : SimpleGraphCMShuffleSpace G) (u v : V) :
    (simpleGraphCMSample G π).Adj u v ↔
      u ≠ v ∧ ∃ pair ∈ genRawPartColumn
        (genKEdgeRows (UndirectedHypergraph.ofSimpleGraph Finset.univ G).toGeneral 1) 1
        (genKEdgeRows_length (UndirectedHypergraph.ofSimpleGraph Finset.univ G).toGeneral 1)
        0 π.perm,
        let _ : DecidableEq V := Classical.decEq V
        pair.toFinset = {u, v} := Iff.rfl
/-- Adjacency characterization for `simpleGraphCMSample G π` using `[DecidableEq V]`. -/
theorem simpleGraphCMSample_adj_iff {V : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V)
    (π : SimpleGraphCMShuffleSpace G) (u v : V) :
    (simpleGraphCMSample G π).Adj u v ↔
      u ≠ v ∧ ∃ pair ∈ genRawPartColumn
        (genKEdgeRows (UndirectedHypergraph.ofSimpleGraph Finset.univ G).toGeneral 1) 1
        (genKEdgeRows_length (UndirectedHypergraph.ofSimpleGraph Finset.univ G).toGeneral 1)
        0 π.perm,
        pair.toFinset = {u, v} := by
  obtain rfl := Subsingleton.elim (Classical.decEq V) ‹DecidableEq V›; rfl

/-- Expected value of a simple-graph observable `g : SimpleGraph V → ℝ` under `G^{CM}`. -/
noncomputable def simpleGraphCMExpectation {V : Type*} [Fintype V] (G : SimpleGraph V)
    (g : SimpleGraph V → ℝ) : ℝ :=
  ∫ π, g (simpleGraphCMSample G π) ∂simpleGraphCMShuffleMeasure G
/-- Definitional unfolding of `simpleGraphCMExpectation`. -/
theorem simpleGraphCMExpectation_def {V : Type*} [Fintype V] (G : SimpleGraph V)
    (g : SimpleGraph V → ℝ) :
    simpleGraphCMExpectation G g =
      ∫ π, g (simpleGraphCMSample G π) ∂simpleGraphCMShuffleMeasure G := by rfl
/-- Evaluation of `simpleGraphCMExpectation` as the finite uniform average over
`SimpleGraphCMShuffleSpace G`. -/
theorem simpleGraphCMExpectation_eq_sum {V : Type*} [Fintype V] (G : SimpleGraph V)
    (g : SimpleGraph V → ℝ) :
    simpleGraphCMExpectation G g = (Fintype.card (SimpleGraphCMShuffleSpace G) : ℝ)⁻¹ *
      ∑ π : SimpleGraphCMShuffleSpace G, g (simpleGraphCMSample G π) := by
  rw [simpleGraphCMExpectation_def, simpleGraphCMShuffleMeasure_def,
    TauCeti.Probability.integral_uniformOn_univ, smul_eq_mul]
/-- Expectation of a constant observable under `simpleGraphCMExpectation` equals the constant. -/
@[simp]
theorem simpleGraphCMExpectation_const {V : Type*} [Fintype V] (G : SimpleGraph V) (c : ℝ) :
    simpleGraphCMExpectation G (fun _ ↦ c) = c := by
  rw [simpleGraphCMExpectation_eq_sum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)]
/-- Non-negativity of `simpleGraphCMExpectation` for observables non-negative on all samples. -/
theorem simpleGraphCMExpectation_nonneg {V : Type*} [Fintype V] (G : SimpleGraph V)
    {g : SimpleGraph V → ℝ}
    (hg : ∀ π : SimpleGraphCMShuffleSpace G, 0 ≤ g (simpleGraphCMSample G π)) :
    0 ≤ simpleGraphCMExpectation G g := by
  rw [simpleGraphCMExpectation_eq_sum]
  exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (Finset.sum_nonneg fun π _ ↦ hg π)

end SimpleGraphCM

/-! ### 3. General configuration model specialization bridge -/

section GeneralCMSpecialization

/-- The maximum hyperedge breadth of
`(UndirectedHypergraph.ofSimpleGraph Finset.univ G).toGeneral` is at most `1`. -/
theorem bmax_ofSimpleGraph_toGeneral_le_one {V : Type*} [Fintype V] (G : SimpleGraph V) :
    (UndirectedHypergraph.ofSimpleGraph Finset.univ G).toGeneral.bmax ≤ 1 := by
  rw [GeneralDirectedHypergraph.bmax_def]
  refine Multiset.sup_le.mpr fun m hm ↦ ?_
  rcases Multiset.mem_map.mp hm with ⟨e, he, rfl⟩
  exact ((UndirectedHypergraph.ofSimpleGraph Finset.univ G).isKBreadthRegular_one_toGeneral
    e he).le

/-- Canonical equivalence between `SimpleGraphCMShuffleSpace G` and `GenCMShuffleSpace` of
`(UndirectedHypergraph.ofSimpleGraph Finset.univ G).toGeneral` at `r = 0` rerolls. -/
noncomputable def simpleGraphCMShuffleEquiv {V : Type*} [Fintype V] (G : SimpleGraph V) :
    SimpleGraphCMShuffleSpace G ≃
      GenCMShuffleSpace (UndirectedHypergraph.ofSimpleGraph Finset.univ G).toGeneral 0 where
  toFun π _ b :=
    match b with
    | ⟨0, _⟩ => fun i ↦
      match i with
      | ⟨0, _⟩ => π.perm
      | ⟨_ + 1, hi⟩ => False.elim (by dsimp only at hi; omega)
    | ⟨_ + 1, hb⟩ =>
      False.elim (by have := bmax_ofSimpleGraph_toGeneral_le_one G; omega)
  invFun ω :=
    ⟨if hb : 0 < (UndirectedHypergraph.ofSimpleGraph Finset.univ G).toGeneral.bmax then
        ω 0 ⟨0, hb⟩ 0
      else Equiv.refl _⟩
  left_inv π := by
    let H := (UndirectedHypergraph.ofSimpleGraph Finset.univ G).toGeneral
    by_cases hb : 0 < H.bmax
    · apply SimpleGraphCMShuffleSpace.ext; dsimp only; split_ifs with hb'
      exacts [rfl, False.elim (hb' hb)]
    · have hk0 : H.kEdges 1 = 0 :=
        GeneralDirectedHypergraph.kEdges_eq_zero_of_bmax_lt (by omega)
      have hpool0 : (genPartPool (genKEdgeRows H 1) 1 (genKEdgeRows_length H 1) 0).card = 0 := by
        rw [card_genPartPool, genPartSizes_ofSimpleGraph_eq G, length_genKEdgeRows, hk0]; simp
      apply SimpleGraphCMShuffleSpace.ext; ext x
      exact False.elim (Nat.not_lt_zero _ (Nat.lt_of_lt_of_eq x.2 hpool0))
  right_inv ω := by
    funext t b i
    obtain rfl : t = 0 := Fin.eq_zero t
    rcases b with ⟨bval, hb⟩
    obtain rfl : bval = 0 := by have := bmax_ofSimpleGraph_toGeneral_le_one G; omega
    rcases i with ⟨ival, hi⟩
    obtain rfl : ival = 0 := by dsimp only at hi; omega
    dsimp only; split_ifs; rfl

private lemma length_mem_genRawPartColumn_ofSimpleGraph {V : Type*} [Fintype V]
    (G : SimpleGraph V) (π : SimpleGraphCMShuffleSpace G) {pair : List V}
    (hp : pair ∈ genRawPartColumn
      (genKEdgeRows (UndirectedHypergraph.ofSimpleGraph Finset.univ G).toGeneral 1) 1
      (genKEdgeRows_length (UndirectedHypergraph.ofSimpleGraph Finset.univ G).toGeneral 1)
      0 π.perm) :
    pair.length = 2 := by
  have hmem : pair.length ∈ (genRawPartColumn
      (genKEdgeRows (UndirectedHypergraph.ofSimpleGraph Finset.univ G).toGeneral 1) 1
      (genKEdgeRows_length (UndirectedHypergraph.ofSimpleGraph Finset.univ G).toGeneral 1)
      0 π.perm).map List.length := List.mem_map_of_mem hp
  rw [map_length_genRawPartColumn, genPartSizes_ofSimpleGraph_eq G, List.mem_replicate] at hmem
  exact hmem.2

private lemma nodup_of_length_two_of_toFinset_card {α : Type*} [DecidableEq α] {l : List α}
    (hl : l.length = 2) (hc : l.toFinset.card = 2) : l.Nodup := by
  rcases l with _ | ⟨a, _ | ⟨b, _ | _⟩⟩ <;> simp at hl
  have hab : a ≠ b := fun h ↦ by subst h; simp at hc
  simpa using hab

/-- Embedding `simpleGraphCMSample G π` via
`(UndirectedHypergraph.ofSimpleGraph Finset.univ _).toGeneral` coincides with `genCMSample` on
`(UndirectedHypergraph.ofSimpleGraph Finset.univ G).toGeneral` at `r = 0` rerolls. -/
theorem ofSimpleGraph_simpleGraphCMSample_eq_genCMSample {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (π : SimpleGraphCMShuffleSpace G) :
    (UndirectedHypergraph.ofSimpleGraph Finset.univ (simpleGraphCMSample G π)).toGeneral =
      genCMSample (UndirectedHypergraph.ofSimpleGraph Finset.univ G).toGeneral 0
        (simpleGraphCMShuffleEquiv G π) := by
  let H := (UndirectedHypergraph.ofSimpleGraph Finset.univ G).toGeneral
  let ω := simpleGraphCMShuffleEquiv G π
  have hs1 :=
    (UndirectedHypergraph.ofSimpleGraph Finset.univ (simpleGraphCMSample G π)).isSimple_toGeneral
  have hs2 := isSimple_toGeneralConfigurationModel H 0 ω
  rw [GeneralDirectedHypergraph.isSimple_def] at hs1 hs2
  ext1
  · simp [toGeneralConfigurationModel_verts]
  rw [Multiset.Nodup.ext hs1.1 hs2.1]
  intro e
  let rows := genKEdgeRows H 1
  let hreg := genKEdgeRows_length H 1
  let col := genRawPartColumn rows 1 hreg 0 π.perm
  by_cases hb : 0 < H.bmax
  · have hbmax1 : H.bmax = 1 := le_antisymm (bmax_ofSimpleGraph_toGeneral_le_one G) hb
    let b0 : Fin H.bmax := ⟨0, hb⟩
    have hsum_single : (toGeneralConfigurationModel H 0 ω).edges =
        (nonDegenerateGenRows (genCMRawTier H 0 ω b0) : Multiset (List (Finset V))) := by
      rw [toGeneralConfigurationModel_edges]
      exact Finset.sum_eq_single b0 (fun b _ hne ↦ False.elim (hne (Fin.ext (by omega))))
        (fun hmem ↦ False.elim (hmem (Finset.mem_univ b0)))
    have hraw_eq : genCMRawTier H 0 ω b0 = col.map fun p ↦ [p] := by
      rw [genCMRawTier_def, genShuffleTierRaw_zero]
      change genShuffleRawRows rows 1 hreg (ω 0 b0) = _
      rw [genShuffleRawRows_def]
      refine List.ext_getElem (by simp [col]) fun j hj₁ hj₂ ↦ ?_
      have hj : j < rows.length := by simpa using hj₁
      have hω0 : ω 0 b0 0 = π.perm := rfl
      simp [col, hω0]
    have hmem_rhs : e ∈ (toGeneralConfigurationModel H 0 ω).edges ↔
        ∃ pair ∈ col, pair.Nodup ∧ e = [pair.toFinset] := by
      rw [hsum_single, hraw_eq, Multiset.mem_coe, nonDegenerateGenRows_def, List.mem_map]
      constructor
      · rintro ⟨idx, hidx, rfl⟩
        rw [List.mem_filter, Bool.not_eq_true', isDegenerateGenRow_eq_false_iff] at hidx
        have hidx_col : idx.1 < col.length := by simpa using idx.2
        refine ⟨col[idx.1]'hidx_col, List.getElem_mem hidx_col, hidx.2.1 _ (by simp), by simp⟩
      · rintro ⟨pair, hpair, hnod, rfl⟩
        obtain ⟨j₀, hj₀, hcol_j₀⟩ := List.mem_iff_getElem.mp hpair
        have hex : ∃ j : ℕ, ∃ hj : j < col.length, (col[j]'hj).toFinset = pair.toFinset :=
          ⟨j₀, hj₀, by rw [hcol_j₀]⟩
        classical
        let m := Nat.find hex
        have hm_spec : ∃ hm : m < col.length, (col[m]'hm).toFinset = pair.toFinset :=
          Nat.find_spec hex
        let idx : Fin (col.map fun p : List V ↦ [p]).length := ⟨m, by simpa using hm_spec.1⟩
        have hlen_p := length_mem_genRawPartColumn_ofSimpleGraph G π hpair
        have hlen_m := length_mem_genRawPartColumn_ofSimpleGraph G π (List.getElem_mem hm_spec.1)
        have hcard_m : (col[m]'hm_spec.1).toFinset.card = 2 := by
          rw [hm_spec.2, List.toFinset_card_of_nodup hnod, hlen_p]
        have hnod_m := nodup_of_length_two_of_toFinset_card hlen_m hcard_m
        refine ⟨idx, List.mem_filter.mpr ⟨List.mem_finRange idx, ?_⟩, by simp [idx, hm_spec.2]⟩
        rw [Bool.not_eq_true', isDegenerateGenRow_eq_false_iff]
        refine ⟨fun r hr ↦ ?_, ?_, fun j hj _ hdup ↦ ?_⟩
        · simp only [List.getElem_map, List.mem_singleton, idx] at hr
          subst hr; exact hnod_m
        · simp only [List.getElem_map, List.map_singleton, isPartDisjoint_def, idx]
          exact List.pairwise_singleton Disjoint _
        · simp only [List.getElem_map, List.map_singleton, List.singleton_inj, idx] at hdup
          exact Nat.find_min hex hj ⟨by simpa using j.2, hdup.trans hm_spec.2⟩
    rw [hmem_rhs, UndirectedHypergraph.toGeneral_edges, Multiset.mem_map]
    simp only [Finset.mem_val, UndirectedHypergraph.mem_ofSimpleGraph_edges, Finset.subset_univ,
      true_and]
    constructor
    · rintro ⟨s, ⟨hcard, hcliq⟩, rfl⟩
      obtain ⟨u, v, huv, rfl⟩ := Finset.card_eq_two.mp hcard
      have hadj : (simpleGraphCMSample G π).Adj u v := hcliq (by simp) (by simp) huv
      rw [simpleGraphCMSample_adj_iff] at hadj
      obtain ⟨pair, hp, hpair⟩ := hadj.2
      have hlen_p := length_mem_genRawPartColumn_ofSimpleGraph G π hp
      have hcard_p : pair.toFinset.card = 2 := by rw [hpair]; exact Finset.card_pair huv
      exact ⟨pair, hp, nodup_of_length_two_of_toFinset_card hlen_p hcard_p, by rw [hpair]⟩
    · rintro ⟨pair, hp, hnod, rfl⟩
      have hlen_p := length_mem_genRawPartColumn_ofSimpleGraph G π hp
      rcases pair with _ | ⟨u, _ | ⟨v, _ | _⟩⟩ <;> simp at hlen_p
      have huv : u ≠ v := by simpa using hnod
      have hpair : ([u, v] : List V).toFinset = {u, v} := by simp
      refine ⟨{u, v}, ⟨Finset.card_pair huv, fun x hx y hy hxy ↦ ?_⟩, by rw [hpair]⟩
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hx hy
      rw [simpleGraphCMSample_adj_iff]
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
      exacts [False.elim (hxy rfl), ⟨hxy, [x, y], hp, by simp⟩,
        ⟨hxy, [y, x], hp, by simp [Finset.pair_comm]⟩, False.elim (hxy rfl)]
  · have hk0 : H.kEdges 1 = 0 := GeneralDirectedHypergraph.kEdges_eq_zero_of_bmax_lt (by omega)
    have hlen_rows : rows.length = 0 := by rw [length_genKEdgeRows, hk0]; simp
    have hcol_nil : col = [] :=
      List.length_eq_zero_iff.mp (by rw [length_genRawPartColumn, hlen_rows])
    have hrhs : (toGeneralConfigurationModel H 0 ω).edges = 0 := by
      rw [toGeneralConfigurationModel_edges]
      exact Finset.sum_eq_zero fun b _ ↦ False.elim (by have := b.2; omega)
    rw [hrhs]
    refine iff_of_false (fun hx ↦ ?_) (Multiset.notMem_zero e)
    rw [UndirectedHypergraph.toGeneral_edges, Multiset.mem_map] at hx
    rcases hx with ⟨s, hs, _⟩
    have hs' := UndirectedHypergraph.mem_ofSimpleGraph_edges.mp (Finset.mem_val.mp hs)
    obtain ⟨u, v, huv, rfl⟩ := Finset.card_eq_two.mp hs'.2.1
    have hadj := hs'.2.2 (by simp) (by simp) huv
    rw [simpleGraphCMSample_adj_iff] at hadj
    obtain ⟨pair, hp, _⟩ := hadj.2
    change pair ∈ col at hp; rw [hcol_nil] at hp; simp at hp

/-- Expectation of `f ∘ (UndirectedHypergraph.ofSimpleGraph Finset.univ ·).toGeneral` under
`simpleGraphCMExpectation` agrees identically with `genCMExpectation` on
`(UndirectedHypergraph.ofSimpleGraph Finset.univ G).toGeneral` at `r = 0` rerolls. -/
theorem simpleGraphCMExpectation_ofSimpleGraph_eq_genCMExpectation {V : Type*} [Fintype V]
    [DecidableEq V] (G : SimpleGraph V) (f : GeneralDirectedHypergraph V → ℝ) :
    simpleGraphCMExpectation G
        (fun G' ↦ f (UndirectedHypergraph.ofSimpleGraph Finset.univ G').toGeneral) =
      genCMExpectation (UndirectedHypergraph.ofSimpleGraph Finset.univ G).toGeneral 0 f := by
  rw [simpleGraphCMExpectation_eq_sum, genCMExpectation_eq_sum,
    Fintype.card_congr (simpleGraphCMShuffleEquiv G)]
  congr 1
  exact Fintype.sum_bijective (simpleGraphCMShuffleEquiv G)
    (simpleGraphCMShuffleEquiv G).bijective _ _
    fun π ↦ congrArg f (ofSimpleGraph_simpleGraphCMSample_eq_genCMSample G π)

end GeneralCMSpecialization

/-! ### 4. Normalized simple-graph rich club curve and edge-count ratio -/

section SimpleGraphNormalizedRichClub

/-- `finsetSimpleGraphDensity verts G` factors as `finsetSimpleGraphEdgeCount verts G` divided by
`choose(|verts|, 2)`. -/
theorem finsetSimpleGraphDensity_eq_edgeCount_div {V : Type*} (verts : Finset V)
    (G : SimpleGraph V) :
    finsetSimpleGraphDensity verts G =
      (finsetSimpleGraphEdgeCount verts G : ℝ) / (verts.card.choose 2 : ℝ) := by
  classical
  rw [finsetSimpleGraphDensity_def]
  have hcard : (verts.offDiag.filter fun p ↦ G.Adj p.1 p.2).card =
      2 * finsetSimpleGraphEdgeCount verts G := by
    convert two_mul_finsetSimpleGraphEdgeCount verts G
  rw [hcard]; push_cast; exact mul_div_mul_left _ _ two_ne_zero

/-- Normalized rich club curve `ρ(ℓ) = δ(G_ℓ) / E[δ(G^{CM}_ℓ)]` of a finite simple graph `G`. -/
noncomputable def simpleGraphNormalizedRichClub {V : Type*} [Fintype V] (G : SimpleGraph V)
    (ℓ : ℕ) : ℝ :=
  simpleGraphRichClubCurve G ℓ /
    simpleGraphCMExpectation G (fun G_cm ↦ simpleGraphRichClubCurve G_cm ℓ)
/-- Definitional unfolding of `simpleGraphNormalizedRichClub`. -/
theorem simpleGraphNormalizedRichClub_def {V : Type*} [Fintype V] (G : SimpleGraph V) (ℓ : ℕ) :
    simpleGraphNormalizedRichClub G ℓ =
      simpleGraphRichClubCurve G ℓ /
        simpleGraphCMExpectation G (fun G_cm ↦ simpleGraphRichClubCurve G_cm ℓ) := by rfl
/-- `simpleGraphNormalizedRichClub G ℓ` is always non-negative. -/
theorem simpleGraphNormalizedRichClub_nonneg {V : Type*} [Fintype V] (G : SimpleGraph V)
    (ℓ : ℕ) : 0 ≤ simpleGraphNormalizedRichClub G ℓ := by
  rw [simpleGraphNormalizedRichClub_def, simpleGraphRichClubCurve_def]
  exact div_nonneg (finsetSimpleGraphDensity_nonneg _ G)
    (simpleGraphCMExpectation_nonneg G fun _ ↦ by
      rw [simpleGraphRichClubCurve_def]; exact finsetSimpleGraphDensity_nonneg _ _)

/-- Edge-count ratio `|E_ℓ| / E[|E_ℓ^{CM}|]` of a finite simple graph `G`. -/
noncomputable def simpleGraphEdgeCountRatio {V : Type*} [Fintype V] (G : SimpleGraph V)
    (ℓ : ℕ) : ℝ :=
  (finsetSimpleGraphEdgeCount (simpleGraphDegreeFiltration G ℓ) G : ℝ) /
    simpleGraphCMExpectation G
      (fun G_cm ↦ (finsetSimpleGraphEdgeCount (simpleGraphDegreeFiltration G_cm ℓ) G_cm : ℝ))
/-- Definitional unfolding of `simpleGraphEdgeCountRatio`. -/
theorem simpleGraphEdgeCountRatio_def {V : Type*} [Fintype V] (G : SimpleGraph V) (ℓ : ℕ) :
    simpleGraphEdgeCountRatio G ℓ =
      (finsetSimpleGraphEdgeCount (simpleGraphDegreeFiltration G ℓ) G : ℝ) /
        simpleGraphCMExpectation G
          (fun G_cm ↦
            (finsetSimpleGraphEdgeCount (simpleGraphDegreeFiltration G_cm ℓ) G_cm : ℝ)) := by rfl

private lemma simpleGraphCMExpectation_congr {V : Type*} [Fintype V] (G : SimpleGraph V)
    {g₁ g₂ : SimpleGraph V → ℝ}
    (h : ∀ π : SimpleGraphCMShuffleSpace G,
      g₁ (simpleGraphCMSample G π) = g₂ (simpleGraphCMSample G π)) :
    simpleGraphCMExpectation G g₁ = simpleGraphCMExpectation G g₂ := by
  rw [simpleGraphCMExpectation_eq_sum, simpleGraphCMExpectation_eq_sum]
  exact congrArg (_ * ·) (Finset.sum_congr rfl fun π _ ↦ h π)

private lemma simpleGraphCMExpectation_div_const {V : Type*} [Fintype V] (G : SimpleGraph V)
    (g : SimpleGraph V → ℝ) (c : ℝ) :
    simpleGraphCMExpectation G (fun G_cm ↦ g G_cm / c) = simpleGraphCMExpectation G g / c := by
  rw [simpleGraphCMExpectation_eq_sum, simpleGraphCMExpectation_eq_sum, ← Finset.sum_div,
    mul_div_assoc]

/-- Whenever `2 ≤ (simpleGraphDegreeFiltration G ℓ).card` and every configuration-model draw
preserves the degree-filtration cardinality, `simpleGraphNormalizedRichClub G ℓ` equals
`simpleGraphEdgeCountRatio G ℓ` identically. -/
theorem simpleGraphNormalizedRichClub_eq_edgeCountRatio {V : Type*} [Fintype V]
    (G : SimpleGraph V) {ℓ : ℕ} (hcard : 2 ≤ (simpleGraphDegreeFiltration G ℓ).card)
    (hconst : ∀ π : SimpleGraphCMShuffleSpace G,
      (simpleGraphDegreeFiltration (simpleGraphCMSample G π) ℓ).card =
        (simpleGraphDegreeFiltration G ℓ).card) :
    simpleGraphNormalizedRichClub G ℓ = simpleGraphEdgeCountRatio G ℓ := by
  let c : ℝ := ((simpleGraphDegreeFiltration G ℓ).card.choose 2 : ℝ)
  have hc : c ≠ 0 := by
    have hpos : 0 < (simpleGraphDegreeFiltration G ℓ).card.choose 2 := Nat.choose_pos hcard
    positivity
  have hexp :
      simpleGraphCMExpectation G (fun G_cm ↦ simpleGraphRichClubCurve G_cm ℓ) =
        simpleGraphCMExpectation G
          (fun G_cm ↦
            (finsetSimpleGraphEdgeCount (simpleGraphDegreeFiltration G_cm ℓ) G_cm : ℝ)) / c := by
    rw [← simpleGraphCMExpectation_div_const]
    refine simpleGraphCMExpectation_congr G fun π ↦ ?_
    rw [simpleGraphRichClubCurve_def, finsetSimpleGraphDensity_eq_edgeCount_div, hconst π]
  rw [simpleGraphNormalizedRichClub_def, simpleGraphEdgeCountRatio_def, hexp,
    simpleGraphRichClubCurve_def, finsetSimpleGraphDensity_eq_edgeCount_div]
  exact div_div_div_cancel_right₀ hc _ _

end SimpleGraphNormalizedRichClub

end Papers.arxiv_2609_01624
