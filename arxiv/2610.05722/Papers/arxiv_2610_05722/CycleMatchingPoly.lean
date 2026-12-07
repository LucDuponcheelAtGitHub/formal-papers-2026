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

public import PaperLib.Combinatorics.GraphCurvature.SimpleCycle
public import PaperLib.Combinatorics.MatchingEnumeration.Basic

/-!
# Cycle-Matching Polynomial and Isomorphism Invariance

This module develops vertex sets and induced-subgraph equivalences for unoriented simple cycles
(`Papers.«arxiv-2610.05722».simpleCycleVertexFinset`,
`Papers.«arxiv-2610.05722».induceSimpleCycleEquiv`), valid cycle-matching pairs, the
two-variable cycle-matching polynomial $P_G(x, t)$
(`Papers.«arxiv-2610.05722».cycleMatchingPolyX`,
`Papers.«arxiv-2610.05722».cycleMatchingPoly`), and graph-isomorphism invariance
(`Papers.«arxiv-2610.05722».cycleMatchingPoly_eq_of_iso`).

## Main declarations

- **Simple-cycle vertices and induced subgraphs**:
  `Papers.«arxiv-2610.05722».simpleCycleVertexFinset`,
  `Papers.«arxiv-2610.05722».mem_simpleCycleVertexFinset_iff`,
  `Papers.«arxiv-2610.05722».card_simpleCycleVertexFinset`,
  `Papers.«arxiv-2610.05722».mapSimpleCycleEmbedding`,
  `Papers.«arxiv-2610.05722».induceSimpleCycleEquiv`.
- **Cycle-matching pairs and $P_G(x, t)$**:
  `Papers.«arxiv-2610.05722».IsValidCycleMatchingPair`,
  `Papers.«arxiv-2610.05722».validCycleMatchingPairs`,
  `Papers.«arxiv-2610.05722».mem_validCycleMatchingPairs_iff`,
  `Papers.«arxiv-2610.05722».cycleMatchingPolyX`,
  `Papers.«arxiv-2610.05722».cycleMatchingPoly`,
  `Papers.«arxiv-2610.05722».cycleMatchingPoly_eq_sum`,
  `Papers.«arxiv-2610.05722».cycleMatchingPoly_isEmpty`,
  `Papers.«arxiv-2610.05722».cycleMatchingPoly_card_one`,
  `Papers.«arxiv-2610.05722».cycleMatchingPoly_eval_zero_eq`,
  `Papers.«arxiv-2610.05722».cycleMatchingPoly_eq_of_iso`.

## Source correspondence

Corresponds to the definition of the cycle-matching polynomial $P_G(x, t)$ (Section 2,
`eq:P_G`) in `arXiv:2610.05722`
(`arXiv:2610.05722`
`A_sharp_upper_bound_on_the_number_of_spanning_forests_of_regular_graphs.tex`).

-/

public section

namespace Papers.arxiv_2610_05722

open SimpleGraph

/-! ### Simple-Cycle Vertex Sets and Induced Subgraph Equivalences -/

section SimpleCycleVertices

variable {V W U : Type*}

/-- Finite set of vertices covered by the edges of an unoriented simple cycle `C`. -/
def simpleCycleVertexFinset [DecidableEq V] {G : SimpleGraph V} (C : SimpleCycle G) :
    Finset V :=
  C.edges.biUnion Sym2.toFinset

/-- Definitional unfolding of `Papers.«arxiv-2610.05722».simpleCycleVertexFinset`. -/
lemma simpleCycleVertexFinset_def [DecidableEq V] {G : SimpleGraph V} (C : SimpleCycle G) :
    simpleCycleVertexFinset C = C.edges.biUnion Sym2.toFinset := by rfl

@[simp, grind =]
lemma mem_simpleCycleVertexFinset_iff [DecidableEq V] {G : SimpleGraph V} (C : SimpleCycle G)
    (v : V) :
    v ∈ simpleCycleVertexFinset C ↔ ∃ e ∈ C.edges, v ∈ e := by
  simp [simpleCycleVertexFinset_def]

/-- The number of vertices of an unoriented simple cycle equals its edge length. -/
lemma card_simpleCycleVertexFinset [DecidableEq V] {G : SimpleGraph V} (C : SimpleCycle G) :
    (simpleCycleVertexFinset C).card = C.length := by
  obtain ⟨u, c, hc, rfl⟩ := C.exists_ofWalk_eq
  have hmem : simpleCycleVertexFinset (SimpleCycle.ofWalk c hc) = c.support.tail.toFinset := by
    ext v
    rw [mem_simpleCycleVertexFinset_iff, List.mem_toFinset]
    simp_rw [SimpleCycle.mem_edges_ofWalk_iff]
    rw [← c.mem_support_iff_exists_mem_edges_of_not_nil hc.not_nil]
    cases hc_eq : c with
    | nil => exact (hc.ne_nil hc_eq).elim
    | @cons _ w _ h q =>
      simp only [Walk.support_cons, List.tail_cons, List.mem_cons]
      exact ⟨fun h' ↦ h'.elim (fun hv ↦ hv ▸ q.end_mem_support) id, Or.inr⟩
  rw [hmem, List.toFinset_card_of_nodup hc.support_nodup, SimpleCycle.length_ofWalk,
    List.length_tail, c.length_support, Nat.add_sub_cancel]

lemma three_le_card_simpleCycleVertexFinset [DecidableEq V] {G : SimpleGraph V}
    (C : SimpleCycle G) :
    3 ≤ (simpleCycleVertexFinset C).card :=
  (card_simpleCycleVertexFinset C).symm ▸ C.three_le_length

lemma simpleCycleVertexFinset_nonempty [DecidableEq V] {G : SimpleGraph V}
    (C : SimpleCycle G) :
    (simpleCycleVertexFinset C).Nonempty :=
  Finset.card_pos.mp (by have := three_le_card_simpleCycleVertexFinset C; omega)

/-- Map an unoriented simple cycle along a graph embedding `f : G ↪g H`. -/
def mapSimpleCycleEmbedding {G : SimpleGraph V} {H : SimpleGraph W} (f : G ↪g H)
    (C : SimpleCycle G) : SimpleCycle H :=
  ⟨C.edges.map f.toEmbedding.sym2Map, by
    obtain ⟨u, c, hc, hmem⟩ := C.isSimpleCycleEdgeSet
    refine ⟨f u, c.map f.toHom, hc.map f.injective, fun e ↦ ?_⟩
    simp only [Finset.mem_map, Function.Embedding.sym2Map_apply, Walk.edges_map, List.mem_map]
    exact ⟨fun ⟨e', he', heq⟩ ↦ ⟨e', (hmem e').mp he', heq⟩,
      fun ⟨e', he', heq⟩ ↦ ⟨e', (hmem e').mpr he', heq⟩⟩⟩

lemma mapSimpleCycleEmbedding_def {G : SimpleGraph V} {H : SimpleGraph W} (f : G ↪g H)
    (C : SimpleCycle G) :
    mapSimpleCycleEmbedding f C =
      ⟨C.edges.map f.toEmbedding.sym2Map, by
        obtain ⟨u, c, hc, hmem⟩ := C.isSimpleCycleEdgeSet
        refine ⟨f u, c.map f.toHom, hc.map f.injective, fun e ↦ ?_⟩
        simp only [Finset.mem_map, Function.Embedding.sym2Map_apply, Walk.edges_map,
          List.mem_map]
        exact ⟨fun ⟨e', he', heq⟩ ↦ ⟨e', (hmem e').mp he', heq⟩,
          fun ⟨e', he', heq⟩ ↦ ⟨e', (hmem e').mpr he', heq⟩⟩⟩ := by rfl

@[simp, grind =]
lemma edges_mapSimpleCycleEmbedding {G : SimpleGraph V} {H : SimpleGraph W} (f : G ↪g H)
    (C : SimpleCycle G) :
    (mapSimpleCycleEmbedding f C).edges = C.edges.map f.toEmbedding.sym2Map := by
  rw [mapSimpleCycleEmbedding_def, SimpleCycle.edges_mk]

@[simp, grind =]
lemma length_mapSimpleCycleEmbedding {G : SimpleGraph V} {H : SimpleGraph W} (f : G ↪g H)
    (C : SimpleCycle G) :
    (mapSimpleCycleEmbedding f C).length = C.length := by
  rw [SimpleCycle.length_def, edges_mapSimpleCycleEmbedding, Finset.card_map,
    ← SimpleCycle.length_def]

@[simp, grind =]
lemma vertexFinset_mapSimpleCycleEmbedding [DecidableEq V] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} (f : G ↪g H) (C : SimpleCycle G) :
    simpleCycleVertexFinset (mapSimpleCycleEmbedding f C) =
      (simpleCycleVertexFinset C).map f.toEmbedding := by
  ext w
  simp only [mem_simpleCycleVertexFinset_iff, edges_mapSimpleCycleEmbedding, Finset.mem_map,
    Function.Embedding.sym2Map_apply, RelEmbedding.coe_toEmbedding]
  refine ⟨?_, fun ⟨v, ⟨e, he, hve⟩, hfv⟩ ↦
    ⟨Sym2.map f e, ⟨e, he, rfl⟩, hfv ▸ Sym2.mem_map.mpr ⟨v, hve, rfl⟩⟩⟩
  rintro ⟨_, ⟨e, he, rfl⟩, hw⟩
  obtain ⟨v, hv, rfl⟩ := Sym2.mem_map.mp hw
  exact ⟨v, ⟨e, he, hv⟩, rfl⟩

lemma mapSimpleCycleEmbedding_injective {G : SimpleGraph V} {H : SimpleGraph W} (f : G ↪g H) :
    Function.Injective (mapSimpleCycleEmbedding f : SimpleCycle G → SimpleCycle H) :=
  fun _ _ h ↦ SimpleCycle.ext (Finset.map_injective f.toEmbedding.sym2Map
    (by simpa [edges_mapSimpleCycleEmbedding] using congrArg SimpleCycle.edges h))

@[simp]
lemma mapSimpleCycleEmbedding_refl {G : SimpleGraph V} (C : SimpleCycle G) :
    mapSimpleCycleEmbedding (RelEmbedding.refl G.Adj) C = C :=
  SimpleCycle.ext <| by ext e; simp

@[simp]
lemma mapSimpleCycleEmbedding_comp {G : SimpleGraph V} {H : SimpleGraph W} {K : SimpleGraph U}
    (f : G ↪g H) (g : H ↪g K) (C : SimpleCycle G) :
    mapSimpleCycleEmbedding g (mapSimpleCycleEmbedding f C) =
      mapSimpleCycleEmbedding (f.trans g) C :=
  SimpleCycle.ext <| by
    ext e
    simp only [edges_mapSimpleCycleEmbedding, Finset.mem_map, Function.Embedding.sym2Map_apply,
      RelEmbedding.coe_toEmbedding, RelEmbedding.coe_trans, Function.comp_apply]
    refine ⟨fun ⟨_, ⟨a, ha, rfl⟩, h⟩ ↦ ⟨a, ha, by simpa [Sym2.map_map] using h⟩,
      fun ⟨a, ha, h⟩ ↦ ⟨Sym2.map f a, ⟨a, ha, rfl⟩, by simpa [Sym2.map_map] using h⟩⟩

private lemma mem_vertexFinset_induce_aux [DecidableEq V] {G : SimpleGraph V} {P : Set V}
    {C : SimpleCycle G} (hC : (simpleCycleVertexFinset C : Set V) ⊆ P) {e : Sym2 V}
    (he : e ∈ C.edges) {v : V} (hv : v ∈ e) : v ∈ P :=
  hC ((mem_simpleCycleVertexFinset_iff C v).mpr ⟨e, he, hv⟩)

/-- Canonical equivalence between unoriented simple cycles of `G.induce P` and unoriented simple
cycles of `G` whose vertex sets lie in `P`. -/
noncomputable def induceSimpleCycleEquiv [DecidableEq V] (G : SimpleGraph V) (P : Set V) :
    SimpleCycle (G.induce P) ≃
      {C : SimpleCycle G // (simpleCycleVertexFinset C : Set V) ⊆ P} where
  toFun C' :=
    ⟨mapSimpleCycleEmbedding (Embedding.induce (G := G) P) C', fun w hw ↦ by
      rw [Finset.mem_coe, vertexFinset_mapSimpleCycleEmbedding, Finset.mem_map] at hw
      obtain ⟨x, _, rfl⟩ := hw
      exact x.2⟩
  invFun C :=
    (⟨C.1.edges.preimage (Embedding.induce (G := G) P).toEmbedding.sym2Map
        (Embedding.induce (G := G) P).toEmbedding.sym2Map.injective.injOn, by
      obtain ⟨u, c, hc, hmem⟩ := C.1.isSimpleCycleEdgeSet
      have hcP : ∀ w ∈ c.support, w ∈ P := fun w hw ↦ by
        obtain ⟨e, he, hwe⟩ := (c.mem_support_iff_exists_mem_edges_of_not_nil hc.not_nil).mp hw
        exact mem_vertexFinset_induce_aux C.2 ((hmem e).mpr he) hwe
      have hc_cyc : (c.induce P hcP).IsCycle := by
        refine Walk.IsCycle.of_map (f := (Embedding.induce (G := G) P).toHom) ?_
        rw [Walk.map_induce]
        exact hc
      refine ⟨⟨u, hcP u c.start_mem_support⟩, c.induce P hcP, hc_cyc, fun e' ↦ ?_⟩
      rw [Finset.mem_preimage, Function.Embedding.sym2Map_apply, hmem]
      have heq := congrArg Walk.edges (c.map_induce hcP)
      rw [Walk.edges_map] at heq
      refine ⟨fun he' ↦ ?_, fun he' ↦ heq ▸ List.mem_map_of_mem he'⟩
      obtain ⟨e₀, he₀, hsym⟩ := List.mem_map.mp (heq ▸ he')
      exact ((Embedding.induce (G := G) P).toEmbedding.sym2Map.injective hsym) ▸ he₀⟩ :
      SimpleCycle (G.induce P))
  left_inv C' := SimpleCycle.ext <| by
    erw [SimpleCycle.edges_mk]
    ext e'
    simp only [Finset.mem_preimage, edges_mapSimpleCycleEmbedding, Finset.mem_map,
      Function.Embedding.sym2Map_apply]
    exact ⟨fun ⟨_, ha, h⟩ ↦ (Embedding.induce (G := G) P).toEmbedding.sym2Map.injective h ▸ ha,
      fun he' ↦ ⟨e', he', rfl⟩⟩
  right_inv C := Subtype.ext <| SimpleCycle.ext <| by
    erw [edges_mapSimpleCycleEmbedding, SimpleCycle.edges_mk]
    ext e
    simp only [Finset.mem_map, Finset.mem_preimage, Function.Embedding.sym2Map_apply]
    refine ⟨fun ⟨_, he', heq⟩ ↦ heq ▸ he', fun he ↦ ?_⟩
    induction e using Sym2.ind with
    | _ a b =>
      refine ⟨s(⟨a, mem_vertexFinset_induce_aux C.2 he (by simp)⟩,
        ⟨b, mem_vertexFinset_induce_aux C.2 he (by simp)⟩), he, rfl⟩

@[simp, grind =]
lemma induceSimpleCycleEquiv_apply_edges [DecidableEq V] (G : SimpleGraph V) (P : Set V)
    (C' : SimpleCycle (G.induce P)) :
    ((induceSimpleCycleEquiv G P C').1).edges =
      C'.edges.map (Embedding.induce (G := G) P).toEmbedding.sym2Map :=
  edges_mapSimpleCycleEmbedding (Embedding.induce (G := G) P) C'

@[simp, grind =]
lemma induceSimpleCycleEquiv_apply_length [DecidableEq V] (G : SimpleGraph V) (P : Set V)
    (C' : SimpleCycle (G.induce P)) :
    ((induceSimpleCycleEquiv G P C').1).length = C'.length :=
  length_mapSimpleCycleEmbedding (Embedding.induce (G := G) P) C'

@[simp, grind =]
lemma induceSimpleCycleEquiv_apply_vertexFinset [DecidableEq V] (G : SimpleGraph V) (P : Set V)
    (C' : SimpleCycle (G.induce P)) :
    simpleCycleVertexFinset (induceSimpleCycleEquiv G P C').1 =
      (simpleCycleVertexFinset C').map (Embedding.induce (G := G) P).toEmbedding :=
  vertexFinset_mapSimpleCycleEmbedding (Embedding.induce (G := G) P) C'

@[simp, grind =]
lemma induceSimpleCycleEquiv_symm_length [DecidableEq V] (G : SimpleGraph V) (P : Set V)
    (C : {C : SimpleCycle G // (simpleCycleVertexFinset C : Set V) ⊆ P}) :
    ((induceSimpleCycleEquiv G P).symm C).length = C.1.length := by
  have h := congrArg
    (fun x : {C : SimpleCycle G // (simpleCycleVertexFinset C : Set V) ⊆ P} ↦ x.1.length)
    ((induceSimpleCycleEquiv G P).apply_symm_apply C)
  rwa [induceSimpleCycleEquiv_apply_length] at h

@[simp, grind =]
lemma induceSimpleCycleEquiv_symm_vertexFinset_map [DecidableEq V] (G : SimpleGraph V) (P : Set V)
    (C : {C : SimpleCycle G // (simpleCycleVertexFinset C : Set V) ⊆ P}) :
    (simpleCycleVertexFinset ((induceSimpleCycleEquiv G P).symm C)).map
        (Embedding.induce (G := G) P).toEmbedding = simpleCycleVertexFinset C.1 := by
  have h := congrArg
    (fun x : {C : SimpleCycle G // (simpleCycleVertexFinset C : Set V) ⊆ P} ↦
      simpleCycleVertexFinset x.1)
    ((induceSimpleCycleEquiv G P).apply_symm_apply C)
  rwa [induceSimpleCycleEquiv_apply_vertexFinset] at h

lemma subset_ne_iff_notMem_simpleCycleVertexFinset [DecidableEq V] {G : SimpleGraph V}
    (C : SimpleCycle G) (v : V) :
    (simpleCycleVertexFinset C : Set V) ⊆ {w : V | w ≠ v} ↔ v ∉ simpleCycleVertexFinset C := by
  rw [Set.subset_def]
  exact ⟨fun h hv ↦ h v hv rfl, fun hv w hw hweq ↦ hv (hweq ▸ hw)⟩

lemma subset_ne_and_ne_iff_notMem_simpleCycleVertexFinset [DecidableEq V] {G : SimpleGraph V}
    (C : SimpleCycle G) (v u : V) :
    (simpleCycleVertexFinset C : Set V) ⊆ {w : V | w ≠ v ∧ w ≠ u} ↔
      v ∉ simpleCycleVertexFinset C ∧ u ∉ simpleCycleVertexFinset C := by
  rw [Set.subset_def]
  exact ⟨fun h ↦ ⟨fun hv ↦ (h v hv).1 rfl, fun hu ↦ (h u hu).2 rfl⟩,
    fun ⟨hv, hu⟩ w hw ↦ ⟨fun h ↦ hv (h ▸ hw), fun h ↦ hu (h ▸ hw)⟩⟩

lemma subset_notMem_simpleCycleVertexFinset_iff_disjoint [DecidableEq V] {G : SimpleGraph V}
    (C C₀ : SimpleCycle G) :
    (simpleCycleVertexFinset C : Set V) ⊆ {w : V | w ∉ simpleCycleVertexFinset C₀} ↔
      Disjoint (simpleCycleVertexFinset C) (simpleCycleVertexFinset C₀) := by
  rw [Finset.disjoint_left]
  rfl

end SimpleCycleVertices

/-! ### Cycle-Matching Pairs and $P_G(x, t)$ -/

section CycleMatchingPairs

variable {V W : Type*}

/-- A pair `(M, Q)` of an edge set `M` and a simple-cycle set `Q` in `G` is a *valid
cycle-matching pair* if `M` is a matching of `G`, the cycles in `Q` are pairwise vertex-disjoint,
and the vertex sets covered by `M` and `Q` are disjoint. -/
def IsValidCycleMatchingPair [DecidableEq V] (G : SimpleGraph V) (M : Finset (Sym2 V))
    (Q : Finset (SimpleCycle G)) : Prop :=
  G.IsMatchingSet (M : Set (Sym2 V)) ∧
    (Q : Set (SimpleCycle G)).PairwiseDisjoint simpleCycleVertexFinset ∧
    Disjoint (M.biUnion Sym2.toFinset) (Q.biUnion simpleCycleVertexFinset)

/-- Definitional unfolding of `Papers.«arxiv-2610.05722».IsValidCycleMatchingPair`. -/
lemma isValidCycleMatchingPair_def [DecidableEq V] (G : SimpleGraph V) (M : Finset (Sym2 V))
    (Q : Finset (SimpleCycle G)) :
    IsValidCycleMatchingPair G M Q =
      (G.IsMatchingSet (M : Set (Sym2 V)) ∧
        (Q : Set (SimpleCycle G)).PairwiseDisjoint simpleCycleVertexFinset ∧
        Disjoint (M.biUnion Sym2.toFinset) (Q.biUnion simpleCycleVertexFinset)) := by rfl

@[simp, grind =]
lemma isValidCycleMatchingPair_iff [DecidableEq V] (G : SimpleGraph V) (M : Finset (Sym2 V))
    (Q : Finset (SimpleCycle G)) :
    IsValidCycleMatchingPair G M Q ↔
      G.IsMatchingSet (M : Set (Sym2 V)) ∧
        (Q : Set (SimpleCycle G)).PairwiseDisjoint simpleCycleVertexFinset ∧
        Disjoint (M.biUnion Sym2.toFinset) (Q.biUnion simpleCycleVertexFinset) := Iff.rfl

namespace IsValidCycleMatchingPair

variable [DecidableEq V] {G : SimpleGraph V} {M : Finset (Sym2 V)} {Q : Finset (SimpleCycle G)}

lemma isMatchingSet (h : IsValidCycleMatchingPair G M Q) :
    G.IsMatchingSet (M : Set (Sym2 V)) := h.1

lemma pairwiseDisjoint (h : IsValidCycleMatchingPair G M Q) :
    (Q : Set (SimpleCycle G)).PairwiseDisjoint simpleCycleVertexFinset := h.2.1

lemma disjoint (h : IsValidCycleMatchingPair G M Q) :
    Disjoint (M.biUnion Sym2.toFinset) (Q.biUnion simpleCycleVertexFinset) := h.2.2

lemma card_matching_biUnion (h : IsValidCycleMatchingPair G M Q) :
    (M.biUnion Sym2.toFinset).card = 2 * M.card :=
  (isEdgeMatching_iff_isKMatching.mp ((isEdgeMatching_iff_isMatchingSet G M.card M).mpr
    ⟨h.1, rfl⟩)).2.2

lemma card_cycles_biUnion (h : IsValidCycleMatchingPair G M Q) :
    (Q.biUnion simpleCycleVertexFinset).card = ∑ C ∈ Q, C.length := by
  rw [Finset.card_biUnion h.2.1]
  exact Finset.sum_congr rfl fun C _ ↦ card_simpleCycleVertexFinset C

lemma two_mul_card_add_sum_length_le [Fintype V] (h : IsValidCycleMatchingPair G M Q) :
    2 * M.card + ∑ C ∈ Q, C.length ≤ Fintype.card V := by
  rw [← h.card_matching_biUnion, ← h.card_cycles_biUnion,
    ← Finset.card_union_of_disjoint h.disjoint]
  exact Finset.card_le_univ _

end IsValidCycleMatchingPair

lemma isValidCycleMatchingPair_empty [DecidableEq V] (G : SimpleGraph V) :
    IsValidCycleMatchingPair G ∅ ∅ := by
  simp [isValidCycleMatchingPair_iff]

lemma isValidCycleMatchingPair_empty_right [DecidableEq V] (G : SimpleGraph V)
    (M : Finset (Sym2 V)) :
    IsValidCycleMatchingPair G M ∅ ↔ G.IsMatchingSet (M : Set (Sym2 V)) := by
  simp [isValidCycleMatchingPair_iff]

/-- Finite set of all valid cycle-matching pairs `(M, Q)` of a finite simple graph `G`. -/
noncomputable def validCycleMatchingPairs [Fintype V] [DecidableEq V] (G : SimpleGraph V) :
    Finset (Finset (Sym2 V) × Finset (SimpleCycle G)) := by
  classical
  exact ((Finset.univ : Finset (Sym2 V)).powerset ×ˢ G.allSimpleCycles.powerset).filter
    fun p ↦ IsValidCycleMatchingPair G p.1 p.2

lemma validCycleMatchingPairs_def [Fintype V] [DecidableEq V] (G : SimpleGraph V) :
    validCycleMatchingPairs G =
      @Finset.filter _ (fun p : Finset (Sym2 V) × Finset (SimpleCycle G) ↦
        IsValidCycleMatchingPair G p.1 p.2) (Classical.decPred _)
        ((Finset.univ : Finset (Sym2 V)).powerset ×ˢ G.allSimpleCycles.powerset) := by rfl

@[simp, grind =]
lemma mem_validCycleMatchingPairs_iff [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {p : Finset (Sym2 V) × Finset (SimpleCycle G)} :
    p ∈ validCycleMatchingPairs G ↔ IsValidCycleMatchingPair G p.1 p.2 := by
  classical
  simp [validCycleMatchingPairs_def, Finset.subset_iff]

/-- The cycle-matching polynomial $P_G(x, t)$ viewed as a polynomial in `t` over `ℝ` with
parameter `x : ℝ`. -/
noncomputable def cycleMatchingPolyX [Fintype V] [DecidableEq V] (G : SimpleGraph V) (x : ℝ) :
    Polynomial ℝ :=
  ∑ p ∈ validCycleMatchingPairs G,
    Polynomial.monomial p.2.card
      ((-2 : ℝ) ^ (p.1.card + p.2.card) *
        x ^ (Fintype.card V - 2 * p.1.card - ∑ C ∈ p.2, C.length))

lemma cycleMatchingPolyX_def [Fintype V] [DecidableEq V] (G : SimpleGraph V) (x : ℝ) :
    cycleMatchingPolyX G x =
      ∑ p ∈ validCycleMatchingPairs G,
        Polynomial.monomial p.2.card
          ((-2 : ℝ) ^ (p.1.card + p.2.card) *
            x ^ (Fintype.card V - 2 * p.1.card - ∑ C ∈ p.2, C.length)) := by rfl

/-- The two-variable cycle-matching polynomial $P_G(x, t)$ evaluated at `(x, t)`. -/
noncomputable def cycleMatchingPoly [Fintype V] (G : SimpleGraph V) (x t : ℝ) : ℝ := by
  classical
  exact (cycleMatchingPolyX G x).eval t

lemma cycleMatchingPoly_def [Fintype V] (G : SimpleGraph V) (x t : ℝ) :
    cycleMatchingPoly G x t = (@cycleMatchingPolyX V _ (Classical.decEq V) G x).eval t := by rfl

lemma cycleMatchingPoly_eq_eval [Fintype V] [DecidableEq V] (G : SimpleGraph V) (x t : ℝ) :
    cycleMatchingPoly G x t = (cycleMatchingPolyX G x).eval t := by
  rw [cycleMatchingPoly_def]
  congr 2

/-- Direct summation formula for `Papers.«arxiv-2610.05722».cycleMatchingPoly`. -/
theorem cycleMatchingPoly_eq_sum [Fintype V] [DecidableEq V] (G : SimpleGraph V) (x t : ℝ) :
    cycleMatchingPoly G x t =
      ∑ p ∈ validCycleMatchingPairs G,
        (-2 : ℝ) ^ (p.1.card + p.2.card) * t ^ p.2.card *
          x ^ (Fintype.card V - 2 * p.1.card - ∑ C ∈ p.2, C.length) := by
  rw [cycleMatchingPoly_eq_eval, cycleMatchingPolyX_def, Polynomial.eval_finsetSum]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [Polynomial.eval_monomial]
  ring

/-- Empty-vertex graphs have $P_{\varnothing}(x, t) = 1$. -/
theorem cycleMatchingPoly_isEmpty [Fintype V] (G : SimpleGraph V) (hV : IsEmpty V) (x t : ℝ) :
    cycleMatchingPoly G x t = 1 := by
  classical
  rw [cycleMatchingPoly_eq_sum]
  have hpairs : validCycleMatchingPairs G = {(∅, ∅)} := by
    ext ⟨M, Q⟩
    simp only [mem_validCycleMatchingPairs_iff, Finset.mem_singleton, Prod.mk.injEq]
    refine ⟨fun _ ↦ ⟨Finset.eq_empty_of_forall_notMem fun e _ ↦ ?_,
        Finset.eq_empty_of_forall_notMem fun C _ ↦ ?_⟩,
      fun ⟨hM, hQ⟩ ↦ by rw [hM, hQ]; exact isValidCycleMatchingPair_empty G⟩
    · induction e using Sym2.ind with | _ a _ => exact hV.false a
    · obtain ⟨v, _⟩ := simpleCycleVertexFinset_nonempty C; exact hV.false v
  rw [hpairs, Finset.sum_singleton]
  simp [Fintype.card_eq_zero]

/-- Single-vertex graphs have $P_G(x, t) = x$. -/
theorem cycleMatchingPoly_card_one [Fintype V] (G : SimpleGraph V) (hV : Fintype.card V = 1)
    (x t : ℝ) : cycleMatchingPoly G x t = x := by
  classical
  rw [cycleMatchingPoly_eq_sum]
  have hpairs : validCycleMatchingPairs G = {(∅, ∅)} := by
    ext ⟨M, Q⟩
    simp only [mem_validCycleMatchingPairs_iff, Finset.mem_singleton, Prod.mk.injEq]
    refine ⟨fun h ↦ ⟨Finset.eq_empty_of_forall_notMem fun e he ↦ ?_,
        Finset.eq_empty_of_forall_notMem fun C _ ↦ ?_⟩,
      fun ⟨hM, hQ⟩ ↦ by rw [hM, hQ]; exact isValidCycleMatchingPair_empty G⟩
    · have hadj := h.isMatchingSet.1 he
      induction e using Sym2.ind with
      | _ a b =>
        have h2 : 2 ≤ Fintype.card V := Fintype.one_lt_card_iff.mpr ⟨a, b, G.ne_of_adj hadj⟩
        omega
    · have hle := C.length_le_card; have h3 := C.three_le_length; omega
  rw [hpairs, Finset.sum_singleton]
  simp [hV]

/-- Evaluating $P_G(x, t)$ at $t = 0$ yields the $(-2)$-weighted matching polynomial. -/
theorem cycleMatchingPoly_eval_zero_eq [Fintype V] (G : SimpleGraph V) (x : ℝ) :
    cycleMatchingPoly G x 0 =
      ∑ M ∈ G.matchingFinsets, (-2 : ℝ) ^ M.card * x ^ (Fintype.card V - 2 * M.card) := by
  classical
  rw [cycleMatchingPoly_eq_sum]
  have hzero :
      ∀ p ∈ validCycleMatchingPairs G,
        (-2 : ℝ) ^ (p.1.card + p.2.card) * (0 : ℝ) ^ p.2.card *
          x ^ (Fintype.card V - 2 * p.1.card - ∑ C ∈ p.2, C.length) =
        if p.2 = ∅ then (-2 : ℝ) ^ p.1.card * x ^ (Fintype.card V - 2 * p.1.card) else 0 := by
    intro p _
    by_cases hQ : p.2 = ∅
    · simp [hQ]
    · simp [hQ, zero_pow (Finset.card_ne_zero.mpr (Finset.nonempty_iff_ne_empty.mpr hQ))]
  rw [Finset.sum_congr rfl hzero, ← Finset.sum_filter]
  refine Finset.sum_nbij (fun p ↦ p.1)
    (fun p hp ↦ (G.mem_matchingFinsets p.1).mpr
      (mem_validCycleMatchingPairs_iff.mp (Finset.mem_filter.mp hp).1).isMatchingSet)
    (fun p₁ hp₁ p₂ hp₂ heq ↦ Prod.ext heq
      ((Finset.mem_filter.mp hp₁).2.trans (Finset.mem_filter.mp hp₂).2.symm))
    (fun M hM ↦ ⟨(M, ∅), Finset.mem_coe.mpr (Finset.mem_filter.mpr
      ⟨mem_validCycleMatchingPairs_iff.mpr
        ((isValidCycleMatchingPair_empty_right G M).mpr ((G.mem_matchingFinsets M).mp hM)),
        rfl⟩), rfl⟩)
    (fun _ _ ↦ rfl)

/-- Graph isomorphism induces an equivalence of unoriented simple cycles. -/
def simpleCycleEquivOfIso {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    SimpleCycle G ≃ SimpleCycle H where
  toFun := mapSimpleCycleEmbedding e.toEmbedding
  invFun := mapSimpleCycleEmbedding e.symm.toEmbedding
  left_inv C := by
    rw [mapSimpleCycleEmbedding_comp]
    have hcomp : e.toEmbedding.trans e.symm.toEmbedding = RelEmbedding.refl G.Adj := by ext v; simp
    rw [hcomp, mapSimpleCycleEmbedding_refl]
  right_inv C := by
    rw [mapSimpleCycleEmbedding_comp]
    have hcomp : e.symm.toEmbedding.trans e.toEmbedding = RelEmbedding.refl H.Adj := by ext w; simp
    rw [hcomp, mapSimpleCycleEmbedding_refl]

@[simp, grind =]
lemma simpleCycleEquivOfIso_apply_length {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    (C : SimpleCycle G) : (simpleCycleEquivOfIso e C).length = C.length :=
  length_mapSimpleCycleEmbedding e.toEmbedding C

@[simp, grind =]
lemma simpleCycleEquivOfIso_apply_vertexFinset [DecidableEq V] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) (C : SimpleCycle G) :
    simpleCycleVertexFinset (simpleCycleEquivOfIso e C) =
      (simpleCycleVertexFinset C).map e.toEmbedding.toEmbedding :=
  vertexFinset_mapSimpleCycleEmbedding e.toEmbedding C

lemma isValidCycleMatchingPair_mapEmbedding_iff [DecidableEq V] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} (f : G ↪g H)
    (M : Finset (Sym2 V)) (Q : Finset (SimpleCycle G)) :
    IsValidCycleMatchingPair H (M.map f.toEmbedding.sym2Map)
        (Q.map ⟨mapSimpleCycleEmbedding f, mapSimpleCycleEmbedding_injective f⟩) ↔
      IsValidCycleMatchingPair G M Q := by
  let femb : V ↪ W := f.toEmbedding
  let cycEmb : SimpleCycle G ↪ SimpleCycle H :=
    ⟨mapSimpleCycleEmbedding f, mapSimpleCycleEmbedding_injective f⟩
  have hm : H.IsMatchingSet ((M.map femb.sym2Map : Finset (Sym2 W)) : Set _) ↔
      G.IsMatchingSet (M : Set (Sym2 V)) := by
    rw [isMatchingSet_iff, isMatchingSet_iff]
    refine and_congr ?_ ?_
    · simp only [Set.subset_def, Finset.mem_coe, Finset.mem_map, Function.Embedding.sym2Map_apply,
        forall_exists_index, and_imp]
      refine ⟨fun h e he ↦ ?_, fun h _ e he hEq ↦ ?_⟩
      · have heH := h (Sym2.map femb e) e he rfl
        induction e using Sym2.ind with | _ a b => exact f.map_adj_iff.mp heH
      · have heG := h e he
        rw [← hEq]
        induction e using Sym2.ind with | _ a b => exact f.map_adj_iff.mpr heG
    · simp only [Set.Pairwise, Finset.mem_coe, Finset.mem_map, Function.Embedding.sym2Map_apply]
      refine ⟨fun h e₁ he₁ e₂ he₂ hne ↦ ?_, fun h _ ⟨e₁, he₁, h1⟩ _ ⟨e₂, he₂, h2⟩ hne ↦ ?_⟩
      · have hd := h ⟨e₁, he₁, rfl⟩ ⟨e₂, he₂, rfl⟩ fun heq ↦ hne (femb.sym2Map.injective heq)
        rw [Set.disjoint_left] at hd ⊢
        exact fun x hx₁ hx₂ ↦
          hd (Sym2.mem_map.mpr ⟨x, hx₁, rfl⟩) (Sym2.mem_map.mpr ⟨x, hx₂, rfl⟩)
      · rw [← h1, ← h2]
        have hd := h he₁ he₂ fun heq ↦ hne (h1 ▸ h2 ▸ congrArg femb.sym2Map heq)
        rw [Set.disjoint_left] at hd ⊢
        intro y hy₁ hy₂
        obtain ⟨x₁, hx₁, rfl⟩ := Sym2.mem_map.mp hy₁
        obtain ⟨x₂, hx₂, hxy⟩ := Sym2.mem_map.mp hy₂
        exact hd hx₁ (femb.injective hxy ▸ hx₂)
  have hpd : ((Q.map cycEmb : Finset (SimpleCycle H)) :
      Set (SimpleCycle H)).PairwiseDisjoint simpleCycleVertexFinset ↔
      (Q : Set (SimpleCycle G)).PairwiseDisjoint simpleCycleVertexFinset := by
    simp only [Set.PairwiseDisjoint, Set.Pairwise, Finset.mem_coe, Finset.mem_map]
    refine ⟨fun h C₁ hC₁ C₂ hC₂ hne ↦ ?_, fun h _ ⟨C₁, hC₁, h1⟩ _ ⟨C₂, hC₂, h2⟩ hne ↦ ?_⟩
    · have hd := h ⟨C₁, hC₁, rfl⟩ ⟨C₂, hC₂, rfl⟩ fun h' ↦ hne (cycEmb.injective h')
      change Disjoint (simpleCycleVertexFinset (mapSimpleCycleEmbedding f C₁))
        (simpleCycleVertexFinset (mapSimpleCycleEmbedding f C₂)) at hd
      rw [vertexFinset_mapSimpleCycleEmbedding, vertexFinset_mapSimpleCycleEmbedding,
        Finset.disjoint_map] at hd
      exact hd
    · rw [← h1, ← h2]
      have hd := h hC₁ hC₂ fun h' ↦ hne (h1 ▸ h2 ▸ congrArg cycEmb h')
      change Disjoint (simpleCycleVertexFinset (mapSimpleCycleEmbedding f C₁))
        (simpleCycleVertexFinset (mapSimpleCycleEmbedding f C₂))
      rw [vertexFinset_mapSimpleCycleEmbedding, vertexFinset_mapSimpleCycleEmbedding,
        Finset.disjoint_map]
      exact hd
  have hdisj : Disjoint ((M.map femb.sym2Map).biUnion Sym2.toFinset)
      ((Q.map cycEmb).biUnion simpleCycleVertexFinset) ↔
      Disjoint (M.biUnion Sym2.toFinset) (Q.biUnion simpleCycleVertexFinset) := by
    have hM_bi : (M.map femb.sym2Map).biUnion Sym2.toFinset =
        (M.biUnion Sym2.toFinset).map femb := by
      ext w
      simp only [Finset.mem_biUnion, Finset.mem_map, Function.Embedding.sym2Map_apply,
        Sym2.mem_toFinset]
      refine ⟨?_, fun ⟨v, ⟨a, ha, hva⟩, hw⟩ ↦
        ⟨Sym2.map femb a, ⟨a, ha, rfl⟩, hw ▸ Sym2.mem_map.mpr ⟨v, hva, rfl⟩⟩⟩
      rintro ⟨_, ⟨a, ha, rfl⟩, hw⟩
      obtain ⟨v, hva, rfl⟩ := Sym2.mem_map.mp hw
      exact ⟨v, ⟨a, ha, hva⟩, rfl⟩
    have hQ_bi : (Q.map cycEmb).biUnion simpleCycleVertexFinset =
        (Q.biUnion simpleCycleVertexFinset).map femb := by
      ext w
      simp only [Finset.mem_biUnion, Finset.mem_map]
      refine ⟨?_, fun ⟨v, ⟨C, hC, hv⟩, hw⟩ ↦ ⟨cycEmb C, ⟨C, hC, rfl⟩, ?_⟩⟩
      · rintro ⟨_, ⟨C, hC, rfl⟩, hw⟩
        change w ∈ simpleCycleVertexFinset (mapSimpleCycleEmbedding f C) at hw
        rw [vertexFinset_mapSimpleCycleEmbedding, Finset.mem_map] at hw
        obtain ⟨v, hv, hvw⟩ := hw; exact ⟨v, ⟨C, hC, hv⟩, hvw⟩
      · change w ∈ simpleCycleVertexFinset (mapSimpleCycleEmbedding f C)
        rw [vertexFinset_mapSimpleCycleEmbedding, Finset.mem_map]
        exact ⟨v, hv, hw⟩
    rw [hM_bi, hQ_bi, Finset.disjoint_map]
  change IsValidCycleMatchingPair H (M.map femb.sym2Map) (Q.map cycEmb) ↔
    IsValidCycleMatchingPair G M Q
  rw [isValidCycleMatchingPair_iff, isValidCycleMatchingPair_iff]
  exact and_congr hm (and_congr hpd hdisj)

/-- Graph isomorphism preserves `cycleMatchingPolyX`. -/
theorem cycleMatchingPolyX_eq_of_iso [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) (x : ℝ) :
    cycleMatchingPolyX G x = cycleMatchingPolyX H x := by
  let cycEmb : SimpleCycle G ↪ SimpleCycle H :=
    ⟨mapSimpleCycleEmbedding e.toEmbedding, mapSimpleCycleEmbedding_injective e.toEmbedding⟩
  rw [cycleMatchingPolyX_def, cycleMatchingPolyX_def]
  refine Finset.sum_nbij
    (fun p ↦ (p.1.map e.toEmbedding.toEmbedding.sym2Map, p.2.map cycEmb))
    (fun p hp ↦ by
      rw [mem_validCycleMatchingPairs_iff] at hp ⊢
      exact (isValidCycleMatchingPair_mapEmbedding_iff e.toEmbedding p.1 p.2).mpr hp)
    (fun p₁ _ p₂ _ heq ↦ Prod.ext
      (Finset.map_injective _ (congrArg Prod.fst heq))
      (Finset.map_injective _ (congrArg Prod.snd heq)))
    (fun q hq ↦ by
      rw [Finset.mem_coe, mem_validCycleMatchingPairs_iff] at hq
      let cycSymm : SimpleCycle H ↪ SimpleCycle G :=
        ⟨mapSimpleCycleEmbedding e.symm.toEmbedding,
          mapSimpleCycleEmbedding_injective e.symm.toEmbedding⟩
      let M := q.1.map e.symm.toEmbedding.toEmbedding.sym2Map
      let Q := q.2.map cycSymm
      have hcomp : e.symm.toEmbedding.trans e.toEmbedding = RelEmbedding.refl H.Adj := by
        ext w; simp
      have hM_map : M.map e.toEmbedding.toEmbedding.sym2Map = q.1 := by
        rw [Finset.map_map]; ext a
        simp only [Finset.mem_map, Function.Embedding.coe_trans, Function.comp_apply,
          Function.Embedding.sym2Map_apply]
        refine ⟨fun ⟨b, hb, h⟩ ↦ ?_, fun ha ↦ ⟨a, ha, by
          induction a using Sym2.ind with | _ u v => simp⟩⟩
        rw [← h]; induction b using Sym2.ind with | _ u v => simpa using hb
      have hQ_map : Q.map cycEmb = q.2 := by
        rw [Finset.map_map]; ext C
        simp only [Finset.mem_map, Function.Embedding.coe_trans, Function.comp_apply]
        refine ⟨fun ⟨C', hC', h⟩ ↦ ?_, fun hC ↦ ⟨C, hC, ?_⟩⟩
        · have heq : cycEmb (cycSymm C') = C' := by
            change mapSimpleCycleEmbedding e.toEmbedding
              (mapSimpleCycleEmbedding e.symm.toEmbedding C') = C'
            rw [mapSimpleCycleEmbedding_comp, hcomp, mapSimpleCycleEmbedding_refl]
          rwa [← h, heq]
        · change mapSimpleCycleEmbedding e.toEmbedding
            (mapSimpleCycleEmbedding e.symm.toEmbedding C) = C
          rw [mapSimpleCycleEmbedding_comp, hcomp, mapSimpleCycleEmbedding_refl]
      refine ⟨(M, Q), Finset.mem_coe.mpr (mem_validCycleMatchingPairs_iff.mpr ?_),
        Prod.ext hM_map hQ_map⟩
      rw [← isValidCycleMatchingPair_mapEmbedding_iff e.toEmbedding M Q, hM_map, hQ_map]
      exact hq)
    (fun p _ ↦ by
      rw [Finset.card_map, Finset.card_map, Finset.sum_map, e.card_eq]
      have hsum : ∑ C ∈ p.2, C.length = ∑ C ∈ p.2, (cycEmb C).length :=
        Finset.sum_congr rfl fun C _ ↦ (length_mapSimpleCycleEmbedding e.toEmbedding C).symm
      rw [hsum])

/-- Graph isomorphism preserves `cycleMatchingPoly`. -/
theorem cycleMatchingPoly_eq_of_iso [Fintype V] [Fintype W] {G : SimpleGraph V}
    {H : SimpleGraph W} (e : G ≃g H) (x t : ℝ) :
    cycleMatchingPoly G x t = cycleMatchingPoly H x t := by
  classical
  rw [cycleMatchingPoly_eq_eval, cycleMatchingPoly_eq_eval, cycleMatchingPolyX_eq_of_iso e]

end CycleMatchingPairs

end Papers.arxiv_2610_05722
