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

public import PaperLib.AlgebraicTopology.SimplicialComplex.FaceVector.Basic
public import PaperLib.Combinatorics.Caterpillar.Basic
public import PaperLib.Combinatorics.Domination.Contraction
public import PaperLib.Combinatorics.SimpleGraph.RegularIndependentSet.PartitionFunction
public import PaperLib.Combinatorics.SimpleGraph.IndependenceRecurrence
public import PaperLib.Combinatorics.SimpleGraph.Kneser
public import PaperLib.Combinatorics.StructuralDecomposition.Modular
public import PaperLib.Combinatorics.SimpleGraph.TotalMutualVisibility.GeneralizedComplete
public import PaperLib.RingTheory.GradedAlgebra.HilbertReduction
public import PaperLib.RingTheory.StanleyReisner.Defs
public import PaperLib.RingTheory.StanleyReisner.EdgeIdeal
public import PaperLib.RingTheory.StanleyReisner.EdgeRingDepth
public import PaperLib.RingTheory.StanleyReisner.EdgeRingDim
public import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
public import Mathlib.Combinatorics.SimpleGraph.Star

/-!
# Definitions and Section 1 Recurrences (`arXiv:2602.12169v2`)

Core vertex/edge deletion operations, star-graph predicate, graded edge-ring pieces,
$h$-polynomials, $a$-invariant, and Section 1 independence polynomial recurrences on top of
canonical `SimpleGraph.IsIsolated`, `SimpleGraph.IsLeaf`, `SimpleGraph.leafSet`,
`SimpleGraph.IsSupportVertex`, and `SimpleGraph.starGraph`.

## Source correspondence

`h-polynomialV5.tex:191-247`:
- Graph primitives (`L193-206`): canonical `SimpleGraph.IsLeaf`, `SimpleGraph.IsIsolated`,
  `SimpleGraph.IsSupportVertex` (whiskered vertex), `SimpleGraph.leafSet`, `deleteVertices`,
  `deleteEdge`, `IsStarGraph` (`isStarGraph_iff`, `isStarGraph_starGraph`).
- `Lemma \ref{Recusive}` (`L210-214`, `\cite{Hoede}` Theorem 2.3):
  `independencePolynomial_vertex_deletion`, `independencePolynomial_edge_deletion`.
- `Lemma \ref{Joint}` (`L215-219`, `\cite{Hoede}` Corollary 3.8, Theorem 3.9):
  `independencePolynomial_disjointSum`, `independencePolynomial_join`.
- Krull dimension lemma (`L238-240`): `dim_edgeRing_eq_indepNum`.
- Isomorphism invariance at `-1`: `iso_independencePolynomial_eval_neg_one`.
-/

public section

namespace Papers.arxiv_2602_12169

open SimpleGraph

/-! ### Deletion Operations -/

section GraphDefs

variable {V W : Type*}

/-- Deleting a set of vertices `S` from `G` yields the induced subgraph on `{x : V // x ∉ S}`. -/
def deleteVertices (G : SimpleGraph V) (S : Set V) : SimpleGraph {x : V // x ∉ S} :=
  G.induce {x : V | x ∉ S}

/-- Definitional expansion of `deleteVertices`. -/
lemma deleteVertices_def (G : SimpleGraph V) (S : Set V) :
    deleteVertices G S = G.induce {x : V | x ∉ S} := by rfl

/-- Adjacency in `deleteVertices G S`. -/
@[simp]
lemma deleteVertices_adj (G : SimpleGraph V) (S : Set V) (x y : {x : V // x ∉ S}) :
    (deleteVertices G S).Adj x y ↔ G.Adj x.1 y.1 := Iff.rfl

/-- Deleting a single edge `{u, v}` from `G`. -/
def deleteEdge (G : SimpleGraph V) (u v : V) : SimpleGraph V :=
  G.deleteEdges {s(u, v)}

/-- Definitional expansion of `deleteEdge`. -/
lemma deleteEdge_def (G : SimpleGraph V) (u v : V) :
    deleteEdge G u v = G.deleteEdges {s(u, v)} := by rfl

/-- Adjacency in `deleteEdge G u v`. -/
@[simp]
lemma deleteEdge_adj (G : SimpleGraph V) (u v x y : V) :
    (deleteEdge G u v).Adj x y ↔ G.Adj x y ∧ s(x, y) ≠ s(u, v) := by
  simp [deleteEdge_def]

/-- `G` is a star graph if it equals `SimpleGraph.starGraph r` for some center `r : V`. -/
def IsStarGraph (G : SimpleGraph V) : Prop :=
  ∃ r : V, G = SimpleGraph.starGraph r

/-- Characterization of `IsStarGraph`. -/
lemma isStarGraph_iff {G : SimpleGraph V} :
    IsStarGraph G ↔ ∃ r : V, G = SimpleGraph.starGraph r := Iff.rfl

/-- `SimpleGraph.starGraph r` is a star graph. -/
lemma isStarGraph_starGraph (r : V) : IsStarGraph (SimpleGraph.starGraph r) :=
  ⟨r, rfl⟩

end GraphDefs

/-! ### Edge Ring Grading, Hilbert Series, $h$-Polynomial, and $a$-Invariant -/

section HomologicalDefs

/-- The standard `ℕ`-graded piece `(R/I(G))_d` of the edge ring `G.EdgeRing k` over a field `k`. -/
noncomputable def edgeRingPiece (V : Type*) (k : Type*) [Field k] (G : SimpleGraph V) :
    ℕ → Submodule k (G.EdgeRing k) :=
  TauCeti.GradedAlgebra.quotientPiece (MvPolynomial.homogeneousSubmodule V k) (G.edgeIdeal k)

/-- Definitional expansion of `edgeRingPiece`. -/
lemma edgeRingPiece_def (V : Type*) (k : Type*) [Field k] (G : SimpleGraph V) :
    edgeRingPiece V k G =
      TauCeti.GradedAlgebra.quotientPiece (MvPolynomial.homogeneousSubmodule V k) (G.edgeIdeal k) :=
  by rfl

/-- The Hilbert series `H_{R/I(G)}(t) = ∑_d dim_k((R/I(G))_d) t^d` of the edge ring of `G`. -/
noncomputable def edgeRingHilbertSeries (V : Type*) (k : Type*) [Field k] (G : SimpleGraph V) :
    PowerSeries ℤ :=
  GradedAlgebra.hilbertSeries k (edgeRingPiece V k G)

/-- Definitional expansion of `edgeRingHilbertSeries`. -/
lemma edgeRingHilbertSeries_def (V : Type*) (k : Type*) [Field k] (G : SimpleGraph V) :
    edgeRingHilbertSeries V k G = GradedAlgebra.hilbertSeries k (edgeRingPiece V k G) := by rfl

/-- The coefficient of `t^d` in `edgeRingHilbertSeries V k G` is
`Module.finrank k (edgeRingPiece V k G d)`. -/
@[simp]
lemma coeff_edgeRingHilbertSeries (V : Type*) (k : Type*) [Field k] (G : SimpleGraph V) (d : ℕ) :
    PowerSeries.coeff d (edgeRingHilbertSeries V k G) =
      (Module.finrank k (edgeRingPiece V k G d) : ℤ) :=
  GradedAlgebra.coeff_hilbertSeries k (edgeRingPiece V k G) d

/-- The combinatorial $h$-polynomial `h_{R/I(G)}(t) = ∑_{i=0}^α f_{i-1} t^i (1 - t)^{α - i}` of
the edge ideal of `G`, realized via `PreAbstractSimplicialComplex.hPolynomial` at rank `α(G)`. -/
noncomputable def hPoly {V : Type*} (G : SimpleGraph V) : Polynomial ℤ :=
  G.indepComplex.hPolynomial G.indepNum

/-- Definitional expansion of `hPoly`. -/
lemma hPoly_def {V : Type*} (G : SimpleGraph V) :
    hPoly G = G.indepComplex.hPolynomial G.indepNum := by rfl

/-- The $a$-invariant `a(R/I(G)) = deg h_{R/I(G)}(t) - dim(R/I(G)) = deg h_{R/I(G)}(t) - α(G)`. -/
noncomputable def aInvariant {V : Type*} (G : SimpleGraph V) : ℤ :=
  ((hPoly G).natDegree : ℤ) - (G.indepNum : ℤ)

/-- Definitional expansion of `aInvariant`. -/
lemma aInvariant_def {V : Type*} (G : SimpleGraph V) :
    aInvariant G = ((hPoly G).natDegree : ℤ) - (G.indepNum : ℤ) := by rfl

/-- `G.edgeIdeal k` is homogeneous with respect to the standard `ℕ`-grading
`MvPolynomial.homogeneousSubmodule V k`. -/
theorem isHomogeneous_edgeIdeal_standard {V : Type*} (k : Type*) [CommRing k]
    (G : SimpleGraph V) :
    let _ := MvPolynomial.gradedAlgebra (σ := V) (R := k)
    (G.edgeIdeal k).IsHomogeneous (MvPolynomial.homogeneousSubmodule V k) := by
  let _ : GradedAlgebra (MvPolynomial.homogeneousSubmodule V k) := MvPolynomial.gradedAlgebra
  exact (G.isMonomialIdeal_edgeIdeal k).isHomogeneous

/-- For any finite simple graph `G` and field `k`, the Krull dimension of the edge ring
`G.EdgeRing k` equals the independence number `G.indepNum`. -/
theorem dim_edgeRing_eq_indepNum {V : Type*} [Finite V] (k : Type*) [Field k]
    (G : SimpleGraph V) :
    ringKrullDim (G.EdgeRing k) = (G.indepNum : WithBot ℕ∞) ∧ G.edgeRingDim k = G.indepNum :=
  ⟨G.ringKrullDim_edgeRing k, G.edgeRingDim_eq_indepNum k⟩

end HomologicalDefs

/-! ### Section 1 Recurrences for the Independence Polynomial -/

section Recurrences

variable {V W : Type*}

/-- Vertex-deletion recurrence `I(G, t) = I(G - v, t) + t * I(G - N[v], t)`. -/
theorem independencePolynomial_vertex_deletion [Fintype V] (G : SimpleGraph V) (v : V)
    [Fintype {x : V // x ≠ v}] [Fintype {x : V // x ∉ G.closedNeighborSet v}] :
    G.independencePolynomial =
      (G.deleteVertex v).independencePolynomial +
        Polynomial.X * (G.deleteClosedNeighborhood v).independencePolynomial := by
  simpa using
    PaperLib.SimpleGraph.independencePolynomial_eq_deleteVertex_add_X_mul_deleteClosedNeighborhood
      G v

/-- Graph isomorphism preserves `independencePolynomial` and `eval (-1)`. -/
lemma iso_independencePolynomial_eval_neg_one [Fintype V] [Fintype W] {G : SimpleGraph V}
    {H : SimpleGraph W} (e : G ≃g H) :
    G.independencePolynomial.eval (-1) = H.independencePolynomial.eval (-1) := by
  rw [e.independencePolynomial_eq]

/-- The `k`-th coefficient of `G.independencePolynomial` is `G.indepSetCount k`. -/
lemma coeff_independencePolynomial [Fintype V] (G : SimpleGraph V) (k : ℕ) :
    G.independencePolynomial.coeff k = (G.indepSetCount k : ℤ) := by
  classical
  rw [independencePolynomial_def, indepSetCount_def, ← Polynomial.lcoeff_apply, map_sum]
  simp only [Polynomial.lcoeff_apply]
  have hsum : (∑ I ∈ G.indepFinsets, (Polynomial.X ^ I.card : Polynomial ℤ).coeff k) =
      ∑ I ∈ G.indepFinsets, if I.card = k then (1 : ℤ) else 0 := by
    refine Finset.sum_congr rfl fun I _ ↦ ?_
    rw [Polynomial.coeff_X_pow]
    split_ifs <;> simp_all
  rw [hsum, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  congr 1
  rw [← Fintype.card_coe, Nat.card_eq_fintype_card]
  refine Fintype.card_congr
    { toFun := fun ⟨I, hI⟩ ↦ ⟨I, ⟨(mem_indepFinsets G I).mp (Finset.mem_filter.mp hI).1,
        (Finset.mem_filter.mp hI).2⟩⟩
      invFun := fun ⟨I, hI⟩ ↦ ⟨I, Finset.mem_filter.mpr
        ⟨(mem_indepFinsets G I).mpr hI.isIndepSet, hI.card_eq⟩⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

private noncomputable def indepSetDeleteEdgeEquiv {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) {u v : V} (huv : G.Adj u v) (k : ℕ) :
    {I : Finset V // (deleteEdge G u v).IsNIndepSet k I} ≃
      {I : Finset V // G.IsNIndepSet k I} ⊕
        {J : Finset {x : V // x ∉ G.neighborSet u ∪ G.neighborSet v} //
          (deleteVertices G (G.neighborSet u ∪ G.neighborSet v)).IsNIndepSet (k - 2) J ∧
          2 ≤ k} := by
  classical
  let S : Set V := G.neighborSet u ∪ G.neighborSet v
  let f : {x : V // x ∉ S} ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
  have huS : u ∈ S := Or.inr huv.symm
  have hvS : v ∈ S := Or.inl huv
  refine
    { toFun := fun ⟨I, hI⟩ ↦
        if hpair : u ∈ I ∧ v ∈ I then
          Sum.inr ⟨I.preimage f f.injective.injOn, ⟨⟨?_, ?_⟩, ?_⟩⟩
        else
          Sum.inl ⟨I, ⟨?_, hI.card_eq⟩⟩
      invFun := fun
        | Sum.inl ⟨I, hI⟩ => ⟨I, ⟨fun x hx y hy hxy hadj ↦
            hI.isIndepSet hx hy hxy (SimpleGraph.deleteEdges_le _ hadj), hI.card_eq⟩⟩
        | Sum.inr ⟨J, ⟨hJ, hk⟩⟩ => ⟨insert u (insert v (J.map f)), ⟨?_, ?_⟩⟩
      left_inv := ?_
      right_inv := ?_ }
  · intro x hx y hy hxy hadj
    simp only [Finset.mem_coe, Finset.mem_preimage, f] at hx hy
    have hadj' : (deleteEdge G u v).Adj x.1 y.1 := by
      refine (deleteEdge_adj G u v x.1 y.1).mpr ⟨hadj, fun heq ↦ ?_⟩
      rw [Sym2.eq_iff] at heq
      rcases heq with ⟨hx1, _⟩ | ⟨hx1, _⟩
      · exact x.2 (by rw [hx1]; exact huS)
      · exact x.2 (by rw [hx1]; exact hvS)
    exact hI.isIndepSet hx hy (fun h ↦ hxy (Subtype.ext h)) hadj'
  · have hsub : I \ {u, v} = (I.preimage f f.injective.injOn).map f := by
      ext w
      simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, Finset.mem_map,
        Finset.mem_preimage, f, Function.Embedding.coeFn_mk, Subtype.exists, exists_and_right,
        exists_eq_right, S, Set.mem_union, mem_neighborSet, not_or]
      refine ⟨fun ⟨hwI, hnot⟩ ↦ ?_, fun ⟨⟨hnu, hnv⟩, hwI⟩ ↦ ⟨hwI, ?_⟩⟩
      · push Not at hnot
        refine ⟨⟨fun h ↦ ?_, fun h ↦ ?_⟩, hwI⟩
        · exact hI.isIndepSet hpair.1 hwI hnot.1.symm
            ((deleteEdge_adj G u v u w).mpr ⟨h, by
              rw [ne_eq, Sym2.eq_iff]
              rintro (⟨_, hwv⟩ | ⟨huv', _⟩)
              · exact hnot.2 hwv
              · exact huv.ne huv'⟩)
        · exact hI.isIndepSet hpair.2 hwI hnot.2.symm
            ((deleteEdge_adj G u v v w).mpr ⟨h, by
              rw [ne_eq, Sym2.eq_iff]
              rintro (⟨hvu, _⟩ | ⟨_, hwu⟩)
              · exact huv.ne hvu.symm
              · exact hnot.1 hwu⟩)
      · exact ⟨fun h ↦ hnv (h ▸ huv.symm), fun h ↦ hnu (h ▸ huv)⟩
    rw [← Finset.card_map f, ← hsub, Finset.card_sdiff_of_subset, Finset.card_pair huv.ne,
      hI.card_eq]
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact hpair.1
    · exact hpair.2
  · have hpair_sub : ({u, v} : Finset V) ⊆ I := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact hpair.1
      · exact hpair.2
    have h2 : ({u, v} : Finset V).card ≤ I.card := Finset.card_le_card hpair_sub
    rwa [Finset.card_pair huv.ne, hI.card_eq] at h2
  · intro x hx y hy hxy hadj
    push Not at hpair
    refine (hI.isIndepSet hx hy hxy) ((deleteEdge_adj G u v x y).mpr ⟨hadj, fun heq ↦ ?_⟩)
    rw [Sym2.eq_iff] at heq
    rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact (hpair hx) hy
    · exact (hpair hy) hx
  · intro x hx y hy hxy hadj
    rw [deleteEdge_adj] at hadj
    have hx' : x = u ∨ x = v ∨ x ∈ J.map f := by simpa using hx
    have hy' : y = u ∨ y = v ∨ y ∈ J.map f := by simpa using hy
    have no_S : ∀ z ∈ J.map f, ¬ G.Adj u z ∧ ¬ G.Adj v z := by
      intro z hz
      obtain ⟨w, _, rfl⟩ := Finset.mem_map.mp hz
      exact ⟨fun h ↦ w.2 (Or.inl h), fun h ↦ w.2 (Or.inr h)⟩
    rcases hx' with rfl | rfl | hxm <;> rcases hy' with rfl | rfl | hym
    · exact hxy rfl
    · exact hadj.2 rfl
    · exact (no_S y hym).1 hadj.1
    · exact hadj.2 Sym2.eq_swap
    · exact hxy rfl
    · exact (no_S y hym).2 hadj.1
    · exact (no_S x hxm).1 hadj.1.symm
    · exact (no_S x hxm).2 hadj.1.symm
    · obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hxm
      obtain ⟨b, hb, rfl⟩ := Finset.mem_map.mp hym
      exact hJ.isIndepSet ha hb (fun h ↦ hxy (congrArg Subtype.val h)) hadj.1
  · have hunot' : u ∉ insert v (J.map f) := by
      simp only [Finset.mem_insert, Finset.mem_map, f, Function.Embedding.coeFn_mk]
      rintro (rfl | ⟨w, _, hw⟩)
      · exact huv.ne rfl
      · exact w.2 (hw ▸ huS)
    have hvnot' : v ∉ J.map f := by
      simp only [Finset.mem_map, f, Function.Embedding.coeFn_mk]
      rintro ⟨w, _, hw⟩
      exact w.2 (hw ▸ hvS)
    rw [Finset.card_insert_of_notMem hunot', Finset.card_insert_of_notMem hvnot',
      Finset.card_map, hJ.card_eq]
    omega
  · rintro ⟨I, hI⟩
    dsimp only
    split_ifs with hpair
    · apply Subtype.ext
      ext w
      simp only [Finset.mem_insert, Finset.mem_map, Finset.mem_preimage, f,
        Function.Embedding.coeFn_mk, Subtype.exists, exists_and_right, exists_eq_right,
        S, Set.mem_union, mem_neighborSet, not_or]
      refine ⟨?_, fun hwI ↦ ?_⟩
      · rintro (rfl | rfl | ⟨_, hwI⟩)
        · exact hpair.1
        · exact hpair.2
        · exact hwI
      · by_cases hwu : w = u
        · exact Or.inl hwu
        · by_cases hwv : w = v
          · exact Or.inr (Or.inl hwv)
          · refine Or.inr (Or.inr ⟨⟨fun hadj ↦ hwu ?_, fun hadj ↦ hwv ?_⟩, hwI⟩)
            · refine (hI.isIndepSet hpair.1 hwI (Ne.symm hwu)
                ((deleteEdge_adj G u v u w).mpr ⟨hadj, ?_⟩)).elim
              rw [ne_eq, Sym2.eq_iff]
              rintro (⟨_, hwv'⟩ | ⟨huv', _⟩)
              · exact hwv hwv'
              · exact huv.ne huv'
            · refine (hI.isIndepSet hpair.2 hwI (Ne.symm hwv)
                ((deleteEdge_adj G u v v w).mpr ⟨hadj, ?_⟩)).elim
              rw [ne_eq, Sym2.eq_iff]
              rintro (⟨hvu, _⟩ | ⟨_, hwu'⟩)
              · exact huv.ne hvu.symm
              · exact hwu hwu'
    · rfl
  · rintro (⟨I, hI⟩ | ⟨J, hJ, hk⟩)
    · have hnot : ¬ (u ∈ I ∧ v ∈ I) := fun ⟨hu, hv⟩ ↦ hI.isIndepSet hu hv huv.ne huv
      dsimp only
      simp [hnot]
    · have hu_mem : u ∈ insert u (insert v (J.map f)) := by simp
      have hv_mem : v ∈ insert u (insert v (J.map f)) := by simp
      dsimp only
      simp only [hu_mem, hv_mem, and_self, ↓reduceDIte]
      apply congrArg Sum.inr
      apply Subtype.ext
      ext x
      simp only [Finset.mem_preimage, Finset.mem_insert, Finset.mem_map, f,
        Function.Embedding.coeFn_mk]
      refine ⟨?_, fun hx ↦ Or.inr (Or.inr ⟨x, hx, rfl⟩)⟩
      rintro (hx | hx | ⟨y, hy, hyx⟩)
      · exact (x.2 (by rw [hx]; exact huS)).elim
      · exact (x.2 (by rw [hx]; exact hvS)).elim
      · exact (Subtype.ext hyx) ▸ hy

/-- Edge-deletion recurrence `I(G, t) = I(G - uv, t) - t^2 * I(G - (N(u) ∪ N(v)), t)`. -/
theorem independencePolynomial_edge_deletion [Fintype V] (G : SimpleGraph V) {u v : V}
    (huv : G.Adj u v) [Fintype {x : V // x ∉ G.neighborSet u ∪ G.neighborSet v}] :
    G.independencePolynomial =
      (deleteEdge G u v).independencePolynomial -
        Polynomial.X ^ 2 *
          (deleteVertices G (G.neighborSet u ∪ G.neighborSet v)).independencePolynomial := by
  classical
  let : Fintype {x : V // x ∉ (G.neighborSet u ∪ G.neighborSet v)} :=
    ‹Fintype {x : V // x ∉ G.neighborSet u ∪ G.neighborSet v}›
  apply eq_sub_of_add_eq
  ext k
  rw [Polynomial.coeff_add, coeff_independencePolynomial, coeff_independencePolynomial]
  rw [Polynomial.coeff_X_pow_mul']
  rcases Nat.lt_or_ge k 2 with hk2 | hk2
  · have hiff : ∀ I : Finset V, (deleteEdge G u v).IsNIndepSet k I ↔ G.IsNIndepSet k I := by
      intro I
      refine ⟨fun ⟨hI, hc⟩ ↦ ⟨fun x hx y hy hxy hadj ↦ hI hx hy hxy ?_, hc⟩,
        fun ⟨hI, hc⟩ ↦ ⟨fun x hx y hy hxy hadj ↦ hI hx hy hxy (SimpleGraph.deleteEdges_le _ hadj),
          hc⟩⟩
      rw [deleteEdge_adj]
      refine ⟨hadj, fun heq ↦ ?_⟩
      rw [Sym2.eq_iff] at heq
      have hsub : ({u, v} : Finset V) ⊆ I := fun z hz ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl <;> rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hx
        · exact hy
        · exact hy
        · exact hx
      have hcard := Finset.card_le_card hsub
      rw [Finset.card_pair huv.ne, hc] at hcard
      omega
    have heq : (deleteEdge G u v).indepSetCount k = G.indepSetCount k := by
      simp only [indepSetCount_def]
      congr 2
      ext I
      exact hiff I
    rw [ite_eq_right (by omega), add_zero, heq]
  · have hbij := indepSetDeleteEdgeEquiv G huv k
    have hcard := Nat.card_congr hbij
    rw [Nat.card_sum] at hcard
    let eSub :
        {J : Finset {x : V // x ∉ G.neighborSet u ∪ G.neighborSet v} //
          (deleteVertices G (G.neighborSet u ∪ G.neighborSet v)).IsNIndepSet (k - 2) J ∧
          2 ≤ k} ≃
        {J : Finset {x : V // x ∉ G.neighborSet u ∪ G.neighborSet v} //
          (deleteVertices G (G.neighborSet u ∪ G.neighborSet v)).IsNIndepSet (k - 2) J} :=
      Equiv.subtypeEquivRight fun _ ↦ ⟨fun h ↦ h.1, fun h ↦ ⟨h, hk2⟩⟩
    have h2 : Nat.card {J : Finset {x : V // x ∉ G.neighborSet u ∪ G.neighborSet v} //
        (deleteVertices G (G.neighborSet u ∪ G.neighborSet v)).IsNIndepSet (k - 2) J ∧ 2 ≤ k} =
        (deleteVertices G (G.neighborSet u ∪ G.neighborSet v)).indepSetCount (k - 2) := by
      rw [indepSetCount_def]
      exact Nat.card_congr eSub
    rw [← indepSetCount_def, ← indepSetCount_def, h2] at hcard
    rw [ite_eq_left hk2, coeff_independencePolynomial]
    exact_mod_cast hcard.symm

/-- Disjoint union multiplicativity `I(G_1 ⊕g G_2, t) = I(G_1, t) * I(G_2, t)`. -/
theorem independencePolynomial_disjointSum [Fintype V] [Fintype W] (G : SimpleGraph V)
    (H : SimpleGraph W) :
    (G ⊕g H).independencePolynomial = G.independencePolynomial * H.independencePolynomial := by
  classical
  rw [independencePolynomial_def, independencePolynomial_def, independencePolynomial_def,
    Finset.sum_mul_sum, ← Finset.sum_product']
  refine Finset.sum_bij
    (fun I _ ↦ (I.preimage Sum.inl Sum.inl_injective.injOn,
      I.preimage Sum.inr Sum.inr_injective.injOn))
    ?_ ?_ ?_ ?_
  · intro I hI
    rw [mem_indepFinsets] at hI
    rw [Finset.mem_product, mem_indepFinsets, mem_indepFinsets]
    refine ⟨fun a ha b hb hab hadj ↦ ?_, fun a ha b hb hab hadj ↦ ?_⟩
    · simp only [Finset.mem_coe, Finset.mem_preimage] at ha hb
      exact hI ha hb (fun h ↦ hab (Sum.inl.inj h)) (by simpa using hadj)
    · simp only [Finset.mem_coe, Finset.mem_preimage] at ha hb
      exact hI ha hb (fun h ↦ hab (Sum.inr.inj h)) (by simpa using hadj)
  · intro I₁ _ I₂ _ h
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    ext x
    rcases x with v | w
    · simpa using Finset.ext_iff.mp h1 v
    · simpa using Finset.ext_iff.mp h2 w
  · rintro ⟨A, B⟩ hAB
    rw [Finset.mem_product, mem_indepFinsets, mem_indepFinsets] at hAB
    refine ⟨A.map ⟨Sum.inl, Sum.inl_injective⟩ ∪ B.map ⟨Sum.inr, Sum.inr_injective⟩, ?_, ?_⟩
    · rw [mem_indepFinsets]
      intro x hx y hy hxy hadj
      simp only [Finset.mem_coe, Finset.mem_union, Finset.mem_map,
        Function.Embedding.coeFn_mk] at hx hy
      rcases hx with ⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩ <;> rcases hy with ⟨b, hb, rfl⟩ | ⟨b, hb, rfl⟩
      · exact hAB.1 ha hb (fun h ↦ hxy (congrArg Sum.inl h)) (by simpa using hadj)
      · simp at hadj
      · simp at hadj
      · exact hAB.2 ha hb (fun h ↦ hxy (congrArg Sum.inr h)) (by simpa using hadj)
    · ext <;> simp
  · intro I _
    have hdisj : Disjoint
        ((I.preimage Sum.inl Sum.inl_injective.injOn).map ⟨Sum.inl, Sum.inl_injective⟩)
        ((I.preimage Sum.inr Sum.inr_injective.injOn).map ⟨Sum.inr, Sum.inr_injective⟩) := by
      rw [Finset.disjoint_left]
      simp
    have hunion :
        (I.preimage Sum.inl Sum.inl_injective.injOn).map ⟨Sum.inl, Sum.inl_injective⟩ ∪
          (I.preimage Sum.inr Sum.inr_injective.injOn).map ⟨Sum.inr, Sum.inr_injective⟩ = I := by
      ext x
      rcases x with v | w <;> simp
    rw [← pow_add]
    congr 1
    conv_lhs => rw [← hunion]
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_map, Finset.card_map]

/-- Zykov join identity `I(G_1.join G_2, t) = I(G_1, t) + I(G_2, t) - 1`. -/
theorem independencePolynomial_join [Fintype V] [Fintype W] (G : SimpleGraph V)
    (H : SimpleGraph W) :
    (G.join H).independencePolynomial =
      G.independencePolynomial + H.independencePolynomial - 1 := by
  classical
  let eL : Finset V ↪ Finset (V ⊕ W) :=
    (Finset.mapEmbedding ⟨Sum.inl, Sum.inl_injective⟩).toEmbedding
  let eR : Finset W ↪ Finset (V ⊕ W) :=
    (Finset.mapEmbedding ⟨Sum.inr, Sum.inr_injective⟩).toEmbedding
  let L : Finset (Finset (V ⊕ W)) := G.indepFinsets.map eL
  let R : Finset (Finset (V ⊕ W)) := H.indepFinsets.map eR
  have hunion : (G.join H).indepFinsets = L ∪ R := by
    ext I
    simp only [mem_indepFinsets, Finset.mem_union, L, R, Finset.mem_map, eL, eR,
      RelEmbedding.coe_toEmbedding, Finset.mapEmbedding_apply]
    constructor
    · intro hI
      by_cases hL : ∃ v : V, Sum.inl v ∈ I
      · obtain ⟨v₀, hv₀⟩ := hL
        refine Or.inl ⟨Finset.univ.filter fun v ↦ Sum.inl v ∈ I, ?_, ?_⟩
        · intro a ha b hb hab hadj
          simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
          exact hI ha hb (fun h ↦ hab (Sum.inl.inj h)) (by simpa [SimpleGraph.join_adj] using hadj)
        · ext x
          rcases x with v | w
          · simp
          · simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
              Function.Embedding.coeFn_mk, reduceCtorEq, and_false, exists_false, false_iff]
            intro hw
            exact hI hv₀ hw (by simp) (by simp [SimpleGraph.join_adj])
      · rw [not_exists] at hL
        refine Or.inr ⟨Finset.univ.filter fun w ↦ Sum.inr w ∈ I, ?_, ?_⟩
        · intro a ha b hb hab hadj
          simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
          exact hI ha hb (fun h ↦ hab (Sum.inr.inj h)) (by simpa [SimpleGraph.join_adj] using hadj)
        · ext x
          rcases x with v | w
          · simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
              Function.Embedding.coeFn_mk, reduceCtorEq, and_false, exists_false, false_iff]
            exact hL v
          · simp
    · rintro (⟨A, hA, rfl⟩ | ⟨B, hB, rfl⟩)
      · intro x hx y hy hxy hadj
        simp only [Finset.mem_coe, Finset.mem_map, Function.Embedding.coeFn_mk] at hx hy
        obtain ⟨a, ha, rfl⟩ := hx
        obtain ⟨b, hb, rfl⟩ := hy
        exact hA ha hb (fun h ↦ hxy (congrArg Sum.inl h))
          (by simpa [SimpleGraph.join_adj] using hadj)
      · intro x hx y hy hxy hadj
        simp only [Finset.mem_coe, Finset.mem_map, Function.Embedding.coeFn_mk] at hx hy
        obtain ⟨a, ha, rfl⟩ := hx
        obtain ⟨b, hb, rfl⟩ := hy
        exact hB ha hb (fun h ↦ hxy (congrArg Sum.inr h))
          (by simpa [SimpleGraph.join_adj] using hadj)
  have hinter : L ∩ R = {∅} := by
    ext I
    simp only [Finset.mem_inter, L, R, Finset.mem_map, eL, eR, RelEmbedding.coe_toEmbedding,
      Finset.mapEmbedding_apply, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨A, _, rfl⟩, ⟨B, _, hAB⟩⟩
      ext x
      rcases x with v | w
      · have hnot : Sum.inl v ∉ B.map ⟨Sum.inr, Sum.inr_injective⟩ := by simp
        rw [hAB] at hnot
        simpa using hnot
      · have hnot : Sum.inr w ∉ A.map ⟨Sum.inl, Sum.inl_injective⟩ := by simp
        simpa [← hAB] using hnot
    · rintro rfl
      refine ⟨⟨∅, by simp, by simp⟩, ⟨∅, by simp, by simp⟩⟩
  have hadd := Finset.sum_union_inter (s₁ := L) (s₂ := R)
    (f := fun I ↦ (Polynomial.X : Polynomial ℤ) ^ I.card)
  have hL : ∑ I ∈ L, (Polynomial.X : Polynomial ℤ) ^ I.card = G.independencePolynomial := by
    dsimp only [L]
    rw [Finset.sum_map, independencePolynomial_def]
    refine Finset.sum_congr rfl fun A _ ↦ ?_
    simp [eL]
  have hR : ∑ I ∈ R, (Polynomial.X : Polynomial ℤ) ^ I.card = H.independencePolynomial := by
    dsimp only [R]
    rw [Finset.sum_map, independencePolynomial_def]
    refine Finset.sum_congr rfl fun B _ ↦ ?_
    simp [eR]
  rw [hinter, Finset.sum_singleton, Finset.card_empty, pow_zero, hL, hR] at hadd
  rw [independencePolynomial_def, hunion]
  exact eq_sub_of_add_eq hadd

/-- On a singleton vertex type, `I(G, t) = 1 + t`. -/
theorem independencePolynomial_of_unique [Unique V] [Fintype V] (G : SimpleGraph V) :
    G.independencePolynomial = 1 + Polynomial.X := by
  have hbot : G = ⊥ := Subsingleton.elim _ _
  subst hbot
  classical
  rw [independencePolynomial_def]
  have hind : (⊥ : SimpleGraph V).indepFinsets = {∅, {default}} := by
    ext I
    simp only [mem_indepFinsets, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro _
      by_cases h : default ∈ I
      · right
        ext x
        rw [Subsingleton.elim x default]
        simp [h]
      · left
        ext x
        rw [Subsingleton.elim x default]
        simp [h]
    · rintro (rfl | rfl) <;> simp [IsIndepSet]
  rw [hind, Finset.sum_pair (by simp)]
  simp

/-- If `v` is an isolated vertex of `G`, then `I(G, t) = (1 + t) * I(G - v, t)` and
consequently `I(G, -1) = 0`. -/
theorem independencePolynomial_eq_one_add_X_mul_of_isIsolated [Fintype V] {G : SimpleGraph V}
    {v : V} (hv : G.IsIsolated v) [Fintype {x : V // x ≠ v}] :
    G.independencePolynomial =
      (1 + Polynomial.X) * (G.deleteVertex v).independencePolynomial := by
  classical
  let e : G ≃g (⊥ : SimpleGraph Unit) ⊕g G.deleteVertex v :=
    { toFun := fun x ↦ if hx : x = v then Sum.inl () else Sum.inr ⟨x, hx⟩
      invFun := fun
        | Sum.inl () => v
        | Sum.inr y => y.1
      left_inv := fun x ↦ by by_cases hx : x = v <;> simp [hx]
      right_inv := fun
        | Sum.inl () => by simp
        | Sum.inr y => by simp [y.2]
      map_rel_iff' := fun {x y} ↦ by
        by_cases hx : x = v <;> by_cases hy : y = v
        · subst hx hy; simp
        · subst hx; simp [hv y, hy]
        · have hno : ¬ G.Adj x v := fun hadj ↦ hv x hadj.symm
          simp [hx, hy, hno]
        · simp [hx, hy] }
  rw [e.independencePolynomial_eq, independencePolynomial_disjointSum,
    independencePolynomial_of_unique]

/-- If `G` has an isolated vertex, then `I(G, -1) = 0`. -/
theorem independencePolynomial_eval_neg_one_of_isIsolated [Fintype V] {G : SimpleGraph V}
    {v : V} (hv : G.IsIsolated v) :
    G.independencePolynomial.eval (-1) = 0 := by
  classical
  rw [independencePolynomial_eq_one_add_X_mul_of_isIsolated hv, Polynomial.eval_mul]
  simp

end Recurrences

end Papers.arxiv_2602_12169
