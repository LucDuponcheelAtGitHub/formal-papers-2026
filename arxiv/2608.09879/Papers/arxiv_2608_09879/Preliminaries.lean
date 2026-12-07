module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sebastian M. Cioabă, Abhay Jayarajan, M.
   Rajesh Kannan, Rahul Roy, "Maximizing the algebraic connectivity of graphs of given order and
   size: a proof of a conjecture of Kolokolnikov", arXiv:2608.09879 (v2),
   https://arxiv.org/abs/2608.09879. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SpectralGraph.AlgebraicConnectivity.CompleteBipartite
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Finite

/-!
# Extremal Algebraic Connectivity and Graph Subset Counting (`arXiv:2608.09879v2`)

This module defines the extremal algebraic connectivity $\alpha(n, m)$ and develops the subset
neighborhood, edge-cut, induced-edge, and degree-set counting identities used in the proof of
Kolokolnikov's conjecture (`arXiv:2608.09879v2`).

## Main declarations

- **Extremal algebraic connectivity**: `maxAlgebraicConnectivity`,
  `isGreatest_maxAlgebraicConnectivity`, `algebraicConnectivity_le_maxAlgebraicConnectivity_fin`,
  `maxAlgebraicConnectivity_le_of_forall`, `algebraicConnectivity_le_maxAlgebraicConnectivity`,
  `two_le_maxAlgebraicConnectivity`.
- **Subset neighborhoods, cuts, induced edges, and degree sets**:
  `setNeighbors`, `neighborsIn`, `degIn`, `edgesBetween`, `edgeCountBetween`, `inducedEdges`,
  `inducedEdgeCount`, `edgeBoundaryCard`, `degThreeSet`, `highDegSet`, `degFourOneTSet`,
  together with degree-sum, handshaking, independent-set, and neighborhood-boundary inequalities.

## Source correspondence

- Section 1 (`document.tex`, lines 70–100): `maxAlgebraicConnectivity`,
  `isGreatest_maxAlgebraicConnectivity`, `algebraicConnectivity_le_maxAlgebraicConnectivity`,
  `two_le_maxAlgebraicConnectivity`.
- Section 2 (`document.tex`, lines 200–205, 270–273), Section 5 (`document.tex`, lines 601, 722):
  `setNeighbors`, `neighborsIn`, `degIn`, `edgesBetween`, `edgeCountBetween`, `inducedEdges`,
  `inducedEdgeCount`, `edgeBoundaryCard`, `degThreeSet`, `highDegSet`, `degFourOneTSet`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2608_09879

/-! ### 1. Extremal Algebraic Connectivity $\alpha(n, m)$ -/

section MaxAlgebraicConnectivity

/-- The maximum algebraic connectivity $\alpha(n, m)$ over all simple graphs on `Fin n` with `m`
edges (evaluating to `0` if no simple graph on `Fin n` has `m` edges). -/
noncomputable def maxAlgebraicConnectivity (n m : ℕ) : ℝ :=
  sSup {x : ℝ | ∃ G : SimpleGraph (Fin n), G.edgeSet.ncard = m ∧ x = G.algebraicConnectivity}

/-- Definitional unfolding of `maxAlgebraicConnectivity`. -/
lemma maxAlgebraicConnectivity_def (n m : ℕ) :
    maxAlgebraicConnectivity n m =
      sSup {x : ℝ | ∃ G : SimpleGraph (Fin n),
        G.edgeSet.ncard = m ∧ x = G.algebraicConnectivity} :=
  rfl

private lemma ncard_edgeSet_eq_card_edgeFinset {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    G.edgeSet.ncard = G.edgeFinset.card := by
  rw [← G.coe_edgeFinset, Set.ncard_coe_finset]

private lemma ncard_edgeSet_eq_of_iso {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) :
    G.edgeSet.ncard = H.edgeSet.ncard :=
  Set.ncard_congr' e.mapEdgeSet

private lemma finite_algebraicConnectivity_set (n m : ℕ) :
    {x : ℝ | ∃ G : SimpleGraph (Fin n), G.edgeSet.ncard = m ∧ x = G.algebraicConnectivity}.Finite :=
  (Set.finite_range fun G : SimpleGraph (Fin n) ↦ G.algebraicConnectivity).subset
    fun _ ⟨G, _, hx⟩ ↦ ⟨G, hx.symm⟩

/-- Whenever at least one simple graph on `Fin n` has `m` edges, `maxAlgebraicConnectivity n m` is
the greatest element of `{x | ∃ G : SimpleGraph (Fin n), G.edgeSet.ncard = m ∧ x = a(G)}`. -/
theorem isGreatest_maxAlgebraicConnectivity {n m : ℕ}
    (h : ∃ G : SimpleGraph (Fin n), G.edgeSet.ncard = m) :
    IsGreatest
      {x : ℝ | ∃ G : SimpleGraph (Fin n), G.edgeSet.ncard = m ∧ x = G.algebraicConnectivity}
      (maxAlgebraicConnectivity n m) := by
  obtain ⟨G₀, hG₀⟩ := h
  have hfin := finite_algebraicConnectivity_set n m
  have hne :
      {x : ℝ | ∃ G : SimpleGraph (Fin n),
        G.edgeSet.ncard = m ∧ x = G.algebraicConnectivity}.Nonempty :=
    ⟨G₀.algebraicConnectivity, G₀, hG₀, rfl⟩
  rw [maxAlgebraicConnectivity_def]
  exact ⟨hfin.isCompact.sSup_mem hne, fun _ hx ↦ le_csSup hfin.bddAbove hx⟩

/-- Every simple graph on `Fin n` with `m` edges satisfies `a(G) ≤ α(n, m)`. -/
theorem algebraicConnectivity_le_maxAlgebraicConnectivity_fin {n m : ℕ} (G : SimpleGraph (Fin n))
    (hG : G.edgeSet.ncard = m) :
    G.algebraicConnectivity ≤ maxAlgebraicConnectivity n m :=
  (isGreatest_maxAlgebraicConnectivity ⟨G, hG⟩).2 ⟨G, hG, rfl⟩

/-- Upper-bound principle for `maxAlgebraicConnectivity`. -/
theorem maxAlgebraicConnectivity_le_of_forall {n m : ℕ} {c : ℝ}
    (hne : ∃ G : SimpleGraph (Fin n), G.edgeSet.ncard = m)
    (hub : ∀ G : SimpleGraph (Fin n), G.edgeSet.ncard = m → G.algebraicConnectivity ≤ c) :
    maxAlgebraicConnectivity n m ≤ c := by
  obtain ⟨G, hG, heq⟩ := (isGreatest_maxAlgebraicConnectivity hne).1
  exact heq ▸ hub G hG

/-- Every finite simple graph `G` satisfies
`G.algebraicConnectivity ≤ maxAlgebraicConnectivity (Fintype.card V) G.edgeFinset.card`. -/
theorem algebraicConnectivity_le_maxAlgebraicConnectivity {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.algebraicConnectivity ≤ maxAlgebraicConnectivity (Fintype.card V) G.edgeFinset.card := by
  classical
  let e : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  let φ : G ≃g G.map e.toEmbedding := SimpleGraph.Iso.map e G
  have hcard : (G.map e.toEmbedding).edgeSet.ncard = G.edgeFinset.card := by
    rw [← ncard_edgeSet_eq_of_iso φ, ncard_edgeSet_eq_card_edgeFinset]
  rw [φ.algebraicConnectivity_eq]
  exact algebraicConnectivity_le_maxAlgebraicConnectivity_fin _ hcard

/-- For every $n \ge 4$, $K_{2, n - 2}$ witnesses $2 \le \alpha(n, 2n - 4)$. -/
theorem two_le_maxAlgebraicConnectivity {n : ℕ} (hn : 4 ≤ n) :
    2 ≤ maxAlgebraicConnectivity n (2 * n - 4) := by
  let K := completeBipartiteGraph (Fin 2) (Fin (n - 2))
  let e : Fin 2 ⊕ Fin (n - 2) ≃ Fin n := finSumFinEquiv.trans (finCongr (by omega))
  let φ : K ≃g K.map e.toEmbedding := SimpleGraph.Iso.map e K
  have hK_alg : K.algebraicConnectivity = 2 :=
    PaperLib.SimpleGraph.algebraicConnectivity_completeBipartiteGraph_fin_two (n - 2) (by omega)
  have hK_edges : (K.map e.toEmbedding).edgeSet.ncard = 2 * n - 4 := by
    rw [← ncard_edgeSet_eq_of_iso φ, PaperLib.SimpleGraph.ncard_edgeSet_completeBipartiteGraph]
    simp only [Nat.card_eq_fintype_card, Fintype.card_fin]
    omega
  calc
    (2 : ℝ) = (K.map e.toEmbedding).algebraicConnectivity := by
      rw [← φ.algebraicConnectivity_eq, hK_alg]
    _ ≤ maxAlgebraicConnectivity n (2 * n - 4) :=
      algebraicConnectivity_le_maxAlgebraicConnectivity_fin _ hK_edges

end MaxAlgebraicConnectivity

/-! ### 2. Subset Neighborhoods, Cuts, Induced Edges, and Degree Sets -/

section GraphSubsets

variable {V : Type*}

/-- The open neighborhood $N(P) = \bigcup_{u \in P} N(u)$ of a vertex subset $P \subseteq V$. -/
def setNeighbors [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (P : Finset V) : Finset V :=
  P.biUnion fun u ↦ G.neighborFinset u

/-- Definitional unfolding of `setNeighbors`. -/
lemma setNeighbors_def [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (P : Finset V) :
    setNeighbors G P = P.biUnion fun u ↦ G.neighborFinset u :=
  rfl

/-- Membership in `setNeighbors G P`. -/
@[simp, grind =]
lemma mem_setNeighbors [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {P : Finset V} {v : V} :
    v ∈ setNeighbors G P ↔ ∃ u ∈ P, G.Adj u v := by
  simp [setNeighbors]

/-- The restricted neighborhood $N_P(u) = \{v \in P : u \sim v\}$ of $u$ inside $P$. -/
def neighborsIn (G : SimpleGraph V) [DecidableRel G.Adj] (P : Finset V) (u : V) : Finset V :=
  P.filter fun v ↦ G.Adj u v

/-- Definitional unfolding of `neighborsIn`. -/
lemma neighborsIn_def (G : SimpleGraph V) [DecidableRel G.Adj] (P : Finset V) (u : V) :
    neighborsIn G P u = P.filter fun v ↦ G.Adj u v :=
  rfl

/-- Membership in `neighborsIn G P u`. -/
@[simp, grind =]
lemma mem_neighborsIn {G : SimpleGraph V} [DecidableRel G.Adj] {P : Finset V} {u v : V} :
    v ∈ neighborsIn G P u ↔ v ∈ P ∧ G.Adj u v :=
  Finset.mem_filter

/-- A vertex is never in its own restricted neighborhood `neighborsIn G P u`. -/
lemma notMem_neighborsIn_self (G : SimpleGraph V) [DecidableRel G.Adj] (P : Finset V) (u : V) :
    u ∉ neighborsIn G P u := by
  simp

/-- `neighborsIn G P u` is a subset of `P`. -/
lemma neighborsIn_subset (G : SimpleGraph V) [DecidableRel G.Adj] (P : Finset V) (u : V) :
    neighborsIn G P u ⊆ P :=
  Finset.filter_subset _ _

/-- `neighborsIn G Finset.univ u` equals `G.neighborFinset u`. -/
@[simp]
lemma neighborsIn_univ [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (u : V) :
    neighborsIn G Finset.univ u = G.neighborFinset u := by
  ext v; simp

/-- `neighborsIn G P u` equals `P ∩ G.neighborFinset u`. -/
lemma neighborsIn_eq_inter_neighborFinset [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (P : Finset V) (u : V) :
    neighborsIn G P u = P ∩ G.neighborFinset u := by
  ext v; simp

/-- The number of neighbors $d_P(u) = |N_P(u)|$ of $u$ in $P$. -/
def degIn (G : SimpleGraph V) [DecidableRel G.Adj] (P : Finset V) (u : V) : ℕ :=
  (neighborsIn G P u).card

/-- Definitional unfolding of `degIn`. -/
lemma degIn_def (G : SimpleGraph V) [DecidableRel G.Adj] (P : Finset V) (u : V) :
    degIn G P u = (neighborsIn G P u).card :=
  rfl

/-- `degIn G ∅ u = 0`. -/
@[simp]
lemma degIn_empty (G : SimpleGraph V) [DecidableRel G.Adj] (u : V) : degIn G ∅ u = 0 := by
  simp [degIn, neighborsIn]

/-- `degIn G Finset.univ u` equals `G.degree u`. -/
@[simp]
lemma degIn_univ [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (u : V) :
    degIn G Finset.univ u = G.degree u := by
  simp [degIn, G.card_neighborFinset_eq_degree]

/-- `degIn G {v} u` is `1` if `G.Adj u v` and `0` otherwise. -/
lemma degIn_singleton (G : SimpleGraph V) [DecidableRel G.Adj] (v u : V) :
    degIn G {v} u = if G.Adj u v then 1 else 0 := by
  simp only [degIn, neighborsIn, Finset.filter_singleton]
  split_ifs <;> simp

/-- Monotonicity of `degIn` in the target vertex subset. -/
lemma degIn_mono {G : SimpleGraph V} [DecidableRel G.Adj] {P Q : Finset V} (hPQ : P ⊆ Q) (u : V) :
    degIn G P u ≤ degIn G Q u :=
  Finset.card_le_card (Finset.filter_subset_filter _ hPQ)

/-- `degIn G P u ≤ P.card`. -/
lemma degIn_le_card (G : SimpleGraph V) [DecidableRel G.Adj] (P : Finset V) (u : V) :
    degIn G P u ≤ P.card :=
  Finset.card_filter_le _ _

/-- `degIn G P u ≤ G.degree u`. -/
lemma degIn_le_degree [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (P : Finset V) (u : V) :
    degIn G P u ≤ G.degree u := by
  simpa using degIn_mono (Finset.subset_univ P) u (G := G)

/-- Additivity of `degIn` across disjoint vertex subsets. -/
lemma degIn_union_disjoint [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {P Q : Finset V} (hPQ : Disjoint P Q) (u : V) :
    degIn G (P ∪ Q) u = degIn G P u + degIn G Q u := by
  simp only [degIn, neighborsIn, Finset.filter_union]
  exact Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hPQ)

/-- Partitioning neighbors between `P` and `Pᶜ`: `degIn G P u + degIn G Pᶜ u = G.degree u`. -/
lemma degIn_add_degIn_compl [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (P : Finset V) (u : V) :
    degIn G P u + degIn G Pᶜ u = G.degree u := by
  rw [← degIn_union_disjoint G disjoint_compl_right u, Finset.union_compl, degIn_univ]

/-- The set of edges of `G` having one endpoint in `P` and the other in `Q`. -/
def edgesBetween [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (P Q : Finset V) : Finset (Sym2 V) :=
  G.edgeFinset.filter fun e ↦ ∃ u ∈ P, ∃ v ∈ Q, e = s(u, v)

/-- Definitional unfolding of `edgesBetween`. -/
lemma edgesBetween_def [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (P Q : Finset V) :
    edgesBetween G P Q = G.edgeFinset.filter fun e ↦ ∃ u ∈ P, ∃ v ∈ Q, e = s(u, v) :=
  rfl

/-- Membership in `edgesBetween G P Q`. -/
@[simp, grind =]
lemma mem_edgesBetween [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {P Q : Finset V} {e : Sym2 V} :
    e ∈ edgesBetween G P Q ↔ e ∈ G.edgeFinset ∧ ∃ u ∈ P, ∃ v ∈ Q, e = s(u, v) := by
  simp [edgesBetween]

/-- Symmetry of `edgesBetween` in its two vertex-subset arguments. -/
lemma edgesBetween_comm [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (P Q : Finset V) :
    edgesBetween G P Q = edgesBetween G Q P := by
  ext e
  simp only [mem_edgesBetween]
  refine and_congr_right' ⟨?_, ?_⟩
  · rintro ⟨u, hu, v, hv, rfl⟩; exact ⟨v, hv, u, hu, Sym2.eq_swap⟩
  · rintro ⟨v, hv, u, hu, rfl⟩; exact ⟨u, hu, v, hv, Sym2.eq_swap⟩

/-- The number of edges $e(P, Q)$ of `G` with one endpoint in `P` and the other in `Q`. -/
def edgeCountBetween [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (P Q : Finset V) : ℕ :=
  (edgesBetween G P Q).card

/-- Definitional unfolding of `edgeCountBetween`. -/
lemma edgeCountBetween_def [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (P Q : Finset V) :
    edgeCountBetween G P Q = (edgesBetween G P Q).card :=
  rfl

/-- Symmetry of `edgeCountBetween`: $e(P, Q) = e(Q, P)$. -/
lemma edgeCountBetween_comm [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (P Q : Finset V) :
    edgeCountBetween G P Q = edgeCountBetween G Q P := by
  rw [edgeCountBetween_def, edgeCountBetween_def, edgesBetween_comm]

/-- `edgeCountBetween G ∅ Q = 0`. -/
@[simp]
lemma edgeCountBetween_empty_left [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (Q : Finset V) :
    edgeCountBetween G ∅ Q = 0 := by
  rw [edgeCountBetween_def, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro e he
  rw [mem_edgesBetween] at he
  obtain ⟨_, _, hu, _⟩ := he
  exact absurd hu (Finset.notMem_empty _)

/-- `edgeCountBetween G P ∅ = 0`. -/
@[simp]
lemma edgeCountBetween_empty_right [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (P : Finset V) :
    edgeCountBetween G P ∅ = 0 := by
  rw [edgeCountBetween_comm, edgeCountBetween_empty_left]

/-- `edgeCountBetween G P Q = 0` iff no edge of `G` joins `P` to `Q`. -/
lemma edgeCountBetween_eq_zero_iff [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {P Q : Finset V} :
    edgeCountBetween G P Q = 0 ↔ ∀ u ∈ P, ∀ v ∈ Q, ¬ G.Adj u v := by
  rw [edgeCountBetween_def, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  simp only [mem_edgesBetween, G.mem_edgeFinset, not_and, not_exists]
  constructor
  · intro h u hu v hv hadj
    exact h s(u, v) (G.mem_edgeSet.mpr hadj) u hu v hv rfl
  · rintro h e he u hu v hv rfl
    exact h u hu v hv (G.mem_edgeSet.mp he)

/-- `0 < edgeCountBetween G P Q` iff there is an edge of `G` between `P` and `Q`. -/
lemma edgeCountBetween_pos_iff [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {P Q : Finset V} :
    0 < edgeCountBetween G P Q ↔ ∃ u ∈ P, ∃ v ∈ Q, G.Adj u v := by
  rw [Nat.pos_iff_ne_zero, ne_eq, edgeCountBetween_eq_zero_iff]
  push Not
  rfl

/-- For disjoint subsets `P` and `Q`, $e(P, Q) = |\{(u, v) \in P \times Q : u \sim v\}|$. -/
theorem edgeCountBetween_eq_card_filter_product_of_disjoint [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {P Q : Finset V} (hPQ : Disjoint P Q) :
    edgeCountBetween G P Q = ((P ×ˢ Q).filter fun uv ↦ G.Adj uv.1 uv.2).card := by
  symm
  rw [edgeCountBetween_def]
  refine Finset.card_bij (fun uv _ ↦ s(uv.1, uv.2)) ?_ ?_ ?_
  · intro uv huv
    simp only [Finset.mem_filter, Finset.mem_product] at huv
    rw [mem_edgesBetween, G.mem_edgeFinset]
    exact ⟨G.mem_edgeSet.mpr huv.2, uv.1, huv.1.1, uv.2, huv.1.2, rfl⟩
  · intro uv₁ huv₁ uv₂ huv₂ heq
    simp only [Finset.mem_filter, Finset.mem_product] at huv₁ huv₂
    rw [Sym2.eq_iff] at heq
    rcases heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Prod.ext h1 h2
    · exact False.elim (Finset.disjoint_left.mp hPQ huv₁.1.1 (h1 ▸ huv₂.1.2))
  · intro e he
    rw [mem_edgesBetween, G.mem_edgeFinset] at he
    obtain ⟨he_edge, u, hu, v, hv, rfl⟩ := he
    exact ⟨(u, v), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hu, hv⟩,
      G.mem_edgeSet.mp he_edge⟩, rfl⟩

/-- For disjoint subsets `P` and `Q`, $e(P, Q) = \sum_{u \in P} d_Q(u)$. -/
theorem edgeCountBetween_eq_sum_degIn_of_disjoint [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {P Q : Finset V} (hPQ : Disjoint P Q) :
    edgeCountBetween G P Q = ∑ u ∈ P, degIn G Q u := by
  rw [edgeCountBetween_eq_card_filter_product_of_disjoint G hPQ, Finset.card_filter,
    Finset.sum_product]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [degIn_def, neighborsIn_def, Finset.card_filter]

/-- Symmetric degree-sum formula for disjoint subsets: $e(P, Q) = \sum_{v \in Q} d_P(v)$. -/
theorem edgeCountBetween_eq_sum_degIn_right_of_disjoint [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {P Q : Finset V} (hPQ : Disjoint P Q) :
    edgeCountBetween G P Q = ∑ v ∈ Q, degIn G P v := by
  rw [edgeCountBetween_comm, edgeCountBetween_eq_sum_degIn_of_disjoint G hPQ.symm]

/-- Right union additivity of `edgeCountBetween` when `P`, `Q₁`, `Q₂` are pairwise disjoint. -/
theorem edgeCountBetween_union_right_of_disjoint [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {P Q₁ Q₂ : Finset V} (hPQ₁ : Disjoint P Q₁) (hPQ₂ : Disjoint P Q₂)
    (hQ₁₂ : Disjoint Q₁ Q₂) :
    edgeCountBetween G P (Q₁ ∪ Q₂) = edgeCountBetween G P Q₁ + edgeCountBetween G P Q₂ := by
  rw [edgeCountBetween_eq_sum_degIn_of_disjoint G (Finset.disjoint_union_right.mpr ⟨hPQ₁, hPQ₂⟩),
    edgeCountBetween_eq_sum_degIn_of_disjoint G hPQ₁,
    edgeCountBetween_eq_sum_degIn_of_disjoint G hPQ₂, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun u _ ↦ degIn_union_disjoint G hQ₁₂ u

/-- Left union additivity of `edgeCountBetween` when `P₁`, `P₂`, `Q` are pairwise disjoint. -/
theorem edgeCountBetween_union_left_of_disjoint [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {P₁ P₂ Q : Finset V} (hP₁Q : Disjoint P₁ Q) (hP₂Q : Disjoint P₂ Q)
    (hP₁₂ : Disjoint P₁ P₂) :
    edgeCountBetween G (P₁ ∪ P₂) Q = edgeCountBetween G P₁ Q + edgeCountBetween G P₂ Q := by
  rw [edgeCountBetween_comm, edgeCountBetween_union_right_of_disjoint G hP₁Q.symm hP₂Q.symm hP₁₂,
    edgeCountBetween_comm G Q P₁, edgeCountBetween_comm G Q P₂]

/-- The set of edges of `G` with both endpoints in `P`. -/
def inducedEdges [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (P : Finset V) : Finset (Sym2 V) :=
  G.edgeFinset.filter fun e ↦
    Sym2.lift ⟨fun a b ↦ decide (a ∈ P ∧ b ∈ P), fun _ _ ↦ by simp [and_comm]⟩ e = true

/-- Definitional unfolding of `inducedEdges`. -/
lemma inducedEdges_def [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (P : Finset V) :
    inducedEdges G P =
      G.edgeFinset.filter fun e ↦
        Sym2.lift ⟨fun a b ↦ decide (a ∈ P ∧ b ∈ P), fun _ _ ↦ by simp [and_comm]⟩ e = true :=
  rfl

/-- Membership in `inducedEdges G P`. -/
@[simp, grind =]
lemma mem_inducedEdges [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {P : Finset V} {e : Sym2 V} :
    e ∈ inducedEdges G P ↔ e ∈ G.edgeFinset ∧ ∀ v ∈ e, v ∈ P := by
  induction e using Sym2.ind with
  | _ a b =>
    simp only [inducedEdges, Finset.mem_filter, Sym2.lift_mk, decide_eq_true_eq, Sym2.mem_iff]
    constructor
    · rintro ⟨he, ha, hb⟩; refine ⟨he, ?_⟩; rintro v (rfl | rfl) <;> assumption
    · rintro ⟨he, hv⟩; exact ⟨he, hv a (Or.inl rfl), hv b (Or.inr rfl)⟩

/-- The number of induced edges $e(P) = e(G[P])$ with both endpoints in `P`. -/
def inducedEdgeCount [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (P : Finset V) : ℕ :=
  (inducedEdges G P).card

/-- Definitional unfolding of `inducedEdgeCount`. -/
lemma inducedEdgeCount_def [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (P : Finset V) :
    inducedEdgeCount G P = (inducedEdges G P).card :=
  rfl

/-- `inducedEdgeCount G ∅ = 0`. -/
@[simp]
lemma inducedEdgeCount_empty [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    inducedEdgeCount G ∅ = 0 := by
  rw [inducedEdgeCount_def, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro e he
  rw [mem_inducedEdges] at he
  induction e using Sym2.ind with
  | _ a b => exact absurd (he.2 a (Sym2.mem_mk_left a b)) (Finset.notMem_empty a)

/-- The edge-boundary size $|\partial P| = e(P, P^c)$ of a subset $P \subseteq V$. -/
def edgeBoundaryCard [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (P : Finset V) : ℕ :=
  edgeCountBetween G P Pᶜ

/-- Definitional unfolding of `edgeBoundaryCard`. -/
lemma edgeBoundaryCard_def [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (P : Finset V) :
    edgeBoundaryCard G P = edgeCountBetween G P Pᶜ :=
  rfl

/-- Out-degree sum formula for the edge boundary: $|\partial P| = \sum_{u \in P} d_{P^c}(u)$. -/
theorem edgeBoundaryCard_eq_sum_degIn_compl [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (P : Finset V) :
    edgeBoundaryCard G P = ∑ u ∈ P, degIn G Pᶜ u :=
  edgeCountBetween_eq_sum_degIn_of_disjoint G disjoint_compl_right

/-- In-degree sum formula for the edge boundary: $|\partial P| = \sum_{v \in P^c} d_P(v)$. -/
theorem edgeBoundaryCard_eq_sum_degIn_compl_left [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (P : Finset V) :
    edgeBoundaryCard G P = ∑ v ∈ Pᶜ, degIn G P v :=
  edgeCountBetween_eq_sum_degIn_right_of_disjoint G disjoint_compl_right

/-- Complement invariance of edge boundary size: $|\partial P^c| = |\partial P|$. -/
@[simp]
theorem edgeBoundaryCard_compl [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (P : Finset V) :
    edgeBoundaryCard G Pᶜ = edgeBoundaryCard G P := by
  rw [edgeBoundaryCard_def, compl_compl, edgeCountBetween_comm, edgeBoundaryCard_def]

/-- Handshaking identity on an induced vertex subset: $\sum_{u \in P} d_P(u) = 2 e(P)$. -/
theorem sum_degIn_self_eq_two_mul_inducedEdgeCount [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (P : Finset V) :
    ∑ u ∈ P, degIn G P u = 2 * inducedEdgeCount G P := by
  let O : Finset (V × V) := (P ×ˢ P).filter fun uv ↦ G.Adj uv.1 uv.2
  have hO_card : O.card = ∑ u ∈ P, degIn G P u := by
    rw [Finset.card_filter, Finset.sum_product]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [degIn_def, neighborsIn_def, Finset.card_filter]
  have hmaps : ∀ uv ∈ O, s(uv.1, uv.2) ∈ inducedEdges G P := by
    intro uv huv
    simp only [O, Finset.mem_filter, Finset.mem_product] at huv
    rw [mem_inducedEdges, G.mem_edgeFinset]
    refine ⟨G.mem_edgeSet.mpr huv.2, fun v hv ↦ ?_⟩
    rcases Sym2.mem_iff.mp hv with rfl | rfl <;> [exact huv.1.1; exact huv.1.2]
  have hfib : O.card = ∑ e ∈ inducedEdges G P, (O.filter fun uv ↦ s(uv.1, uv.2) = e).card :=
    Finset.card_eq_sum_card_fiberwise hmaps
  have htwo : ∀ e ∈ inducedEdges G P, (O.filter fun uv ↦ s(uv.1, uv.2) = e).card = 2 := by
    intro e he
    induction e using Sym2.ind with
    | _ a b =>
      rw [mem_inducedEdges, G.mem_edgeFinset] at he
      have hadj : G.Adj a b := G.mem_edgeSet.mp he.1
      have ha : a ∈ P := he.2 a (Sym2.mem_mk_left a b)
      have hb : b ∈ P := he.2 b (Sym2.mem_mk_right a b)
      have hset : O.filter (fun uv ↦ s(uv.1, uv.2) = s(a, b)) = {(a, b), (b, a)} := by
        ext ⟨u, v⟩
        simp only [O, Finset.mem_filter, Finset.mem_product, Sym2.eq_iff, Finset.mem_insert,
          Finset.mem_singleton, Prod.mk.injEq]
        refine ⟨fun h ↦ h.2, ?_⟩
        rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · exact ⟨⟨⟨ha, hb⟩, hadj⟩, Or.inl ⟨rfl, rfl⟩⟩
        · exact ⟨⟨⟨hb, ha⟩, hadj.symm⟩, Or.inr ⟨rfl, rfl⟩⟩
      rw [hset, Finset.card_pair (fun h ↦ hadj.ne (Prod.mk.inj h).1)]
  rw [← hO_card, hfib, Finset.sum_congr rfl htwo, Finset.sum_const, smul_eq_mul, mul_comm,
    inducedEdgeCount_def]

/-- Subset degree-sum identity: $\sum_{u \in P} d(u) = 2 e(P) + |\partial P|$. -/
theorem sum_degree_eq_two_mul_inducedEdgeCount_add_edgeBoundaryCard [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (P : Finset V) :
    ∑ u ∈ P, G.degree u = 2 * inducedEdgeCount G P + edgeBoundaryCard G P := by
  have hsplit : ∀ u : V, G.degree u = degIn G P u + degIn G Pᶜ u :=
    fun u ↦ (degIn_add_degIn_compl G P u).symm
  simp_rw [hsplit, Finset.sum_add_distrib, sum_degIn_self_eq_two_mul_inducedEdgeCount,
    edgeBoundaryCard_eq_sum_degIn_compl]

/-- Partitioning all edges of `G` across `(P, Pᶜ)`:
$|E(G)| = e(P) + e(P^c) + e(P, P^c)$. -/
theorem edgeFinset_card_eq_inducedEdgeCount_add_compl_add_between [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (P : Finset V) :
    G.edgeFinset.card =
      inducedEdgeCount G P + inducedEdgeCount G Pᶜ + edgeCountBetween G P Pᶜ := by
  have h2 := G.sum_degrees_eq_twice_card_edges
  rw [← Finset.sum_add_sum_compl P] at h2
  rw [sum_degree_eq_two_mul_inducedEdgeCount_add_edgeBoundaryCard G P,
    sum_degree_eq_two_mul_inducedEdgeCount_add_edgeBoundaryCard G Pᶜ,
    edgeBoundaryCard_compl, edgeBoundaryCard_def] at h2
  omega

/-- A subset `P` spans zero induced edges iff `(P : Set V)` is an independent set in `G`. -/
theorem inducedEdgeCount_eq_zero_iff_isIndepSet [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (P : Finset V) :
    inducedEdgeCount G P = 0 ↔ G.IsIndepSet (P : Set V) := by
  have hsum := sum_degIn_self_eq_two_mul_inducedEdgeCount G P
  have hzero : inducedEdgeCount G P = 0 ↔ ∑ u ∈ P, degIn G P u = 0 := by omega
  rw [hzero, Finset.sum_eq_zero_iff]
  simp only [degIn_def, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem, mem_neighborsIn,
    G.isIndepSet_iff, Set.Pairwise, Finset.mem_coe, not_and]
  constructor
  · intro h u hu v hv _ hadj; exact h u hu v hv hadj
  · intro h u hu v hv hadj; exact h hu hv hadj.ne hadj

/-- Every vertex in an independent set `P` has `degIn G P u = 0`. -/
lemma degIn_eq_zero_of_isIndepSet {G : SimpleGraph V} [DecidableRel G.Adj] {P : Finset V}
    (hP : G.IsIndepSet (P : Set V)) {u : V} (hu : u ∈ P) :
    degIn G P u = 0 := by
  rw [degIn_def, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro v hv
  rw [mem_neighborsIn] at hv
  exact hP hu hv.1 hv.2.ne hv.2

/-- Every vertex in an independent set `P` satisfies `degIn G Pᶜ u = G.degree u`. -/
lemma degIn_compl_eq_degree_of_isIndepSet [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {P : Finset V} (hP : G.IsIndepSet (P : Set V)) {u : V} (hu : u ∈ P) :
    degIn G Pᶜ u = G.degree u := by
  have h := degIn_add_degIn_compl G P u
  rw [degIn_eq_zero_of_isIndepSet hP hu, zero_add] at h
  exact h

/-- For an independent set `P`, `edgeBoundaryCard G P = ∑ u ∈ P, G.degree u`. -/
lemma edgeBoundaryCard_eq_sum_degree_of_isIndepSet [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {P : Finset V} (hP : G.IsIndepSet (P : Set V)) :
    edgeBoundaryCard G P = ∑ u ∈ P, G.degree u := by
  have h := sum_degree_eq_two_mul_inducedEdgeCount_add_edgeBoundaryCard G P
  rw [(inducedEdgeCount_eq_zero_iff_isIndepSet G P).mpr hP] at h
  omega

/-- Every vertex in $N(P) \setminus P$ contributes at least one boundary edge, so
$|N(P) \setminus P| \le |\partial P|$. -/
theorem card_setNeighbors_sdiff_le_edgeBoundaryCard [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (P : Finset V) :
    (setNeighbors G P \ P).card ≤ edgeBoundaryCard G P := by
  have hsub : setNeighbors G P \ P ⊆ Pᶜ := fun v hv ↦ by
    rw [Finset.mem_sdiff] at hv; exact Finset.mem_compl.mpr hv.2
  have hone : ∀ v ∈ setNeighbors G P \ P, 1 ≤ degIn G P v := by
    intro v hv
    rw [Finset.mem_sdiff, mem_setNeighbors] at hv
    obtain ⟨⟨u, hu, hadj⟩, _⟩ := hv
    exact Finset.card_pos.mpr ⟨u, mem_neighborsIn.mpr ⟨hu, hadj.symm⟩⟩
  calc
    (setNeighbors G P \ P).card = ∑ _v ∈ setNeighbors G P \ P, 1 := by simp
    _ ≤ ∑ v ∈ setNeighbors G P \ P, degIn G P v := Finset.sum_le_sum hone
    _ ≤ ∑ v ∈ Pᶜ, degIn G P v := Finset.sum_le_sum_of_subset hsub
    _ = edgeBoundaryCard G P := (edgeBoundaryCard_eq_sum_degIn_compl_left G P).symm

/-- There are no edges between `X` and `(X ∪ (setNeighbors G X \ X))ᶜ`. -/
lemma edgeCountBetween_compl_union_setNeighbors_eq_zero [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (X : Finset V) :
    edgeCountBetween G X (X ∪ (setNeighbors G X \ X))ᶜ = 0 := by
  rw [edgeCountBetween_eq_zero_iff]
  intro u hu v hv hadj
  rw [Finset.mem_compl, Finset.mem_union, Finset.mem_sdiff] at hv
  push Not at hv
  exact hv.1 (hv.2 (mem_setNeighbors.mpr ⟨u, hu, hadj⟩))

/-- For `Q = setNeighbors G X \ X` and `Y = (X ∪ Q)ᶜ`, `edgeBoundaryCard G Y = e(Q, Y)`. -/
lemma edgeBoundaryCard_compl_union_setNeighbors [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (X : Finset V) :
    let Q := setNeighbors G X \ X
    let Y := (X ∪ Q)ᶜ
    edgeBoundaryCard G Y = edgeCountBetween G Q Y := by
  intro Q Y
  have hYc : Yᶜ = X ∪ Q := compl_compl (X ∪ Q)
  have hXQ : Disjoint X Q := Finset.disjoint_sdiff
  have hYX : Disjoint Y X := Disjoint.mono_right Finset.subset_union_left disjoint_compl_left
  have hYQ : Disjoint Y Q := Disjoint.mono_right Finset.subset_union_right disjoint_compl_left
  rw [edgeBoundaryCard_def, hYc, edgeCountBetween_union_right_of_disjoint G hYX hYQ hXQ,
    edgeCountBetween_comm G Y X, edgeCountBetween_compl_union_setNeighbors_eq_zero G X, zero_add,
    edgeCountBetween_comm]

/-- For `Q = setNeighbors G X \ X`, `edgeCountBetween G X Q = edgeBoundaryCard G X`. -/
lemma edgeCountBetween_setNeighbors_sdiff_eq_edgeBoundaryCard [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (X : Finset V) :
    edgeCountBetween G X (setNeighbors G X \ X) = edgeBoundaryCard G X := by
  let Q := setNeighbors G X \ X
  let Y := (X ∪ Q)ᶜ
  have hXc : Xᶜ = Q ∪ Y := by
    ext v
    simp only [Finset.mem_compl, Finset.mem_union, Finset.mem_sdiff, Q, Y]
    by_cases hvX : v ∈ X <;> by_cases hvN : v ∈ setNeighbors G X <;> simp [hvX, hvN]
  have hXQ : Disjoint X Q := Finset.disjoint_sdiff
  have hXY : Disjoint X Y := Disjoint.mono_left Finset.subset_union_left disjoint_compl_right
  have hQY : Disjoint Q Y := Disjoint.mono_left Finset.subset_union_right disjoint_compl_right
  rw [edgeBoundaryCard_def, hXc, edgeCountBetween_union_right_of_disjoint G hXQ hXY hQY,
    edgeCountBetween_compl_union_setNeighbors_eq_zero G X, add_zero]

/-- The set $T = \{v \in V(G) : d(v) = 3\}$ of degree-$3$ vertices of `G`. -/
def degThreeSet [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] : Finset V :=
  Finset.univ.filter fun v ↦ G.degree v = 3

/-- Definitional unfolding of `degThreeSet`. -/
lemma degThreeSet_def [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    degThreeSet G = Finset.univ.filter fun v ↦ G.degree v = 3 :=
  rfl

/-- Membership in `degThreeSet G`. -/
@[simp, grind =]
lemma mem_degThreeSet [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] {v : V} :
    v ∈ degThreeSet G ↔ G.degree v = 3 := by
  simp [degThreeSet]

/-- The set $H = \{u \in T^c : d(u) \ge 5\}$ of vertices of degree at least $5$. -/
def highDegSet [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] : Finset V :=
  (degThreeSet G)ᶜ.filter fun v ↦ 5 ≤ G.degree v

/-- Definitional unfolding of `highDegSet`. -/
lemma highDegSet_def [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    highDegSet G = (degThreeSet G)ᶜ.filter fun v ↦ 5 ≤ G.degree v :=
  rfl

/-- Membership in `highDegSet G`. -/
@[simp, grind =]
lemma mem_highDegSet [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {v : V} :
    v ∈ highDegSet G ↔ 5 ≤ G.degree v := by
  simp only [highDegSet, Finset.mem_filter, Finset.mem_compl, mem_degThreeSet]
  omega

/-- `highDegSet G` is contained in `(degThreeSet G)ᶜ`. -/
lemma highDegSet_subset_compl_degThreeSet [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    highDegSet G ⊆ (degThreeSet G)ᶜ :=
  Finset.filter_subset _ _

/-- The set $R = \{u \in T^c : d(u) = 4 \text{ and } d_T(u) = 1\}$. -/
def degFourOneTSet [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    Finset V :=
  (degThreeSet G)ᶜ.filter fun u ↦ G.degree u = 4 ∧ degIn G (degThreeSet G) u = 1

/-- Definitional unfolding of `degFourOneTSet`. -/
lemma degFourOneTSet_def [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    degFourOneTSet G =
      (degThreeSet G)ᶜ.filter fun u ↦ G.degree u = 4 ∧ degIn G (degThreeSet G) u = 1 :=
  rfl

/-- Membership in `degFourOneTSet G`. -/
@[simp, grind =]
lemma mem_degFourOneTSet [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {u : V} :
    u ∈ degFourOneTSet G ↔ G.degree u = 4 ∧ degIn G (degThreeSet G) u = 1 := by
  simp only [degFourOneTSet, Finset.mem_filter, Finset.mem_compl, mem_degThreeSet]
  exact ⟨fun h ↦ h.2, fun ⟨h4, h1⟩ ↦ ⟨by omega, h4, h1⟩⟩

/-- `degFourOneTSet G` is contained in `(degThreeSet G)ᶜ`. -/
lemma degFourOneTSet_subset_compl_degThreeSet [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    degFourOneTSet G ⊆ (degThreeSet G)ᶜ :=
  Finset.filter_subset _ _

/-- `degFourOneTSet G` and `highDegSet G` are disjoint. -/
lemma disjoint_degFourOneTSet_highDegSet [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    Disjoint (degFourOneTSet G) (highDegSet G) := by
  rw [Finset.disjoint_left]
  intro u hu hh
  rw [mem_degFourOneTSet] at hu
  rw [mem_highDegSet] at hh
  omega

/-- When `degThreeSet G` is an independent set, $e(T, T^c) = 3 |T|$. -/
theorem edgeCountBetween_degThreeSet_compl_of_isIndepSet [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hT : G.IsIndepSet (degThreeSet G : Set V)) :
    edgeCountBetween G (degThreeSet G) (degThreeSet G)ᶜ = 3 * (degThreeSet G).card := by
  rw [← edgeBoundaryCard_def, edgeBoundaryCard_eq_sum_degree_of_isIndepSet hT]
  have h3 : ∀ u ∈ degThreeSet G, G.degree u = 3 := fun u hu ↦ mem_degThreeSet.mp hu
  rw [Finset.sum_congr rfl h3, Finset.sum_const, smul_eq_mul, mul_comm]

/-- When `degThreeSet G` is an independent set, $|E(G)| = e(T^c) + 3 |T|$. -/
theorem card_edgeFinset_eq_inducedEdgeCount_compl_add_three_mul_card_degThreeSet [Fintype V]
    [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hT : G.IsIndepSet (degThreeSet G : Set V)) :
    G.edgeFinset.card = inducedEdgeCount G (degThreeSet G)ᶜ + 3 * (degThreeSet G).card := by
  rw [edgeFinset_card_eq_inducedEdgeCount_add_compl_add_between G (degThreeSet G),
    (inducedEdgeCount_eq_zero_iff_isIndepSet G (degThreeSet G)).mpr hT, zero_add,
    edgeCountBetween_degThreeSet_compl_of_isIndepSet G hT]

end GraphSubsets

end Papers.arxiv_2608_09879
