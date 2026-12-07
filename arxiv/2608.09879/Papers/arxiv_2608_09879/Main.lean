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

public import Papers.arxiv_2608_09879.Preliminaries
public import Papers.arxiv_2608_09879.VariationalBounds
public import Papers.arxiv_2608_09879.StructuralCases
public import Papers.arxiv_2608_09879.SchurFinal

/-!
# Main Theorem: Proof of Kolokolnikov's Conjecture for $n \ge 12$ (`arXiv:2608.09879v2`)

This module states Kolokolnikov's conjecture (`Conjecture 1.1`, ) and assembles
the structural, variational, and Schur-complement case analysis from `Preliminaries`,
`VariationalBounds`, `StructuralCases`, and `SchurFinal` to prove the main result of
Cioabă–Jayarajan–Kannan–Roy (`Theorem 1.1`, ):

- For every finite simple graph $G$ on $n \ge 12$ vertices with $2n - 4$ edges,
  $a(G) \le 2$ (`algebraicConnectivity_le_two`, `algebraicConnectivity_le_two_of_ncard`).
- Consequently, $\alpha(n, 2n - 4) = 2$ for every $n \ge 12$ (`maxAlgebraicConnectivity_eq_two`),
  attained by $K_{2, n - 2}$ (`isGreatest_algebraicConnectivity_two_mul_sub_four`).
- In addition, `kolokolnikovConjectureAt_of_le_seven` establishes the conjecture directly for
  $4 \le n \le 7$ via minimum-degree averaging, and non-vacuity witnesses verify that both the
  extremal bound on $K_{2, n - 2}$ and the independent-cubic-set hypotheses of the structural and
  Schur-complement theorems are jointly inhabited on concrete graphs of order $12$ and $32$.

## Main declarations

- `KolokolnikovConjectureAt`, `KolokolnikovConjecture`,
  `kolokolnikovConjectureAt_iff_maxAlgebraicConnectivity`,
  `kolokolnikovConjectureAt_of_le_seven`
- `algebraicConnectivity_le_two`, `algebraicConnectivity_le_two_of_ncard`,
  `algebraicConnectivity_le_completeBipartiteGraph`
- `maxAlgebraicConnectivity_eq_two`, `isGreatest_algebraicConnectivity_two_mul_sub_four`,
  `kolokolnikovConjectureAt_of_twelve_le`
- `exists_extremal_graph_of_twelve_le`, `exists_biregular_schur_witness`

## Source correspondence

- Section 1, Conjecture 1.1 (`document.tex`, lines 94–103, ,
  ): `KolokolnikovConjectureAt`, `KolokolnikovConjecture`,
  `kolokolnikovConjectureAt_iff_maxAlgebraicConnectivity`,
  `kolokolnikovConjectureAt_of_le_seven`.
- Section 1, Theorem 1.1 (`document.tex`, lines 105–111, ) & Section 3 Table 1:
  `algebraicConnectivity_le_two`,
  `algebraicConnectivity_le_two_of_ncard`, `algebraicConnectivity_le_completeBipartiteGraph`,
  `maxAlgebraicConnectivity_eq_two`, `isGreatest_algebraicConnectivity_two_mul_sub_four`,
  `kolokolnikovConjectureAt_of_twelve_le`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2608_09879

/-! ### 1. Kolokolnikov's Conjecture and Equivalence with $\alpha(n, 2n - 4) = 2$ -/

/-- Kolokolnikov's conjecture at order $n$: every simple graph on $n$ vertices with $2(n - 2)$
edges has algebraic connectivity at most $2$. -/
def KolokolnikovConjectureAt (n : ℕ) : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
    Fintype.card V = n → G.edgeFinset.card = 2 * (n - 2) → G.algebraicConnectivity ≤ 2

/-- Definitional unfolding of `KolokolnikovConjectureAt`. -/
lemma kolokolnikovConjectureAt_def (n : ℕ) :
    KolokolnikovConjectureAt n ↔
      ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
        Fintype.card V = n → G.edgeFinset.card = 2 * (n - 2) → G.algebraicConnectivity ≤ 2 :=
  Iff.rfl

/-- Kolokolnikov's conjecture (2015): for all $n \ge 4$, every simple graph on $n$ vertices with
$2(n - 2)$ edges satisfies $a(G) \le 2$. -/
def KolokolnikovConjecture : Prop :=
  ∀ n : ℕ, 4 ≤ n → KolokolnikovConjectureAt n

/-- Definitional unfolding of `KolokolnikovConjecture`. -/
lemma kolokolnikovConjecture_def :
    KolokolnikovConjecture ↔ ∀ n : ℕ, 4 ≤ n → KolokolnikovConjectureAt n :=
  Iff.rfl

private lemma exists_graph_two_mul_sub_four {n : ℕ} (hn : 4 ≤ n) :
    ∃ G : SimpleGraph (Fin n), G.edgeSet.ncard = 2 * n - 4 := by
  let K := completeBipartiteGraph (Fin 2) (Fin (n - 2))
  let e : Fin 2 ⊕ Fin (n - 2) ≃ Fin n := finSumFinEquiv.trans (finCongr (by omega))
  let φ : K ≃g K.map e.toEmbedding := SimpleGraph.Iso.map e K
  refine ⟨K.map e.toEmbedding, ?_⟩
  rw [← Set.ncard_congr' φ.mapEdgeSet,
    PaperLib.SimpleGraph.ncard_edgeSet_completeBipartiteGraph]
  simp only [Nat.card_eq_fintype_card, Fintype.card_fin]
  omega

/-- For every $n \ge 4$, `KolokolnikovConjectureAt n` holds if and only if
`maxAlgebraicConnectivity n (2 * n - 4) = 2`. -/
theorem kolokolnikovConjectureAt_iff_maxAlgebraicConnectivity {n : ℕ} (hn : 4 ≤ n) :
    KolokolnikovConjectureAt n ↔ maxAlgebraicConnectivity n (2 * n - 4) = 2 := by
  have hm_eq : 2 * (n - 2) = 2 * n - 4 := by omega
  constructor
  · intro hK
    refine le_antisymm ?_ (two_le_maxAlgebraicConnectivity hn)
    refine maxAlgebraicConnectivity_le_of_forall (exists_graph_two_mul_sub_four hn) fun G hG ↦ ?_
    classical
    have hcard : G.edgeFinset.card = 2 * (n - 2) := by
      rw [← Set.ncard_coe_finset, G.coe_edgeFinset, hG, hm_eq]
    exact hK (Fin n) G (Fintype.card_fin n) hcard
  · intro hmax V _ G _ hV hE
    have hle := algebraicConnectivity_le_maxAlgebraicConnectivity G
    rw [hV, hE, hm_eq, hmax] at hle
    exact hle

/-- Elementary verification of `KolokolnikovConjectureAt n` for $4 \le n \le 7$: since
$2(2n - 4) = 4n - 8 < 3n$, every graph on $n$ vertices with $2n - 4$ edges has minimum degree at
most $2$, hence $a(G) \le 2$. -/
theorem kolokolnikovConjectureAt_of_le_seven {n : ℕ} (hn4 : 4 ≤ n) (hn7 : n ≤ 7) :
    KolokolnikovConjectureAt n := by
  intro V _ G _ hV hE
  have hm : G.edgeFinset.card = 2 * Fintype.card V - 4 := by omega
  have hdeg2 : ∃ v : V, G.degree v ≤ 2 := by
    by_contra hall
    push Not at hall
    have h3 : 3 * Fintype.card V ≤ ∑ v : V, G.degree v := by
      calc
        3 * Fintype.card V = ∑ _v : V, 3 := by simp [mul_comm]
        _ ≤ ∑ v : V, G.degree v := Finset.sum_le_sum fun v _ ↦ hall v
    have hsum := G.sum_degrees_eq_twice_card_edges
    rw [hm] at hsum
    omega
  exact algebraicConnectivity_le_two_of_exists_degree_le_two G (by omega) hm hdeg2

/-! ### 2. Proof of the Main Upper Bound and Extremal Value for All $n \ge 12$ -/

/-- If $G$ is a finite simple graph with $n = |V(G)| \ge 12$ vertices and $2n - 4$ edges, then
$a(G) \le 2$. -/
theorem algebraicConnectivity_le_two {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj]
    (hn : 12 ≤ Fintype.card V) (hm : G.edgeFinset.card = 2 * Fintype.card V - 4) :
    G.algebraicConnectivity ≤ 2 := by
  classical
  by_cases hdeg2 : ∃ v : V, G.degree v ≤ 2
  · exact algebraicConnectivity_le_two_of_exists_degree_le_two G (by omega) hm hdeg2
  push Not at hdeg2
  have hdeg3 : ∀ v : V, 3 ≤ G.degree v := fun v ↦ hdeg2 v
  by_cases hindT : G.IsIndepSet (degThreeSet G : Set V)
  · have hn14 : 14 ≤ Fintype.card V :=
      fourteen_le_card_of_isIndepSet_degThreeSet G (by omega) hm hdeg3 hindT
    by_cases hdeg4 : ∃ v : V, G.degree v = 4
    · by_cases hn19 : Fintype.card V ≤ 19
      · exact algebraicConnectivity_le_two_of_isIndepSet_of_card_le_nineteen G
          hn14 hn19 hm hindT hdeg4
      have hn20 : 20 ≤ Fintype.card V := by omega
      by_cases hex2 : ∃ u ∈ (degThreeSet G)ᶜ, G.degree u = 4 ∧ 2 ≤ degIn G (degThreeSet G) u
      · exact algebraicConnectivity_le_two_of_exists_degFour_two_le_degIn G hn20 hm hindT hex2
      have hle1 : ∀ u ∈ (degThreeSet G)ᶜ, G.degree u = 4 → degIn G (degThreeSet G) u ≤ 1 := by
        intro u hu hdu
        by_contra hgt
        exact hex2 ⟨u, hu, hdu, by omega⟩
      have hn32 : 32 ≤ Fintype.card V :=
        thirty_two_le_card_of_forall_degFour_degIn_le_one G (by omega) hm hdeg3 hindT hle1
      by_cases hadjR : ∃ u ∈ degFourOneTSet G, ∃ v ∈ degFourOneTSet G, G.Adj u v
      · exact algebraicConnectivity_le_two_of_exists_adj_degFourOneTSet G hn32 hm hindT hadjR
      have hindR : G.IsIndepSet (degFourOneTSet G : Set V) := by
        intro u hu v hv _ hadj
        exact hadjR ⟨u, hu, v, hv, hadj⟩
      by_cases hex3 : ∃ x ∈ degThreeSet G, degIn G (degFourOneTSet G) x = 3
      · exact (algebraicConnectivity_lt_two_of_exists_degIn_degFourOneTSet_eq_three G
          hn32 hindT hindR hex3).le
      have hrx2 : ∀ x ∈ degThreeSet G, degIn G (degFourOneTSet G) x ≤ 2 := by
        intro x hx
        have hle_deg : degIn G (degFourOneTSet G) x ≤ G.degree x :=
          degIn_le_degree G (degFourOneTSet G) x
        rw [mem_degThreeSet.mp hx] at hle_deg
        have hne3 : degIn G (degFourOneTSet G) x ≠ 3 := fun h3 ↦ hex3 ⟨x, hx, h3⟩
        omega
      exact algebraicConnectivity_le_two_of_schur_case G hn32 hm hindT hle1 (Or.inr hindR) hrx2
    · push Not at hdeg4
      exact algebraicConnectivity_le_two_of_isIndepSet_of_forall_degree_ne_four G
        hn14 hm hindT hdeg4
  · exact algebraicConnectivity_le_two_of_not_isIndepSet_degThreeSet G hn hm hindT

/-- Decidability-free formulation of the main upper bound: for every finite simple graph $G$ on
$n = |V(G)| \ge 12$ vertices with `G.edgeSet.ncard = 2 * n - 4`, `a(G) ≤ 2`. -/
theorem algebraicConnectivity_le_two_of_ncard {V : Type*} [Fintype V] (G : SimpleGraph V)
    (hn : 12 ≤ Fintype.card V) (hm : G.edgeSet.ncard = 2 * Fintype.card V - 4) :
    G.algebraicConnectivity ≤ 2 := by
  classical
  have hm_fin : G.edgeFinset.card = 2 * Fintype.card V - 4 := by
    rwa [← Set.ncard_coe_finset, G.coe_edgeFinset]
  exact algebraicConnectivity_le_two G hn hm_fin

/-- For every finite simple graph $G$ on $n \ge 12$ vertices with $2n - 4$ edges,
$a(G) \le a(K_{2, n - 2})$. -/
theorem algebraicConnectivity_le_completeBipartiteGraph {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hn : 12 ≤ Fintype.card V) (hm : G.edgeFinset.card = 2 * Fintype.card V - 4) :
    G.algebraicConnectivity ≤
      (completeBipartiteGraph (Fin 2) (Fin (Fintype.card V - 2))).algebraicConnectivity := by
  rw [PaperLib.SimpleGraph.algebraicConnectivity_completeBipartiteGraph_fin_two _ (by omega)]
  exact algebraicConnectivity_le_two G hn hm

/-- For all $n \ge 12$, the maximum algebraic connectivity over simple graphs on $n$ vertices with
$2n - 4$ edges equals $2$: $\alpha(n, 2n - 4) = 2$. -/
theorem maxAlgebraicConnectivity_eq_two {n : ℕ} (hn : 12 ≤ n) :
    maxAlgebraicConnectivity n (2 * n - 4) = 2 := by
  refine le_antisymm ?_ (two_le_maxAlgebraicConnectivity (by omega))
  refine maxAlgebraicConnectivity_le_of_forall
    (exists_graph_two_mul_sub_four (by omega)) fun G hG ↦ ?_
  exact algebraicConnectivity_le_two_of_ncard G (by simpa using hn) (by simpa using hG)

/-- For all $n \ge 12$, $2$ is the greatest algebraic connectivity among all simple graphs on
`Fin n` with $2n - 4$ edges. -/
theorem isGreatest_algebraicConnectivity_two_mul_sub_four {n : ℕ} (hn : 12 ≤ n) :
    IsGreatest
      {x : ℝ | ∃ G : SimpleGraph (Fin n),
        G.edgeSet.ncard = 2 * n - 4 ∧ x = G.algebraicConnectivity}
      2 := by
  rw [← maxAlgebraicConnectivity_eq_two hn]
  exact isGreatest_maxAlgebraicConnectivity (exists_graph_two_mul_sub_four (by omega))

/-- `KolokolnikovConjectureAt n` holds for all $n \ge 12$. -/
theorem kolokolnikovConjectureAt_of_twelve_le {n : ℕ} (hn : 12 ≤ n) :
    KolokolnikovConjectureAt n :=
  (kolokolnikovConjectureAt_iff_maxAlgebraicConnectivity (by omega)).mpr
    (maxAlgebraicConnectivity_eq_two hn)

/-! ### 3. Joint Intended-Domain Non-Vacuity Witnesses -/

/-- For every $n \ge 12$, there exists a connected simple graph $G$ on `Fin n` with $2n - 4$ edges
attaining the sharp upper bound $a(G) = 2$. -/
theorem exists_extremal_graph_of_twelve_le {n : ℕ} (hn : 12 ≤ n) :
    ∃ G : SimpleGraph (Fin n),
      G.Connected ∧ G.edgeSet.ncard = 2 * n - 4 ∧ G.algebraicConnectivity = 2 := by
  obtain ⟨hmem, _⟩ := isGreatest_algebraicConnectivity_two_mul_sub_four hn
  obtain ⟨G, hG_edges, hG_alg⟩ := hmem
  have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr (by omega)
  have hconn : G.Connected :=
    (SimpleGraph.algebraicConnectivity_pos_iff_connected G).mp (by linarith)
  exact ⟨G, hconn, hG_edges, hG_alg.symm⟩

private def biregularCrossBool (x : Fin 20) (u : Fin 12) : Bool :=
  u.1 == (3 * x.1) % 12 || u.1 == (3 * x.1 + 1) % 12 || u.1 == (3 * x.1 + 2) % 12

private def biregularWitness : SimpleGraph (Fin 20 ⊕ Fin 12) where
  Adj a b :=
    match a, b with
    | Sum.inl x, Sum.inr u => biregularCrossBool x u = true
    | Sum.inr u, Sum.inl x => biregularCrossBool x u = true
    | Sum.inl _, Sum.inl _ => False
    | Sum.inr _, Sum.inr _ => False
  symm.symm a b := by
    cases a <;> cases b <;> exact id
  loopless.irrefl a := by
    cases a <;> simp

private instance : DecidableRel biregularWitness.Adj := by
  intro a b
  cases a <;> cases b <;> dsimp [biregularWitness] <;> infer_instance

private lemma degree_biregularWitness_inl (x : Fin 20) :
    biregularWitness.degree (Sum.inl x) = 3 := by
  rw [← biregularWitness.card_neighborFinset_eq_degree]
  have hset :
      biregularWitness.neighborFinset (Sum.inl x) =
        (Finset.univ.filter fun u : Fin 12 ↦ biregularCrossBool x u = true).map
          Function.Embedding.inr := by
    ext v
    rw [SimpleGraph.mem_neighborFinset]
    cases v with
    | inl y => simp [biregularWitness]
    | inr u => simp [biregularWitness]
  rw [hset, Finset.card_map]
  fin_cases x <;> decide

private lemma degree_biregularWitness_inr (u : Fin 12) :
    biregularWitness.degree (Sum.inr u) = 5 := by
  rw [← biregularWitness.card_neighborFinset_eq_degree]
  have hset :
      biregularWitness.neighborFinset (Sum.inr u) =
        (Finset.univ.filter fun x : Fin 20 ↦ biregularCrossBool x u = true).map
          Function.Embedding.inl := by
    ext v
    rw [SimpleGraph.mem_neighborFinset]
    cases v with
    | inl x => simp [biregularWitness]
    | inr w => simp [biregularWitness]
  rw [hset, Finset.card_map]
  fin_cases u <;> decide

/-- Concrete $(3, 5)$-biregular witness on `Fin 20 ⊕ Fin 12` ($32$ vertices, $60 = 2 \cdot 32 - 4$
edges) with $20$ independent cubic vertices and $12$ degree-$5$ vertices, jointly inhabiting all
hypotheses of the independent-cubic-set and Schur-complement theorems with a nonempty cubic set. -/
theorem exists_biregular_schur_witness :
    ∃ (G : SimpleGraph (Fin 20 ⊕ Fin 12)) (_ : DecidableRel G.Adj),
      Fintype.card (Fin 20 ⊕ Fin 12) = 32 ∧
      G.edgeFinset.card = 2 * Fintype.card (Fin 20 ⊕ Fin 12) - 4 ∧
      (degThreeSet G).card = 20 ∧
      G.IsIndepSet (degThreeSet G : Set (Fin 20 ⊕ Fin 12)) ∧
      (∀ v : Fin 20 ⊕ Fin 12, G.degree v ≠ 4) ∧
      (∀ u ∈ (degThreeSet G)ᶜ, G.degree u = 4 → degIn G (degThreeSet G) u ≤ 1) ∧
      (degFourOneTSet G = ∅ ∨ G.IsIndepSet (degFourOneTSet G : Set (Fin 20 ⊕ Fin 12))) ∧
      (∀ x ∈ degThreeSet G, degIn G (degFourOneTSet G) x ≤ 2) ∧
      G.algebraicConnectivity ≤ 2 := by
  have hcard : Fintype.card (Fin 20 ⊕ Fin 12) = 32 := by simp
  have hno4 : ∀ v : Fin 20 ⊕ Fin 12, biregularWitness.degree v ≠ 4 := by
    rintro (x | u)
    · rw [degree_biregularWitness_inl x]; decide
    · rw [degree_biregularWitness_inr u]; decide
  have hT_eq :
      degThreeSet biregularWitness = Finset.univ.map Function.Embedding.inl := by
    ext v
    cases v with
    | inl x => simp [mem_degThreeSet, degree_biregularWitness_inl x]
    | inr u => simp [mem_degThreeSet, degree_biregularWitness_inr u]
  have hT_card : (degThreeSet biregularWitness).card = 20 := by
    rw [hT_eq, Finset.card_map, Finset.card_univ, Fintype.card_fin]
  have hindT :
      biregularWitness.IsIndepSet (degThreeSet biregularWitness : Set (Fin 20 ⊕ Fin 12)) := by
    intro a ha b hb _ hadj
    rw [Finset.mem_coe, hT_eq, Finset.mem_map] at ha hb
    obtain ⟨x, _, rfl⟩ := ha
    obtain ⟨y, _, rfl⟩ := hb
    exact hadj
  have hedges : biregularWitness.edgeFinset.card = 2 * Fintype.card (Fin 20 ⊕ Fin 12) - 4 := by
    have hsum := biregularWitness.sum_degrees_eq_twice_card_edges
    rw [Fintype.sum_sum_type] at hsum
    simp_rw [degree_biregularWitness_inl, degree_biregularWitness_inr, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hsum
    rw [hcard]
    omega
  have hR_empty : degFourOneTSet biregularWitness = ∅ := by
    ext v
    simp only [mem_degFourOneTSet, Finset.notMem_empty, iff_false, not_and]
    intro h4 _
    exact absurd h4 (hno4 v)
  refine ⟨biregularWitness, inferInstance, hcard, hedges, hT_card, hindT, hno4,
    fun u _ h4 ↦ absurd h4 (hno4 u), Or.inl hR_empty, ?_, ?_⟩
  · intro x _
    rw [hR_empty, degIn_empty]
    omega
  · exact algebraicConnectivity_le_two biregularWitness (by omega) hedges

end Papers.arxiv_2608_09879
