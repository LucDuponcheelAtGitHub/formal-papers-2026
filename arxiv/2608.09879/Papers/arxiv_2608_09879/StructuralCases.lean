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

/-!
# Structural Case Analysis for Kolokolnikov's Conjecture (`arXiv:2608.09879v2`)

This module formalizes the structural and variational case analysis in the proof of Kolokolnikov's
conjecture (`arXiv:2608.09879v2`) for simple graphs $G$ on $n$ vertices with $2n - 4$ edges:
- **Non-independent degree-$3$ locus**: `algebraicConnectivity_le_two_of_not_isIndepSet_degThreeSet`
  proves $a(G) \le 2$ for $n \ge 12$ whenever $T = \{v \in V : d(v) = 3\}$ is not independent.
- **Independent degree-$3$ setup**: `inducedEdgeCount_compl_add_three_mul_card_degThreeSet_eq`,
  `inducedEdgeCount_compl_degThreeSet_eq`, and `fourteen_le_card_of_isIndepSet_degThreeSet`.
- **No degree-$4$ vertex**: `lowTcDegSet` ($S = \{u \in T^c : d_{T^c}(u) \le 2\}$), degree-counting
  and cut-expansion bounds (`card_le_two_mul_card_degThreeSet_sub_eight`,
  `twenty_le_card_degThreeSet`, `card_degThreeSet_add_sixteen_le_three_mul_card_lowTcDegSet`,
  `div_three_le_card_lowTcDegSet`, `two_mul_inducedEdgeCount_lowTcDegSet_add_le`,
  `inducedEdgeCount_lowTcDegSet_le`, `edgeBoundaryCard_insert_neighborsIn_degThreeSet_eq`,
  `edgeBoundaryCard_insert_neighborsIn_degThreeSet_le`,
  `edgeBoundaryCard_div_card_insert_neighborsIn_degThreeSet_le_two`,
  `nonempty_inter_neighborsIn_degThreeSet_of_not_adj`), and
  `algebraicConnectivity_le_two_of_isIndepSet_of_forall_degree_ne_four`.
- **Degree-$4$ reductions**: small-order all-pairs Rayleigh bound for $14 \le n \le 19$
  (`algebraicConnectivity_le_two_of_isIndepSet_of_card_le_nineteen`), degree-$4$ vertices with at
  least two neighbors in $T$ for $n \ge 20$
  (`algebraicConnectivity_le_two_of_exists_degFour_two_le_degIn`), the resulting order bound
  $32 \le n$ (`thirty_two_le_card_of_forall_degFour_degIn_le_one`), adjacent vertices in
  $R = \{u \in T^c : d(u) = 4,\; d_T(u) = 1\}$
  (`algebraicConnectivity_le_two_of_exists_adj_degFourOneTSet`), and vertices $x \in T$ with
  $d_R(x) = 3$ (`algebraicConnectivity_lt_two_of_exists_degIn_degFourOneTSet_eq_three`).

Throughout Sections 4–5 of the source paper, graphs have order $n$ and size $2n - 4$; this standing
size assumption is made explicit as `(hm : G.edgeFinset.card = 2 * Fintype.card V - 4)` wherever
used.

## Main declarations

- `algebraicConnectivity_le_two_of_not_isIndepSet_degThreeSet`
- `inducedEdgeCount_compl_add_three_mul_card_degThreeSet_eq`,
  `inducedEdgeCount_compl_degThreeSet_eq`, `fourteen_le_card_of_isIndepSet_degThreeSet`
- `lowTcDegSet`, `card_le_two_mul_card_degThreeSet_sub_eight`, `twenty_le_card_degThreeSet`,
  `card_degThreeSet_add_sixteen_le_three_mul_card_lowTcDegSet`, `div_three_le_card_lowTcDegSet`,
  `two_mul_inducedEdgeCount_lowTcDegSet_add_le`, `inducedEdgeCount_lowTcDegSet_le`,
  `edgeBoundaryCard_insert_neighborsIn_degThreeSet_eq`,
  `edgeBoundaryCard_insert_neighborsIn_degThreeSet_le`,
  `edgeBoundaryCard_div_card_insert_neighborsIn_degThreeSet_le_two`,
  `nonempty_inter_neighborsIn_degThreeSet_of_not_adj`,
  `algebraicConnectivity_le_two_of_isIndepSet_of_forall_degree_ne_four`
- `algebraicConnectivity_le_two_of_isIndepSet_of_card_le_nineteen`,
  `algebraicConnectivity_le_two_of_exists_degFour_two_le_degIn`,
  `thirty_two_le_card_of_forall_degFour_degIn_le_one`,
  `algebraicConnectivity_le_two_of_exists_adj_degFourOneTSet`,
  `algebraicConnectivity_lt_two_of_exists_degIn_degFourOneTSet_eq_three`

## Source correspondence

- Section 5.1 (`document.tex`, lines 418–460), Theorem 5.1:
  `algebraicConnectivity_le_two_of_not_isIndepSet_degThreeSet`.
- Section 5.2 (`document.tex`, lines 464–469), Equation (4):
  `inducedEdgeCount_compl_add_three_mul_card_degThreeSet_eq`,
  `inducedEdgeCount_compl_degThreeSet_eq`, `fourteen_le_card_of_isIndepSet_degThreeSet`.
- Section 5.2.1 (`document.tex`, lines 471–596), Theorem 5.2 and
  Observations 5.1–5.5:
  `lowTcDegSet`, `card_le_two_mul_card_degThreeSet_sub_eight`, `twenty_le_card_degThreeSet`,
  `card_degThreeSet_add_sixteen_le_three_mul_card_lowTcDegSet`, `div_three_le_card_lowTcDegSet`,
  `two_mul_inducedEdgeCount_lowTcDegSet_add_le`, `inducedEdgeCount_lowTcDegSet_le`,
  `edgeBoundaryCard_insert_neighborsIn_degThreeSet_eq`,
  `edgeBoundaryCard_insert_neighborsIn_degThreeSet_le`,
  `edgeBoundaryCard_div_card_insert_neighborsIn_degThreeSet_le_two`,
  `nonempty_inter_neighborsIn_degThreeSet_of_not_adj`,
  `algebraicConnectivity_le_two_of_isIndepSet_of_forall_degree_ne_four`.
- Section 5.2.2 (`document.tex`, lines 597–810), Lemmas 5.1–5.4 and order
  reduction $32 \le n$ (lines 706–720):
  `algebraicConnectivity_le_two_of_isIndepSet_of_card_le_nineteen`,
  `algebraicConnectivity_le_two_of_exists_degFour_two_le_degIn`,
  `thirty_two_le_card_of_forall_degFour_degIn_le_one`,
  `algebraicConnectivity_le_two_of_exists_adj_degFourOneTSet`,
  `algebraicConnectivity_lt_two_of_exists_degIn_degFourOneTSet_eq_three`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2608_09879

/-! ### 0. Shared Neighborhood-Cut and Three-Partition Helpers -/

section SharedHelpers

private lemma neighborhood_complement_degree_bound {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hn : 2 ≤ Fintype.card V)
    (hm : G.edgeFinset.card = 2 * Fintype.card V - 4) (hdeg : ∀ v : V, 3 ≤ G.degree v)
    (X : Finset V) :
    let Q := setNeighbors G X \ X
    let Y := (X ∪ Q)ᶜ
    X.card + Q.card + Y.card = Fintype.card V ∧
      Q.card ≤ edgeBoundaryCard G X ∧
      2 * inducedEdgeCount G Q + edgeBoundaryCard G X + edgeBoundaryCard G Y +
          (Q ∩ degThreeSet G).card + 8 ≤
        4 * Q.card + (degThreeSet G).card := by
  intro Q Y
  have hXQ : Disjoint X Q := Finset.disjoint_sdiff
  have hXQY : Disjoint (X ∪ Q) Y := disjoint_compl_right
  have hXY : Disjoint X Y := Disjoint.mono_left Finset.subset_union_left hXQY
  have hcard : X.card + Q.card + Y.card = Fintype.card V := by
    have hu := Finset.card_add_card_compl (X ∪ Q)
    rw [Finset.card_union_of_disjoint hXQ] at hu
    exact hu
  have hQ_le : Q.card ≤ edgeBoundaryCard G X := card_setNeighbors_sdiff_le_edgeBoundaryCard G X
  have hQc : Qᶜ = X ∪ Y := by
    ext v
    simp only [Y, Finset.mem_compl, Finset.mem_union]
    by_cases hvX : v ∈ X <;> by_cases hvQ : v ∈ Q
    · exact False.elim (Finset.disjoint_left.mp hXQ hvX hvQ)
    · simp [hvX, hvQ]
    · simp [hvX, hvQ]
    · simp [hvX, hvQ]
  have hQX : Disjoint Q X := hXQ.symm
  have hQY : Disjoint Q Y := Disjoint.mono_left Finset.subset_union_right hXQY
  have hbQ : edgeBoundaryCard G Q = edgeBoundaryCard G X + edgeBoundaryCard G Y := by
    rw [edgeBoundaryCard_def, hQc, edgeCountBetween_union_right_of_disjoint G hQX hQY hXY,
      edgeCountBetween_comm G Q X, edgeCountBetween_setNeighbors_sdiff_eq_edgeBoundaryCard G X,
      ← edgeBoundaryCard_compl_union_setNeighbors G X]
  have hsumQ :
      ∑ u ∈ Q, G.degree u =
        2 * inducedEdgeCount G Q + edgeBoundaryCard G X + edgeBoundaryCard G Y := by
    rw [sum_degree_eq_two_mul_inducedEdgeCount_add_edgeBoundaryCard G Q, hbQ]
    omega
  let QT := Q ∩ degThreeSet G
  let QTc := Q ∩ (degThreeSet G)ᶜ
  have hQT_disj : Disjoint QT QTc :=
    Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right disjoint_compl_right
  have hQT_union : QT ∪ QTc = Q := by
    ext v
    simp only [QT, QTc, Finset.mem_union, Finset.mem_inter, Finset.mem_compl]
    by_cases hvT : v ∈ degThreeSet G <;> simp [hvT]
  have hQ_card_split : QT.card + QTc.card = Q.card := by
    rw [← Finset.card_union_of_disjoint hQT_disj, hQT_union]
  have hsum_QT : ∑ u ∈ QT, G.degree u = 3 * QT.card := by
    have h3 : ∀ u ∈ QT, G.degree u = 3 := fun u hu ↦
      mem_degThreeSet.mp (Finset.mem_inter.mp hu).2
    rw [Finset.sum_congr rfl h3, Finset.sum_const, smul_eq_mul, mul_comm]
  have hge4 : ∀ u ∈ QTc, 4 ≤ G.degree u := fun u hu ↦ by
    have huTc : u ∈ (degThreeSet G)ᶜ := (Finset.mem_inter.mp hu).2
    have hne3 : G.degree u ≠ 3 := by simpa [mem_degThreeSet] using huTc
    have h3 := hdeg u
    omega
  have hsum_QTc :
      ∑ u ∈ QTc, G.degree u = (∑ u ∈ QTc, (G.degree u - 4)) + 4 * QTc.card := by
    have h4 : 4 * QTc.card = ∑ _u ∈ QTc, 4 := by simp [mul_comm]
    rw [h4, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun u hu ↦ (Nat.sub_add_cancel (hge4 u hu)).symm
  have hexcess_le : ∑ u ∈ QTc, (G.degree u - 4) ≤ (degThreeSet G).card - 8 := by
    rw [← sum_degree_sub_four_eq_card_degThreeSet_sub_eight G hn hm hdeg]
    exact Finset.sum_le_sum_of_subset Finset.inter_subset_right
  have ht8 : 8 ≤ (degThreeSet G).card := eight_le_card_degThreeSet G hn hm hdeg
  have hsumQ_split : ∑ u ∈ Q, G.degree u = ∑ u ∈ QT, G.degree u + ∑ u ∈ QTc, G.degree u := by
    rw [← hQT_union, Finset.sum_union hQT_disj]
  refine ⟨hcard, hQ_le, ?_⟩
  dsimp [QT, QTc] at *
  omega

private lemma algebraicConnectivity_le_two_of_sdiff_compl_boundary_le {V : Type*} [Fintype V]
    [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] {X : Finset V}
    (hX : X.Nonempty) (hY : (X ∪ (setNeighbors G X \ X))ᶜ.Nonempty)
    (hX_le : edgeBoundaryCard G X ≤ 2 * X.card)
    (hY_le : edgeBoundaryCard G (X ∪ (setNeighbors G X \ X))ᶜ ≤
      2 * (X ∪ (setNeighbors G X \ X))ᶜ.card) :
    G.algebraicConnectivity ≤ 2 := by
  by_contra hgt
  push Not at hgt
  have hXY : Disjoint X (X ∪ (setNeighbors G X \ X))ᶜ :=
    Disjoint.mono_left Finset.subset_union_left disjoint_compl_right
  have hpos := edgeCountBetween_pos_of_two_lt_algebraicConnectivity G hX hY hXY hX_le hY_le hgt
  rw [edgeCountBetween_compl_union_setNeighbors_eq_zero G X] at hpos
  exact Nat.lt_irrefl 0 hpos

private lemma algebraicConnectivity_le_two_of_isIndepSet_of_boundary_eq_two_mul
    {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hn : 2 ≤ Fintype.card V) (hm : G.edgeFinset.card = 2 * Fintype.card V - 4)
    (hdeg : ∀ v : V, 3 ≤ G.degree v) (hind : G.IsIndepSet (degThreeSet G : Set V))
    {X : Finset V} (hX : X.Nonempty) (hbX : edgeBoundaryCard G X = 2 * X.card)
    (hnX : 9 * X.card ≤ Fintype.card V + 7) :
    G.algebraicConnectivity ≤ 2 := by
  obtain ⟨hcard, hQ_le, hdeg_ineq⟩ := neighborhood_complement_degree_bound G hn hm hdeg X
  have heTc := card_edgeFinset_eq_inducedEdgeCount_compl_add_three_mul_card_degThreeSet G hind
  rw [hm] at heTc
  let Q := setNeighbors G X \ X
  let Y := (X ∪ Q)ᶜ
  change X.card + Q.card + Y.card = Fintype.card V at hcard
  change Q.card ≤ edgeBoundaryCard G X at hQ_le
  change 2 * inducedEdgeCount G Q + edgeBoundaryCard G X + edgeBoundaryCard G Y +
      (Q ∩ degThreeSet G).card + 8 ≤ 4 * Q.card + (degThreeSet G).card at hdeg_ineq
  have hx_pos : 0 < X.card := hX.card_pos
  have hY_pos : 0 < Y.card := by omega
  have hY_le : edgeBoundaryCard G Y ≤ 2 * Y.card := by omega
  exact algebraicConnectivity_le_two_of_sdiff_compl_boundary_le G hX
    (Finset.card_pos.mp hY_pos) (by omega) hY_le

end SharedHelpers

/-! ### 1. Non-Independent Degree-$3$ Set -/

section NotIndependent

/-- For any simple graph $G$ on $n \ge 12$ vertices with $2n - 4$ edges, if the degree-$3$ vertex
set $T = \mathrm{degThreeSet}\; G$ is not an independent set, then $a(G) \le 2$. -/
theorem algebraicConnectivity_le_two_of_not_isIndepSet_degThreeSet
    {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hn : 12 ≤ Fintype.card V) (hm : G.edgeFinset.card = 2 * Fintype.card V - 4)
    (hnot : ¬ G.IsIndepSet (degThreeSet G : Set V)) :
    G.algebraicConnectivity ≤ 2 := by
  classical
  by_cases hmin : ∃ v : V, G.degree v ≤ 2
  · exact algebraicConnectivity_le_two_of_exists_degree_le_two G (by omega) hm hmin
  push Not at hmin
  rw [G.isIndepSet_iff, Set.Pairwise] at hnot
  push Not at hnot
  obtain ⟨x₁, hx₁T, x₂, hx₂T, hx₁₂, hadj⟩ := hnot
  rw [Finset.mem_coe] at hx₁T hx₂T
  let X : Finset V := {x₁, x₂}
  have hX_card : X.card = 2 := Finset.card_pair hx₁₂
  have hX_ne : X.Nonempty := ⟨x₁, by simp [X]⟩
  have heX : inducedEdgeCount G X = 1 := by
    have hsum := sum_degIn_self_eq_two_mul_inducedEdgeCount G X
    have hd1 : degIn G X x₁ = 1 := by
      simp [X, degIn_def, neighborsIn_def, Finset.filter_insert, Finset.filter_singleton, hadj]
    have hd2 : degIn G X x₂ = 1 := by
      simp [X, degIn_def, neighborsIn_def, Finset.filter_insert, Finset.filter_singleton, hadj.symm]
    rw [Finset.sum_pair hx₁₂, hd1, hd2] at hsum
    omega
  have hbX : edgeBoundaryCard G X = 4 := by
    have hsum := sum_degree_eq_two_mul_inducedEdgeCount_add_edgeBoundaryCard G X
    rw [Finset.sum_pair hx₁₂, mem_degThreeSet.mp hx₁T, mem_degThreeSet.mp hx₂T, heX] at hsum
    omega
  obtain ⟨hcard, hQ_le, hdeg_ineq⟩ :=
    neighborhood_complement_degree_bound G (by omega) hm hmin X
  let Q := setNeighbors G X \ X
  let Y := (X ∪ Q)ᶜ
  change X.card + Q.card + Y.card = Fintype.card V at hcard
  change Q.card ≤ edgeBoundaryCard G X at hQ_le
  change 2 * inducedEdgeCount G Q + edgeBoundaryCard G X + edgeBoundaryCard G Y +
      (Q ∩ degThreeSet G).card + 8 ≤ 4 * Q.card + (degThreeSet G).card at hdeg_ineq
  have hQT_union_inter := Finset.card_union_add_card_inter Q (degThreeSet G)
  have hQT_le_univ : (Q ∪ degThreeSet G).card ≤ Fintype.card V := Finset.card_le_univ _
  have hY_pos : 0 < Y.card := by omega
  have hY_le : edgeBoundaryCard G Y ≤ 2 * Y.card := by omega
  exact algebraicConnectivity_le_two_of_sdiff_compl_boundary_le G hX_ne
    (Finset.card_pos.mp hY_pos) (by omega) hY_le

end NotIndependent

/-! ### 2. Independent Degree-$3$ Set: Edge Identity and Order Lower Bound -/

section IndependentSetup

/-- Additive form of the induced-edge count on $T^c$ when $T = \mathrm{degThreeSet}\; G$ is an
independent set in a graph with $2n - 4$ edges: $e(T^c) + 3 |T| = 2n - 4$. -/
theorem inducedEdgeCount_compl_add_three_mul_card_degThreeSet_eq
    {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hm : G.edgeFinset.card = 2 * Fintype.card V - 4)
    (hind : G.IsIndepSet (degThreeSet G : Set V)) :
    inducedEdgeCount G (degThreeSet G)ᶜ + 3 * (degThreeSet G).card =
      2 * Fintype.card V - 4 := by
  have h := card_edgeFinset_eq_inducedEdgeCount_compl_add_three_mul_card_degThreeSet G hind
  omega

/-- For a graph $G$ on $n$ vertices with $2n - 4$ edges whose degree-$3$ vertex set $T$ is
independent, the number of edges induced by $T^c$ satisfies $e(T^c) = 2n - 4 - 3 |T|$ (with
$3 |T| \le 2n - 4$ holding automatically from $e(T^c) + 3 |T| = 2n - 4$). -/
theorem inducedEdgeCount_compl_degThreeSet_eq
    {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hm : G.edgeFinset.card = 2 * Fintype.card V - 4)
    (hind : G.IsIndepSet (degThreeSet G : Set V)) :
    inducedEdgeCount G (degThreeSet G)ᶜ =
      2 * Fintype.card V - 4 - 3 * (degThreeSet G).card := by
  have h := inducedEdgeCount_compl_add_three_mul_card_degThreeSet_eq G hm hind
  omega

/-- Every graph on $n \ge 2$ vertices with $2n - 4$ edges, minimum degree at least $3$, and an
independent degree-$3$ vertex set $T$ has at least $14$ vertices. -/
theorem fourteen_le_card_of_isIndepSet_degThreeSet
    {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hn : 2 ≤ Fintype.card V) (hm : G.edgeFinset.card = 2 * Fintype.card V - 4)
    (hdeg : ∀ v : V, 3 ≤ G.degree v) (hind : G.IsIndepSet (degThreeSet G : Set V)) :
    14 ≤ Fintype.card V := by
  classical
  have ht := eight_le_card_degThreeSet G hn hm hdeg
  have he := inducedEdgeCount_compl_add_three_mul_card_degThreeSet_eq G hm hind
  omega

end IndependentSetup

/-! ### 3. Independent Degree-$3$ Set with No Degree-$4$ Vertex -/

section NoDegFour

/-- The subset $S = \{u \in T^c : d_{T^c}(u) \le 2\}$ of vertices outside `degThreeSet G` having
at most two neighbors in `(degThreeSet G)ᶜ`. -/
def lowTcDegSet {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : Finset V :=
  (degThreeSet G)ᶜ.filter fun u ↦ degIn G (degThreeSet G)ᶜ u ≤ 2

/-- Definitional unfolding of `lowTcDegSet`. -/
lemma lowTcDegSet_def {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    lowTcDegSet G = (degThreeSet G)ᶜ.filter fun u ↦ degIn G (degThreeSet G)ᶜ u ≤ 2 :=
  rfl

/-- Membership in `lowTcDegSet G`. -/
@[simp, grind =]
lemma mem_lowTcDegSet {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {u : V} :
    u ∈ lowTcDegSet G ↔ G.degree u ≠ 3 ∧ degIn G (degThreeSet G)ᶜ u ≤ 2 := by
  simp [lowTcDegSet]

/-- `lowTcDegSet G` is contained in `(degThreeSet G)ᶜ`. -/
lemma lowTcDegSet_subset_compl_degThreeSet {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    lowTcDegSet G ⊆ (degThreeSet G)ᶜ :=
  Finset.filter_subset _ _

/-- In any graph on $n \ge 2$ vertices with $2n - 4$ edges, minimum degree at least $3$, and no
vertex of degree $4$, the order satisfies $n \le 2 |T| - 8$. -/
theorem card_le_two_mul_card_degThreeSet_sub_eight
    {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hn : 2 ≤ Fintype.card V) (hm : G.edgeFinset.card = 2 * Fintype.card V - 4)
    (hdeg : ∀ v : V, 3 ≤ G.degree v) (hno4 : ∀ v : V, G.degree v ≠ 4) :
    Fintype.card V ≤ 2 * (degThreeSet G).card - 8 := by
  classical
  have hexcess := sum_degree_sub_four_eq_card_degThreeSet_sub_eight G hn hm hdeg
  have hone : ∀ u ∈ (degThreeSet G)ᶜ, 1 ≤ G.degree u - 4 := fun u hu ↦ by
    have hne3 : G.degree u ≠ 3 := by simpa [mem_degThreeSet] using hu
    have hne4 := hno4 u
    have h3 := hdeg u
    omega
  have hTc_le : (degThreeSet G)ᶜ.card ≤ ∑ u ∈ (degThreeSet G)ᶜ, (G.degree u - 4) := by
    calc
      (degThreeSet G)ᶜ.card = ∑ _u ∈ (degThreeSet G)ᶜ, 1 := by simp
      _ ≤ ∑ u ∈ (degThreeSet G)ᶜ, (G.degree u - 4) := Finset.sum_le_sum hone
  have hcard := Finset.card_add_card_compl (degThreeSet G)
  have ht8 := eight_le_card_degThreeSet G hn hm hdeg
  omega

/-- If $G$ has $n \ge 2$ vertices, $2n - 4$ edges, minimum degree at least $3$, an independent
degree-$3$ vertex set $T$, and no degree-$4$ vertex, then $20 \le |T|$. -/
theorem twenty_le_card_degThreeSet
    {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hn : 2 ≤ Fintype.card V) (hm : G.edgeFinset.card = 2 * Fintype.card V - 4)
    (hdeg : ∀ v : V, 3 ≤ G.degree v) (hind : G.IsIndepSet (degThreeSet G : Set V))
    (hno4 : ∀ v : V, G.degree v ≠ 4) :
    20 ≤ (degThreeSet G).card := by
  classical
  have hn_le := card_le_two_mul_card_degThreeSet_sub_eight G hn hm hdeg hno4
  have he := inducedEdgeCount_compl_add_three_mul_card_degThreeSet_eq G hm hind
  omega

/-- Division-free lower bound $|T| + 16 \le 3 |S|$ on $S = \mathrm{lowTcDegSet}\; G$ when $T$ is
independent and $G$ has $2n - 4$ edges, minimum degree at least $3$, and no degree-$4$ vertex. -/
theorem card_degThreeSet_add_sixteen_le_three_mul_card_lowTcDegSet
    {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hn : 2 ≤ Fintype.card V) (hm : G.edgeFinset.card = 2 * Fintype.card V - 4)
    (hdeg : ∀ v : V, 3 ≤ G.degree v) (hind : G.IsIndepSet (degThreeSet G : Set V))
    (hno4 : ∀ v : V, G.degree v ≠ 4) :
    (degThreeSet G).card + 16 ≤ 3 * (lowTcDegSet G).card := by
  let Tc := (degThreeSet G)ᶜ
  let S := lowTcDegSet G
  have hsub : S ⊆ Tc := lowTcDegSet_subset_compl_degThreeSet G
  have h2e := sum_degIn_self_eq_two_mul_inducedEdgeCount G Tc
  have hsplit := Finset.sum_sdiff hsub (f := fun u ↦ degIn G Tc u)
  have hge3 : ∀ u ∈ Tc \ S, 3 ≤ degIn G Tc u := fun u hu ↦ by
    rw [Finset.mem_sdiff] at hu
    have hnot : ¬ (G.degree u ≠ 3 ∧ degIn G Tc u ≤ 2) := by
      simpa [S, Tc, mem_lowTcDegSet] using hu.2
    have hne3 : G.degree u ≠ 3 := by simpa [Tc, mem_degThreeSet] using hu.1
    omega
  have hsum_sdiff : 3 * (Tc \ S).card ≤ ∑ u ∈ Tc \ S, degIn G Tc u := by
    calc
      3 * (Tc \ S).card = ∑ _u ∈ Tc \ S, 3 := by simp [mul_comm]
      _ ≤ ∑ u ∈ Tc \ S, degIn G Tc u := Finset.sum_le_sum hge3
  have hcard_sdiff : (Tc \ S).card + S.card = Tc.card := Finset.card_sdiff_add_card_eq_card hsub
  have hcard_T := Finset.card_add_card_compl (degThreeSet G)
  have he := inducedEdgeCount_compl_add_three_mul_card_degThreeSet_eq G hm hind
  have hn_le := card_le_two_mul_card_degThreeSet_sub_eight G hn hm hdeg hno4
  have ht20 := twenty_le_card_degThreeSet G hn hm hdeg hind hno4
  dsimp [S, Tc] at *
  omega

/-- Real-valued lower bound $(|T| + 16) / 3 \le |S|$ on $S = \mathrm{lowTcDegSet}\; G$. -/
theorem div_three_le_card_lowTcDegSet
    {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hn : 2 ≤ Fintype.card V) (hm : G.edgeFinset.card = 2 * Fintype.card V - 4)
    (hdeg : ∀ v : V, 3 ≤ G.degree v) (hind : G.IsIndepSet (degThreeSet G : Set V))
    (hno4 : ∀ v : V, G.degree v ≠ 4) :
    ((degThreeSet G).card + 16 : ℝ) / 3 ≤ ((lowTcDegSet G).card : ℝ) := by
  have hnat := card_degThreeSet_add_sixteen_le_three_mul_card_lowTcDegSet G hn hm hdeg hind hno4
  have hreal : ((degThreeSet G).card : ℝ) + 16 ≤ 3 * ((lowTcDegSet G).card : ℝ) := by
    exact_mod_cast hnat
  linarith

/-- Division-free upper bound $2 e(S) + 3 |T| + 8 \le n + 3 |S|$ on induced edges in
$S = \mathrm{lowTcDegSet}\; G$ when $n \ge 2$, $|E(G)| = 2n - 4$, and $T$ is independent. -/
theorem two_mul_inducedEdgeCount_lowTcDegSet_add_le
    {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hn : 2 ≤ Fintype.card V) (hm : G.edgeFinset.card = 2 * Fintype.card V - 4)
    (hind : G.IsIndepSet (degThreeSet G : Set V)) :
    2 * inducedEdgeCount G (lowTcDegSet G) + 3 * (degThreeSet G).card + 8 ≤
      Fintype.card V + 3 * (lowTcDegSet G).card := by
  let Tc := (degThreeSet G)ᶜ
  let S := lowTcDegSet G
  have hsub : S ⊆ Tc := lowTcDegSet_subset_compl_degThreeSet G
  have h2eS : 2 * inducedEdgeCount G S ≤ ∑ u ∈ S, degIn G Tc u := by
    rw [← sum_degIn_self_eq_two_mul_inducedEdgeCount G S]
    exact Finset.sum_le_sum fun u _ ↦ degIn_mono hsub u
  have h2eTc := sum_degIn_self_eq_two_mul_inducedEdgeCount G Tc
  have hsplit := Finset.sum_sdiff hsub (f := fun u ↦ degIn G Tc u)
  have hge3 : ∀ u ∈ Tc \ S, 3 ≤ degIn G Tc u := fun u hu ↦ by
    rw [Finset.mem_sdiff] at hu
    have hnot : ¬ (G.degree u ≠ 3 ∧ degIn G Tc u ≤ 2) := by
      simpa [S, Tc, mem_lowTcDegSet] using hu.2
    have hne3 : G.degree u ≠ 3 := by simpa [Tc, mem_degThreeSet] using hu.1
    omega
  have hsum_sdiff : 3 * (Tc \ S).card ≤ ∑ u ∈ Tc \ S, degIn G Tc u := by
    calc
      3 * (Tc \ S).card = ∑ _u ∈ Tc \ S, 3 := by simp [mul_comm]
      _ ≤ ∑ u ∈ Tc \ S, degIn G Tc u := Finset.sum_le_sum hge3
  have hcard_sdiff : (Tc \ S).card + S.card = Tc.card := Finset.card_sdiff_add_card_eq_card hsub
  have hcard_T := Finset.card_add_card_compl (degThreeSet G)
  have he := inducedEdgeCount_compl_add_three_mul_card_degThreeSet_eq G hm hind
  dsimp [S, Tc] at *
  omega

/-- Real-valued upper bound $e(S) \le (n + 3 |S| - 3 |T| - 8) / 2$ on induced edges in
$S = \mathrm{lowTcDegSet}\; G$. -/
theorem inducedEdgeCount_lowTcDegSet_le
    {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hn : 2 ≤ Fintype.card V) (hm : G.edgeFinset.card = 2 * Fintype.card V - 4)
    (hind : G.IsIndepSet (degThreeSet G : Set V)) :
    (inducedEdgeCount G (lowTcDegSet G) : ℝ) ≤
      ((Fintype.card V : ℝ) + 3 * (lowTcDegSet G).card - 3 * (degThreeSet G).card - 8) / 2 := by
  have hnat := two_mul_inducedEdgeCount_lowTcDegSet_add_le G hn hm hind
  have hreal :
      2 * (inducedEdgeCount G (lowTcDegSet G) : ℝ) + 3 * (degThreeSet G).card + 8 ≤
        (Fintype.card V : ℝ) + 3 * (lowTcDegSet G).card := by
    exact_mod_cast hnat
  linarith

/-- Exact boundary size $|\partial (\{u\} \cup N_T(u))| = 2 d_T(u) + d_{T^c}(u)$ for any vertex
$u$ when $T = \mathrm{degThreeSet}\; G$ is an independent set. -/
theorem edgeBoundaryCard_insert_neighborsIn_degThreeSet_eq
    {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hind : G.IsIndepSet (degThreeSet G : Set V)) (u : V) :
    edgeBoundaryCard G (insert u (neighborsIn G (degThreeSet G) u)) =
      2 * degIn G (degThreeSet G) u + degIn G (degThreeSet G)ᶜ u := by
  let N := neighborsIn G (degThreeSet G) u
  let Xu := insert u N
  have huN : u ∉ N := notMem_neighborsIn_self G (degThreeSet G) u
  have hsum_in := sum_degIn_self_eq_two_mul_inducedEdgeCount G Xu
  have hdeg_u : degIn G Xu u = degIn G (degThreeSet G) u := by
    have hset : neighborsIn G Xu u = N := by
      ext w
      simp only [Xu, N, mem_neighborsIn, Finset.mem_insert]
      refine ⟨?_, fun ⟨hwT, hadj⟩ ↦ ⟨Or.inr ⟨hwT, hadj⟩, hadj⟩⟩
      rintro ⟨rfl | ⟨hwT, _⟩, hadj⟩
      · exact False.elim (G.ne_of_adj hadj rfl)
      · exact ⟨hwT, hadj⟩
    rw [degIn_def, hset, ← degIn_def]
  have hdeg_w : ∀ w ∈ N, degIn G Xu w = 1 := fun w hw ↦ by
    obtain ⟨hwT, hadj_uw⟩ := mem_neighborsIn.mp hw
    have hset : neighborsIn G Xu w = {u} := by
      ext z
      simp only [Xu, N, mem_neighborsIn, Finset.mem_insert, Finset.mem_singleton]
      refine ⟨?_, fun h ↦ by subst h; exact ⟨Or.inl rfl, hadj_uw.symm⟩⟩
      rintro ⟨rfl | ⟨hzT, _⟩, hadj_wz⟩
      · rfl
      · exact False.elim (hind hwT hzT hadj_wz.ne hadj_wz)
    rw [degIn_def, hset, Finset.card_singleton]
  rw [Finset.sum_insert huN, hdeg_u, Finset.sum_congr rfl hdeg_w, Finset.sum_const, smul_eq_mul,
    mul_one, ← degIn_def] at hsum_in
  have hsum_deg := sum_degree_eq_two_mul_inducedEdgeCount_add_edgeBoundaryCard G Xu
  have hN_deg : ∑ w ∈ N, G.degree w = 3 * degIn G (degThreeSet G) u := by
    have h3 : ∀ w ∈ N, G.degree w = 3 := fun w hw ↦ mem_degThreeSet.mp (mem_neighborsIn.mp hw).1
    rw [Finset.sum_congr rfl h3, Finset.sum_const, smul_eq_mul, mul_comm, ← degIn_def]
  rw [Finset.sum_insert huN, hN_deg, ← degIn_add_degIn_compl G (degThreeSet G) u] at hsum_deg
  dsimp [Xu, N] at *
  omega

/-- Division-free edge-expansion bound $|\partial X_u| \le 2 |X_u|$ for $X_u = \{u\} \cup N_T(u)$
whenever $u \in \mathrm{lowTcDegSet}\; G$ and $T$ is independent. -/
theorem edgeBoundaryCard_insert_neighborsIn_degThreeSet_le
    {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hind : G.IsIndepSet (degThreeSet G : Set V)) {u : V} (hu : u ∈ lowTcDegSet G) :
    edgeBoundaryCard G (insert u (neighborsIn G (degThreeSet G) u)) ≤
      2 * (insert u (neighborsIn G (degThreeSet G) u)).card := by
  have hu2 : degIn G (degThreeSet G)ᶜ u ≤ 2 := (mem_lowTcDegSet.mp hu).2
  have hb := edgeBoundaryCard_insert_neighborsIn_degThreeSet_eq G hind u
  have hcard :
      (insert u (neighborsIn G (degThreeSet G) u)).card = 1 + degIn G (degThreeSet G) u := by
    rw [Finset.card_insert_of_notMem (notMem_neighborsIn_self G (degThreeSet G) u), ← degIn_def,
      add_comm]
  omega

/-- Ratio form $|\partial X_u| / |X_u| \le 2$ for $X_u = \{u\} \cup N_T(u)$ whenever
$u \in \mathrm{lowTcDegSet}\; G$ and $T$ is independent. -/
theorem edgeBoundaryCard_div_card_insert_neighborsIn_degThreeSet_le_two
    {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hind : G.IsIndepSet (degThreeSet G : Set V)) {u : V} (hu : u ∈ lowTcDegSet G) :
    (edgeBoundaryCard G (insert u (neighborsIn G (degThreeSet G) u)) : ℝ) /
        ((insert u (neighborsIn G (degThreeSet G) u)).card : ℝ) ≤ 2 := by
  let Xu := insert u (neighborsIn G (degThreeSet G) u)
  have hpos : (0 : ℝ) < (Xu.card : ℝ) :=
    Nat.cast_pos.mpr (Finset.insert_nonempty u _).card_pos
  rw [div_le_iff₀ hpos]
  exact_mod_cast edgeBoundaryCard_insert_neighborsIn_degThreeSet_le G hind hu

/-- When $T$ is independent and $2 < a(G)$, any two distinct non-adjacent vertices
$u_1, u_2 \in \mathrm{lowTcDegSet}\; G$ share at least one common neighbor in $T$. -/
theorem nonempty_inter_neighborsIn_degThreeSet_of_not_adj
    {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hind : G.IsIndepSet (degThreeSet G : Set V)) (ha : 2 < G.algebraicConnectivity)
    {u₁ u₂ : V} (hu₁ : u₁ ∈ lowTcDegSet G) (hu₂ : u₂ ∈ lowTcDegSet G)
    (hne : u₁ ≠ u₂) (hnadj : ¬ G.Adj u₁ u₂) :
    (neighborsIn G (degThreeSet G) u₁ ∩ neighborsIn G (degThreeSet G) u₂).Nonempty := by
  by_contra hempty
  rw [Finset.not_nonempty_iff_eq_empty] at hempty
  let N₁ := neighborsIn G (degThreeSet G) u₁
  let N₂ := neighborsIn G (degThreeSet G) u₂
  let X₁ := insert u₁ N₁
  let X₂ := insert u₂ N₂
  have hu₁_notT : u₁ ∉ degThreeSet G :=
    Finset.mem_compl.mp (lowTcDegSet_subset_compl_degThreeSet G hu₁)
  have hu₂_notT : u₂ ∉ degThreeSet G :=
    Finset.mem_compl.mp (lowTcDegSet_subset_compl_degThreeSet G hu₂)
  have hdisj_N : Disjoint N₁ N₂ := Finset.disjoint_iff_inter_eq_empty.mpr hempty
  have hdisj : Disjoint X₁ X₂ := by
    rw [Finset.disjoint_left]
    intro z hz₁ hz₂
    simp only [X₁, X₂, Finset.mem_insert] at hz₁ hz₂
    rcases hz₁ with rfl | hz₁N <;> rcases hz₂ with h_eq | hz₂N
    · exact hne h_eq
    · exact hu₁_notT (neighborsIn_subset G (degThreeSet G) u₂ hz₂N)
    · subst h_eq; exact hu₂_notT (neighborsIn_subset G (degThreeSet G) u₁ hz₁N)
    · exact Finset.disjoint_left.mp hdisj_N hz₁N hz₂N
  have hpos := edgeCountBetween_pos_of_two_lt_algebraicConnectivity G
    (Finset.insert_nonempty u₁ N₁) (Finset.insert_nonempty u₂ N₂) hdisj
    (edgeBoundaryCard_insert_neighborsIn_degThreeSet_le G hind hu₁)
    (edgeBoundaryCard_insert_neighborsIn_degThreeSet_le G hind hu₂) ha
  obtain ⟨a, haX₁, b, hbX₂, hadj⟩ := edgeCountBetween_pos_iff.mp hpos
  rw [Finset.mem_insert] at haX₁ hbX₂
  rcases haX₁ with rfl | haN₁ <;> rcases hbX₂ with rfl | hbN₂
  · exact hnadj hadj
  · have hbN₁ : b ∈ N₁ := mem_neighborsIn.mpr ⟨(mem_neighborsIn.mp hbN₂).1, hadj⟩
    exact Finset.disjoint_left.mp hdisj_N hbN₁ hbN₂
  · have haN₂ : a ∈ N₂ := mem_neighborsIn.mpr ⟨(mem_neighborsIn.mp haN₁).1, hadj.symm⟩
    exact Finset.disjoint_left.mp hdisj_N haN₁ haN₂
  · exact hind (mem_neighborsIn.mp haN₁).1 (mem_neighborsIn.mp hbN₂).1 hadj.ne hadj

/-- For any simple graph $G$ on $n \ge 14$ vertices with $2n - 4$ edges, if
$T = \mathrm{degThreeSet}\; G$ is an independent set and $G$ has no vertex of degree $4$, then
$a(G) \le 2$. -/
theorem algebraicConnectivity_le_two_of_isIndepSet_of_forall_degree_ne_four
    {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hn : 14 ≤ Fintype.card V) (hm : G.edgeFinset.card = 2 * Fintype.card V - 4)
    (hind : G.IsIndepSet (degThreeSet G : Set V)) (hno4 : ∀ v : V, G.degree v ≠ 4) :
    G.algebraicConnectivity ≤ 2 := by
  classical
  by_cases hmin : ∃ v : V, G.degree v ≤ 2
  · exact algebraicConnectivity_le_two_of_exists_degree_le_two G (by omega) hm hmin
  push Not at hmin
  by_contra hgt
  push Not at hgt
  let T := degThreeSet G
  let S := lowTcDegSet G
  have hn_le := card_le_two_mul_card_degThreeSet_sub_eight G (by omega) hm hmin hno4
  have ht20 := twenty_le_card_degThreeSet G (by omega) hm hmin hind hno4
  have hs_lb := card_degThreeSet_add_sixteen_le_three_mul_card_lowTcDegSet G (by omega) hm hmin
    hind hno4
  have heS_ub := two_mul_inducedEdgeCount_lowTcDegSet_add_le G (by omega) hm hind
  let A := S.offDiag.filter fun uv ↦ G.Adj uv.1 uv.2
  let B := S.offDiag.filter fun uv ↦ ¬ G.Adj uv.1 uv.2
  have hAB : A.card + B.card = S.card * S.card - S.card := by
    have hdisjAB : Disjoint A B := by
      rw [Finset.disjoint_left]
      intro uv huvA huvB
      exact (Finset.mem_filter.mp huvB).2 (Finset.mem_filter.mp huvA).2
    have hunionAB : A ∪ B = S.offDiag := by
      ext uv
      simp only [A, B, Finset.mem_union, Finset.mem_filter]
      by_cases hadj : G.Adj uv.1 uv.2 <;> simp [hadj]
    rw [← Finset.card_union_of_disjoint hdisjAB, hunionAB, Finset.offDiag_card]
  have hA_card : A.card = 2 * inducedEdgeCount G S := by
    have hset : A = (S ×ˢ S).filter fun uv ↦ G.Adj uv.1 uv.2 := by
      ext ⟨u₁, u₂⟩
      simp only [A, Finset.mem_filter, Finset.mem_offDiag, Finset.mem_product]
      exact ⟨fun ⟨⟨h1, h2, _⟩, hadj⟩ ↦ ⟨⟨h1, h2⟩, hadj⟩,
        fun ⟨⟨h1, h2⟩, hadj⟩ ↦ ⟨⟨h1, h2, hadj.ne⟩, hadj⟩⟩
    rw [hset, Finset.card_filter, Finset.sum_product,
      ← sum_degIn_self_eq_two_mul_inducedEdgeCount G S]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [degIn_def, neighborsIn_def, Finset.card_filter]
  have hB_sub : B ⊆ T.biUnion fun x ↦ (neighborsIn G S x).offDiag := by
    intro ⟨u₁, u₂⟩ huv
    simp only [B, Finset.mem_filter, Finset.mem_offDiag] at huv
    obtain ⟨⟨hu₁, hu₂, hne⟩, hnadj⟩ := huv
    obtain ⟨x, hx⟩ :=
      nonempty_inter_neighborsIn_degThreeSet_of_not_adj G hind hgt hu₁ hu₂ hne hnadj
    rw [Finset.mem_inter, mem_neighborsIn, mem_neighborsIn] at hx
    rw [Finset.mem_biUnion]
    exact ⟨x, hx.1.1, Finset.mem_offDiag.mpr ⟨mem_neighborsIn.mpr ⟨hu₁, hx.1.2.symm⟩,
      mem_neighborsIn.mpr ⟨hu₂, hx.2.2.symm⟩, hne⟩⟩
  have hB_card : B.card ≤ 6 * T.card := by
    calc
      B.card ≤ (T.biUnion fun x ↦ (neighborsIn G S x).offDiag).card := Finset.card_le_card hB_sub
      _ ≤ ∑ x ∈ T, (neighborsIn G S x).offDiag.card := Finset.card_biUnion_le
      _ ≤ ∑ _x ∈ T, 6 := Finset.sum_le_sum fun x hx ↦ by
        have hd : (neighborsIn G S x).card ≤ 3 := by
          have hle := degIn_le_degree G S x
          rw [degIn_def, mem_degThreeSet.mp hx] at hle
          exact hle
        rcases (by omega : (neighborsIn G S x).card = 0 ∨ (neighborsIn G S x).card = 1 ∨
            (neighborsIn G S x).card = 2 ∨ (neighborsIn G S x).card = 3) with h | h | h | h <;>
          simp [Finset.offDiag_card, h]
      _ = 6 * T.card := by simp [mul_comm]
  let s : ℤ := (S.card : ℤ)
  let t : ℤ := (T.card : ℤ)
  let n : ℤ := (Fintype.card V : ℤ)
  let eS : ℤ := (inducedEdgeCount G S : ℤ)
  have hs_pairs : s * s - s ≤ 2 * eS + 6 * t := by
    have hnat : S.card * S.card ≤ S.card + 2 * inducedEdgeCount G S + 6 * T.card := by omega
    have hint : s * s ≤ s + 2 * eS + 6 * t := by dsimp [s, t, eS]; exact_mod_cast hnat
    linarith
  have heS_int : 2 * eS + 3 * t + 8 ≤ n + 3 * s := by
    dsimp [s, t, n, eS, S, T]; exact_mod_cast heS_ub
  have hn_int : n + 8 ≤ 2 * t := by
    have hnat : Fintype.card V + 8 ≤ 2 * T.card := by dsimp [T]; omega
    dsimp [n, t]; exact_mod_cast hnat
  have ht_int : 20 ≤ t := by dsimp [t, T]; exact_mod_cast ht20
  have hs_int : t + 16 ≤ 3 * s := by dsimp [s, t, S, T]; exact_mod_cast hs_lb
  have hprod_nn : 0 ≤ (3 * s - t - 16) * (3 * s + t + 4) :=
    mul_nonneg (by linarith) (by linarith)
  nlinarith [sq_nonneg (2 * t - 25), hprod_nn]

end NoDegFour

/-! ### 4. Independent Degree-$3$ Set with a Degree-$4$ Vertex -/

section HasDegFour

private lemma small_order_trial_vector_bound {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hind : G.IsIndepSet (degThreeSet G : Set V))
    {v : V} (hvTc : v ∈ (degThreeSet G)ᶜ) (hv4 : G.degree v = 4)
    (hk_ge : 3 ≤ degIn G (degThreeSet G) v) :
    let n : ℝ := (Fintype.card V : ℝ)
    let t : ℝ := ((degThreeSet G).card : ℝ)
    let k : ℝ := (degIn G (degThreeSet G) v : ℝ)
    (0 ≤ 2 * (8 * k * t - 16 * k ^ 2 - 32 * k + 8 * k * n + 8 * t - 16 + n * t + 16 * n - t ^ 2) -
        n * (3 * t + 64)) →
      G.algebraicConnectivity ≤ 2 := by
  intro n t k hpoly
  let T := degThreeSet G
  let A := neighborsIn G T v
  let B := T \ A
  let D := Tᶜ.erase v
  have hA_sub : A ⊆ T := neighborsIn_subset G T v
  have hAB_disj : Disjoint A B := disjoint_sdiff_self_right
  have hAB_union : A ∪ B = T := Finset.union_sdiff_of_subset hA_sub
  have hv_notT : v ∉ T := Finset.mem_compl.mp hvTc
  let x : V → ℝ := fun w ↦ if w ∈ A then 3 else if w ∈ B then -1 else if w = v then 4 else 0
  have hxA : ∀ w ∈ A, x w = 3 := fun w hw ↦ by simp [x, hw]
  have hxB : ∀ w ∈ B, x w = -1 := fun w hw ↦ by
    have hwA : w ∉ A := Finset.disjoint_left.mp hAB_disj.symm hw
    simp [x, hwA, hw]
  have hxv : x v = 4 := by
    have hvA : v ∉ A := fun h ↦ hv_notT (hA_sub h)
    have hvB : v ∉ B := fun h ↦ hv_notT (Finset.sdiff_subset h)
    simp [x, hvA, hvB]
  have hxD : ∀ w ∈ D, x w = 0 := fun w hw ↦ by
    rw [Finset.mem_erase] at hw
    have hw_notT : w ∉ T := Finset.mem_compl.mp hw.2
    have hwA : w ∉ A := fun h ↦ hw_notT (hA_sub h)
    have hwB : w ∉ B := fun h ↦ hw_notT (Finset.sdiff_subset h)
    simp [x, hwA, hwB, hw.1]
  have hA_ne : A.Nonempty := Finset.card_pos.mp (by rw [degIn_def] at hk_ge; dsimp [A, T]; omega)
  obtain ⟨a₀, ha₀⟩ := hA_ne
  have hnc : ∃ a b : V, x a ≠ x b := ⟨v, a₀, by rw [hxv, hxA a₀ ha₀]; norm_num⟩
  have hsplit_V : ∀ f : V → ℝ,
      ∑ w : V, f w = (∑ w ∈ A, f w) + (∑ w ∈ B, f w) + f v + ∑ w ∈ D, f w := fun f ↦ by
    have hT_sum : ∑ w ∈ T, f w = (∑ w ∈ A, f w) + ∑ w ∈ B, f w := by
      rw [← Finset.sum_union hAB_disj, hAB_union]
    rw [← Finset.sum_add_sum_compl T, hT_sum, ← Finset.add_sum_erase Tᶜ f hvTc]
    ring
  have hB_card : (B.card : ℝ) = t - k := by
    have hnat : A.card + B.card = T.card := by
      rw [← Finset.card_union_of_disjoint hAB_disj, hAB_union]
    have hreal : k + (B.card : ℝ) = t := by
      dsimp [k, t]; rw [degIn_def]; exact_mod_cast hnat
    linarith
  have hsum_x : ∑ w : V, x w = 4 * k - t + 4 := by
    rw [hsplit_V x, Finset.sum_congr rfl hxA, Finset.sum_congr rfl hxB, hxv,
      Finset.sum_congr rfl hxD]
    simp only [Finset.sum_const, nsmul_eq_mul, mul_zero]
    change (A.card : ℝ) * 3 + (B.card : ℝ) * (-1) + 4 + 0 = 4 * k - t + 4
    have hAc : (A.card : ℝ) = k := by dsimp [k, A]; rw [degIn_def]
    rw [hAc, hB_card]
    ring
  have hsum_x_sq : ∑ w : V, x w ^ 2 = 8 * k + t + 16 := by
    rw [hsplit_V fun w ↦ x w ^ 2]
    have hsA : ∑ w ∈ A, x w ^ 2 = ∑ _w ∈ A, (3 : ℝ) ^ 2 :=
      Finset.sum_congr rfl fun w hw ↦ by rw [hxA w hw]
    have hsB : ∑ w ∈ B, x w ^ 2 = ∑ _w ∈ B, (-1 : ℝ) ^ 2 :=
      Finset.sum_congr rfl fun w hw ↦ by rw [hxB w hw]
    have hsD : ∑ w ∈ D, x w ^ 2 = ∑ _w ∈ D, (0 : ℝ) ^ 2 :=
      Finset.sum_congr rfl fun w hw ↦ by rw [hxD w hw]
    rw [hsA, hsB, hxv, hsD]
    simp only [Finset.sum_const, nsmul_eq_mul]
    change (A.card : ℝ) * 3 ^ 2 + (B.card : ℝ) * (-1) ^ 2 + 4 ^ 2 + (D.card : ℝ) * 0 ^ 2 = _
    have hAc : (A.card : ℝ) = k := by dsimp [k, A]; rw [degIn_def]
    rw [hAc, hB_card]
    ring
  have hall_pairs :
      ∑ e ∈ Finset.univ.filter (fun e : Sym2 V ↦ ¬ e.IsDiag), sym2SqDiff x e =
        8 * k * t - 16 * k ^ 2 - 32 * k + 8 * k * n + 8 * t - 16 + n * t + 16 * n - t ^ 2 := by
    rw [sum_filter_not_isDiag_sym2SqDiff_eq]
    have hexp :
        ∑ a : V, ∑ b : V, (x a - x b) ^ 2 =
          2 * n * (∑ a : V, x a ^ 2) - 2 * (∑ a : V, x a) ^ 2 := by
      have hdiff : ∀ a b : V, (x a - x b) ^ 2 = x a ^ 2 - 2 * (x a * x b) + x b ^ 2 :=
        fun a b ↦ by ring
      simp_rw [hdiff, Finset.sum_add_distrib, Finset.sum_sub_distrib]
      have h1 : ∑ a : V, ∑ _b : V, x a ^ 2 = n * ∑ a : V, x a ^ 2 := by
        simp [n, Finset.sum_const, nsmul_eq_mul, Finset.mul_sum]
      have h2 : ∑ a : V, ∑ b : V, 2 * (x a * x b) = 2 * (∑ a : V, x a) ^ 2 := by
        calc
          ∑ a : V, ∑ b : V, 2 * (x a * x b) = ∑ a : V, (2 * x a) * ∑ b : V, x b := by
            refine Finset.sum_congr rfl fun a _ ↦ ?_
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun b _ ↦ by ring
          _ = 2 * (∑ a : V, x a) * ∑ b : V, x b := by rw [← Finset.sum_mul, ← Finset.mul_sum]
          _ = 2 * (∑ a : V, x a) ^ 2 := by ring
      have h3 : ∑ _a : V, ∑ b : V, x b ^ 2 = n * ∑ b : V, x b ^ 2 := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      rw [h1, h2, h3]
      ring
    rw [hexp, hsum_x, hsum_x_sq]
    ring
  let F : V → V → ℝ := fun a b ↦ if G.Adj a b then (x a - x b) ^ 2 else 0
  have hF_symm : ∀ a b : V, F a b = F b a := fun a b ↦ by
    dsimp [F]
    by_cases h : G.Adj a b
    · simp [h, h.symm]; ring
    · have h' : ¬ G.Adj b a := fun hba ↦ h hba.symm
      simp [h, h']
  have hTT : ∑ a ∈ T, ∑ b ∈ T, F a b = 0 :=
    Finset.sum_eq_zero fun a ha ↦ Finset.sum_eq_zero fun b hb ↦ by
      have hnadj : ¬ G.Adj a b := fun hadj ↦ hind ha hb hadj.ne hadj
      simp [F, hnadj]
  have hTTc : ∑ a ∈ T, ∑ b ∈ Tᶜ, F a b = 16 * k + 3 * t := by
    have hsplitT :
        ∑ a ∈ T, ∑ b ∈ Tᶜ, F a b = (∑ a ∈ A, ∑ b ∈ Tᶜ, F a b) + ∑ a ∈ B, ∑ b ∈ Tᶜ, F a b := by
      rw [← Finset.sum_union hAB_disj, hAB_union]
    rw [hsplitT]
    have hpart : Tᶜ = {v} ∪ D := by
      ext z; simp only [D, Finset.mem_union, Finset.mem_singleton, Finset.mem_erase]
      by_cases hzv : z = v
      · subst hzv; simp [hv_notT]
      · simp [hzv]
    have hdisj_vD : Disjoint ({v} : Finset V) D := by simp [D]
    have hdegD_add : ∀ a ∈ T, (if G.Adj a v then 1 else 0) + degIn G D a = 3 := fun a haT ↦ by
      have hdTc : degIn G Tᶜ a = 3 := by
        rw [degIn_compl_eq_degree_of_isIndepSet hind haT, mem_degThreeSet.mp haT]
      rwa [hpart, degIn_union_disjoint G hdisj_vD a, degIn_singleton] at hdTc
    have hA_row : ∀ a ∈ A, ∑ b ∈ Tᶜ, F a b = 19 := fun a ha ↦ by
      obtain ⟨haT, hadj_va⟩ := mem_neighborsIn.mp ha
      rw [← Finset.add_sum_erase Tᶜ (F a) hvTc]
      have head : F a v = 1 := by simp [F, hadj_va.symm, hxA a ha, hxv]; norm_num
      have htail : ∑ b ∈ D, F a b = (degIn G D a : ℝ) * 9 := by
        have hc : ∑ b ∈ D, F a b = ∑ b ∈ D, (if G.Adj a b then (1 : ℝ) else 0) * 9 :=
          Finset.sum_congr rfl fun b hb ↦ by
            simp only [F, hxA a ha, hxD b hb]; split_ifs <;> ring
        rw [hc, ← Finset.sum_mul, Finset.sum_boole, degIn_def, neighborsIn_def]
      have hdegD : degIn G D a = 2 := by
        have h3 := hdegD_add a haT
        simp only [hadj_va.symm, ↓reduceIte] at h3
        omega
      change F a v + ∑ b ∈ D, F a b = 19
      rw [head, htail, hdegD]; norm_num
    have hB_row : ∀ a ∈ B, ∑ b ∈ Tᶜ, F a b = 3 := fun a ha ↦ by
      have haT : a ∈ T := Finset.sdiff_subset ha
      have hnadj_av : ¬ G.Adj a v := fun hadj ↦
        (Finset.mem_sdiff.mp ha).2 (mem_neighborsIn.mpr ⟨haT, hadj.symm⟩)
      rw [← Finset.add_sum_erase Tᶜ (F a) hvTc]
      have head : F a v = 0 := by simp [F, hnadj_av]
      have htail : ∑ b ∈ D, F a b = (degIn G D a : ℝ) * 1 := by
        have hc : ∑ b ∈ D, F a b = ∑ b ∈ D, (if G.Adj a b then (1 : ℝ) else 0) * 1 :=
          Finset.sum_congr rfl fun b hb ↦ by
            simp only [F, hxB a ha, hxD b hb]; split_ifs <;> ring
        rw [hc, ← Finset.sum_mul, Finset.sum_boole, degIn_def, neighborsIn_def]
      have hdegD : degIn G D a = 3 := by
        have h3 := hdegD_add a haT
        simp only [hnadj_av, ↓reduceIte, zero_add] at h3
        exact h3
      change F a v + ∑ b ∈ D, F a b = 3
      rw [head, htail, hdegD]; norm_num
    rw [Finset.sum_congr rfl hA_row, Finset.sum_congr rfl hB_row]
    simp only [Finset.sum_const, nsmul_eq_mul]
    have hAc : (A.card : ℝ) = k := by dsimp [k, A]; rw [degIn_def]
    rw [hAc, hB_card]
    ring
  have hTcTc : ∑ a ∈ Tᶜ, ∑ b ∈ Tᶜ, F a b = 32 * (4 - k) := by
    rw [← Finset.add_sum_erase Tᶜ (fun a ↦ ∑ b ∈ Tᶜ, F a b) hvTc]
    have hv_row : ∑ b ∈ Tᶜ, F v b = 16 * (4 - k) := by
      rw [← Finset.add_sum_erase Tᶜ (F v) hvTc]
      have hvv : F v v = 0 := by simp [F]
      have hvD : ∑ b ∈ D, F v b = (degIn G D v : ℝ) * 16 := by
        have hc : ∑ b ∈ D, F v b = ∑ b ∈ D, (if G.Adj v b then (1 : ℝ) else 0) * 16 :=
          Finset.sum_congr rfl fun b hb ↦ by
            simp only [F, hxv, hxD b hb]; split_ifs <;> ring
        rw [hc, ← Finset.sum_mul, Finset.sum_boole, degIn_def, neighborsIn_def]
      have hdegDv : (degIn G D v : ℝ) = 4 - k := by
        have hset : neighborsIn G D v = neighborsIn G Tᶜ v := by
          ext z
          simp only [D, mem_neighborsIn, Finset.mem_erase]
          exact ⟨fun ⟨⟨_, hz⟩, hadj⟩ ↦ ⟨hz, hadj⟩,
            fun ⟨hz, hadj⟩ ↦ ⟨⟨hadj.ne', hz⟩, hadj⟩⟩
        have hsum_v := degIn_add_degIn_compl G T v
        rw [hv4] at hsum_v
        have hnat : degIn G D v + degIn G T v = 4 := by
          rw [degIn_def, hset, ← degIn_def]; omega
        have hreal : (degIn G D v : ℝ) + k = 4 := by dsimp [k]; exact_mod_cast hnat
        linarith
      change F v v + ∑ b ∈ D, F v b = 16 * (4 - k)
      rw [hvv, hvD, hdegDv]
      ring
    have hD_rows : ∑ a ∈ D, ∑ b ∈ Tᶜ, F a b = 16 * (4 - k) := by
      have hswap : ∑ a ∈ D, ∑ b ∈ Tᶜ, F a b = ∑ a ∈ D, F v a := by
        refine Finset.sum_congr rfl fun a ha ↦ ?_
        rw [← Finset.add_sum_erase Tᶜ (F a) hvTc]
        have hDD : ∑ b ∈ D, F a b = 0 :=
          Finset.sum_eq_zero fun b hb ↦ by simp [F, hxD a ha, hxD b hb]
        change F a v + ∑ b ∈ D, F a b = F v a
        rw [hDD, add_zero, hF_symm a v]
      rw [hswap]
      rw [← Finset.add_sum_erase Tᶜ (F v) hvTc] at hv_row
      have hvv : F v v = 0 := by simp [F]
      change F v v + ∑ b ∈ D, F v b = 16 * (4 - k) at hv_row
      linarith
    change (∑ b ∈ Tᶜ, F v b) + ∑ a ∈ D, ∑ b ∈ Tᶜ, F a b = 32 * (4 - k)
    rw [hv_row, hD_rows]
    ring
  have hedges : ∑ e ∈ G.edgeFinset, sym2SqDiff x e = 3 * t + 64 := by
    rw [sum_edgeFinset_sym2SqDiff_eq]
    have hsplit2 :
        ∑ a : V, ∑ b : V, F a b =
          (∑ a ∈ T, ∑ b ∈ T, F a b) + 2 * (∑ a ∈ T, ∑ b ∈ Tᶜ, F a b) +
            ∑ a ∈ Tᶜ, ∑ b ∈ Tᶜ, F a b := by
      rw [← Finset.sum_add_sum_compl T]
      simp_rw [← Finset.sum_add_sum_compl T, Finset.sum_add_distrib]
      have hsymm_sum : ∑ a ∈ Tᶜ, ∑ b ∈ T, F a b = ∑ a ∈ T, ∑ b ∈ Tᶜ, F a b := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ hF_symm b a
      rw [hsymm_sum]
      ring
    change (1 / 2 : ℝ) * ∑ a : V, ∑ b : V, F a b = 3 * t + 64
    rw [hsplit2, hTT, hTTc, hTcTc]
    ring
  have hray := algebraicConnectivity_mul_sum_allPairs_le G x
  have hpos := sum_filter_not_isDiag_sym2SqDiff_pos hnc
  rw [hall_pairs, hedges] at hray
  rw [hall_pairs] at hpos
  change G.algebraicConnectivity * _ ≤ n * (3 * t + 64) at hray
  exact le_of_mul_le_mul_right (by linarith) hpos

/-- For any simple graph $G$ on $14 \le n \le 19$ vertices with $2n - 4$ edges, if
$T = \mathrm{degThreeSet}\; G$ is an independent set and $G$ contains at least one vertex of
degree $4$, then $a(G) \le 2$. -/
theorem algebraicConnectivity_le_two_of_isIndepSet_of_card_le_nineteen
    {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hn_low : 14 ≤ Fintype.card V) (hn_high : Fintype.card V ≤ 19)
    (hm : G.edgeFinset.card = 2 * Fintype.card V - 4)
    (hind : G.IsIndepSet (degThreeSet G : Set V)) (hdeg4 : ∃ v : V, G.degree v = 4) :
    G.algebraicConnectivity ≤ 2 := by
  classical
  by_cases hmin : ∃ v : V, G.degree v ≤ 2
  · exact algebraicConnectivity_le_two_of_exists_degree_le_two G (by omega) hm hmin
  push Not at hmin
  have ht8 := eight_le_card_degThreeSet G (by omega) hm hmin
  have heTc := inducedEdgeCount_compl_add_three_mul_card_degThreeSet_eq G hm hind
  have ht11 : (degThreeSet G).card ≤ 11 := by omega
  by_cases hn14 : Fintype.card V = 14
  · obtain ⟨v, hv4⟩ := hdeg4
    have hvTc : v ∈ (degThreeSet G)ᶜ := by simp [mem_degThreeSet, hv4]
    have ht_eq8 : (degThreeSet G).card = 8 := by omega
    have he0 : inducedEdgeCount G (degThreeSet G)ᶜ = 0 := by omega
    have hindTc : G.IsIndepSet (((degThreeSet G)ᶜ : Finset V) : Set V) :=
      (inducedEdgeCount_eq_zero_iff_isIndepSet G (degThreeSet G)ᶜ).mp he0
    have hdTc0 : degIn G (degThreeSet G)ᶜ v = 0 := degIn_eq_zero_of_isIndepSet hindTc hvTc
    have hk4 : degIn G (degThreeSet G) v = 4 := by
      have h := degIn_add_degIn_compl G (degThreeSet G) v
      omega
    refine small_order_trial_vector_bound G hind hvTc hv4 (by omega) ?_
    simp only [hn14, ht_eq8, hk4, Nat.cast_ofNat]
    norm_num
  by_cases hn15 : Fintype.card V = 15
  · have ht_eq8 : (degThreeSet G).card = 8 := by omega
    have he2 : inducedEdgeCount G (degThreeSet G)ᶜ = 2 := by omega
    have hTc_card : (degThreeSet G)ᶜ.card = 7 := by
      have hc := Finset.card_add_card_compl (degThreeSet G)
      omega
    have hexcess0 : ∑ u ∈ (degThreeSet G)ᶜ, (G.degree u - 4) = 0 := by
      rw [sum_degree_sub_four_eq_card_degThreeSet_sub_eight G (by omega) hm hmin, ht_eq8]
    have hall4 : ∀ u ∈ (degThreeSet G)ᶜ, G.degree u = 4 := fun u hu ↦ by
      have h0 : G.degree u - 4 = 0 := (Finset.sum_eq_zero_iff.mp hexcess0) u hu
      have hne3 : G.degree u ≠ 3 := by simpa [mem_degThreeSet] using hu
      have h3 := hmin u
      omega
    have hex_iso : ∃ v ∈ (degThreeSet G)ᶜ, degIn G (degThreeSet G)ᶜ v = 0 := by
      by_contra hall_pos
      push Not at hall_pos
      have hsum4 := sum_degIn_self_eq_two_mul_inducedEdgeCount G (degThreeSet G)ᶜ
      have hge7 : 7 ≤ ∑ u ∈ (degThreeSet G)ᶜ, degIn G (degThreeSet G)ᶜ u := by
        calc
          7 = ∑ _u ∈ (degThreeSet G)ᶜ, 1 := by simp [hTc_card]
          _ ≤ ∑ u ∈ (degThreeSet G)ᶜ, degIn G (degThreeSet G)ᶜ u :=
            Finset.sum_le_sum fun u hu ↦ Nat.pos_iff_ne_zero.mpr (hall_pos u hu)
      omega
    obtain ⟨v, hvTc, hdTc0⟩ := hex_iso
    have hv4 : G.degree v = 4 := hall4 v hvTc
    have hk4 : degIn G (degThreeSet G) v = 4 := by
      have h := degIn_add_degIn_compl G (degThreeSet G) v
      omega
    refine small_order_trial_vector_bound G hind hvTc hv4 (by omega) ?_
    simp only [hn15, ht_eq8, hk4, Nat.cast_ofNat]
    norm_num
  have hn16 : 16 ≤ Fintype.card V := by omega
  have hex_v : ∃ v ∈ (degThreeSet G)ᶜ, G.degree v = 4 ∧ 3 ≤ degIn G (degThreeSet G) v := by
    by_contra hall_le2
    push Not at hall_le2
    have h3t :
        3 * (degThreeSet G).card = ∑ u ∈ (degThreeSet G)ᶜ, degIn G (degThreeSet G) u := by
      rw [← edgeCountBetween_degThreeSet_compl_of_isIndepSet G hind,
        edgeCountBetween_eq_sum_degIn_right_of_disjoint G disjoint_compl_right]
    have hpt : ∀ u ∈ (degThreeSet G)ᶜ,
        degIn G (degThreeSet G) u ≤ 2 + 3 * (G.degree u - 4) := fun u hu ↦ by
      have hne3 : G.degree u ≠ 3 := by simpa [mem_degThreeSet] using hu
      have h3 := hmin u
      have hd_le := degIn_le_degree G (degThreeSet G) u
      by_cases hu4 : G.degree u = 4
      · have h2 : degIn G (degThreeSet G) u ≤ 2 := Nat.lt_succ_iff.mp (hall_le2 u hu hu4)
        omega
      · omega
    have hsum_le :
        3 * (degThreeSet G).card ≤
          2 * (degThreeSet G)ᶜ.card + 3 * ∑ u ∈ (degThreeSet G)ᶜ, (G.degree u - 4) := by
      rw [h3t]
      calc
        ∑ u ∈ (degThreeSet G)ᶜ, degIn G (degThreeSet G) u ≤
            ∑ u ∈ (degThreeSet G)ᶜ, (2 + 3 * (G.degree u - 4)) := Finset.sum_le_sum hpt
        _ = 2 * (degThreeSet G)ᶜ.card + 3 * ∑ u ∈ (degThreeSet G)ᶜ, (G.degree u - 4) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum]
          simp [mul_comm]
    rw [sum_degree_sub_four_eq_card_degThreeSet_sub_eight G (by omega) hm hmin] at hsum_le
    have hcard_T := Finset.card_add_card_compl (degThreeSet G)
    omega
  obtain ⟨v, hvTc, hv4, hk_ge3⟩ := hex_v
  have hk_le4 : degIn G (degThreeSet G) v ≤ 4 := hv4 ▸ degIn_le_degree G (degThreeSet G) v
  refine small_order_trial_vector_bound G hind hvTc hv4 hk_ge3 ?_
  let n : ℝ := (Fintype.card V : ℝ)
  let t : ℝ := ((degThreeSet G).card : ℝ)
  have hn_l : (16 : ℝ) ≤ n := by dsimp [n]; exact_mod_cast hn16
  have hn_u : n ≤ 19 := by dsimp [n]; exact_mod_cast hn_high
  have ht_l : (8 : ℝ) ≤ t := by dsimp [t]; exact_mod_cast ht8
  have ht_u : t ≤ 11 := by dsimp [t]; exact_mod_cast ht11
  have hk_cases : degIn G (degThreeSet G) v = 3 ∨ degIn G (degThreeSet G) v = 4 := by omega
  rcases hk_cases with hk3 | hk4
  · simp only [hk3, Nat.cast_ofNat]
    have hfac :
        2 * (8 * 3 * t - 16 * 3 ^ 2 - 32 * 3 + 8 * 3 * n + 8 * t - 16 + n * t + 16 * n - t ^ 2) -
            n * (3 * t + 64) =
          (16 - t) * (n + 2 * t - 32) := by ring
    rw [hfac]
    exact mul_nonneg (by linarith) (by linarith)
  · simp only [hk4, Nat.cast_ofNat]
    have hfac :
        2 * (8 * 4 * t - 16 * 4 ^ 2 - 32 * 4 + 8 * 4 * n + 8 * t - 16 + n * t + 16 * n - t ^ 2) -
            n * (3 * t + 64) =
          n * (32 - t) - 2 * (20 - t) ^ 2 := by ring
    rw [hfac]
    have h1 : 16 * 21 ≤ n * (32 - t) := by nlinarith
    have h2 : (20 - t) ^ 2 ≤ 12 ^ 2 := by nlinarith
    linarith

/-- For any simple graph $G$ on $n \ge 20$ vertices with $2n - 4$ edges and independent degree-$3$
vertex set $T$, if there exists a vertex $u \in T^c$ with $d(u) = 4$ and $d_T(u) \ge 2$, then
$a(G) \le 2$. -/
theorem algebraicConnectivity_le_two_of_exists_degFour_two_le_degIn
    {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hn : 20 ≤ Fintype.card V) (hm : G.edgeFinset.card = 2 * Fintype.card V - 4)
    (hind : G.IsIndepSet (degThreeSet G : Set V))
    (hex : ∃ u ∈ (degThreeSet G)ᶜ, G.degree u = 4 ∧ 2 ≤ degIn G (degThreeSet G) u) :
    G.algebraicConnectivity ≤ 2 := by
  by_cases hmin : ∃ v : V, G.degree v ≤ 2
  · exact algebraicConnectivity_le_two_of_exists_degree_le_two G (by omega) hm hmin
  push Not at hmin
  obtain ⟨u, huTc, hu4, h2⟩ := hex
  rw [degIn_def] at h2
  obtain ⟨u₁, u₂, hu₁, hu₂, hu₁₂⟩ :=
    Finset.one_lt_card_iff.mp (by omega : 1 < (neighborsIn G (degThreeSet G) u).card)
  obtain ⟨hu₁T, hadj₁⟩ := mem_neighborsIn.mp hu₁
  obtain ⟨hu₂T, hadj₂⟩ := mem_neighborsIn.mp hu₂
  have hu_notT : u ∉ degThreeSet G := Finset.mem_compl.mp huTc
  have hu_ne₁ : u ≠ u₁ := fun h ↦ hu_notT (h ▸ hu₁T)
  have hu_ne₂ : u ≠ u₂ := fun h ↦ hu_notT (h ▸ hu₂T)
  let X : Finset V := {u, u₁, u₂}
  have hu_not_pair : u ∉ ({u₁, u₂} : Finset V) := by simp [hu_ne₁, hu_ne₂]
  have hX_card : X.card = 3 := by
    change (insert u ({u₁, u₂} : Finset V)).card = 3
    rw [Finset.card_insert_of_notMem hu_not_pair, Finset.card_pair hu₁₂]
  have hX_ne : X.Nonempty := ⟨u, by simp [X]⟩
  have heX : inducedEdgeCount G X = 2 := by
    have hsum := sum_degIn_self_eq_two_mul_inducedEdgeCount G X
    have hnot₁₂ : ¬ G.Adj u₁ u₂ := hind hu₁T hu₂T hu₁₂
    have hnot₂₁ : ¬ G.Adj u₂ u₁ := hind hu₂T hu₁T hu₁₂.symm
    have hdu : degIn G X u = 2 := by
      simp [X, degIn_def, neighborsIn_def, Finset.filter_insert, Finset.filter_singleton, hadj₁,
        hadj₂, Finset.card_pair hu₁₂]
    have hdu₁ : degIn G X u₁ = 1 := by
      simp [X, degIn_def, neighborsIn_def, Finset.filter_insert, Finset.filter_singleton,
        hadj₁.symm, hnot₁₂]
    have hdu₂ : degIn G X u₂ = 1 := by
      simp [X, degIn_def, neighborsIn_def, Finset.filter_insert, Finset.filter_singleton,
        hadj₂.symm, hnot₂₁]
    change ∑ w ∈ insert u ({u₁, u₂} : Finset V), degIn G X w = 2 * inducedEdgeCount G X at hsum
    rw [Finset.sum_insert hu_not_pair, Finset.sum_pair hu₁₂, hdu, hdu₁, hdu₂] at hsum
    omega
  have hbX : edgeBoundaryCard G X = 2 * X.card := by
    have hsum := sum_degree_eq_two_mul_inducedEdgeCount_add_edgeBoundaryCard G X
    change ∑ w ∈ insert u ({u₁, u₂} : Finset V), G.degree w = _ at hsum
    rw [Finset.sum_insert hu_not_pair, Finset.sum_pair hu₁₂, hu4, mem_degThreeSet.mp hu₁T,
      mem_degThreeSet.mp hu₂T, heX] at hsum
    omega
  exact algebraicConnectivity_le_two_of_isIndepSet_of_boundary_eq_two_mul G (by omega) hm hmin
    hind hX_ne hbX (by omega)

/-- If a simple graph $G$ on $n \ge 2$ vertices has $2n - 4$ edges, minimum degree at least $3$,
an independent degree-$3$ vertex set $T$, and every degree-$4$ vertex has at most one neighbor in
$T$, then $32 \le n$. -/
theorem thirty_two_le_card_of_forall_degFour_degIn_le_one
    {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hn : 2 ≤ Fintype.card V) (hm : G.edgeFinset.card = 2 * Fintype.card V - 4)
    (hdeg : ∀ v : V, 3 ≤ G.degree v) (hind : G.IsIndepSet (degThreeSet G : Set V))
    (h1 : ∀ u ∈ (degThreeSet G)ᶜ, G.degree u = 4 → degIn G (degThreeSet G) u ≤ 1) :
    32 ≤ Fintype.card V := by
  have h3t : 3 * (degThreeSet G).card = ∑ u ∈ (degThreeSet G)ᶜ, degIn G (degThreeSet G) u := by
    rw [← edgeCountBetween_degThreeSet_compl_of_isIndepSet G hind,
      edgeCountBetween_eq_sum_degIn_right_of_disjoint G disjoint_compl_right]
  have hpt : ∀ u ∈ (degThreeSet G)ᶜ,
      degIn G (degThreeSet G) u ≤ 1 + 4 * (G.degree u - 4) := fun u hu ↦ by
    have hne3 : G.degree u ≠ 3 := by simpa [mem_degThreeSet] using hu
    have h3 := hdeg u
    have hd_le := degIn_le_degree G (degThreeSet G) u
    by_cases hu4 : G.degree u = 4
    · have hle1 := h1 u hu hu4
      omega
    · omega
  have hsum_le :
      3 * (degThreeSet G).card ≤
        (degThreeSet G)ᶜ.card + 4 * ∑ u ∈ (degThreeSet G)ᶜ, (G.degree u - 4) := by
    rw [h3t]
    calc
      ∑ u ∈ (degThreeSet G)ᶜ, degIn G (degThreeSet G) u ≤
          ∑ u ∈ (degThreeSet G)ᶜ, (1 + 4 * (G.degree u - 4)) := Finset.sum_le_sum hpt
      _ = (degThreeSet G)ᶜ.card + 4 * ∑ u ∈ (degThreeSet G)ᶜ, (G.degree u - 4) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum]
        simp
  rw [sum_degree_sub_four_eq_card_degThreeSet_sub_eight G hn hm hdeg] at hsum_le
  have ht8 := eight_le_card_degThreeSet G hn hm hdeg
  have hcard_T := Finset.card_add_card_compl (degThreeSet G)
  omega

/-- For any simple graph $G$ on $n \ge 32$ vertices with $2n - 4$ edges and independent degree-$3$
vertex set $T$, if there exist adjacent vertices $u, v \in \mathrm{degFourOneTSet}\; G$, then
$a(G) \le 2$. -/
theorem algebraicConnectivity_le_two_of_exists_adj_degFourOneTSet
    {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hn : 32 ≤ Fintype.card V) (hm : G.edgeFinset.card = 2 * Fintype.card V - 4)
    (hind : G.IsIndepSet (degThreeSet G : Set V))
    (hadj : ∃ u ∈ degFourOneTSet G, ∃ v ∈ degFourOneTSet G, G.Adj u v) :
    G.algebraicConnectivity ≤ 2 := by
  by_cases hmin : ∃ z : V, G.degree z ≤ 2
  · exact algebraicConnectivity_le_two_of_exists_degree_le_two G (by omega) hm hmin
  push Not at hmin
  obtain ⟨u, huR, v, hvR, huv⟩ := hadj
  have huv_ne : u ≠ v := huv.ne
  obtain ⟨hu4, huT1⟩ := mem_degFourOneTSet.mp huR
  obtain ⟨hv4, hvT1⟩ := mem_degFourOneTSet.mp hvR
  rw [degIn_def, Finset.card_eq_one] at huT1 hvT1
  obtain ⟨u', hu'set⟩ := huT1
  obtain ⟨v', hv'set⟩ := hvT1
  have hu'mem : u' ∈ neighborsIn G (degThreeSet G) u := hu'set ▸ Finset.mem_singleton_self u'
  have hv'mem : v' ∈ neighborsIn G (degThreeSet G) v := hv'set ▸ Finset.mem_singleton_self v'
  obtain ⟨hu'T, hadj_uu'⟩ := mem_neighborsIn.mp hu'mem
  obtain ⟨hv'T, hadj_vv'⟩ := mem_neighborsIn.mp hv'mem
  have hu_notT : u ∉ degThreeSet G := by simp [mem_degThreeSet, hu4]
  have hv_notT : v ∉ degThreeSet G := by simp [mem_degThreeSet, hv4]
  by_cases hsame : u' = v'
  · subst hsame
    let w := u'
    have hw_ne_u : w ≠ u := fun h ↦ hu_notT (h ▸ hu'T)
    have hw_ne_v : w ≠ v := fun h ↦ hv_notT (h ▸ hu'T)
    let V₁ : Finset V := {w}
    let V₂ : Finset V := {u, v}
    let V₃ : Finset V := (V₁ ∪ V₂)ᶜ
    have h₁ : V₁.Nonempty := ⟨w, by simp [V₁]⟩
    have h₂ : V₂.Nonempty := ⟨u, by simp [V₂]⟩
    have h₁₂ : Disjoint V₁ V₂ := by simp [V₁, V₂, hw_ne_u, hw_ne_v]
    have h₁₃ : Disjoint V₁ V₃ := Disjoint.mono_left Finset.subset_union_left disjoint_compl_right
    have h₂₃ : Disjoint V₂ V₃ := Disjoint.mono_left Finset.subset_union_right disjoint_compl_right
    have huniv : V₁ ∪ V₂ ∪ V₃ = Finset.univ := Finset.union_compl (V₁ ∪ V₂)
    have hV₁_card : V₁.card = 1 := Finset.card_singleton w
    have hV₂_card : V₂.card = 2 := Finset.card_pair huv_ne
    have hV₃_card : V₃.card = Fintype.card V - 3 := by
      have hc := Finset.card_add_card_compl (V₁ ∪ V₂)
      rw [Finset.card_union_of_disjoint h₁₂, hV₁_card, hV₂_card] at hc
      change 1 + 2 + V₃.card = Fintype.card V at hc
      omega
    have h₃ : V₃.Nonempty := Finset.card_pos.mp (by omega)
    have ht₁ : edgeCountBetween G V₁ V₂ = 2 := by
      rw [edgeCountBetween_eq_sum_degIn_of_disjoint G h₁₂, Finset.sum_singleton]
      simp [V₂, w, degIn_def, neighborsIn_def, Finset.filter_insert, Finset.filter_singleton,
        hadj_uu'.symm, hadj_vv'.symm, Finset.card_pair huv_ne]
    have ht₂ : edgeCountBetween G V₁ V₃ = 1 := by
      rw [edgeCountBetween_eq_sum_degIn_of_disjoint G h₁₃, Finset.sum_singleton]
      have htot := degIn_add_degIn_compl G (V₁ ∪ V₂) w
      rw [degIn_union_disjoint G h₁₂ w, mem_degThreeSet.mp hu'T] at htot
      have hd1 : degIn G V₁ w = 0 := by simp [V₁, degIn_singleton]
      have hd2 : degIn G V₂ w = 2 := by
        have h12 := ht₁
        rw [edgeCountBetween_eq_sum_degIn_of_disjoint G h₁₂, Finset.sum_singleton] at h12
        exact h12
      change degIn G V₁ w + degIn G V₂ w + degIn G V₃ w = 3 at htot
      omega
    have ht₃ : edgeCountBetween G V₂ V₃ = 4 := by
      rw [edgeCountBetween_eq_sum_degIn_of_disjoint G h₂₃, Finset.sum_pair huv_ne]
      have hdu : degIn G V₃ u = 2 := by
        have htot := degIn_add_degIn_compl G (V₁ ∪ V₂) u
        rw [degIn_union_disjoint G h₁₂ u, hu4] at htot
        have hd1 : degIn G V₁ u = 1 := by simp [V₁, w, degIn_singleton, hadj_uu']
        have hd2 : degIn G V₂ u = 1 := by
          simp [V₂, degIn_def, neighborsIn_def, Finset.filter_insert, Finset.filter_singleton, huv]
        change degIn G V₁ u + degIn G V₂ u + degIn G V₃ u = 4 at htot
        omega
      have hdv : degIn G V₃ v = 2 := by
        have htot := degIn_add_degIn_compl G (V₁ ∪ V₂) v
        rw [degIn_union_disjoint G h₁₂ v, hv4] at htot
        have hd1 : degIn G V₁ v = 1 := by simp [V₁, w, degIn_singleton, hadj_vv']
        have hd2 : degIn G V₂ v = 1 := by
          simp [V₂, degIn_def, neighborsIn_def, Finset.filter_insert, Finset.filter_singleton,
            huv.symm]
        change degIn G V₁ v + degIn G V₂ v + degIn G V₃ v = 4 at htot
        omega
      omega
    have hpoly_neg : threePartPoly G V₁ V₂ V₃ 2 < 0 := by
      rw [threePartPoly_def, threePartAlpha_def, threePartBeta_def, threePartGamma_def,
        hV₁_card, hV₂_card, hV₃_card, ht₁, ht₂, ht₃]
      have hsub : ((Fintype.card V - 3 : ℕ) : ℝ) = (Fintype.card V : ℝ) - 3 :=
        Nat.cast_sub (by omega)
      rw [hsub]
      push_cast
      have hn_real : (32 : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast hn
      linarith
    exact (algebraicConnectivity_lt_of_threePartPoly_neg G h₁ h₂ h₃ h₁₂ h₁₃ h₂₃ huniv hpoly_neg).le
  · have hu_ne_u' : u ≠ u' := fun h ↦ hu_notT (h ▸ hu'T)
    have hu_ne_v' : u ≠ v' := fun h ↦ hu_notT (h ▸ hv'T)
    have hv_ne_u' : v ≠ u' := fun h ↦ hv_notT (h ▸ hu'T)
    have hv_ne_v' : v ≠ v' := fun h ↦ hv_notT (h ▸ hv'T)
    have hnadj_uv' : ¬ G.Adj u v' := fun h ↦ by
      have hv'u : v' ∈ neighborsIn G (degThreeSet G) u := mem_neighborsIn.mpr ⟨hv'T, h⟩
      rw [hu'set, Finset.mem_singleton] at hv'u
      exact hsame hv'u.symm
    have hnadj_vu' : ¬ G.Adj v u' := fun h ↦ by
      have hu'v : u' ∈ neighborsIn G (degThreeSet G) v := mem_neighborsIn.mpr ⟨hu'T, h⟩
      rw [hv'set, Finset.mem_singleton] at hu'v
      exact hsame hu'v
    have hnadj_u'v : ¬ G.Adj u' v := fun h ↦ hnadj_vu' h.symm
    have hnadj_v'u : ¬ G.Adj v' u := fun h ↦ hnadj_uv' h.symm
    have hnadj_u'v' : ¬ G.Adj u' v' := hind hu'T hv'T hsame
    have hnadj_v'u' : ¬ G.Adj v' u' := hind hv'T hu'T (Ne.symm hsame)
    let X : Finset V := {u, v, u', v'}
    have hu_not3 : u ∉ ({v, u', v'} : Finset V) := by simp [huv_ne, hu_ne_u', hu_ne_v']
    have hv_not2 : v ∉ ({u', v'} : Finset V) := by simp [hv_ne_u', hv_ne_v']
    have hX_card : X.card = 4 := by
      change (insert u (insert v ({u', v'} : Finset V))).card = 4
      rw [Finset.card_insert_of_notMem hu_not3, Finset.card_insert_of_notMem hv_not2,
        Finset.card_pair hsame]
    have hX_ne : X.Nonempty := ⟨u, by simp [X]⟩
    have heX : inducedEdgeCount G X = 3 := by
      have hsum := sum_degIn_self_eq_two_mul_inducedEdgeCount G X
      have hdu : degIn G X u = 2 := by
        simp [X, degIn_def, neighborsIn_def, Finset.filter_insert, Finset.filter_singleton, huv,
          hadj_uu', hnadj_uv', Finset.card_pair hv_ne_u']
      have hdv : degIn G X v = 2 := by
        simp [X, degIn_def, neighborsIn_def, Finset.filter_insert, Finset.filter_singleton,
          huv.symm, hnadj_vu', hadj_vv', Finset.card_pair hu_ne_v']
      have hdu' : degIn G X u' = 1 := by
        simp [X, degIn_def, neighborsIn_def, Finset.filter_insert, Finset.filter_singleton,
          hadj_uu'.symm, hnadj_u'v, hnadj_u'v']
      have hdv' : degIn G X v' = 1 := by
        simp [X, degIn_def, neighborsIn_def, Finset.filter_insert, Finset.filter_singleton,
          hnadj_v'u, hadj_vv'.symm, hnadj_v'u']
      change ∑ z ∈ insert u (insert v ({u', v'} : Finset V)), degIn G X z =
        2 * inducedEdgeCount G X at hsum
      rw [Finset.sum_insert hu_not3, Finset.sum_insert hv_not2, Finset.sum_pair hsame,
        hdu, hdv, hdu', hdv'] at hsum
      omega
    have hbX : edgeBoundaryCard G X = 2 * X.card := by
      have hsum := sum_degree_eq_two_mul_inducedEdgeCount_add_edgeBoundaryCard G X
      change ∑ z ∈ insert u (insert v ({u', v'} : Finset V)), G.degree z = _ at hsum
      rw [Finset.sum_insert hu_not3, Finset.sum_insert hv_not2, Finset.sum_pair hsame,
        hu4, hv4, mem_degThreeSet.mp hu'T, mem_degThreeSet.mp hv'T, heX] at hsum
      omega
    exact algebraicConnectivity_le_two_of_isIndepSet_of_boundary_eq_two_mul G (by omega) hm hmin
      hind hX_ne hbX (by omega)

/-- For any simple graph $G$ on $n \ge 32$ vertices in which both $T = \mathrm{degThreeSet}\; G$
and $R = \mathrm{degFourOneTSet}\; G$ are independent sets, if there exists a vertex $x \in T$ with
$d_R(x) = 3$, then $a(G) < 2$. -/
theorem algebraicConnectivity_lt_two_of_exists_degIn_degFourOneTSet_eq_three
    {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hn : 32 ≤ Fintype.card V) (hindT : G.IsIndepSet (degThreeSet G : Set V))
    (hindR : G.IsIndepSet (degFourOneTSet G : Set V))
    (hex : ∃ x ∈ degThreeSet G, degIn G (degFourOneTSet G) x = 3) :
    G.algebraicConnectivity < 2 := by
  obtain ⟨x, hxT, hrx⟩ := hex
  let R := degFourOneTSet G
  let V₁ : Finset V := {x}
  let V₂ : Finset V := neighborsIn G R x
  let V₃ : Finset V := (V₁ ∪ V₂)ᶜ
  have hx_deg : G.degree x = 3 := mem_degThreeSet.mp hxT
  have hTc_eq_nbhd : neighborsIn G (degThreeSet G)ᶜ x = G.neighborFinset x := by
    ext y
    simp only [mem_neighborsIn, Finset.mem_compl, G.mem_neighborFinset]
    exact ⟨fun h ↦ h.2, fun hadj ↦ ⟨fun hyT ↦ hindT hxT hyT hadj.ne hadj, hadj⟩⟩
  have hV₁_card : V₁.card = 1 := Finset.card_singleton x
  have hV₂_card : V₂.card = 3 := hrx
  have hV₂_sub_Tc : V₂ ⊆ neighborsIn G (degThreeSet G)ᶜ x := fun y hy ↦
    mem_neighborsIn.mpr ⟨degFourOneTSet_subset_compl_degThreeSet G (mem_neighborsIn.mp hy).1,
      (mem_neighborsIn.mp hy).2⟩
  have hV₂_eq_nbhd : V₂ = G.neighborFinset x :=
    (Finset.eq_of_subset_of_card_le hV₂_sub_Tc
      (by rw [hTc_eq_nbhd, G.card_neighborFinset_eq_degree, hx_deg, hV₂_card])).trans
      hTc_eq_nbhd
  have hx_not_V₂ : x ∉ V₂ := notMem_neighborsIn_self G R x
  have h₁₂ : Disjoint V₁ V₂ := by simp [V₁, hx_not_V₂]
  have h₁₃ : Disjoint V₁ V₃ := Disjoint.mono_left Finset.subset_union_left disjoint_compl_right
  have h₂₃ : Disjoint V₂ V₃ := Disjoint.mono_left Finset.subset_union_right disjoint_compl_right
  have huniv : V₁ ∪ V₂ ∪ V₃ = Finset.univ := Finset.union_compl (V₁ ∪ V₂)
  have hV₃_card : V₃.card = Fintype.card V - 4 := by
    have hc := Finset.card_add_card_compl (V₁ ∪ V₂)
    rw [Finset.card_union_of_disjoint h₁₂, hV₁_card, hV₂_card] at hc
    change 1 + 3 + V₃.card = Fintype.card V at hc
    omega
  let N : ℝ := (V₃.card : ℝ)
  have hN_ge : (28 : ℝ) ≤ N := by
    have hnat : 28 ≤ V₃.card := by omega
    dsimp [N]; exact_mod_cast hnat
  have hN_pos : 0 < N := by linarith
  have hN0 : N ≠ 0 := hN_pos.ne'
  let z : V → ℝ := fun w ↦ if w = x then 3 else if w ∈ V₂ then 1 else -6 / N
  have hz₁ : ∀ w ∈ V₁, z w = 3 := fun w hw ↦ by
    rw [Finset.mem_singleton.mp hw]; simp [z]
  have hz₂ : ∀ w ∈ V₂, z w = 1 := fun w hw ↦ by
    have hwx : w ≠ x := fun h ↦ hx_not_V₂ (h ▸ hw)
    simp [z, hwx, hw]
  have hz₃ : ∀ w ∈ V₃, z w = -6 / N := fun w hw ↦ by
    have hwx : w ≠ x := fun h ↦ Finset.disjoint_left.mp h₁₃ (Finset.mem_singleton.mpr h) hw
    have hw2 : w ∉ V₂ := fun h ↦ Finset.disjoint_left.mp h₂₃ h hw
    simp [z, hwx, hw2]
  have hsplit : ∀ f : V → ℝ, ∑ w : V, f w = (∑ w ∈ V₁, f w) + (∑ w ∈ V₂, f w) + ∑ w ∈ V₃, f w :=
    fun f ↦ by
      have h₁₂_₃ : Disjoint (V₁ ∪ V₂) V₃ := Finset.disjoint_union_left.mpr ⟨h₁₃, h₂₃⟩
      rw [← Finset.sum_union h₁₂, ← Finset.sum_union h₁₂_₃, huniv]
  have hz_sum : ∑ w : V, z w = 0 := by
    rw [hsplit z, Finset.sum_congr rfl hz₁, Finset.sum_congr rfl hz₂, Finset.sum_congr rfl hz₃]
    simp only [Finset.sum_const, nsmul_eq_mul, hV₁_card, hV₂_card]
    dsimp [N] at hN0 ⊢; push_cast; field_simp; ring
  have hz_sq : ∑ w : V, z w ^ 2 = 12 + 36 / N := by
    rw [hsplit fun w ↦ z w ^ 2]
    have hs₁ : ∑ w ∈ V₁, z w ^ 2 = ∑ _w ∈ V₁, (3 : ℝ) ^ 2 :=
      Finset.sum_congr rfl fun w hw ↦ by rw [hz₁ w hw]
    have hs₂ : ∑ w ∈ V₂, z w ^ 2 = ∑ _w ∈ V₂, (1 : ℝ) ^ 2 :=
      Finset.sum_congr rfl fun w hw ↦ by rw [hz₂ w hw]
    have hs₃ : ∑ w ∈ V₃, z w ^ 2 = ∑ _w ∈ V₃, (-6 / N) ^ 2 :=
      Finset.sum_congr rfl fun w hw ↦ by rw [hz₃ w hw]
    rw [hs₁, hs₂, hs₃]
    simp only [Finset.sum_const, nsmul_eq_mul, hV₁_card, hV₂_card]
    dsimp [N] at hN0 ⊢; push_cast; field_simp; ring
  have ht₁₂ : edgeCountBetween G V₁ V₂ = 3 := by
    rw [edgeCountBetween_eq_sum_degIn_of_disjoint G h₁₂, Finset.sum_singleton, degIn_def]
    have hset : neighborsIn G V₂ x = V₂ := by
      ext y; simp only [mem_neighborsIn]
      exact ⟨fun h ↦ h.1, fun hy ↦ ⟨hy, (mem_neighborsIn.mp hy).2⟩⟩
    rw [hset, hV₂_card]
  have ht₁₃ : edgeCountBetween G V₁ V₃ = 0 := by
    rw [edgeCountBetween_eq_zero_iff]
    intro a ha b hb hadj
    rw [Finset.mem_singleton.mp ha] at hadj
    have hb₂ : b ∈ V₂ := by rw [hV₂_eq_nbhd]; exact (G.mem_neighborFinset x b).mpr hadj
    exact Finset.disjoint_left.mp h₂₃ hb₂ hb
  have ht₂₃ : edgeCountBetween G V₂ V₃ = 9 := by
    rw [edgeCountBetween_eq_sum_degIn_of_disjoint G h₂₃]
    have hdeg3 : ∀ y ∈ V₂, degIn G V₃ y = 3 := fun y hy ↦ by
      obtain ⟨hyR, hadj_xy⟩ := mem_neighborsIn.mp hy
      have hy4 : G.degree y = 4 := (mem_degFourOneTSet.mp hyR).1
      have htot := degIn_add_degIn_compl G (V₁ ∪ V₂) y
      rw [degIn_union_disjoint G h₁₂ y, hy4] at htot
      have hd1 : degIn G V₁ y = 1 := by simp [V₁, degIn_singleton, hadj_xy.symm]
      have hd2 : degIn G V₂ y = 0 := by
        rw [degIn_def, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
        intro w hw
        obtain ⟨hw2, hadj_yw⟩ := mem_neighborsIn.mp hw
        exact hindR hyR (mem_neighborsIn.mp hw2).1 hadj_yw.ne hadj_yw
      change degIn G V₁ y + degIn G V₂ y + degIn G V₃ y = 4 at htot
      omega
    rw [Finset.sum_congr rfl hdeg3, Finset.sum_const, smul_eq_mul, hV₂_card]
  have hz_ray :
      (1 / 2 : ℝ) * (∑ a : V, ∑ b : V, if G.Adj a b then (z a - z b) ^ 2 else 0) =
        12 + 9 * (1 + 6 / N) ^ 2 := by
    rw [sum_adj_sq_of_three_partition G h₁₂ h₁₃ h₂₃ huniv hz₁ hz₂ hz₃, ht₁₂, ht₁₃, ht₂₃]
    push_cast
    ring
  have hle := SimpleGraph.algebraicConnectivity_mul_sum_sq_le G hz_sum
  rw [hz_sq, hz_ray] at hle
  have hsq_pos : 0 < 12 + 36 / N := by positivity
  have hlt_rhs : 12 + 9 * (1 + 6 / N) ^ 2 < 2 * (12 + 36 / N) := by
    have hdiff_mul :
        N ^ 2 * (2 * (12 + 36 / N) - (12 + 9 * (1 + 6 / N) ^ 2)) =
          3 * (N - 18) * (N + 6) := by
      field_simp
      ring
    have hpos_rhs : 0 < 3 * (N - 18) * (N + 6) := by nlinarith
    have hpos_diff : 0 < 2 * (12 + 36 / N) - (12 + 9 * (1 + 6 / N) ^ 2) :=
      pos_of_mul_pos_right (hdiff_mul ▸ hpos_rhs) (sq_nonneg N)
    linarith
  exact lt_of_mul_lt_mul_right (hle.trans_lt hlt_rhs) hsq_pos.le

end HasDegFour

end Papers.arxiv_2608_09879
