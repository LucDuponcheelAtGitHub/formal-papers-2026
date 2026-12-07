module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John Fairfax-Ball, "The stacking number of
   a tree", arXiv:2609.31811 (v1), https://arxiv.org/abs/2609.31811. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_31811.Defs

/-!
# Retained Edges, Defect Classification, Owners, and Auxiliary Weights

This module formalizes Section 5.1 (Retained edges and the local defect equations) and Section 5.2
(Owners, orientations and auxiliary weights) of John Fairfax-Ball, *"The stacking number of a tree"*
(`arXiv:2609.31811v2`, `sections/upper.tex:1–176`).

## Main definitions and results

- `defect` ($\delta_v = -S_v(C)$) and `config_eq_neg_defect_sub_sum_contrib` (Equation (16)).
- `IsRetainedEdge`: edges $uv$ for which both $T_{u \mid v}$ and $T_{v \mid u}$ are occupied.
- Support separation (Lemma 5.1, `lem:upper-support`):
  - `edgeSide_disjoint_of_isTree`, `compl_edgeSide_of_isTree`, `edgeSide_union_of_isTree`;
  - `isBranchOccupied_or_symm_of_isTree` and `nonretained_edge_exact_one_occupied_of_isTree`;
  - `isRetainedEdge_iff_exists_path_between_occupied` and
    `isRetainedEdge_of_mem_edges_path_occupied`;
  - `isRetainedEdge_of_mem_edges_path_to_occupied`;
  - `pos_of_isRetainedEdge_of_unique_incident`;
  - `not_isRetainedEdge_of_not_isBranchOccupied`.
- Local defect equations (`retained_edge_message_eq`, Equation (17)) and classification of retained
  edge states (Lemma 5.2, `lem:upper-classification`, Equations (18)–(19)):
  - `IsOrientedEdgeState`, `IsTwoNegativeEdgeState`, `IsDefectiveOrientedEdgeState`,
    `IsDefectiveTwoNegativeEdgeState`, `IsNeutralEdgeState`;
  - `not_both_messages_nonneg`, `edge_equations_iff_classification`,
    `isTwoNegativeEdgeState_params_eq`, `isTwoNegativeEdgeState_unique`,
    `retained_edge_classification`.
- Edge owners (`fartherEndpoint`, `edgeOwner`) and injective incident owners (Lemma 5.3,
  `lem:upper-owners`):
  - `dist_add_one_eq_iff_mem_edgeSide`, `fartherEndpoint_comm`, `fartherEndpoint_inj`,
    `edgeOwner_injOn_edgeSet`, `fartherEndpoint_eq_right_of_not_isBranchOccupied`.
- Auxiliary partial orientation (`AuxArrow`), directed path lengths (`HasAuxPathOfLength`),
  auxiliary heights (`auxHeight`), and auxiliary weights (`auxWeight`, Equations (20)–(21)):
  - `AuxArrow.asymm`, `HasAuxPathOfLength.exists_isPath`, `HasAuxPathOfLength.eq_dist`,
    `HasAuxPathOfLength.lt_card`;
  - `auxHeight_add_one_le`, `two_mul_auxWeight_le`, `auxHeight_pos_iff_exists_auxArrow`,
    `exists_auxArrow_auxHeight_add_one_eq`, `auxHeight_eq_zero_of_not_isBranchOccupied`,
    `auxWeight_eq_one_of_not_isBranchOccupied`.
-/

public section

namespace Papers.arxiv_2609_31811

open SimpleGraph Finset

variable {V : Type*}

/-! ## Section 5.1: Defect $\delta_v$, retained edges, and support separation -/

/-- The vertex defect $\delta_v = -S_v(C)$ (`sections/upper.tex:11–13`). -/
noncomputable def defect [Fintype V] (G : SimpleGraph V) (C : V → ℕ) (v : V) : ℤ :=
  -rootScore G C v

lemma defect_def [Fintype V] (G : SimpleGraph V) (C : V → ℕ) (v : V) :
    defect G C v = -rootScore G C v := by rfl

theorem rootScore_eq_neg_defect [Fintype V] (G : SimpleGraph V) (C : V → ℕ) (v : V) :
    rootScore G C v = -defect G C v := by
  rw [defect_def, neg_neg]

theorem defect_nonneg_of_rootScore_nonpos [Fintype V] {G : SimpleGraph V} {C : V → ℕ} {v : V}
    (h : rootScore G C v ≤ 0) : 0 ≤ defect G C v := by
  rw [defect_def]
  omega

theorem defect_nonneg_iff [Fintype V] {G : SimpleGraph V} {C : V → ℕ} {v : V} :
    0 ≤ defect G C v ↔ rootScore G C v ≤ 0 := by
  rw [defect_def]
  omega

/-- Score decomposition of configuration mass at $v$ (`sections/upper.tex:34–36`, Equation (16)):
$$C(v) = -\delta_v - \sum_{u \sim v} \bar d_{u \to v}.$$ -/
theorem config_eq_neg_defect_sub_sum_filter_contrib [Fintype V] (G : SimpleGraph V) (C : V → ℕ)
    (v : V) :
    (C v : ℤ) =
      -defect G C v -
        by classical exact ∑ u ∈ Finset.univ.filter (fun u : V ↦ G.Adj v u),
          branchMessageContrib G C u v := by
  classical
  have hscore := rootScore_def G C v
  rw [defect_def]
  linarith

/-- Score decomposition of configuration mass at $v$ over `G.neighborFinset v`
(`sections/upper.tex:34–36`, Equation (16)). -/
theorem config_eq_neg_defect_sub_sum_contrib [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (C : V → ℕ) (v : V) :
    (C v : ℤ) =
      -defect G C v - ∑ u ∈ G.neighborFinset v, branchMessageContrib G C u v := by
  rw [config_eq_neg_defect_sub_sum_filter_contrib G C v]
  congr 1
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext u
  simp [SimpleGraph.mem_neighborFinset]

/-- An edge $uv$ is *retained* under configuration $C$ when $u \sim v$ and both $T_{u \mid v}$
and $T_{v \mid u}$ contain an occupied vertex (`sections/upper.tex:20–23`). -/
def IsRetainedEdge [Fintype V] (G : SimpleGraph V) (C : V → ℕ) (u v : V) : Prop :=
  G.Adj u v ∧ IsBranchOccupied G C u v ∧ IsBranchOccupied G C v u

lemma isRetainedEdge_def [Fintype V] (G : SimpleGraph V) (C : V → ℕ) (u v : V) :
    IsRetainedEdge G C u v =
      (G.Adj u v ∧ IsBranchOccupied G C u v ∧ IsBranchOccupied G C v u) := by rfl

theorem isRetainedEdge_iff [Fintype V] {G : SimpleGraph V} {C : V → ℕ} {u v : V} :
    IsRetainedEdge G C u v ↔
      G.Adj u v ∧ IsBranchOccupied G C u v ∧ IsBranchOccupied G C v u := by rfl

theorem IsRetainedEdge.adj [Fintype V] {G : SimpleGraph V} {C : V → ℕ} {u v : V}
    (h : IsRetainedEdge G C u v) : G.Adj u v :=
  h.1

theorem IsRetainedEdge.occupied_left [Fintype V] {G : SimpleGraph V} {C : V → ℕ} {u v : V}
    (h : IsRetainedEdge G C u v) : IsBranchOccupied G C u v :=
  h.2.1

theorem IsRetainedEdge.occupied_right [Fintype V] {G : SimpleGraph V} {C : V → ℕ} {u v : V}
    (h : IsRetainedEdge G C u v) : IsBranchOccupied G C v u :=
  h.2.2

theorem IsRetainedEdge.symm [Fintype V] {G : SimpleGraph V} {C : V → ℕ} {u v : V}
    (h : IsRetainedEdge G C u v) : IsRetainedEdge G C v u :=
  ⟨h.1.symm, h.2.2, h.2.1⟩

theorem isRetainedEdge_comm [Fintype V] {G : SimpleGraph V} {C : V → ℕ} {u v : V} :
    IsRetainedEdge G C u v ↔ IsRetainedEdge G C v u :=
  ⟨IsRetainedEdge.symm, IsRetainedEdge.symm⟩

/-! ### Lemma 5.1 (`lem:upper-support`): Support separation -/

/-- In an acyclic graph, the two sides $T_{u \mid v}$ and $T_{v \mid u}$ of any edge $uv$ are
disjoint (`sections/upper.tex:39`). -/
theorem edgeSide_disjoint_of_isAcyclic [Fintype V] {G : SimpleGraph V} (hG : G.IsAcyclic)
    {u v : V} (hadj : G.Adj u v) :
    Disjoint (G.edgeSide u v) (G.edgeSide v u) :=
  (isAcyclic_iff_forall_adj_isBridge.mp hG hadj).disjoint_edgeSide

theorem edgeSide_disjoint_of_isTree [Fintype V] {G : SimpleGraph V} (hT : G.IsTree)
    {u v : V} (hadj : G.Adj u v) :
    Disjoint (G.edgeSide u v) (G.edgeSide v u) :=
  edgeSide_disjoint_of_isAcyclic hT.isAcyclic hadj

/-- In a tree, the complement of $T_{u \mid v}$ is $T_{v \mid u}$ (`sections/upper.tex:39`). -/
theorem compl_edgeSide_of_isTree [Fintype V] [DecidableEq V] {G : SimpleGraph V} (hT : G.IsTree)
    {u v : V} (hadj : G.Adj u v) :
    (G.edgeSide u v)ᶜ = G.edgeSide v u :=
  (isAcyclic_iff_forall_adj_isBridge.mp hT.isAcyclic hadj).compl_edgeSide hT.connected.preconnected

/-- In a tree, the two sides $T_{u \mid v}$ and $T_{v \mid u}$ of an edge partition $V(T)$
(`sections/upper.tex:39`, Lemma 5.1). -/
theorem edgeSide_union_of_isTree [Fintype V] [DecidableEq V] {G : SimpleGraph V} (hT : G.IsTree)
    {u v : V} (hadj : G.Adj u v) :
    G.edgeSide u v ∪ G.edgeSide v u = Finset.univ := by
  rw [← compl_edgeSide_of_isTree hT hadj, Finset.union_compl]

theorem mem_edgeSide_iff_notMem_edgeSide_of_isTree [Fintype V] {G : SimpleGraph V} (hT : G.IsTree)
    {u v : V} (hadj : G.Adj u v) (x : V) :
    x ∈ G.edgeSide v u ↔ x ∉ G.edgeSide u v := by
  classical
  rw [← compl_edgeSide_of_isTree hT hadj, Finset.mem_compl]

theorem mem_edgeSide_or_mem_edgeSide_of_isTree [Fintype V] {G : SimpleGraph V} (hT : G.IsTree)
    (u v x : V) :
    x ∈ G.edgeSide u v ∨ x ∈ G.edgeSide v u :=
  (hT.connected u x).mem_edgeSide_or_mem_edgeSide

/-- If $C(o) > 0$, at least one side of every edge in a tree is occupied
(`sections/upper.tex:51–52`). -/
theorem isBranchOccupied_or_symm_of_isTree [Fintype V] {G : SimpleGraph V} (hT : G.IsTree)
    {C : V → ℕ} {o : V} (ho : 0 < C o) (u v : V) :
    IsBranchOccupied G C u v ∨ IsBranchOccupied G C v u := by
  rcases mem_edgeSide_or_mem_edgeSide_of_isTree hT u v o with h | h
  · exact Or.inl (isBranchOccupied_iff.mpr ⟨o, h, ho⟩)
  · exact Or.inr (isBranchOccupied_iff.mpr ⟨o, h, ho⟩)

/-- Every nonretained edge of a tree (when $C(o) > 0$) has exactly one occupied side and one empty
side (`sections/upper.tex:39–40`, Lemma 5.1). -/
theorem nonretained_edge_exact_one_occupied_of_isTree [Fintype V] {G : SimpleGraph V}
    (hT : G.IsTree) {C : V → ℕ} {o : V} (ho : 0 < C o) {u v : V} (hadj : G.Adj u v)
    (hnot : ¬ IsRetainedEdge G C u v) :
    (IsBranchOccupied G C u v ∧ ¬ IsBranchOccupied G C v u) ∨
      (¬ IsBranchOccupied G C u v ∧ IsBranchOccupied G C v u) := by
  rcases isBranchOccupied_or_symm_of_isTree hT ho u v with h1 | h2
  · exact Or.inl ⟨h1, fun h2 ↦ hnot ⟨hadj, h1, h2⟩⟩
  · exact Or.inr ⟨fun h1 ↦ hnot ⟨hadj, h1, h2⟩, h2⟩

/-- Every edge on a path between two occupied vertices in a tree is retained
(`sections/upper.tex:40–41`, Lemma 5.1). -/
theorem isRetainedEdge_of_mem_edges_path_occupied [Fintype V] {G : SimpleGraph V} (hT : G.IsTree)
    {C : V → ℕ} {x y u v : V} (hx : 0 < C x) (hy : 0 < C y) {p : G.Walk x y} (hp : p.IsPath)
    (he : s(u, v) ∈ p.edges) :
    IsRetainedEdge G C u v := by
  have hadj : G.Adj u v := p.adj_of_mem_edges he
  rcases mem_edgeSide_or_mem_edgeSide_of_isTree hT u v x with hxu | hxv
  · have hy_not : y ∉ G.edgeSide u v :=
      (hp.mem_edges_iff_notMem_edgeSide hT.isAcyclic hxu).mp he
    have hyv : y ∈ G.edgeSide v u :=
      (mem_edgeSide_iff_notMem_edgeSide_of_isTree hT hadj y).mpr hy_not
    exact ⟨hadj, isBranchOccupied_iff.mpr ⟨x, hxu, hx⟩, isBranchOccupied_iff.mpr ⟨y, hyv, hy⟩⟩
  · have he' : s(v, u) ∈ p.edges := by simpa [Sym2.eq_swap] using he
    have hy_not : y ∉ G.edgeSide v u :=
      (hp.mem_edges_iff_notMem_edgeSide hT.isAcyclic hxv).mp he'
    have hyu : y ∈ G.edgeSide u v :=
      (mem_edgeSide_iff_notMem_edgeSide_of_isTree hT hadj.symm y).mpr hy_not
    exact ⟨hadj, isBranchOccupied_iff.mpr ⟨y, hyu, hy⟩, isBranchOccupied_iff.mpr ⟨x, hxv, hx⟩⟩

/-- Path characterization of retained edges (`sections/upper.tex:40–41`, Lemma 5.1):
an edge $uv$ of a tree is retained if and only if it lies on a path between two occupied
vertices. -/
theorem isRetainedEdge_iff_exists_path_between_occupied [Fintype V] {G : SimpleGraph V}
    (hT : G.IsTree) {C : V → ℕ} {u v : V} (hadj : G.Adj u v) :
    IsRetainedEdge G C u v ↔
      ∃ (x y : V) (p : G.Walk x y), 0 < C x ∧ 0 < C y ∧ p.IsPath ∧ s(u, v) ∈ p.edges := by
  constructor
  · rintro ⟨-, hocc_u, hocc_v⟩
    rcases isBranchOccupied_iff.mp hocc_u with ⟨x, hxu, hx⟩
    rcases isBranchOccupied_iff.mp hocc_v with ⟨y, hyv, hy⟩
    obtain ⟨p, hp, -⟩ := hT.existsUnique_path x y
    have hy_not : y ∉ G.edgeSide u v :=
      (mem_edgeSide_iff_notMem_edgeSide_of_isTree hT hadj y).mp hyv
    have he : s(u, v) ∈ p.edges :=
      (hp.mem_edges_iff_notMem_edgeSide hT.isAcyclic hxu).mpr hy_not
    exact ⟨x, y, p, hx, hy, hp, he⟩
  · rintro ⟨x, y, p, hx, hy, hp, he⟩
    exact isRetainedEdge_of_mem_edges_path_occupied hT hx hy hp he

/-- In an acyclic graph, if a path starts and ends in $T_{u \mid v}$, every vertex on the path
lies in $T_{u \mid v}$. -/
theorem mem_edgeSide_of_mem_support_of_isPath [Fintype V] {G : SimpleGraph V} (hG : G.IsAcyclic)
    {u v x y z : V} (hadj : G.Adj u v) {p : G.Walk x y} (hp : p.IsPath)
    (hx : x ∈ G.edgeSide u v) (hy : y ∈ G.edgeSide u v) (hz : z ∈ p.support) :
    z ∈ G.edgeSide u v := by
  have hbr : G.IsBridge s(u, v) := isAcyclic_iff_forall_adj_isBridge.mp hG hadj
  have hx' : x ∈ G.bridgeReachSet u v := by
    rw [← coe_edgeSide_eq_bridgeReachSet]; exact hx
  have hy' : y ∈ G.bridgeReachSet u v := by
    rw [← coe_edgeSide_eq_bridgeReachSet]; exact hy
  have hz' : z ∈ G.bridgeReachSet u v :=
    hbr.mem_bridgeReachSet_of_mem_support_of_isPath hp hx' hy' hz
  rw [← coe_edgeSide_eq_bridgeReachSet] at hz'
  exact hz'

/-- If $uv$ is retained and $x$ is an occupied vertex in $T_{u \mid v}$, then every edge on the
path from $u$ to $x$ is retained (`sections/upper.tex:42–43`, Lemma 5.1). -/
theorem isRetainedEdge_of_mem_edges_path_to_occupied [Fintype V] {G : SimpleGraph V}
    (hT : G.IsTree) {C : V → ℕ} {u v x a b : V} (hret : IsRetainedEdge G C u v)
    (hx_mem : x ∈ G.edgeSide u v) (hx_pos : 0 < C x) {p : G.Walk u x} (hp : p.IsPath)
    (he : s(a, b) ∈ p.edges) :
    IsRetainedEdge G C a b := by
  have hab : G.Adj a b := p.adj_of_mem_edges he
  have ha_supp : a ∈ p.support := Walk.fst_mem_support_of_mem_edges p he
  have ha_uv : a ∈ G.edgeSide u v :=
    mem_edgeSide_of_mem_support_of_isPath hT.isAcyclic hret.adj hp
      (G.self_mem_edgeSide u v) hx_mem ha_supp
  rcases isBranchOccupied_iff.mp hret.occupied_right with ⟨y, hy_vu, hy_pos⟩
  obtain ⟨q, hq, -⟩ := hT.existsUnique_path v y
  have hnot_ab_q : s(a, b) ∉ (Walk.cons hret.adj q).edges := by
    intro hmem
    have hb_uv : b ∈ G.edgeSide u v :=
      mem_edgeSide_of_mem_support_of_isPath hT.isAcyclic hret.adj hp
        (G.self_mem_edgeSide u v) hx_mem (Walk.snd_mem_support_of_mem_edges p he)
    simp only [Walk.edges_cons, List.mem_cons] at hmem
    rcases hmem with h_eq | hmem_q
    · rcases Sym2.eq_iff.mp h_eq with ⟨_, rfl⟩ | ⟨rfl, _⟩
      · exact (isAcyclic_iff_forall_adj_isBridge.mp hT.isAcyclic hret.adj).notMem_edgeSide hb_uv
      · exact (isAcyclic_iff_forall_adj_isBridge.mp hT.isAcyclic hret.adj).notMem_edgeSide ha_uv
    · have ha_q : a ∈ q.support := Walk.fst_mem_support_of_mem_edges q hmem_q
      have ha_vu : a ∈ G.edgeSide v u :=
        mem_edgeSide_of_mem_support_of_isPath hT.isAcyclic hret.adj.symm hq
          (G.self_mem_edgeSide v u) hy_vu ha_q
      exact (mem_edgeSide_iff_notMem_edgeSide_of_isTree hT hret.adj a).mp ha_vu ha_uv
  rcases mem_edgeSide_or_mem_edgeSide_of_isTree hT a b u with hu_ab | hu_ba
  · have hx_not : x ∉ G.edgeSide a b :=
      (hp.mem_edges_iff_notMem_edgeSide hT.isAcyclic hu_ab).mp he
    have hx_ba : x ∈ G.edgeSide b a :=
      (mem_edgeSide_iff_notMem_edgeSide_of_isTree hT hab x).mpr hx_not
    have hy_ab : y ∈ G.edgeSide a b := by
      have hu_br : u ∈ G.bridgeReachSet a b := by
        rw [← coe_edgeSide_eq_bridgeReachSet]; exact hu_ab
      have hy_br : y ∈ G.bridgeReachSet a b :=
        Walk.mem_bridgeReachSet_of_mem_support_of_notMem_edges hu_br hnot_ab_q
          (Walk.end_mem_support _)
      rw [← coe_edgeSide_eq_bridgeReachSet] at hy_br
      exact hy_br
    exact ⟨hab, isBranchOccupied_iff.mpr ⟨y, hy_ab, hy_pos⟩,
      isBranchOccupied_iff.mpr ⟨x, hx_ba, hx_pos⟩⟩
  · have he' : s(b, a) ∈ p.edges := by simpa [Sym2.eq_swap] using he
    have hx_not : x ∉ G.edgeSide b a :=
      (hp.mem_edges_iff_notMem_edgeSide hT.isAcyclic hu_ba).mp he'
    have hx_ab : x ∈ G.edgeSide a b :=
      (mem_edgeSide_iff_notMem_edgeSide_of_isTree hT hab.symm x).mpr hx_not
    have hnot_ba_q : s(b, a) ∉ (Walk.cons hret.adj q).edges := by
      simpa [Sym2.eq_swap] using hnot_ab_q
    have hy_ba : y ∈ G.edgeSide b a := by
      have hu_br : u ∈ G.bridgeReachSet b a := by
        rw [← coe_edgeSide_eq_bridgeReachSet]; exact hu_ba
      have hy_br : y ∈ G.bridgeReachSet b a :=
        Walk.mem_bridgeReachSet_of_mem_support_of_notMem_edges hu_br hnot_ba_q
          (Walk.end_mem_support _)
      rw [← coe_edgeSide_eq_bridgeReachSet] at hy_br
      exact hy_br
    exact ⟨hab, isBranchOccupied_iff.mpr ⟨x, hx_ab, hx_pos⟩,
      isBranchOccupied_iff.mpr ⟨y, hy_ba, hy_pos⟩⟩

/-- If $uv$ is retained and no other retained edge is incident with $u$, then $C(u) > 0$
(`sections/upper.tex:43–45`, Lemma 5.1). -/
theorem pos_of_isRetainedEdge_of_unique_incident [Fintype V] {G : SimpleGraph V} (hT : G.IsTree)
    {C : V → ℕ} {u v : V} (hret : IsRetainedEdge G C u v)
    (huniq : ∀ w : V, IsRetainedEdge G C u w → w = v) :
    0 < C u := by
  rcases isBranchOccupied_iff.mp hret.occupied_left with ⟨x, hx_mem, hx_pos⟩
  by_cases hxu : x = u
  · subst hxu; exact hx_pos
  · obtain ⟨p, hp, -⟩ := hT.existsUnique_path u x
    cases p with
    | nil => exact (hxu rfl).elim
    | @cons _ w _ hadj_uw p' =>
      have he : s(u, w) ∈ (Walk.cons hadj_uw p').edges := by simp
      have hret_uw : IsRetainedEdge G C u w :=
        isRetainedEdge_of_mem_edges_path_to_occupied hT hret hx_mem hx_pos hp he
      have hw_eq_v : w = v := huniq w hret_uw
      subst hw_eq_v
      have hw_mem : w ∈ G.edgeSide u w :=
        mem_edgeSide_of_mem_support_of_isPath hT.isAcyclic hret.adj hp
          (G.self_mem_edgeSide u w) hx_mem (by simp)
      exact ((isAcyclic_iff_forall_adj_isBridge.mp hT.isAcyclic hret.adj).notMem_edgeSide
        hw_mem).elim

/-- An endpoint on the empty side of an edge is incident with no retained edge
(`sections/upper.tex:46–47`, Lemma 5.1). -/
theorem not_isRetainedEdge_of_not_isBranchOccupied [Fintype V] {G : SimpleGraph V}
    (hG : G.IsAcyclic) {C : V → ℕ} {u v : V} (hadj : G.Adj u v)
    (hemp : ¬ IsBranchOccupied G C v u) (w : V) :
    ¬ IsRetainedEdge G C v w := by
  intro hret
  by_cases hwu : w = u
  · subst hwu
    exact hemp hret.occupied_left
  · have hsub : G.edgeSide w v ⊂ G.edgeSide v u :=
      edgeSide_ssubset_of_isAcyclic hG hret.adj hwu
    rcases isBranchOccupied_iff.mp hret.occupied_right with ⟨x, hx_wv, hx_pos⟩
    exact hemp (isBranchOccupied_iff.mpr ⟨x, hsub.subset hx_wv, hx_pos⟩)

theorem not_isRetainedEdge_symm_of_not_isBranchOccupied [Fintype V] {G : SimpleGraph V}
    (hG : G.IsAcyclic) {C : V → ℕ} {u v : V} (hadj : G.Adj u v)
    (hemp : ¬ IsBranchOccupied G C v u) (w : V) :
    ¬ IsRetainedEdge G C w v := by
  rw [isRetainedEdge_comm]
  exact not_isRetainedEdge_of_not_isBranchOccupied hG hadj hemp w

/-! ## Local defect equations and Lemma 5.2 (`lem:upper-classification`) -/

/-- First local defect equation for a retained edge $uv$ (`sections/upper.tex:74–76`, Eq. (17)):
$$d_{u \to v} = F(-\delta_u - d_{v \to u}).$$ -/
theorem retained_edge_message_eq_left [Fintype V] {G : SimpleGraph V} (hG : G.IsAcyclic)
    {C : V → ℕ} {u v : V} (hret : IsRetainedEdge G C u v) :
    branchMessageInt G C u v = transfer (-defect G C u - branchMessageInt G C v u) := by
  rw [branchMessageInt_eq_transfer_rootScore_sub_of_isAcyclic hG C hret.adj,
    rootScore_eq_neg_defect, branchMessageContrib_of_occupied hret.occupied_right]

/-- Second local defect equation for a retained edge $uv$ (`sections/upper.tex:74–76`, Eq. (17)):
$$d_{v \to u} = F(-\delta_v - d_{u \to v}).$$ -/
theorem retained_edge_message_eq_right [Fintype V] {G : SimpleGraph V} (hG : G.IsAcyclic)
    {C : V → ℕ} {u v : V} (hret : IsRetainedEdge G C u v) :
    branchMessageInt G C v u = transfer (-defect G C v - branchMessageInt G C u v) :=
  retained_edge_message_eq_left hG hret.symm

/-- Pair of local defect equations for a retained edge $uv$ (`sections/upper.tex:74–76`,
Equation (17)). -/
theorem retained_edge_message_eq [Fintype V] {G : SimpleGraph V} (hG : G.IsAcyclic)
    {C : V → ℕ} {u v : V} (hret : IsRetainedEdge G C u v) :
    branchMessageInt G C u v = transfer (-defect G C u - branchMessageInt G C v u) ∧
      branchMessageInt G C v u = transfer (-defect G C v - branchMessageInt G C u v) :=
  ⟨retained_edge_message_eq_left hG hret, retained_edge_message_eq_right hG hret⟩

/-- An *oriented state* $u \to v$ for message pair $(a, b)$ and endpoint defects
$(\delta_u, \delta_v)$ (`sections/upper.tex:84–90`, Equation (18)):
$$a \ge 0,\quad b = -2(a + \delta_v) - 3,\quad
  \delta_u = 2\delta_v \lor (\delta_u = 2\delta_v + 3 \land a > 0).$$ -/
def IsOrientedEdgeState (a b δu δv : ℤ) : Prop :=
  0 ≤ a ∧ b = -2 * (a + δv) - 3 ∧ (δu = 2 * δv ∨ (δu = 2 * δv + 3 ∧ 0 < a))

lemma isOrientedEdgeState_def (a b δu δv : ℤ) :
    IsOrientedEdgeState a b δu δv =
      (0 ≤ a ∧ b = -2 * (a + δv) - 3 ∧ (δu = 2 * δv ∨ (δu = 2 * δv + 3 ∧ 0 < a))) := by rfl

theorem isOrientedEdgeState_iff {a b δu δv : ℤ} :
    IsOrientedEdgeState a b δu δv ↔
      0 ≤ a ∧ b = -2 * (a + δv) - 3 ∧ (δu = 2 * δv ∨ (δu = 2 * δv + 3 ∧ 0 < a)) := by rfl

/-- A *two-negative state* for message pair $(a, b)$ and endpoint defects $(\delta_u, \delta_v)$
(`sections/upper.tex:91–95`, Equation (19)):
$$a = -(2r + 1),\quad b = -(2q + 1),\quad \delta_u = r + 2q,\quad \delta_v = q + 2r
  \qquad (r, q \in \mathbb{N}).$$ -/
def IsTwoNegativeEdgeState (a b δu δv : ℤ) : Prop :=
  ∃ r q : ℕ,
    a = -(2 * (r : ℤ) + 1) ∧
    b = -(2 * (q : ℤ) + 1) ∧
    δu = (r : ℤ) + 2 * (q : ℤ) ∧
    δv = (q : ℤ) + 2 * (r : ℤ)

lemma isTwoNegativeEdgeState_def (a b δu δv : ℤ) :
    IsTwoNegativeEdgeState a b δu δv =
      (∃ r q : ℕ,
        a = -(2 * (r : ℤ) + 1) ∧
        b = -(2 * (q : ℤ) + 1) ∧
        δu = (r : ℤ) + 2 * (q : ℤ) ∧
        δv = (q : ℤ) + 2 * (r : ℤ)) := by rfl

theorem isTwoNegativeEdgeState_iff {a b δu δv : ℤ} :
    IsTwoNegativeEdgeState a b δu δv ↔
      ∃ r q : ℕ,
        a = -(2 * (r : ℤ) + 1) ∧
        b = -(2 * (q : ℤ) + 1) ∧
        δu = (r : ℤ) + 2 * (q : ℤ) ∧
        δv = (q : ℤ) + 2 * (r : ℤ) := by rfl

theorem IsTwoNegativeEdgeState.symm {a b δu δv : ℤ} (h : IsTwoNegativeEdgeState a b δu δv) :
    IsTwoNegativeEdgeState b a δv δu := by
  rcases h with ⟨r, q, ha, hb, hδu, hδv⟩
  exact ⟨q, r, hb, ha, hδv, hδu⟩

/-- An oriented state $u \to v$ is *defective* when its head defect $\delta_v$ is positive
(`sections/upper.tex:129–130`). -/
def IsDefectiveOrientedEdgeState (a b δu δv : ℤ) : Prop :=
  IsOrientedEdgeState a b δu δv ∧ 0 < δv

lemma isDefectiveOrientedEdgeState_def (a b δu δv : ℤ) :
    IsDefectiveOrientedEdgeState a b δu δv = (IsOrientedEdgeState a b δu δv ∧ 0 < δv) := by rfl

/-- A two-negative state is *defective* when $r + q > 0$ (`sections/upper.tex:130`). -/
def IsDefectiveTwoNegativeEdgeState (a b δu δv : ℤ) : Prop :=
  ∃ r q : ℕ,
    0 < r + q ∧
    a = -(2 * (r : ℤ) + 1) ∧
    b = -(2 * (q : ℤ) + 1) ∧
    δu = (r : ℤ) + 2 * (q : ℤ) ∧
    δv = (q : ℤ) + 2 * (r : ℤ)

lemma isDefectiveTwoNegativeEdgeState_def (a b δu δv : ℤ) :
    IsDefectiveTwoNegativeEdgeState a b δu δv =
      (∃ r q : ℕ,
        0 < r + q ∧
        a = -(2 * (r : ℤ) + 1) ∧
        b = -(2 * (q : ℤ) + 1) ∧
        δu = (r : ℤ) + 2 * (q : ℤ) ∧
        δv = (q : ℤ) + 2 * (r : ℤ)) := by rfl

theorem isDefectiveTwoNegativeEdgeState_iff_defect_pos {a b δu δv : ℤ} :
    IsDefectiveTwoNegativeEdgeState a b δu δv ↔
      IsTwoNegativeEdgeState a b δu δv ∧ (0 < δu ∨ 0 < δv) := by
  constructor
  · rintro ⟨r, q, hrq, ha, hb, hδu, hδv⟩
    refine ⟨⟨r, q, ha, hb, hδu, hδv⟩, ?_⟩
    omega
  · rintro ⟨⟨r, q, ha, hb, hδu, hδv⟩, hpos⟩
    refine ⟨r, q, ?_, ha, hb, hδu, hδv⟩
    omega

/-- The *neutral* state $(-1, -1)$ with both endpoint defects zero
(`sections/upper.tex:130–132`). -/
def IsNeutralEdgeState (a b δu δv : ℤ) : Prop :=
  a = -1 ∧ b = -1 ∧ δu = 0 ∧ δv = 0

lemma isNeutralEdgeState_def (a b δu δv : ℤ) :
    IsNeutralEdgeState a b δu δv = (a = -1 ∧ b = -1 ∧ δu = 0 ∧ δv = 0) := by rfl

theorem isTwoNegativeEdgeState_iff_defective_or_neutral {a b δu δv : ℤ} :
    IsTwoNegativeEdgeState a b δu δv ↔
      IsDefectiveTwoNegativeEdgeState a b δu δv ∨ IsNeutralEdgeState a b δu δv := by
  constructor
  · rintro ⟨r, q, ha, hb, hδu, hδv⟩
    by_cases hrq : 0 < r + q
    · exact Or.inl ⟨r, q, hrq, ha, hb, hδu, hδv⟩
    · refine Or.inr ?_
      rw [isNeutralEdgeState_def]
      omega
  · rintro (⟨r, q, _, ha, hb, hδu, hδv⟩ | ⟨ha, hb, hδu, hδv⟩)
    · exact ⟨r, q, ha, hb, hδu, hδv⟩
    · exact ⟨0, 0, by omega, by omega, by omega, by omega⟩

/-- Both messages of a solution to Equation (17) with $\delta_u, \delta_v \ge 0$ cannot be
nonnegative (`sections/upper.tex:97`, Lemma 5.2). -/
theorem not_both_messages_nonneg {a b δu δv : ℤ} (hδu : 0 ≤ δu) (hδv : 0 ≤ δv)
    (ha : a = transfer (-δu - b)) (hb : b = transfer (-δv - a)) :
    ¬ (0 ≤ a ∧ 0 ≤ b) := by
  simp only [transfer_def] at ha hb
  split_ifs at ha hb <;> omega

/-- Uniqueness of parameters $(r, q) \in \mathbb{N}^2$ in a two-negative state
(`sections/upper.tex:91`, Lemma 5.2). -/
theorem isTwoNegativeEdgeState_params_eq {a b : ℤ} {r q : ℕ}
    (ha : a = -(2 * (r : ℤ) + 1)) (hb : b = -(2 * (q : ℤ) + 1)) :
    r = ((-a - 1) / 2).toNat ∧ q = ((-b - 1) / 2).toNat := by
  omega

theorem isTwoNegativeEdgeState_unique {a b : ℤ} {r₁ q₁ r₂ q₂ : ℕ}
    (h₁ : a = -(2 * (r₁ : ℤ) + 1) ∧ b = -(2 * (q₁ : ℤ) + 1))
    (h₂ : a = -(2 * (r₂ : ℤ) + 1) ∧ b = -(2 * (q₂ : ℤ) + 1)) :
    r₁ = r₂ ∧ q₁ = q₂ := by
  omega

/-- Classification of retained edge states (`sections/upper.tex:79–127`, Lemma 5.2):
for $\delta_u, \delta_v \ge 0$, $(a, b)$ satisfies $a = F(-\delta_u - b)$ and
$b = F(-\delta_v - a)$ if and only if it is an oriented state $u \to v$, an oriented state
$v \to u$, or a two-negative state. -/
theorem edge_equations_iff_classification {a b δu δv : ℤ} (hδu : 0 ≤ δu) (hδv : 0 ≤ δv) :
    (a = transfer (-δu - b) ∧ b = transfer (-δv - a)) ↔
      (IsOrientedEdgeState a b δu δv ∨
        IsOrientedEdgeState b a δv δu ∨
        IsTwoNegativeEdgeState a b δu δv) := by
  constructor
  · rintro ⟨ha, hb⟩
    by_cases ha_nonneg : 0 ≤ a
    · left
      have hz_le : -δv - a ≤ 1 := by omega
      have hb_eq : b = -2 * (a + δv) - 3 := by
        rw [hb, transfer_of_le_one hz_le]
        ring
      have ha_pre : (0 < a ∧ -δu - b = 2 * a) ∨ -δu - b = 2 * a + 3 :=
        (transfer_eq_nonneg_iff ha_nonneg).mp ha.symm
      refine ⟨ha_nonneg, hb_eq, ?_⟩
      rcases ha_pre with ⟨ha_pos, h1⟩ | h2
      · exact Or.inr ⟨by omega, ha_pos⟩
      · exact Or.inl (by omega)
    · by_cases hb_nonneg : 0 ≤ b
      · right; left
        have hz_le : -δu - b ≤ 1 := by omega
        have ha_eq : a = -2 * (b + δu) - 3 := by
          rw [ha, transfer_of_le_one hz_le]
          ring
        have hb_pre : (0 < b ∧ -δv - a = 2 * b) ∨ -δv - a = 2 * b + 3 :=
          (transfer_eq_nonneg_iff hb_nonneg).mp hb.symm
        refine ⟨hb_nonneg, ha_eq, ?_⟩
        rcases hb_pre with ⟨hb_pos, h1⟩ | h2
        · exact Or.inr ⟨by omega, hb_pos⟩
        · exact Or.inl (by omega)
      · right; right
        have ha_lt : transfer (-δu - b) < 0 := by omega
        have hb_lt : transfer (-δv - a) < 0 := by omega
        have hzu : -δu - b ≤ 1 := transfer_lt_zero_iff.mp ha_lt
        have hzv : -δv - a ≤ 1 := transfer_lt_zero_iff.mp hb_lt
        have ha_lin : a = 2 * (-δu - b) - 3 := by rw [ha, transfer_of_le_one hzu]
        have hb_lin : b = 2 * (-δv - a) - 3 := by rw [hb, transfer_of_le_one hzv]
        refine ⟨(1 - (-δu - b)).toNat, (1 - (-δv - a)).toNat, ?_, ?_, ?_, ?_⟩ <;> omega
  · rintro (⟨ha_nonneg, hb_eq, hδ⟩ | ⟨hb_nonneg, ha_eq, hδ⟩ | ⟨r, q, ha_eq, hb_eq, hδu_eq, hδv_eq⟩)
    · simp only [transfer_def]
      split_ifs <;> omega
    · simp only [transfer_def]
      split_ifs <;> omega
    · simp only [transfer_def]
      split_ifs <;> omega

/-- Classification of retained edge states specialized to a retained edge $uv$ of an acyclic graph
with $\delta_u, \delta_v \ge 0$ (`sections/upper.tex:79–98`, Lemma 5.2). -/
theorem retained_edge_classification [Fintype V] {G : SimpleGraph V} (hG : G.IsAcyclic)
    {C : V → ℕ} {u v : V} (hret : IsRetainedEdge G C u v)
    (hδu : 0 ≤ defect G C u) (hδv : 0 ≤ defect G C v) :
    IsOrientedEdgeState (branchMessageInt G C u v) (branchMessageInt G C v u)
        (defect G C u) (defect G C v) ∨
      IsOrientedEdgeState (branchMessageInt G C v u) (branchMessageInt G C u v)
        (defect G C v) (defect G C u) ∨
      IsTwoNegativeEdgeState (branchMessageInt G C u v) (branchMessageInt G C v u)
        (defect G C u) (defect G C v) :=
  (edge_equations_iff_classification hδu hδv).mp (retained_edge_message_eq hG hret)

theorem retained_edge_not_both_nonneg [Fintype V] {G : SimpleGraph V} (hG : G.IsAcyclic)
    {C : V → ℕ} {u v : V} (hret : IsRetainedEdge G C u v)
    (hδu : 0 ≤ defect G C u) (hδv : 0 ≤ defect G C v) :
    ¬ (0 ≤ branchMessageInt G C u v ∧ 0 ≤ branchMessageInt G C v u) :=
  not_both_messages_nonneg hδu hδv
    (retained_edge_message_eq_left hG hret)
    (retained_edge_message_eq_right hG hret)

/-! ## Section 5.2: Owners, orientations, and auxiliary weights -/

/-- The endpoint of an edge $uv$ that is farther from the chosen occupied vertex $o$
(`sections/upper.tex:138`). -/
noncomputable def fartherEndpoint (G : SimpleGraph V) (o u v : V) : V :=
  if G.dist o u < G.dist o v then v else u

lemma fartherEndpoint_def (G : SimpleGraph V) (o u v : V) :
    fartherEndpoint G o u v = if G.dist o u < G.dist o v then v else u := by rfl

/-- The owner $\omega(e)$ of an undirected edge $e \in \mathrm{Sym2}(V)$ with respect to $o$:
the unique endpoint farther from $o$ (`sections/upper.tex:138`). -/
noncomputable def edgeOwner (G : SimpleGraph V) (o : V) (e : Sym2 V) : V := by
  classical
  exact if h : ∃ u v : V, e = s(u, v) ∧ G.dist o u < G.dist o v
    then h.choose_spec.choose
    else o

lemma edgeOwner_def (G : SimpleGraph V) (o : V) (e : Sym2 V) :
    edgeOwner G o e = by
      classical
      exact if h : ∃ u v : V, e = s(u, v) ∧ G.dist o u < G.dist o v
        then h.choose_spec.choose
        else o := by rfl

theorem edgeOwner_eq_of_dist_lt {G : SimpleGraph V} {o u v : V} (h : G.dist o u < G.dist o v) :
    edgeOwner G o s(u, v) = v := by
  classical
  have hex : ∃ u' v' : V, s(u, v) = s(u', v') ∧ G.dist o u' < G.dist o v' := ⟨u, v, rfl, h⟩
  rw [edgeOwner_def]
  split_ifs
  have hspec := hex.choose_spec.choose_spec
  rcases Sym2.eq_iff.mp hspec.1 with ⟨hu, hv⟩ | ⟨hu, hv⟩
  · exact hv.symm
  · rw [← hu, ← hv] at hspec
    omega

theorem edgeOwner_mk_eq_fartherEndpoint_of_dist_ne {G : SimpleGraph V} {o u v : V}
    (hne : G.dist o u ≠ G.dist o v) :
    edgeOwner G o s(u, v) = fartherEndpoint G o u v := by
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · rw [edgeOwner_eq_of_dist_lt hlt, fartherEndpoint_def,
      ite_eq_left_iff.mpr (fun h ↦ (h hlt).elim)]
  · have hnot : ¬ (G.dist o u < G.dist o v) := by omega
    rw [Sym2.eq_swap, edgeOwner_eq_of_dist_lt hgt, fartherEndpoint_def,
      ite_eq_right_iff.mpr (fun h ↦ (hnot h).elim)]

/-- In a tree, `edgeOwner G o s(u, v)` coincides with `fartherEndpoint G o u v` for every edge
$uv$ (`sections/upper.tex:138–139`, Lemma 5.3). -/
theorem edgeOwner_mk_eq_fartherEndpoint {G : SimpleGraph V} (hT : G.IsTree) (o : V) {u v : V}
    (hadj : G.Adj u v) :
    edgeOwner G o s(u, v) = fartherEndpoint G o u v :=
  edgeOwner_mk_eq_fartherEndpoint_of_dist_ne (hT.dist_ne_of_adj o hadj)

/-- In a tree, `fartherEndpoint G o u v` is symmetric on adjacent vertices $u \sim v$
(`sections/upper.tex:138–139`, Lemma 5.3). -/
theorem fartherEndpoint_comm {G : SimpleGraph V} (hT : G.IsTree) (o : V) {u v : V}
    (hadj : G.Adj u v) :
    fartherEndpoint G o u v = fartherEndpoint G o v u := by
  rw [← edgeOwner_mk_eq_fartherEndpoint hT o hadj,
    ← edgeOwner_mk_eq_fartherEndpoint hT o hadj.symm, Sym2.eq_swap]

/-- In a tree, if $o \in T_{u \mid v}$ for an edge $uv$, then $\mathrm{d}_T(o, v) =
\mathrm{d}_T(o, u) + 1$ (`sections/upper.tex:144–146`, Lemma 5.3). -/
theorem dist_eq_add_one_of_mem_edgeSide [Fintype V] {G : SimpleGraph V} (hT : G.IsTree)
    {o u v : V} (hadj : G.Adj u v) (ho : o ∈ G.edgeSide u v) :
    G.dist o v = G.dist o u + 1 := by
  have hbr : G.IsBridge s(u, v) := isAcyclic_iff_forall_adj_isBridge.mp hT.isAcyclic hadj
  have ho_br : o ∈ G.bridgeReachSet u v := by
    rw [← coe_edgeSide_eq_bridgeReachSet]; exact ho
  have h := hbr.dist_eq_add_one_add_of_adj hadj ho_br (G.self_mem_bridgeReachSet v u)
  simp only [dist_self, add_zero] at h
  exact h

theorem dist_add_one_eq_iff_mem_edgeSide [Fintype V] {G : SimpleGraph V} (hT : G.IsTree)
    {o u v : V} (hadj : G.Adj u v) :
    G.dist o u + 1 = G.dist o v ↔ o ∈ G.edgeSide u v := by
  constructor
  · intro hdist
    rcases mem_edgeSide_or_mem_edgeSide_of_isTree hT u v o with h | h
    · exact h
    · have h' := dist_eq_add_one_of_mem_edgeSide hT hadj.symm h
      omega
  · intro ho
    exact (dist_eq_add_one_of_mem_edgeSide hT hadj ho).symm

theorem dist_lt_iff_mem_edgeSide [Fintype V] {G : SimpleGraph V} (hT : G.IsTree)
    {o u v : V} (hadj : G.Adj u v) :
    G.dist o u < G.dist o v ↔ o ∈ G.edgeSide u v := by
  constructor
  · intro hlt
    rcases mem_edgeSide_or_mem_edgeSide_of_isTree hT u v o with h | h
    · exact h
    · have h' := dist_eq_add_one_of_mem_edgeSide hT hadj.symm h
      omega
  · intro ho
    have h' := dist_eq_add_one_of_mem_edgeSide hT hadj ho
    omega

theorem fartherEndpoint_eq_right_iff_mem_edgeSide [Fintype V] {G : SimpleGraph V} (hT : G.IsTree)
    {o u v : V} (hadj : G.Adj u v) :
    fartherEndpoint G o u v = v ↔ o ∈ G.edgeSide u v := by
  rw [fartherEndpoint_def, ← dist_lt_iff_mem_edgeSide hT hadj]
  constructor
  · intro h
    by_contra hnot
    rw [ite_eq_right_iff.mpr (fun h' ↦ (hnot h').elim)] at h
    exact hadj.ne h
  · intro h
    exact ite_eq_left_iff.mpr (fun hnot ↦ (hnot h).elim)

theorem fartherEndpoint_eq_left_iff_mem_edgeSide [Fintype V] {G : SimpleGraph V} (hT : G.IsTree)
    {o u v : V} (hadj : G.Adj u v) :
    fartherEndpoint G o u v = u ↔ o ∈ G.edgeSide v u := by
  rw [fartherEndpoint_comm hT o hadj]
  exact fartherEndpoint_eq_right_iff_mem_edgeSide hT hadj.symm

/-- At most one neighbor $p$ of $w$ in a tree can have $o \in T_{p \mid w}$
(`sections/upper.tex:146–149`, Lemma 5.3). -/
theorem eq_of_adj_of_mem_edgeSide [Fintype V] {G : SimpleGraph V} (hT : G.IsTree)
    {o w p₁ p₂ : V} (h₁ : G.Adj p₁ w) (h₂ : G.Adj p₂ w)
    (ho₁ : o ∈ G.edgeSide p₁ w) (ho₂ : o ∈ G.edgeSide p₂ w) :
    p₁ = p₂ := by
  by_contra hne
  have hsub : G.edgeSide p₁ w ⊂ G.edgeSide w p₂ :=
    edgeSide_ssubset_of_isAcyclic hT.isAcyclic h₁.symm hne
  have ho_wp₂ : o ∈ G.edgeSide w p₂ := hsub.subset ho₁
  exact (mem_edgeSide_iff_notMem_edgeSide_of_isTree hT h₂ o).mp ho_wp₂ ho₂

/-- Edge owners are injective on the edges of a tree (`sections/upper.tex:137–151`, Lemma 5.3). -/
theorem fartherEndpoint_inj [Finite V] {G : SimpleGraph V} (hT : G.IsTree) (o : V)
    {u₁ v₁ u₂ v₂ : V} (h₁ : G.Adj u₁ v₁) (h₂ : G.Adj u₂ v₂)
    (heq : fartherEndpoint G o u₁ v₁ = fartherEndpoint G o u₂ v₂) :
    s(u₁, v₁) = s(u₂, v₂) := by
  cases nonempty_fintype V
  rcases mem_edgeSide_or_mem_edgeSide_of_isTree hT u₁ v₁ o with ho₁ | ho₁ <;>
    rcases mem_edgeSide_or_mem_edgeSide_of_isTree hT u₂ v₂ o with ho₂ | ho₂
  · have hw₁ : fartherEndpoint G o u₁ v₁ = v₁ :=
      (fartherEndpoint_eq_right_iff_mem_edgeSide hT h₁).mpr ho₁
    have hw₂ : fartherEndpoint G o u₂ v₂ = v₂ :=
      (fartherEndpoint_eq_right_iff_mem_edgeSide hT h₂).mpr ho₂
    have hv : v₁ = v₂ := by rw [← hw₁, ← hw₂, heq]
    subst hv
    have hu : u₁ = u₂ := eq_of_adj_of_mem_edgeSide hT h₁ h₂ ho₁ ho₂
    subst hu
    rfl
  · have hw₁ : fartherEndpoint G o u₁ v₁ = v₁ :=
      (fartherEndpoint_eq_right_iff_mem_edgeSide hT h₁).mpr ho₁
    have hw₂ : fartherEndpoint G o u₂ v₂ = u₂ :=
      (fartherEndpoint_eq_left_iff_mem_edgeSide hT h₂).mpr ho₂
    have hv : v₁ = u₂ := by rw [← hw₁, ← hw₂, heq]
    subst hv
    have hu : u₁ = v₂ := eq_of_adj_of_mem_edgeSide hT h₁ h₂.symm ho₁ ho₂
    subst hu
    exact Sym2.eq_swap
  · have hw₁ : fartherEndpoint G o u₁ v₁ = u₁ :=
      (fartherEndpoint_eq_left_iff_mem_edgeSide hT h₁).mpr ho₁
    have hw₂ : fartherEndpoint G o u₂ v₂ = v₂ :=
      (fartherEndpoint_eq_right_iff_mem_edgeSide hT h₂).mpr ho₂
    have hu : u₁ = v₂ := by rw [← hw₁, ← hw₂, heq]
    subst hu
    have hv : v₁ = u₂ := eq_of_adj_of_mem_edgeSide hT h₁.symm h₂ ho₁ ho₂
    subst hv
    exact Sym2.eq_swap
  · have hw₁ : fartherEndpoint G o u₁ v₁ = u₁ :=
      (fartherEndpoint_eq_left_iff_mem_edgeSide hT h₁).mpr ho₁
    have hw₂ : fartherEndpoint G o u₂ v₂ = u₂ :=
      (fartherEndpoint_eq_left_iff_mem_edgeSide hT h₂).mpr ho₂
    have hu : u₁ = u₂ := by rw [← hw₁, ← hw₂, heq]
    subst hu
    have hv : v₁ = v₂ := eq_of_adj_of_mem_edgeSide hT h₁.symm h₂.symm ho₁ ho₂
    subst hv
    rfl

/-- `edgeOwner G o` is injective on `G.edgeSet` (`sections/upper.tex:138–139`, Lemma 5.3). -/
theorem edgeOwner_injOn_edgeSet [Finite V] {G : SimpleGraph V} (hT : G.IsTree) (o : V) :
    Set.InjOn (edgeOwner G o) G.edgeSet := by
  intro e₁ he₁ e₂ he₂ heq
  induction e₁ using Sym2.ind with
  | _ u₁ v₁ =>
    induction e₂ using Sym2.ind with
    | _ u₂ v₂ =>
      have h₁ : G.Adj u₁ v₁ := he₁
      have h₂ : G.Adj u₂ v₂ := he₂
      rw [edgeOwner_mk_eq_fartherEndpoint hT o h₁,
        edgeOwner_mk_eq_fartherEndpoint hT o h₂] at heq
      exact fartherEndpoint_inj hT o h₁ h₂ heq

/-- If $C(o) > 0$ and $T_{v \mid u}$ is empty, then $\omega(uv) = v$
(`sections/upper.tex:139–140`, Lemma 5.3). -/
theorem fartherEndpoint_eq_right_of_not_isBranchOccupied [Fintype V] {G : SimpleGraph V}
    (hT : G.IsTree) {C : V → ℕ} {o u v : V} (ho : 0 < C o) (hadj : G.Adj u v)
    (hemp : ¬ IsBranchOccupied G C v u) :
    fartherEndpoint G o u v = v := by
  rw [fartherEndpoint_eq_right_iff_mem_edgeSide hT hadj]
  rcases mem_edgeSide_or_mem_edgeSide_of_isTree hT u v o with h | h
  · exact h
  · exact (hemp (isBranchOccupied_iff.mpr ⟨o, h, ho⟩)).elim

theorem edgeOwner_eq_right_of_not_isBranchOccupied [Fintype V] {G : SimpleGraph V}
    (hT : G.IsTree) {C : V → ℕ} {o u v : V} (ho : 0 < C o) (hadj : G.Adj u v)
    (hemp : ¬ IsBranchOccupied G C v u) :
    edgeOwner G o s(u, v) = v := by
  rw [edgeOwner_mk_eq_fartherEndpoint hT o hadj,
    fartherEndpoint_eq_right_of_not_isBranchOccupied hT ho hadj hemp]

/-! ### Auxiliary partial orientation (`sections/upper.tex:153–158`) -/

/-- The auxiliary partial orientation $u \to v$ on a tree $T$ with chosen occupied vertex $o$
(`sections/upper.tex:153–158`):
- retains the direction $u \to v$ of every oriented state ($d_{u \to v} \ge 0$), including those
  with zero head defect;
- directs each defective two-negative retained edge toward its owner $\omega(uv) = v$
  ($\mathrm{d}_T(o, u) < \mathrm{d}_T(o, v)$);
- leaves neutral edges and nonretained edges unoriented. -/
def AuxArrow [Fintype V] (G : SimpleGraph V) (C : V → ℕ) (o u v : V) : Prop :=
  IsRetainedEdge G C u v ∧
    (0 ≤ branchMessageInt G C u v ∨
      (branchMessageInt G C u v < 0 ∧ branchMessageInt G C v u < 0 ∧
        (0 < defect G C u ∨ 0 < defect G C v) ∧ G.dist o u < G.dist o v))

lemma auxArrow_def [Fintype V] (G : SimpleGraph V) (C : V → ℕ) (o u v : V) :
    AuxArrow G C o u v =
      (IsRetainedEdge G C u v ∧
        (0 ≤ branchMessageInt G C u v ∨
          (branchMessageInt G C u v < 0 ∧ branchMessageInt G C v u < 0 ∧
            (0 < defect G C u ∨ 0 < defect G C v) ∧ G.dist o u < G.dist o v))) := by rfl

theorem auxArrow_iff [Fintype V] {G : SimpleGraph V} {C : V → ℕ} {o u v : V} :
    AuxArrow G C o u v ↔
      IsRetainedEdge G C u v ∧
        (0 ≤ branchMessageInt G C u v ∨
          (branchMessageInt G C u v < 0 ∧ branchMessageInt G C v u < 0 ∧
            (0 < defect G C u ∨ 0 < defect G C v) ∧ G.dist o u < G.dist o v)) := by rfl

theorem AuxArrow.isRetainedEdge [Fintype V] {G : SimpleGraph V} {C : V → ℕ} {o u v : V}
    (h : AuxArrow G C o u v) : IsRetainedEdge G C u v :=
  h.1

theorem AuxArrow.adj [Fintype V] {G : SimpleGraph V} {C : V → ℕ} {o u v : V}
    (h : AuxArrow G C o u v) : G.Adj u v :=
  h.1.adj

theorem AuxArrow.of_nonneg [Fintype V] {G : SimpleGraph V} {C : V → ℕ} {o u v : V}
    (hret : IsRetainedEdge G C u v) (h : 0 ≤ branchMessageInt G C u v) :
    AuxArrow G C o u v :=
  ⟨hret, Or.inl h⟩

theorem AuxArrow.of_two_negative [Fintype V] {G : SimpleGraph V} {C : V → ℕ} {o u v : V}
    (hret : IsRetainedEdge G C u v) (ha : branchMessageInt G C u v < 0)
    (hb : branchMessageInt G C v u < 0) (hδ : 0 < defect G C u ∨ 0 < defect G C v)
    (hdist : G.dist o u < G.dist o v) :
    AuxArrow G C o u v :=
  ⟨hret, Or.inr ⟨ha, hb, hδ, hdist⟩⟩

/-- No edge has both auxiliary directions (`sections/upper.tex:156–157`). -/
theorem AuxArrow.asymm [Fintype V] {G : SimpleGraph V} (hG : G.IsAcyclic) {C : V → ℕ}
    {o u v : V} (hδu : 0 ≤ defect G C u) (hδv : 0 ≤ defect G C v)
    (h : AuxArrow G C o u v) :
    ¬ AuxArrow G C o v u := by
  intro h'
  have hnot_both := retained_edge_not_both_nonneg hG h.isRetainedEdge hδu hδv
  rcases h.2 with ha | ⟨ha, hb, -, hdist⟩ <;> rcases h'.2 with hb' | ⟨hb', ha', -, hdist'⟩
  · exact hnot_both ⟨ha, hb'⟩
  · omega
  · omega
  · omega

/-! ### Directed paths, auxiliary heights $h(v)$, and auxiliary weights $A_v = 2^{h(v)}$ -/

/-- In an acyclic graph, the length of any simple path between $u$ and $v$ equals their graph
distance $\mathrm{d}_G(u, v)$. -/
theorem dist_eq_length_of_isPath {G : SimpleGraph V} (hG : G.IsAcyclic) {u v : V}
    {p : G.Walk u v} (hp : p.IsPath) :
    G.dist u v = p.length := by
  obtain ⟨q, hq, hq_len⟩ := p.reachable.exists_path_of_dist
  have hpq : p = q :=
    Subtype.ext_iff.mp ((isAcyclic_iff_subsingleton_path.mp hG u v).elim ⟨p, hp⟩ ⟨q, hq⟩)
  rw [hpq, hq_len]

/-- Existence of a directed auxiliary walk of length $k$ from $s$ to $v$
(`sections/upper.tex:160–161`). -/
def HasAuxPathOfLength [Fintype V] (G : SimpleGraph V) (C : V → ℕ) (o : V) :
    ℕ → V → V → Prop
  | 0, s, v => s = v
  | k + 1, s, v => ∃ u : V, HasAuxPathOfLength G C o k s u ∧ AuxArrow G C o u v

@[simp]
theorem hasAuxPathOfLength_zero [Fintype V] (G : SimpleGraph V) (C : V → ℕ) (o s v : V) :
    HasAuxPathOfLength G C o 0 s v ↔ s = v := by rfl

@[simp]
theorem hasAuxPathOfLength_succ [Fintype V] (G : SimpleGraph V) (C : V → ℕ) (o : V)
    (k : ℕ) (s v : V) :
    HasAuxPathOfLength G C o (k + 1) s v ↔
      ∃ u : V, HasAuxPathOfLength G C o k s u ∧ AuxArrow G C o u v := by rfl

/-- Because $G$ has no undirected cycle and `AuxArrow` has no opposite arrows, every directed
auxiliary walk of length $k$ from $s$ to $v$ forms a simple path in $G$ of length $k$ that no
outgoing auxiliary arrow from $v$ can re-enter (`sections/upper.tex:157–168`). -/
theorem HasAuxPathOfLength.exists_isPath [Fintype V] {G : SimpleGraph V} (hG : G.IsAcyclic)
    {C : V → ℕ} (hδ : ∀ w : V, 0 ≤ defect G C w) {o : V} {k : ℕ} {s v : V}
    (h : HasAuxPathOfLength G C o k s v) :
    ∃ p : G.Walk s v, p.IsPath ∧ p.length = k ∧
      ∀ w : V, AuxArrow G C o v w → w ∉ p.support := by
  induction k generalizing v with
  | zero =>
    rw [hasAuxPathOfLength_zero] at h
    subst h
    refine ⟨Walk.nil, Walk.IsPath.nil, rfl, fun w hw hmem ↦ ?_⟩
    simp only [Walk.support_nil, List.mem_singleton] at hmem
    exact hw.adj.ne hmem.symm
  | succ k ih =>
    rcases h with ⟨u, hku, huv⟩
    obtain ⟨q, hq_path, hq_len, hq_notMem⟩ := ih hku
    have hv_notMem : v ∉ q.support := hq_notMem v huv
    refine ⟨q.concat huv.adj, hq_path.concat hv_notMem huv.adj, by simp [hq_len],
      fun w hvw hw_mem ↦ ?_⟩
    have hrev_path : (q.concat huv.adj).reverse.IsPath :=
      (hq_path.concat hv_notMem huv.adj).reverse
    have hw_rev : w ∈ (q.concat huv.adj).reverse.support := by
      rw [Walk.support_reverse, List.mem_reverse]
      exact hw_mem
    have h_eq_snd : w = (q.concat huv.adj).reverse.snd :=
      hG.eq_snd_of_adj_start hrev_path hvw.adj hw_rev
    rw [Walk.reverse_concat] at h_eq_snd
    simp only [Walk.snd_cons] at h_eq_snd
    subst w
    exact huv.asymm hG (hδ u) (hδ v) hvw

/-- In an acyclic graph with nonnegative defects, a directed auxiliary path from $s$ to $v$ of
length $k$ has $k = \mathrm{d}_G(s, v)$ (`sections/upper.tex:165–168`). -/
theorem HasAuxPathOfLength.eq_dist [Fintype V] {G : SimpleGraph V} (hG : G.IsAcyclic)
    {C : V → ℕ} (hδ : ∀ w : V, 0 ≤ defect G C w) {o : V} {k : ℕ} {s v : V}
    (h : HasAuxPathOfLength G C o k s v) :
    k = G.dist s v := by
  obtain ⟨p, hp, hlen, -⟩ := h.exists_isPath hG hδ
  rw [← hlen, dist_eq_length_of_isPath hG hp]

/-- In an acyclic graph with nonnegative defects, any directed auxiliary path length is strictly
less than $|V|$ (`sections/upper.tex:165`). -/
theorem HasAuxPathOfLength.lt_card [Fintype V] {G : SimpleGraph V} (hG : G.IsAcyclic)
    {C : V → ℕ} (hδ : ∀ w : V, 0 ≤ defect G C w) {o : V} {k : ℕ} {s v : V}
    (h : HasAuxPathOfLength G C o k s v) :
    k < Fintype.card V := by
  obtain ⟨p, hp, hlen, -⟩ := h.exists_isPath hG hδ
  rw [← hlen]
  exact hp.length_lt

/-- The set of lengths of directed auxiliary paths ending at $v$ (`sections/upper.tex:160–161`). -/
def auxPathLengths [Fintype V] (G : SimpleGraph V) (C : V → ℕ) (o v : V) : Set ℕ :=
  {k : ℕ | ∃ s : V, HasAuxPathOfLength G C o k s v}

lemma auxPathLengths_def [Fintype V] (G : SimpleGraph V) (C : V → ℕ) (o v : V) :
    auxPathLengths G C o v = {k : ℕ | ∃ s : V, HasAuxPathOfLength G C o k s v} := by rfl

theorem zero_mem_auxPathLengths [Fintype V] (G : SimpleGraph V) (C : V → ℕ) (o v : V) :
    0 ∈ auxPathLengths G C o v :=
  ⟨v, rfl⟩

theorem auxPathLengths_nonempty [Fintype V] (G : SimpleGraph V) (C : V → ℕ) (o v : V) :
    (auxPathLengths G C o v).Nonempty :=
  ⟨0, zero_mem_auxPathLengths G C o v⟩

theorem auxPathLengths_bddAbove [Fintype V] {G : SimpleGraph V} (hG : G.IsAcyclic)
    {C : V → ℕ} (hδ : ∀ w : V, 0 ≤ defect G C w) (o v : V) :
    BddAbove (auxPathLengths G C o v) := by
  refine ⟨Fintype.card V, fun k hk ↦ ?_⟩
  rcases hk with ⟨s, hs⟩
  exact (hs.lt_card hG hδ).le

/-- The auxiliary height $h(v)$: the maximum length of a directed auxiliary path ending at $v$,
allowing the path of length zero (`sections/upper.tex:160–161`). -/
noncomputable def auxHeight [Fintype V] (G : SimpleGraph V) (C : V → ℕ) (o v : V) : ℕ :=
  sSup (auxPathLengths G C o v)

lemma auxHeight_def [Fintype V] (G : SimpleGraph V) (C : V → ℕ) (o v : V) :
    auxHeight G C o v = sSup (auxPathLengths G C o v) := by rfl

/-- The auxiliary vertex weight $A_v = 2^{h(v)}$ (`sections/upper.tex:162–164`, Equation (20)). -/
noncomputable def auxWeight [Fintype V] (G : SimpleGraph V) (C : V → ℕ) (o v : V) : ℕ :=
  2 ^ auxHeight G C o v

lemma auxWeight_def [Fintype V] (G : SimpleGraph V) (C : V → ℕ) (o v : V) :
    auxWeight G C o v = 2 ^ auxHeight G C o v := by rfl

@[simp]
theorem one_le_auxWeight [Fintype V] (G : SimpleGraph V) (C : V → ℕ) (o v : V) :
    1 ≤ auxWeight G C o v := by
  rw [auxWeight_def]
  exact Nat.one_le_two_pow

theorem auxWeight_pos [Fintype V] (G : SimpleGraph V) (C : V → ℕ) (o v : V) :
    0 < auxWeight G C o v :=
  one_le_auxWeight G C o v

/-- The maximum length $h(v)$ is attained by some directed auxiliary path ending at $v$
(`sections/upper.tex:165`). -/
theorem auxHeight_mem_auxPathLengths [Fintype V] {G : SimpleGraph V} (hG : G.IsAcyclic)
    {C : V → ℕ} (hδ : ∀ w : V, 0 ≤ defect G C w) (o v : V) :
    auxHeight G C o v ∈ auxPathLengths G C o v :=
  Nat.sSup_mem (auxPathLengths_nonempty G C o v) (auxPathLengths_bddAbove hG hδ o v)

theorem exists_hasAuxPathOfLength_auxHeight [Fintype V] {G : SimpleGraph V} (hG : G.IsAcyclic)
    {C : V → ℕ} (hδ : ∀ w : V, 0 ≤ defect G C w) (o v : V) :
    ∃ s : V, HasAuxPathOfLength G C o (auxHeight G C o v) s v :=
  auxHeight_mem_auxPathLengths hG hδ o v

theorem le_auxHeight_of_hasAuxPathOfLength [Fintype V] {G : SimpleGraph V} (hG : G.IsAcyclic)
    {C : V → ℕ} (hδ : ∀ w : V, 0 ≤ defect G C w) {o s v : V} {k : ℕ}
    (h : HasAuxPathOfLength G C o k s v) :
    k ≤ auxHeight G C o v :=
  le_csSup (auxPathLengths_bddAbove hG hδ o v) ⟨s, h⟩

/-- Height step inequality across an auxiliary arrow $u \to v$ (`sections/upper.tex:169–171`,
Equation (21)): $h(v) \ge h(u) + 1$. -/
theorem auxHeight_add_one_le [Fintype V] {G : SimpleGraph V} (hG : G.IsAcyclic)
    {C : V → ℕ} (hδ : ∀ w : V, 0 ≤ defect G C w) {o u v : V}
    (harrow : AuxArrow G C o u v) :
    auxHeight G C o u + 1 ≤ auxHeight G C o v := by
  obtain ⟨s, hs⟩ := exists_hasAuxPathOfLength_auxHeight hG hδ o u
  exact le_auxHeight_of_hasAuxPathOfLength hG hδ ⟨u, hs, harrow⟩

/-- Weight doubling inequality across an auxiliary arrow $u \to v$ (`sections/upper.tex:169–171`,
Equation (21)): $A_v \ge 2 A_u$. -/
theorem two_mul_auxWeight_le [Fintype V] {G : SimpleGraph V} (hG : G.IsAcyclic)
    {C : V → ℕ} (hδ : ∀ w : V, 0 ≤ defect G C w) {o u v : V}
    (harrow : AuxArrow G C o u v) :
    2 * auxWeight G C o u ≤ auxWeight G C o v := by
  rw [auxWeight_def, auxWeight_def]
  have hle := auxHeight_add_one_le hG hδ harrow
  calc
    2 * 2 ^ auxHeight G C o u = 2 ^ (auxHeight G C o u + 1) := by ring
    _ ≤ 2 ^ auxHeight G C o v := Nat.pow_le_pow_right (by decide) hle

/-- If $h(v) > 0$, there exists an incoming auxiliary arrow $u \to v$ with $h(u) + 1 = h(v)$
(`sections/upper.tex:172–173, 333–337`). -/
theorem exists_auxArrow_auxHeight_add_one_eq [Fintype V] {G : SimpleGraph V} (hG : G.IsAcyclic)
    {C : V → ℕ} (hδ : ∀ w : V, 0 ≤ defect G C w) {o v : V}
    (hpos : 0 < auxHeight G C o v) :
    ∃ u : V, AuxArrow G C o u v ∧ auxHeight G C o u + 1 = auxHeight G C o v := by
  obtain ⟨s, hs⟩ := exists_hasAuxPathOfLength_auxHeight hG hδ o v
  obtain ⟨k, hk⟩ : ∃ k : ℕ, auxHeight G C o v = k + 1 := Nat.exists_eq_succ_of_ne_zero hpos.ne'
  rw [hk] at hs
  rcases hs with ⟨u, hku, huv⟩
  have hle₁ : k ≤ auxHeight G C o u := le_auxHeight_of_hasAuxPathOfLength hG hδ hku
  have hle₂ : auxHeight G C o u + 1 ≤ auxHeight G C o v := auxHeight_add_one_le hG hδ huv
  refine ⟨u, huv, by omega⟩

/-- A vertex has positive height if and only if it has an incoming auxiliary arrow
(`sections/upper.tex:172–173`). -/
theorem auxHeight_pos_iff_exists_auxArrow [Fintype V] {G : SimpleGraph V} (hG : G.IsAcyclic)
    {C : V → ℕ} (hδ : ∀ w : V, 0 ≤ defect G C w) {o v : V} :
    0 < auxHeight G C o v ↔ ∃ u : V, AuxArrow G C o u v := by
  constructor
  · intro hpos
    obtain ⟨u, huv, -⟩ := exists_auxArrow_auxHeight_add_one_eq hG hδ hpos
    exact ⟨u, huv⟩
  · rintro ⟨u, huv⟩
    have hle := auxHeight_add_one_le hG hδ huv
    omega

theorem auxHeight_eq_zero_iff_forall_not_auxArrow [Fintype V] {G : SimpleGraph V}
    (hG : G.IsAcyclic) {C : V → ℕ} (hδ : ∀ w : V, 0 ≤ defect G C w) {o v : V} :
    auxHeight G C o v = 0 ↔ ∀ u : V, ¬ AuxArrow G C o u v := by
  rw [← not_iff_not]
  push Not
  rw [← Nat.pos_iff_ne_zero]
  exact auxHeight_pos_iff_exists_auxArrow hG hδ

/-- The endpoint $v$ on the empty side $T_{v \mid u}$ of any edge $uv$ has auxiliary height zero
(`sections/upper.tex:173–175`). -/
theorem auxHeight_eq_zero_of_not_isBranchOccupied [Fintype V] {G : SimpleGraph V}
    (hG : G.IsAcyclic) {C : V → ℕ} (hδ : ∀ w : V, 0 ≤ defect G C w) (o : V)
    {u v : V} (hadj : G.Adj u v) (hemp : ¬ IsBranchOccupied G C v u) :
    auxHeight G C o v = 0 := by
  rw [auxHeight_eq_zero_iff_forall_not_auxArrow hG hδ]
  intro w hw
  exact not_isRetainedEdge_symm_of_not_isBranchOccupied hG hadj hemp w hw.isRetainedEdge

/-- The endpoint $v$ on the empty side $T_{v \mid u}$ of any edge $uv$ has auxiliary weight one
(`sections/upper.tex:173–175`). -/
theorem auxWeight_eq_one_of_not_isBranchOccupied [Fintype V] {G : SimpleGraph V}
    (hG : G.IsAcyclic) {C : V → ℕ} (hδ : ∀ w : V, 0 ≤ defect G C w) (o : V)
    {u v : V} (hadj : G.Adj u v) (hemp : ¬ IsBranchOccupied G C v u) :
    auxWeight G C o v = 1 := by
  rw [auxWeight_def, auxHeight_eq_zero_of_not_isBranchOccupied hG hδ o hadj hemp, pow_zero]

end Papers.arxiv_2609_31811
