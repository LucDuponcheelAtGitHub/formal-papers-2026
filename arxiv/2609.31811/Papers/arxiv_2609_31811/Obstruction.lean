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
# Section 4: An Extremal Zero-Score Configuration

This module formalizes Section 4 (*An extremal zero-score configuration*,
`sections/obstruction.tex:1–74`) of John Fairfax-Ball, *"The stacking number of a tree"*
(`arXiv:2609.31811v2`):

- The extremal rooted configuration $C_r$ (`obstructionConfig`, Equation (12)) and its mass formula
  $\mathrm{pebblingSize}(C_r) = E_T(r) - 1$ (`pebblingSize_obstructionConfig`);
- The descendant branch height $H_{v \mid p}$ (`obstructionHeight`), its recursive characterization
  on acyclic graphs (`obstructionHeight_eq_of_isAcyclic`, Equation (13)), its closed form on trees
  (`obstructionHeight_eq_closed_form`, Equation (14)), and the root-neighbor summation identity
  $\sum_{u \sim r} H_{u \mid r} = \sigma_T(r) - 1$
  (`sum_obstructionHeight_neighbors_eq_sigmaEstimator_sub_one`, Equation (15));
- Branch occupancy for $C_r$ across every tree edge (`isBranchOccupied_obstructionConfig`), the
  upward message identity $d_{v \to p} = -H_{v \mid p}$ away from the root
  (`branchMessageInt_obstructionConfig_of_notMem`), the zero score at the root
  (`rootScore_obstructionConfig_self`), downward zero-score propagation along edges away from the
  root (`rootScore_obstructionConfig_eq_zero_of_adj`), Theorem 4.1 (`rootScore_obstructionConfig`,
  `obstructionConfig_rootScore_and_pebblingSize`), and the zero-score configuration of mass
  $\mathrm{estim}(T) - 1$ from Corollary 4.2
  (`exists_config_pebblingSize_eq_estim_sub_one_and_rootScore_eq_zero`).
-/

public section

namespace Papers.arxiv_2609_31811

open SimpleGraph Finset

variable {V : Type*}

/-! ## Section 4.1: The extremal configuration $C_r$ and its mass -/

/-- The extremal configuration $C_r : V \to \mathbb{N}$ rooted at $r \in V(T)$
(`sections/obstruction.tex:2–9`, Equation (12)):
$$C_r(v) = \begin{cases}
  \sigma_T(r) - 1, & v = r, \\
  1, & v \ne r \text{ and } \deg_T(v) = 1, \\
  0, & \text{otherwise}.
\end{cases}$$ -/
noncomputable def obstructionConfig [Fintype V] (G : SimpleGraph V) (r v : V) : ℕ := by
  classical
  exact if v = r then sigmaEstimator G r - 1
    else if G.degree v = 1 then 1
    else 0

lemma obstructionConfig_def [Fintype V] (G : SimpleGraph V) (r v : V) :
    obstructionConfig G r v = by
      classical
      exact if v = r then sigmaEstimator G r - 1
        else if G.degree v = 1 then 1
        else 0 := by rfl

@[simp]
theorem obstructionConfig_self [Fintype V] (G : SimpleGraph V) (r : V) :
    obstructionConfig G r r = sigmaEstimator G r - 1 := by
  classical
  simp [obstructionConfig_def]

theorem obstructionConfig_of_ne [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] {r v : V}
    (hvr : v ≠ r) :
    obstructionConfig G r v = if G.degree v = 1 then 1 else 0 := by
  classical
  simp only [obstructionConfig_def, hvr, ↓reduceIte]
  congr!

theorem obstructionConfig_of_ne_of_degree_eq_one [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {r v : V} (hvr : v ≠ r) (hdeg : G.degree v = 1) :
    obstructionConfig G r v = 1 := by
  rw [obstructionConfig_of_ne hvr]
  simp [hdeg]

theorem obstructionConfig_of_ne_of_degree_ne_one [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {r v : V} (hvr : v ≠ r) (hdeg : G.degree v ≠ 1) :
    obstructionConfig G r v = 0 := by
  rw [obstructionConfig_of_ne hvr]
  simp [hdeg]

/-- On any graph, $C_r(r) = \sigma_T(r) - 1 \ge \deg_T(r)$ (`sections/obstruction.tex:48–49`). -/
theorem degree_le_obstructionConfig_self [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (r : V) :
    G.degree r ≤ obstructionConfig G r r := by
  classical
  rw [obstructionConfig_self, sigmaEstimator_def, Nat.add_sub_cancel_left]
  have hr_mem : r ∈ Finset.univ.filter (fun v : V ↦ v = r ∨ 1 < G.degree v) := by
    simp
  have hle :
      G.degree r * 2 ^ G.dist r r ≤
        ∑ v : V with v = r ∨ 1 < G.degree v, G.degree v * 2 ^ G.dist r v :=
    Finset.single_le_sum (f := fun v : V ↦ G.degree v * 2 ^ G.dist r v)
      (fun _ _ ↦ Nat.zero_le _) hr_mem
  rw [G.dist_self, pow_zero, mul_one] at hle
  refine hle.trans (le_of_eq ?_)
  congr!

/-- On a connected graph with at least two vertices, $C_r(r) \ge 1$
(`sections/obstruction.tex:48–49`). -/
theorem one_le_obstructionConfig_self [Fintype V] [Nontrivial V] {G : SimpleGraph V}
    (hconn : G.Connected) (r : V) :
    1 ≤ obstructionConfig G r r := by
  classical
  exact (one_le_degree_of_connected hconn r).trans (degree_le_obstructionConfig_self G r)

/-- Total mass of the extremal configuration $C_r$ (`sections/obstruction.tex:42, 63–64`):
$$|C_r| = \sigma_T(r) - 1 + \ell_T(r) = E_T(r) - 1.$$ -/
theorem pebblingSize_obstructionConfig [Fintype V] (G : SimpleGraph V) (r : V) :
    pebblingSize (obstructionConfig G r) = rootedEstimator G r - 1 := by
  classical
  rw [pebblingSize_def, ← Finset.add_sum_erase _ _ (Finset.mem_univ r), obstructionConfig_self]
  have herase :
      ∑ v ∈ Finset.univ.erase r, obstructionConfig G r v = leafCountOutside G r := by
    have hcongr :
        ∑ v ∈ Finset.univ.erase r, obstructionConfig G r v =
          ∑ v ∈ Finset.univ.erase r, if G.degree v = 1 then 1 else 0 := by
      refine Finset.sum_congr rfl fun v hv ↦ ?_
      exact obstructionConfig_of_ne (Finset.mem_erase.mp hv).1
    rw [hcongr, ← Finset.sum_filter, ← Finset.card_eq_sum_ones, leafCountOutside_def]
    congr 1
    ext v
    simp [and_comm]
  rw [herase, rootedEstimator_def]
  have h1 : 1 ≤ sigmaEstimator G r := one_le_sigmaEstimator G r
  omega

/-! ## Section 4.2: Tree branch decompositions and descendant height $H_v$ -/

/-- Helper: in any graph with $v \sim p$, the set of children $\{u \in V : v \sim u \land u \ne p\}$
is `(G.neighborFinset v).erase p`, which has cardinality $\deg_G(v) - 1$. -/
private theorem filter_adj_ne_eq_erase_neighborFinset [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (v p : V) :
    Finset.univ.filter (fun u : V ↦ G.Adj v u ∧ u ≠ p) = (G.neighborFinset v).erase p := by
  ext u
  simp [SimpleGraph.mem_neighborFinset, and_comm]

private theorem card_filter_adj_ne_of_adj [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {v p : V} (hadj : G.Adj v p) :
    #(Finset.univ.filter (fun u : V ↦ G.Adj v u ∧ u ≠ p)) = G.degree v - 1 := by
  have hp : p ∈ G.neighborFinset v := (G.mem_neighborFinset v p).mpr hadj
  rw [filter_adj_ne_eq_erase_neighborFinset, Finset.card_erase_of_mem hp,
    G.card_neighborFinset_eq_degree]

private theorem one_le_degree_of_adj [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {v p : V} (hadj : G.Adj v p) :
    1 ≤ G.degree v := by
  have hp : p ∈ G.neighborFinset v := (G.mem_neighborFinset v p).mpr hadj
  rw [← G.card_neighborFinset_eq_degree]
  exact Finset.card_pos.mpr ⟨p, hp⟩

private theorem filter_adj_ne_eq_empty_iff_degree_eq_one [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {v p : V} (hadj : G.Adj v p) :
    Finset.univ.filter (fun u : V ↦ G.Adj v u ∧ u ≠ p) = ∅ ↔ G.degree v = 1 := by
  rw [← Finset.card_eq_zero, card_filter_adj_ne_of_adj hadj]
  have h1 : 1 ≤ G.degree v := one_le_degree_of_adj hadj
  omega

private theorem filter_adj_ne_ne_empty_iff_one_lt_degree [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {v p : V} (hadj : G.Adj v p) :
    Finset.univ.filter (fun u : V ↦ G.Adj v u ∧ u ≠ p) ≠ ∅ ↔ 1 < G.degree v := by
  rw [ne_eq, filter_adj_ne_eq_empty_iff_degree_eq_one hadj]
  have h1 : 1 ≤ G.degree v := one_le_degree_of_adj hadj
  omega

/-- Helper: in an acyclic graph, the branches `G.edgeSide u v` over neighbors $u \sim v$ are
pairwise disjoint. -/
private theorem pairwiseDisjoint_edgeSide_of_isAcyclic [Fintype V] {G : SimpleGraph V}
    (hG : G.IsAcyclic) (v : V) :
    {u : V | G.Adj v u}.PairwiseDisjoint (fun u ↦ G.edgeSide u v) := by
  intro u₁ hu₁ u₂ hu₂ h12
  have hsub : G.edgeSide u₁ v ⊆ G.edgeSide v u₂ :=
    (edgeSide_ssubset_of_isAcyclic hG hu₁ h12).subset
  have hbr₂ : G.IsBridge s(u₂, v) := isAcyclic_iff_forall_adj_isBridge.mp hG hu₂.symm
  exact Disjoint.mono_left hsub hbr₂.disjoint_edgeSide.symm

/-- Helper: in an acyclic graph, `G.edgeSide v p` decomposes into `insert v` of the disjoint union
of child branches `G.edgeSide u v` over `{u | G.Adj v u ∧ u ≠ p}`. -/
private theorem edgeSide_eq_insert_biUnion_children_of_isAcyclic [Fintype V] {G : SimpleGraph V}
    (hG : G.IsAcyclic) (v p : V) :
    G.edgeSide v p =
      by
        classical
        exact insert v
          ((Finset.univ.filter (fun u : V ↦ G.Adj v u ∧ u ≠ p)).biUnion
            (fun u ↦ G.edgeSide u v)) := by
  classical
  ext w
  simp only [Finset.mem_insert, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro hw
    by_cases hwv : w = v
    · exact Or.inl hwv
    · have hreach : G.Reachable v w :=
        (G.reachable_of_mem_bridgeReachSet
          (by rw [← G.coe_edgeSide_eq_bridgeReachSet]; exact hw))
      obtain ⟨u, hadj_vu, hw_uv⟩ := hreach.exists_adj_mem_edgeSide hwv
      have hup : u ≠ p := by
        rintro rfl
        have hbr : G.IsBridge s(v, u) := isAcyclic_iff_forall_adj_isBridge.mp hG hadj_vu
        exact Finset.disjoint_left.mp hbr.disjoint_edgeSide hw hw_uv
      exact Or.inr ⟨u, ⟨hadj_vu, hup⟩, hw_uv⟩
  · rintro (rfl | ⟨u, ⟨hadj_vu, hup⟩, hw_uv⟩)
    · exact G.self_mem_edgeSide w p
    · exact (edgeSide_ssubset_of_isAcyclic hG hadj_vu hup).subset hw_uv

private theorem notMem_biUnion_children_edgeSide_of_isAcyclic [Fintype V] {G : SimpleGraph V}
    (hG : G.IsAcyclic) (v p : V) :
    by
      classical
      exact v ∉ (Finset.univ.filter (fun u : V ↦ G.Adj v u ∧ u ≠ p)).biUnion
        (fun u ↦ G.edgeSide u v) := by
  classical
  simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and, not_exists,
    not_and]
  intro u hu
  exact (isAcyclic_iff_forall_adj_isBridge.mp hG hu.1.symm).notMem_edgeSide

/-- Helper: in a tree, `Finset.univ.erase r` is the disjoint union of `G.edgeSide u r` over all
neighbors $u \sim r$. -/
private theorem univ_erase_eq_biUnion_edgeSide_of_isTree [Fintype V] {G : SimpleGraph V}
    (hT : G.IsTree) (r : V) :
    by
      classical
      exact Finset.univ.erase r =
        (Finset.univ.filter (fun u : V ↦ G.Adj r u)).biUnion (fun u ↦ G.edgeSide u r) := by
  classical
  ext w
  simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_biUnion, Finset.mem_filter,
    true_and]
  constructor
  · intro hwr
    exact (hT.connected r w).exists_adj_mem_edgeSide hwr
  · rintro ⟨u, hadj_ru, hw_ur⟩ rfl
    exact (isAcyclic_iff_forall_adj_isBridge.mp hT.isAcyclic hadj_ru.symm).notMem_edgeSide hw_ur

/-- Helper: in a tree, for any neighbor $u \sim x$ and any vertex $w \in B_{u \mid x}$, the distance
from $x$ to $w$ satisfies $\mathrm{dist}_G(x, w) = 1 + \mathrm{dist}_G(u, w)$. -/
theorem dist_eq_one_add_dist_of_mem_edgeSide [Fintype V] {G : SimpleGraph V} (hT : G.IsTree)
    {x u w : V} (hadj : G.Adj x u) (hw : w ∈ G.edgeSide u x) :
    G.dist x w = 1 + G.dist u w := by
  have hbr : G.IsBridge s(x, u) := isAcyclic_iff_forall_adj_isBridge.mp hT.isAcyclic hadj
  have hx : x ∈ G.bridgeReachSet x u := G.self_mem_bridgeReachSet x u
  have hw' : w ∈ G.bridgeReachSet u x := by
    rw [← G.coe_edgeSide_eq_bridgeReachSet]
    exact hw
  have hdist := hT.connected.dist_eq_add_one_add_of_isBridge hbr hx hw'
  rw [G.dist_self, zero_add] at hdist
  exact hdist

/-- The recursive branch height $H_{v \mid p} \in \mathbb{N}$ of a descendant subtree $B_{v \mid p}$
(`sections/obstruction.tex:10–16`, Equation (13)). -/
noncomputable def obstructionHeight [Fintype V] (G : SimpleGraph V) (v p : V) : ℕ := by
  classical
  let children := Finset.univ.filter fun u : V ↦
    G.Adj v u ∧ u ≠ p ∧ #(G.edgeSide u v) < #(G.edgeSide v p)
  exact if children = ∅ then 1
    else 3 + 2 * ∑ u ∈ children.attach,
      have : #(G.edgeSide u.1 v) < #(G.edgeSide v p) := (Finset.mem_filter.mp u.2).2.2.2
      obstructionHeight G u.1 v
termination_by #(G.edgeSide v p)

/-- In an acyclic graph, `obstructionHeight` satisfies the exact recursion of Equation (13)
(`sections/obstruction.tex:11–16`):
$$H_v = \begin{cases}
  1, & v \text{ has no children}, \\
  3 + 2 \sum_{u \text{ child of } v} H_u, & \text{otherwise}.
\end{cases}$$ -/
theorem obstructionHeight_eq_of_isAcyclic [Fintype V] {G : SimpleGraph V} (hG : G.IsAcyclic)
    (v p : V) :
    obstructionHeight G v p =
      by
        classical
        let children := Finset.univ.filter (fun u : V ↦ G.Adj v u ∧ u ≠ p)
        exact if children = ∅ then 1
          else 3 + 2 * ∑ u ∈ children, obstructionHeight G u v := by
  classical
  rw [obstructionHeight]
  have hchildren :
      Finset.univ.filter (fun u : V ↦
          G.Adj v u ∧ u ≠ p ∧ #(G.edgeSide u v) < #(G.edgeSide v p)) =
        Finset.univ.filter (fun u : V ↦ G.Adj v u ∧ u ≠ p) := by
    ext u
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun ⟨h1, h2, _⟩ ↦ ⟨h1, h2⟩,
      fun ⟨h1, h2⟩ ↦ ⟨h1, h2, card_edgeSide_lt_of_isAcyclic hG h1 h2⟩⟩
  dsimp only
  split_ifs with h1 h2 h2
  · rfl
  · exact (h2 (hchildren ▸ h1)).elim
  · exact (h1 (hchildren.symm ▸ h2)).elim
  · congr 2
    rw [Finset.sum_attach _ (fun u ↦ obstructionHeight G u v)]
    exact Finset.sum_congr hchildren fun _ _ ↦ rfl

/-- The heights $H_v$ are positive integers (`sections/obstruction.tex:17`). -/
@[simp]
theorem one_le_obstructionHeight [Fintype V] (G : SimpleGraph V) (v p : V) :
    1 ≤ obstructionHeight G v p := by
  classical
  rw [obstructionHeight]
  dsimp only
  split_ifs <;> omega

/-- Every branch height $H_v$ is odd. -/
theorem obstructionHeight_mod_two [Fintype V] (G : SimpleGraph V) (v p : V) :
    obstructionHeight G v p % 2 = 1 := by
  classical
  rw [obstructionHeight]
  dsimp only
  split_ifs <;> omega

/-- Private induction helper for Equation (14). -/
private theorem obstructionHeight_eq_closed_form_aux [Fintype V] {G : SimpleGraph V}
    (hT : G.IsTree) :
    ∀ (n : ℕ) {v p : V}, G.Adj v p → #(G.edgeSide v p) = n →
      obstructionHeight G v p =
        by
          classical
          exact 1 + 2 * ∑ w ∈ G.edgeSide v p with 1 < G.degree w,
            G.degree w * 2 ^ G.dist v w := by
  classical
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro v p hadj hcard
    rw [obstructionHeight_eq_of_isAcyclic hT.isAcyclic v p]
    dsimp only
    set children := Finset.univ.filter (fun u : V ↦ G.Adj v u ∧ u ≠ p)
    have hdecomp :
        G.edgeSide v p = insert v (children.biUnion (fun u ↦ G.edgeSide u v)) :=
      edgeSide_eq_insert_biUnion_children_of_isAcyclic hT.isAcyclic v p
    have hv_notMem : v ∉ children.biUnion (fun u ↦ G.edgeSide u v) :=
      notMem_biUnion_children_edgeSide_of_isAcyclic hT.isAcyclic v p
    have hdisj :
        (↑children : Set V).PairwiseDisjoint
          (fun u ↦ (G.edgeSide u v).filter (fun w : V ↦ 1 < G.degree w)) := by
      intro u₁ hu₁ u₂ hu₂ h12
      have h1 : G.Adj v u₁ := (Finset.mem_filter.mp hu₁).2.1
      have h2 : G.Adj v u₂ := (Finset.mem_filter.mp hu₂).2.1
      exact Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
        (pairwiseDisjoint_edgeSide_of_isAcyclic hT.isAcyclic v h1 h2 h12)
    split_ifs with h0
    · have hdeg1 : G.degree v = 1 :=
        (filter_adj_ne_eq_empty_iff_degree_eq_one hadj).mp h0
      have hedge : G.edgeSide v p = {v} := by
        simp [hdecomp, h0]
      have hnot_gt : ¬ (1 < G.degree v) := by omega
      have hfilter_empty :
          (G.edgeSide v p).filter (fun w : V ↦ 1 < G.degree w) = ∅ := by
        simp [hedge, Finset.filter_singleton, hnot_gt]
      simp [hfilter_empty]
    · have hdeg_gt : 1 < G.degree v :=
        (filter_adj_ne_ne_empty_iff_one_lt_degree hadj).mp h0
      have hchild_sum :
          ∑ u ∈ children, obstructionHeight G u v =
            ∑ u ∈ children,
              (1 + ∑ w ∈ G.edgeSide u v with 1 < G.degree w,
                G.degree w * 2 ^ G.dist v w) := by
        refine Finset.sum_congr rfl fun u hu ↦ ?_
        have hu_adj : G.Adj v u := (Finset.mem_filter.mp hu).2.1
        have hu_ne : u ≠ p := (Finset.mem_filter.mp hu).2.2
        have hlt : #(G.edgeSide u v) < n :=
          hcard ▸ card_edgeSide_lt_of_isAcyclic hT.isAcyclic hu_adj hu_ne
        rw [ih _ hlt hu_adj.symm rfl, Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun w hw ↦ ?_
        have hw_mem : w ∈ G.edgeSide u v := (Finset.mem_filter.mp hw).1
        rw [dist_eq_one_add_dist_of_mem_edgeSide hT hu_adj hw_mem, pow_add, pow_one]
        ring
      rw [hchild_sum, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one,
        card_filter_adj_ne_of_adj hadj]
      have hfilter_decomp :
          (G.edgeSide v p).filter (fun w : V ↦ 1 < G.degree w) =
            insert v (children.biUnion
              (fun u ↦ (G.edgeSide u v).filter (fun w : V ↦ 1 < G.degree w))) := by
        simp [hdecomp, Finset.filter_insert, hdeg_gt, Finset.filter_biUnion]
      have hv_notMem_filter :
          v ∉ children.biUnion
            (fun u ↦ (G.edgeSide u v).filter (fun w : V ↦ 1 < G.degree w)) := by
        rw [← Finset.filter_biUnion]
        exact fun h ↦ hv_notMem (Finset.filter_subset _ _ h)
      rw [hfilter_decomp, Finset.sum_insert hv_notMem_filter, G.dist_self, pow_zero, mul_one,
        Finset.sum_biUnion hdisj]
      omega

/-- Closed form of the branch height $H_v$ (`sections/obstruction.tex:18–30`, Equation (14)):
for any adjacent vertices $v \sim p$ in a finite tree $T$,
$$H_{v \mid p} = 1 + 2 \sum_{\substack{w \in B_{v \mid p} \\ \deg_T(w) > 1}}
  \deg_T(w) 2^{\mathrm{dist}_T(v, w)}.$$ -/
theorem obstructionHeight_eq_closed_form [Fintype V] {G : SimpleGraph V} (hT : G.IsTree)
    {v p : V} (hadj : G.Adj v p) :
    obstructionHeight G v p =
      by
        classical
        exact 1 + 2 * ∑ w ∈ G.edgeSide v p with 1 < G.degree w,
          G.degree w * 2 ^ G.dist v w :=
  obstructionHeight_eq_closed_form_aux hT _ hadj rfl

/-- Decomposition of $\sigma_T(r) - 1$ into the root degree and non-root internal vertices
(`sections/obstruction.tex:34–36`, second equality of Equation (15)):
$$\sigma_T(r) - 1 = \deg_T(r) + \sum_{\substack{w \ne r \\ \deg_T(w) > 1}}
  \deg_T(w) 2^{\mathrm{dist}_T(r, w)}.$$ -/
theorem sigmaEstimator_sub_one_eq [Fintype V] (G : SimpleGraph V) (r : V) :
    sigmaEstimator G r - 1 =
      by
        classical
        exact G.degree r +
          ∑ w : V with w ≠ r ∧ 1 < G.degree w, G.degree w * 2 ^ G.dist r w := by
  classical
  rw [sigmaEstimator_def, Nat.add_sub_cancel_left]
  have hfilter :
      Finset.univ.filter (fun w : V ↦ w = r ∨ 1 < G.degree w) =
        insert r (Finset.univ.filter (fun w : V ↦ w ≠ r ∧ 1 < G.degree w)) := by
    ext w
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    tauto
  have hr_notMem : r ∉ Finset.univ.filter (fun w : V ↦ w ≠ r ∧ 1 < G.degree w) := by
    simp
  rw [hfilter, Finset.sum_insert hr_notMem, G.dist_self, pow_zero, mul_one]

/-- Summation of branch heights over the children of the root $r$
(`sections/obstruction.tex:31–37`, first equality of Equation (15)):
$$\sum_{u \sim r} H_{u \mid r} = \deg_T(r) + \sum_{\substack{w \ne r \\ \deg_T(w) > 1}}
  \deg_T(w) 2^{\mathrm{dist}_T(r, w)}.$$ -/
theorem sum_obstructionHeight_neighbors_eq [Fintype V] {G : SimpleGraph V} (hT : G.IsTree)
    (r : V) :
    by
      classical
      exact ∑ u ∈ Finset.univ.filter (fun u : V ↦ G.Adj r u), obstructionHeight G u r =
        G.degree r +
          ∑ w : V with w ≠ r ∧ 1 < G.degree w, G.degree w * 2 ^ G.dist r w := by
  classical
  have hsum :
      ∑ u ∈ Finset.univ.filter (fun u : V ↦ G.Adj r u), obstructionHeight G u r =
        ∑ u ∈ Finset.univ.filter (fun u : V ↦ G.Adj r u),
          (1 + ∑ w ∈ G.edgeSide u r with 1 < G.degree w,
            G.degree w * 2 ^ G.dist r w) := by
    refine Finset.sum_congr rfl fun u hu ↦ ?_
    have hadj : G.Adj r u := (Finset.mem_filter.mp hu).2
    rw [obstructionHeight_eq_closed_form hT hadj.symm, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun w hw ↦ ?_
    have hw_mem : w ∈ G.edgeSide u r := (Finset.mem_filter.mp hw).1
    rw [dist_eq_one_add_dist_of_mem_edgeSide hT hadj hw_mem, pow_add, pow_one]
    ring
  rw [hsum, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one]
  have hdeg : #(Finset.univ.filter (fun u : V ↦ G.Adj r u)) = G.degree r := by
    rw [← G.card_neighborFinset_eq_degree]
    congr 1
    ext u
    simp [SimpleGraph.mem_neighborFinset]
  rw [hdeg]
  congr 1
  have hdisj :
      (↑(Finset.univ.filter (fun u : V ↦ G.Adj r u)) : Set V).PairwiseDisjoint
        (fun u ↦ (G.edgeSide u r).filter (fun w : V ↦ 1 < G.degree w)) := by
    intro u₁ hu₁ u₂ hu₂ h12
    have h1 : G.Adj r u₁ := (Finset.mem_filter.mp hu₁).2
    have h2 : G.Adj r u₂ := (Finset.mem_filter.mp hu₂).2
    exact Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
      (pairwiseDisjoint_edgeSide_of_isAcyclic hT.isAcyclic r h1 h2 h12)
  rw [← Finset.sum_biUnion hdisj, ← Finset.filter_biUnion,
    ← univ_erase_eq_biUnion_edgeSide_of_isTree hT r]
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext w
  simp [and_comm]

/-- Root-neighbor height summation identity (`sections/obstruction.tex:31–37`, Equation (15)):
$$\sum_{u \text{ child of } r} H_u = \sigma_T(r) - 1.$$ -/
theorem sum_obstructionHeight_neighbors_eq_sigmaEstimator_sub_one [Fintype V]
    {G : SimpleGraph V} (hT : G.IsTree) (r : V) :
    by
      classical
      exact ∑ u ∈ Finset.univ.filter (fun u : V ↦ G.Adj r u), obstructionHeight G u r =
        sigmaEstimator G r - 1 := by
  classical
  rw [sum_obstructionHeight_neighbors_eq hT r, sigmaEstimator_sub_one_eq G r]

/-! ## Section 4.3: Branch occupancy, messages, and score propagation for $C_r$ -/

/-- Every branch `G.edgeSide v p` across an edge $v \sim p$ in a finite acyclic graph contains
at least one leaf $w \in B_{v \mid p}$ with $\deg_G(w) = 1$ (`sections/obstruction.tex:47–48`). -/
theorem exists_mem_edgeSide_degree_eq_one_of_isAcyclic [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.IsAcyclic) {v p : V} (hadj : G.Adj v p) :
    ∃ w ∈ G.edgeSide v p, G.degree w = 1 := by
  classical
  suffices h : ∀ (n : ℕ) {v p : V}, G.Adj v p → #(G.edgeSide v p) = n →
      ∃ w ∈ G.edgeSide v p, G.degree w = 1 from h _ hadj rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro v p hadj hcard
    set children := Finset.univ.filter (fun u : V ↦ G.Adj v u ∧ u ≠ p)
    by_cases h0 : children = ∅
    · refine ⟨v, G.self_mem_edgeSide v p, ?_⟩
      exact (filter_adj_ne_eq_empty_iff_degree_eq_one hadj).mp h0
    · obtain ⟨u, hu⟩ := Finset.nonempty_iff_ne_empty.mpr h0
      have hu_adj : G.Adj v u := (Finset.mem_filter.mp hu).2.1
      have hu_ne : u ≠ p := (Finset.mem_filter.mp hu).2.2
      have hlt : #(G.edgeSide u v) < n :=
        hcard ▸ card_edgeSide_lt_of_isAcyclic hG hu_adj hu_ne
      obtain ⟨w, hw_mem, hw_deg⟩ := ih _ hlt hu_adj.symm rfl
      exact ⟨w, (edgeSide_ssubset_of_isAcyclic hG hu_adj hu_ne).subset hw_mem, hw_deg⟩

/-- Every descendant branch $B_{v \mid p}$ ($r \notin B_{v \mid p}$) is occupied under $C_r$,
since it contains a leaf other than $r$ (`sections/obstruction.tex:47–48`). -/
theorem isBranchOccupied_obstructionConfig_of_notMem [Fintype V] {G : SimpleGraph V}
    (hG : G.IsAcyclic) {r v p : V} (hadj : G.Adj v p) (hr : r ∉ G.edgeSide v p) :
    IsBranchOccupied G (obstructionConfig G r) v p := by
  classical
  obtain ⟨w, hw_mem, hw_deg⟩ := exists_mem_edgeSide_degree_eq_one_of_isAcyclic hG hadj
  have hwr : w ≠ r := fun h ↦ hr (h ▸ hw_mem)
  rw [isBranchOccupied_iff]
  refine ⟨w, hw_mem, ?_⟩
  rw [obstructionConfig_of_ne_of_degree_eq_one hwr hw_deg]
  exact Nat.zero_lt_one

/-- Every branch $B_{v \mid p}$ containing $r$ ($r \in B_{v \mid p}$) in a connected nontrivial
graph is occupied under $C_r$, since $C_r(r) = \sigma_T(r) - 1 \ge \deg_T(r) \ge 1$
(`sections/obstruction.tex:48–49`). -/
theorem isBranchOccupied_obstructionConfig_of_mem [Fintype V] [Nontrivial V] {G : SimpleGraph V}
    (hconn : G.Connected) {r v p : V} (hr : r ∈ G.edgeSide v p) :
    IsBranchOccupied G (obstructionConfig G r) v p :=
  isBranchOccupied_iff.mpr ⟨r, hr, one_le_obstructionConfig_self hconn r⟩

/-- In a finite tree with at least two vertices, every branch $B_{v \mid p}$ across an edge
$v \sim p$ is occupied under $C_r$ (`sections/obstruction.tex:47–49`). -/
theorem isBranchOccupied_obstructionConfig [Fintype V] [Nontrivial V] {G : SimpleGraph V}
    (hT : G.IsTree) (r : V) {v p : V} (hadj : G.Adj v p) :
    IsBranchOccupied G (obstructionConfig G r) v p := by
  by_cases hr : r ∈ G.edgeSide v p
  · exact isBranchOccupied_obstructionConfig_of_mem hT.connected hr
  · exact isBranchOccupied_obstructionConfig_of_notMem hT.isAcyclic hadj hr

/-- Upward message formula for $C_r$ on descendant branches (`sections/obstruction.tex:50–53`):
whenever $v \sim p$ and $r \notin B_{v \mid p}$,
$$d_{v \to p} = -H_{v \mid p}.$$ -/
theorem branchMessageInt_obstructionConfig_of_notMem [Fintype V] {G : SimpleGraph V}
    (hG : G.IsAcyclic) {r v p : V} (hadj : G.Adj v p) (hr : r ∉ G.edgeSide v p) :
    branchMessageInt G (obstructionConfig G r) v p = - (obstructionHeight G v p : ℤ) := by
  classical
  suffices h : ∀ (n : ℕ) {v p : V}, G.Adj v p → r ∉ G.edgeSide v p →
      #(G.edgeSide v p) = n →
      branchMessageInt G (obstructionConfig G r) v p = - (obstructionHeight G v p : ℤ) from
    h _ hadj hr rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro v p hadj hr hcard
    have hvr : v ≠ r := fun h ↦ hr (h ▸ G.self_mem_edgeSide v p)
    rw [branchMessageInt_eq_of_isAcyclic hG, obstructionHeight_eq_of_isAcyclic hG]
    dsimp only
    set children := Finset.univ.filter (fun u : V ↦ G.Adj v u ∧ u ≠ p)
    have hfilter_occ :
        Finset.univ.filter (fun u : V ↦
            G.Adj v u ∧ u ≠ p ∧ IsBranchOccupied G (obstructionConfig G r) u v) =
          children := by
      ext u
      simp only [children, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨fun ⟨h1, h2, _⟩ ↦ ⟨h1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, h2, ?_⟩⟩
      have hr_uv : r ∉ G.edgeSide u v :=
        fun h ↦ hr ((edgeSide_ssubset_of_isAcyclic hG h1 h2).subset h)
      exact isBranchOccupied_obstructionConfig_of_notMem hG h1.symm hr_uv
    have hsum_ih :
        ∑ u ∈ Finset.univ.filter (fun u : V ↦
            G.Adj v u ∧ u ≠ p ∧ IsBranchOccupied G (obstructionConfig G r) u v),
          branchMessageInt G (obstructionConfig G r) u v =
        - ∑ u ∈ children, (obstructionHeight G u v : ℤ) := by
      rw [hfilter_occ, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun u hu ↦ ?_
      have hu_adj : G.Adj v u := (Finset.mem_filter.mp hu).2.1
      have hu_ne : u ≠ p := (Finset.mem_filter.mp hu).2.2
      have hr_uv : r ∉ G.edgeSide u v :=
        fun h ↦ hr ((edgeSide_ssubset_of_isAcyclic hG hu_adj hu_ne).subset h)
      have hlt : #(G.edgeSide u v) < n :=
        hcard ▸ card_edgeSide_lt_of_isAcyclic hG hu_adj hu_ne
      exact ih _ hlt hu_adj.symm hr_uv rfl
    rw [hsum_ih]
    split_ifs with h0
    · have hdeg1 : G.degree v = 1 :=
        (filter_adj_ne_eq_empty_iff_degree_eq_one hadj).mp h0
      change children = ∅ at h0
      rw [obstructionConfig_of_ne_of_degree_eq_one hvr hdeg1, h0, Finset.sum_empty]
      simp
    · have hdeg_gt : 1 < G.degree v :=
        (filter_adj_ne_ne_empty_iff_one_lt_degree hadj).mp h0
      rw [obstructionConfig_of_ne_of_degree_ne_one hvr (by omega)]
      have hnonneg : 0 ≤ ∑ u ∈ children, (obstructionHeight G u v : ℤ) :=
        Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
      rw [Nat.cast_zero, zero_add, transfer_of_le_one (by omega)]
      push_cast
      ring

/-- Numerical contribution of a descendant branch $B_{v \mid p}$ ($r \notin B_{v \mid p}$) under
$C_r$: $\bar d_{v \to p} = -H_{v \mid p}$ (`sections/obstruction.tex:50–53`). -/
theorem branchMessageContrib_obstructionConfig_of_notMem [Fintype V] {G : SimpleGraph V}
    (hG : G.IsAcyclic) {r v p : V} (hadj : G.Adj v p) (hr : r ∉ G.edgeSide v p) :
    branchMessageContrib G (obstructionConfig G r) v p = - (obstructionHeight G v p : ℤ) := by
  rw [branchMessageContrib_of_occupied (isBranchOccupied_obstructionConfig_of_notMem hG hadj hr),
    branchMessageInt_obstructionConfig_of_notMem hG hadj hr]

/-- The score of $C_r$ at the root $r$ is zero (`sections/obstruction.tex:53–54`):
$$S_r(C_r) = (\sigma_T(r) - 1) - \sum_{u \sim r} H_{u \mid r} = 0.$$ -/
theorem rootScore_obstructionConfig_self [Fintype V] {G : SimpleGraph V} (hT : G.IsTree)
    (r : V) :
    rootScore G (obstructionConfig G r) r = 0 := by
  classical
  rw [rootScore_def, obstructionConfig_self]
  have hsum :
      ∑ u ∈ Finset.univ.filter (fun u : V ↦ G.Adj r u),
        branchMessageContrib G (obstructionConfig G r) u r =
      - ((∑ u ∈ Finset.univ.filter (fun u : V ↦ G.Adj r u),
          obstructionHeight G u r : ℕ) : ℤ) := by
    rw [Nat.cast_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun u hu ↦ ?_
    have hadj : G.Adj r u := (Finset.mem_filter.mp hu).2
    have hr_ur : r ∉ G.edgeSide u r :=
      (isAcyclic_iff_forall_adj_isBridge.mp hT.isAcyclic hadj.symm).notMem_edgeSide
    exact branchMessageContrib_obstructionConfig_of_notMem hT.isAcyclic hadj.symm hr_ur
  rw [hsum, sum_obstructionHeight_neighbors_eq_sigmaEstimator_sub_one hT r]
  ring

/-- Downward score propagation for $C_r$ (`sections/obstruction.tex:56–62`):
if $p$ has score zero ($S_p(C_r) = 0$) and $v \sim p$ is a child of $p$ away from $r$
($r \notin B_{v \mid p}$), then $S_v(C_r) = 0$. -/
theorem rootScore_obstructionConfig_eq_zero_of_adj [Fintype V] [Nontrivial V]
    {G : SimpleGraph V} (hT : G.IsTree) {r v p : V} (hadj : G.Adj v p)
    (hr : r ∉ G.edgeSide v p) (hp : rootScore G (obstructionConfig G r) p = 0) :
    rootScore G (obstructionConfig G r) v = 0 := by
  classical
  have hvr : v ≠ r := fun h ↦ hr (h ▸ G.self_mem_edgeSide v p)
  have hdpv_occ : IsBranchOccupied G (obstructionConfig G r) p v :=
    isBranchOccupied_obstructionConfig hT r hadj.symm
  have hdpv :
      branchMessageContrib G (obstructionConfig G r) p v =
        transfer (obstructionHeight G v p : ℤ) := by
    rw [branchMessageContrib_of_occupied hdpv_occ,
      branchMessageInt_eq_transfer_rootScore_sub_of_isAcyclic hT.isAcyclic _ hadj.symm,
      hp, branchMessageContrib_obstructionConfig_of_notMem hT.isAcyclic hadj hr]
    simp
  rw [rootScore_def]
  set children := Finset.univ.filter (fun u : V ↦ G.Adj v u ∧ u ≠ p)
  have hp_mem : p ∈ Finset.univ.filter (fun u : V ↦ G.Adj v u) := by
    simp [hadj]
  have hfilter :
      (Finset.univ.filter (fun u : V ↦ G.Adj v u)).erase p = children := by
    ext u
    simp [children, and_comm]
  rw [← Finset.add_sum_erase _ _ hp_mem, hfilter, hdpv]
  have hchild_sum :
      ∑ u ∈ children, branchMessageContrib G (obstructionConfig G r) u v =
        - ((∑ u ∈ children, obstructionHeight G u v : ℕ) : ℤ) := by
    rw [Nat.cast_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun u hu ↦ ?_
    have hu_adj : G.Adj v u := (Finset.mem_filter.mp hu).2.1
    have hu_ne : u ≠ p := (Finset.mem_filter.mp hu).2.2
    have hr_uv : r ∉ G.edgeSide u v :=
      fun h ↦ hr ((edgeSide_ssubset_of_isAcyclic hT.isAcyclic hu_adj hu_ne).subset h)
    exact branchMessageContrib_obstructionConfig_of_notMem hT.isAcyclic hu_adj.symm hr_uv
  rw [hchild_sum, obstructionHeight_eq_of_isAcyclic hT.isAcyclic v p]
  dsimp only
  split_ifs with h0
  · have hdeg1 : G.degree v = 1 :=
      (filter_adj_ne_eq_empty_iff_degree_eq_one hadj).mp h0
    change children = ∅ at h0
    rw [obstructionConfig_of_ne_of_degree_eq_one hvr hdeg1, h0, Finset.sum_empty]
    simp
  · have hdeg_gt : 1 < G.degree v :=
      (filter_adj_ne_ne_empty_iff_one_lt_degree hadj).mp h0
    rw [obstructionConfig_of_ne_of_degree_ne_one hvr (by omega)]
    set K : ℕ := ∑ u ∈ children, obstructionHeight G u v
    have hodd : ((3 + 2 * K : ℕ) : ℤ) % 2 ≠ 0 := by omega
    have hge3 : (3 : ℤ) ≤ ((3 + 2 * K : ℕ) : ℤ) := by omega
    rw [transfer_of_odd hge3 hodd]
    omega

/-- Private path-induction helper for Theorem 4.1 (`sections/obstruction.tex:62`). -/
private theorem rootScore_obstructionConfig_of_isPath [Fintype V] [Nontrivial V]
    {G : SimpleGraph V} (hT : G.IsTree) {r v : V} (P : G.Walk v r) (hP : P.IsPath) :
    rootScore G (obstructionConfig G r) v = 0 := by
  induction P with
  | nil => exact rootScore_obstructionConfig_self hT _
  | @cons v p r hadj q ih =>
    have hq : q.IsPath := hP.of_cons
    have hp : rootScore G (obstructionConfig G r) p = 0 := ih hq
    have hr : r ∉ G.edgeSide v p :=
      (hP.mem_edges_iff_notMem_edgeSide hT.isAcyclic (G.self_mem_edgeSide v p)).mp (by simp)
    exact rootScore_obstructionConfig_eq_zero_of_adj hT hadj hr hp

/-- **Theorem 4.1 (Zero score of $C_r$ at every vertex)**
(`sections/obstruction.tex:39–45`, `thm:obstruction`):
in a finite tree $T$ on at least two vertices, $S_v(C_r) = 0$ for every $v \in V(T)$. -/
theorem rootScore_obstructionConfig [Fintype V] [Nontrivial V] {G : SimpleGraph V}
    (hT : G.IsTree) (r v : V) :
    rootScore G (obstructionConfig G r) v = 0 := by
  obtain ⟨P, hP⟩ := hT.connected.exists_isPath v r
  exact rootScore_obstructionConfig_of_isPath hT P hP

/-- **Theorem 4.1 (`thm:obstruction`)** — combined zero-score and mass statement
(`sections/obstruction.tex:39–45`):
for the extremal configuration $C_r$ on a finite tree $T$ with $|V(T)| \ge 2$,
$S_v(C_r) = 0$ for all $v \in V(T)$ and $|C_r| = E_T(r) - 1$. -/
theorem obstructionConfig_rootScore_and_pebblingSize [Fintype V] [Nontrivial V]
    {G : SimpleGraph V} (hT : G.IsTree) (r : V) :
    (∀ v : V, rootScore G (obstructionConfig G r) v = 0) ∧
      pebblingSize (obstructionConfig G r) = rootedEstimator G r - 1 :=
  ⟨rootScore_obstructionConfig hT r, pebblingSize_obstructionConfig G r⟩

/-- **Corollary 4.2 (`cor:extremal-obstruction`, zero-score and mass part)**
(`sections/obstruction.tex:68–74`):
on any finite tree $T$ with $|V(T)| \ge 2$, there is a configuration $C$ of mass
$\mathrm{estim}(T) - 1$ whose rooted score is zero at every vertex. -/
theorem exists_config_pebblingSize_eq_estim_sub_one_and_rootScore_eq_zero
    [Fintype V] [Nontrivial V] {G : SimpleGraph V} (hT : G.IsTree) :
    ∃ C : V → ℕ, pebblingSize C = estim G - 1 ∧ ∀ v : V, rootScore G C v = 0 := by
  obtain ⟨r, hr⟩ := exists_rootedEstimator_eq_estim G
  refine ⟨obstructionConfig G r, ?_, rootScore_obstructionConfig hT r⟩
  rw [pebblingSize_obstructionConfig, hr]

end Papers.arxiv_2609_31811
