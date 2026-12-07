module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wenqian Zhang, "Some lemmas on spectral
   radius of graphs: including an application", arXiv:2601.00621 (v3),
   https://arxiv.org/abs/2601.00621. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Papers.arxiv_2601_00621.Defs

import PaperLib.Combinatorics.PlanarExtremal.CycleReduction
import PaperLib.Combinatorics.StructuralDecomposition.PlanarColoring
import PaperLib.GroupTheory.GeometricGroupTheory.GraphMinor

/-!
# Common-Neighborhood Planarity Bounds and Bridge/Leaf Surgery

This module establishes the common-neighborhood structural bounds ($K_{3,3}$-free degree $\le 2$
and $K_5$-minor acyclicity on $R = N_G(u') \cap N_G(u'')$), together with preservation of
`IsCycleFreePlanar` under component-bridge addition and pendant-leaf re-attachment ($G_1$) for
Section 4 of Wenqian Zhang's *Some lemmas on spectral radius of graphs: including an application*
(`arXiv:2601.00621v3`).

## Main declarations

- `Papers.«arxiv-2601.00621».card_neighbors_inter_common_le_two`,
  `Papers.«arxiv-2601.00621».degree_induce_common_le_two`,
  `Papers.«arxiv-2601.00621».isAcyclic_induce_common_sdiff_singleton`,
  `Papers.«arxiv-2601.00621».isAcyclic_induce_common_of_adj`: degree bounds and acyclicity on the
  common neighborhood $R = N_G(u') \cap N_G(u'')$.
- `Papers.«arxiv-2601.00621».sup_edge_isTopologicallyPlanar_of_not_reachable`,
  `Papers.«arxiv-2601.00621».sup_edge_isCycleFreePlanar_of_not_reachable`: preservation of planarity
  and $C_\ell$-freeness when adding a bridge between two distinct components.
- `Papers.«arxiv-2601.00621».reattachLeafGraph`,
  `Papers.«arxiv-2601.00621».reattachLeafGraph_adj`,
  `Papers.«arxiv-2601.00621».reattachLeaf_isCycleFreePlanar`: surgical graph $G_1$ from Claim 4 of
  Lemma `\label{spanning}`.

## Source correspondence

Corresponds to Section 4 of `Lemmas_on_spectral_radius.tex`
(`arXiv:2601.00621v3`):
- Lines 470–472, 520–526, 550–552, 600–602 (`\label{spanning}`): connected-component bridging,
  Claim 4 leaf re-attachment $G_1$, $K_{3,3}$-free common-neighborhood degree bounds, and
  acyclicity of $G[R]$ / $G[R \setminus \{u_3\}]$.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2601_00621

open SimpleGraph Finset

/-! ### 1. Common-Neighborhood Degree Bound and $K_5$-Minor Acyclicity -/

section CommonNeighborhood

private lemma connected_singleton_induce {V : Type*} (G : SimpleGraph V) (x : V) :
    (G.induce ({x} : Set V)).Connected where
  preconnected := by rintro ⟨a, ha⟩ ⟨b, hb⟩; cases ha; cases hb; exact Reachable.refl _
  nonempty := ⟨⟨x, rfl⟩⟩

private lemma connected_pair_induce {V : Type*} {G : SimpleGraph V} {x y : V} (hxy : G.Adj x y) :
    (G.induce ({x, y} : Set V)).Connected where
  preconnected := by
    rintro ⟨a, rfl | rfl⟩ ⟨b, rfl | rfl⟩
    · exact Reachable.refl _
    · exact Adj.reachable hxy
    · exact Adj.reachable hxy.symm
    · exact Reachable.refl _
  nonempty := ⟨⟨x, Or.inl rfl⟩⟩

/-- In a finite topologically planar graph `G`, for any two distinct vertices `u' ≠ u''` and any
third vertex `v ∉ {u', u''}`, `v` has at most `2` neighbors in the common neighborhood
$R = N_G(u') \cap N_G(u'')$. -/
theorem card_neighbors_inter_common_le_two {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.IsTopologicallyPlanar)
    {u' u'' v : V} (hu : u' ≠ u'') (hvu' : v ≠ u') (hvu'' : v ≠ u'') :
    (Finset.univ.filter fun r : V ↦ G.Adj u' r ∧ G.Adj u'' r ∧ G.Adj v r).card ≤ 2 := by
  let F := Finset.univ.filter fun r : V ↦ G.Adj u' r ∧ G.Adj u'' r ∧ G.Adj v r
  change F.card ≤ 2
  by_contra hgt
  obtain ⟨T, hTsub, hTcard⟩ := Finset.exists_subset_card_eq (show 3 ≤ F.card by omega)
  classical
  let eT : Fin 3 ≃ T := (Fintype.equivFinOfCardEq (by simp [hTcard])).symm
  let r : Fin 3 → V := fun i ↦ (eT i).1
  have hr_adj : ∀ i : Fin 3, G.Adj u' (r i) ∧ G.Adj u'' (r i) ∧ G.Adj v (r i) := fun i ↦
    (Finset.mem_filter.mp (hTsub (eT i).2)).2
  let L : Fin 3 → V := ![u', u'', v]
  have hL_inj : Function.Injective L := fun a b hab ↦ by
    fin_cases a <;> fin_cases b <;> first
      | rfl | exact absurd hab hu | exact absurd hab hu.symm
      | exact absurd hab hvu'.symm | exact absurd hab hvu' | exact absurd hab hvu''.symm
      | exact absurd hab hvu''
  have hL_adj : ∀ (a b : Fin 3), G.Adj (L a) (r b) := fun a b ↦ by
    fin_cases a
    · exact (hr_adj b).1
    · exact (hr_adj b).2.1
    · exact (hr_adj b).2.2
  let f : Copy (completeBipartiteGraph (Fin 3) (Fin 3)) G :=
    { toHom :=
        { toFun := Sum.elim L r
          map_rel' := by
            rintro (a | a) (b | b) h
            · simp at h
            · exact hL_adj a b
            · exact (hL_adj b a).symm
            · simp at h }
      injective' := by
        rintro (a | a) (b | b) h
        · exact congrArg Sum.inl (hL_inj h)
        · exact absurd h (hL_adj a b).ne
        · exact absurd h (hL_adj b a).ne.symm
        · exact congrArg Sum.inr (eT.injective (Subtype.ext h)) }
  exact hG.completeBipartiteGraph_fin3_free ⟨f⟩

/-- For any subset `S₀` of the common neighborhood `R = {v | G.Adj u' v ∧ G.Adj u'' v}` of two
distinct vertices `u' ≠ u''` in a finite topologically planar graph `G`, the induced subgraph
`G.induce S₀` has maximum degree at most `2`. -/
theorem degree_induce_common_le_two {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.IsTopologicallyPlanar)
    {u' u'' : V} (hu : u' ≠ u'') {S₀ : Set V} [DecidablePred (· ∈ S₀)]
    (hS₀ : ∀ v ∈ S₀, G.Adj u' v ∧ G.Adj u'' v) (x : S₀) :
    (G.induce S₀).degree x ≤ 2 := by
  classical
  have hx := hS₀ x.1 x.2
  have hsub : ((G.induce S₀).neighborFinset x).map ⟨Subtype.val, Subtype.val_injective⟩ ⊆
      Finset.univ.filter fun r : V ↦ G.Adj u' r ∧ G.Adj u'' r ∧ G.Adj x.1 r := by
    intro z hz; rcases Finset.mem_map.mp hz with ⟨y, hy, rfl⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hS₀ y.1 y.2).1, (hS₀ y.1 y.2).2,
      ((G.induce S₀).mem_neighborFinset x y).mp hy⟩
  exact ((Finset.card_map _).symm.trans_le (Finset.card_le_card hsub)).trans
    (card_neighbors_inter_common_le_two hG hu hx.1.ne.symm hx.2.ne.symm)

private lemma not_isCycle_of_common_branch_sets {V : Type*} [Finite V] {G : SimpleGraph V}
    (hG : G.IsTopologicallyPlanar) {u' u'' : V} {S₀ : Set V}
    (hS₀ : ∀ v ∈ S₀, G.Adj u' v ∧ G.Adj u'' v)
    (B1 : Set V) (hu''B1 : u'' ∈ B1) (hu'B1 : u' ∉ B1)
    (hB1_disj : Disjoint B1 S₀) (hB1_conn : (G.induce B1).Connected)
    (h01 : ∃ w ∈ B1, G.Adj u' w) :
    (G.induce S₀).IsAcyclic := by
  intro c₀ p hp
  have hlen : 3 ≤ p.length := hp.three_le_length
  let c : ℕ → V := fun i ↦ (p.getVert i).1
  have hc_mem : ∀ i : ℕ, c i ∈ S₀ := fun i ↦ (p.getVert i).2
  have hc_adj : ∀ {i : ℕ}, i < p.length → G.Adj (c i) (c (i + 1)) := fun hi ↦ p.adj_getVert_succ hi
  have hc_inj : ∀ {i j : ℕ}, i ≤ p.length - 1 → j ≤ p.length - 1 → c i = c j → i = j :=
    fun hi hj hcij ↦ hp.getVert_injOn' hi hj (Subtype.ext hcij)
  let tailSet : Set V := {x : V | ∃ i : ℕ, 2 ≤ i ∧ i ≤ p.length - 1 ∧ x = c i}
  have htail_sub : tailSet ⊆ S₀ := by rintro x ⟨i, _, _, rfl⟩; exact hc_mem i
  have htail_conn : (G.induce tailSet).Connected :=
    { preconnected := fun ⟨x, hx⟩ ⟨y, hy⟩ ↦ by
        have hreach2 : ∀ (i : ℕ) (hi2 : 2 ≤ i) (hi : i ≤ p.length - 1),
            (G.induce tailSet).Reachable ⟨c 2, ⟨2, le_rfl, by omega, rfl⟩⟩
              ⟨c i, ⟨i, hi2, hi, rfl⟩⟩ := fun i hi2 hi ↦ by
          induction i, hi2 using Nat.le_induction with
          | base => exact Reachable.refl _
          | succ k hk ih => exact (ih (by omega)).trans (Adj.reachable (hc_adj (by omega)))
        rcases hx with ⟨i, hi2, hi, rfl⟩; rcases hy with ⟨j, hj2, hj, rfl⟩
        exact (hreach2 i hi2 hi).symm.trans (hreach2 j hj2 hj)
      nonempty := ⟨⟨c 2, ⟨2, le_rfl, by omega, rfl⟩⟩⟩ }
  let B : Fin 5 → Set V
    | ⟨0, _⟩ => {u'} | ⟨1, _⟩ => B1 | ⟨2, _⟩ => {c 0} | ⟨3, _⟩ => {c 1} | ⟨4, _⟩ => tailSet
  have hu'S₀ : u' ∉ S₀ := fun h ↦ (hS₀ u' h).1.ne rfl
  have hlast_adj : G.Adj (c (p.length - 1)) (c 0) := by
    simpa [c, Walk.penultimate] using p.adj_penultimate hp.not_nil
  have hmodel : IsMinorModel (completeGraph (Fin 5)) G B := by
    refine (isMinorModel_iff (completeGraph (Fin 5)) G B).mpr ⟨?_, ?_, ?_, ?_⟩
    · intro k; fin_cases k
      · exact ⟨u', rfl⟩
      · exact ⟨u'', hu''B1⟩
      · exact ⟨c 0, rfl⟩
      · exact ⟨c 1, rfl⟩
      · exact ⟨c 2, 2, le_rfl, by omega, rfl⟩
    · intro k; fin_cases k
      · exact connected_singleton_induce G u'
      · exact hB1_conn
      · exact connected_singleton_induce G (c 0)
      · exact connected_singleton_induce G (c 1)
      · exact htail_conn
    · intro i j hij
      fin_cases i <;> fin_cases j <;> try exact absurd rfl hij
      · exact Set.disjoint_singleton_left.mpr hu'B1
      · exact Set.disjoint_singleton_left.mpr fun h ↦ hu'S₀ (h ▸ hc_mem 0)
      · exact Set.disjoint_singleton_left.mpr fun h ↦ hu'S₀ (h ▸ hc_mem 1)
      · exact Set.disjoint_singleton_left.mpr fun h ↦ hu'S₀ (htail_sub h)
      · exact Set.disjoint_singleton_right.mpr hu'B1
      · exact Set.disjoint_singleton_right.mpr (Set.disjoint_right.mp hB1_disj (hc_mem 0))
      · exact Set.disjoint_singleton_right.mpr (Set.disjoint_right.mp hB1_disj (hc_mem 1))
      · exact hB1_disj.mono_right htail_sub
      · exact Set.disjoint_singleton_right.mpr fun h ↦ hu'S₀ (h ▸ hc_mem 0)
      · exact Set.disjoint_singleton_left.mpr (Set.disjoint_right.mp hB1_disj (hc_mem 0))
      · exact Set.disjoint_singleton.mpr fun h ↦ by have := hc_inj (by omega) (by omega) h; omega
      · exact Set.disjoint_singleton_left.mpr fun ⟨_, _, hi, hci⟩ ↦ by
          have := hc_inj (by omega) hi hci; omega
      · exact Set.disjoint_singleton_right.mpr fun h ↦ hu'S₀ (h ▸ hc_mem 1)
      · exact Set.disjoint_singleton_left.mpr (Set.disjoint_right.mp hB1_disj (hc_mem 1))
      · exact Set.disjoint_singleton.mpr fun h ↦ by have := hc_inj (by omega) (by omega) h; omega
      · exact Set.disjoint_singleton_left.mpr fun ⟨_, _, hi, hci⟩ ↦ by
          have := hc_inj (by omega) hi hci; omega
      · exact Set.disjoint_singleton_right.mpr fun h ↦ hu'S₀ (htail_sub h)
      · exact hB1_disj.symm.mono_left htail_sub
      · exact Set.disjoint_singleton_right.mpr fun ⟨_, _, hi, hci⟩ ↦ by
          have := hc_inj hi (by omega) hci.symm; omega
      · exact Set.disjoint_singleton_right.mpr fun ⟨_, _, hi, hci⟩ ↦ by
          have := hc_inj hi (by omega) hci.symm; omega
    · intro i j hij
      fin_cases i <;> fin_cases j <;> try exact absurd rfl hij
      · obtain ⟨w, hw1, hwu'⟩ := h01; exact ⟨u', rfl, w, hw1, hwu'⟩
      · exact ⟨u', rfl, c 0, rfl, (hS₀ (c 0) (hc_mem 0)).1⟩
      · exact ⟨u', rfl, c 1, rfl, (hS₀ (c 1) (hc_mem 1)).1⟩
      · exact ⟨u', rfl, c 2, ⟨2, le_rfl, by omega, rfl⟩, (hS₀ (c 2) (hc_mem 2)).1⟩
      · obtain ⟨w, hw1, hwu'⟩ := h01; exact ⟨w, hw1, u', rfl, hwu'.symm⟩
      · exact ⟨u'', hu''B1, c 0, rfl, (hS₀ (c 0) (hc_mem 0)).2⟩
      · exact ⟨u'', hu''B1, c 1, rfl, (hS₀ (c 1) (hc_mem 1)).2⟩
      · exact ⟨u'', hu''B1, c 2, ⟨2, le_rfl, by omega, rfl⟩, (hS₀ (c 2) (hc_mem 2)).2⟩
      · exact ⟨c 0, rfl, u', rfl, (hS₀ (c 0) (hc_mem 0)).1.symm⟩
      · exact ⟨c 0, rfl, u'', hu''B1, (hS₀ (c 0) (hc_mem 0)).2.symm⟩
      · exact ⟨c 0, rfl, c 1, rfl, hc_adj (by omega)⟩
      · exact ⟨c 0, rfl, c (p.length - 1), ⟨p.length - 1, by omega, le_rfl, rfl⟩, hlast_adj.symm⟩
      · exact ⟨c 1, rfl, u', rfl, (hS₀ (c 1) (hc_mem 1)).1.symm⟩
      · exact ⟨c 1, rfl, u'', hu''B1, (hS₀ (c 1) (hc_mem 1)).2.symm⟩
      · exact ⟨c 1, rfl, c 0, rfl, (hc_adj (by omega)).symm⟩
      · exact ⟨c 1, rfl, c 2, ⟨2, le_rfl, by omega, rfl⟩, hc_adj (by omega)⟩
      · exact ⟨c 2, ⟨2, le_rfl, by omega, rfl⟩, u', rfl, (hS₀ (c 2) (hc_mem 2)).1.symm⟩
      · exact ⟨c 2, ⟨2, le_rfl, by omega, rfl⟩, u'', hu''B1, (hS₀ (c 2) (hc_mem 2)).2.symm⟩
      · exact ⟨c (p.length - 1), ⟨p.length - 1, by omega, le_rfl, rfl⟩, c 0, rfl, hlast_adj⟩
      · exact ⟨c 2, ⟨2, le_rfl, by omega, rfl⟩, c 1, rfl, (hc_adj (by omega)).symm⟩
  exact ((isTopologicallyPlanar_iff_isWagnerPlanar G).mp hG).not_isMinor_completeGraph_fin5
    ⟨B, hmodel⟩

/-- If `u₃` belongs to the common neighborhood `R = {v | G.Adj u' v ∧ G.Adj u'' v}` of two
distinct vertices `u' ≠ u''` in a finite topologically planar graph `G`, then
`G.induce (R \ {u₃})` is acyclic (otherwise contracting `u'' u₃` yields a $K_5$ minor). -/
theorem isAcyclic_induce_common_sdiff_singleton {V : Type*} [Finite V] {G : SimpleGraph V}
    (hG : G.IsTopologicallyPlanar) {u' u'' u₃ : V} (hu : u' ≠ u'')
    (hu₃ : G.Adj u' u₃ ∧ G.Adj u'' u₃) :
    (G.induce ({v : V | G.Adj u' v ∧ G.Adj u'' v} \ {u₃})).IsAcyclic := by
  refine not_isCycle_of_common_branch_sets hG (fun _ hv ↦ hv.1) {u'', u₃}
    (Or.inl rfl) ?_ ?_ (connected_pair_induce hu₃.2) ⟨u₃, Or.inr rfl, hu₃.1⟩
  · rintro (rfl | rfl)
    · exact hu rfl
    · exact hu₃.1.ne rfl
  · refine Set.disjoint_left.mpr fun x hx hR ↦ ?_
    rcases hx with rfl | rfl
    · exact hR.1.2.ne rfl
    · exact hR.2 rfl

/-- If `u'` and `u''` are adjacent in a finite topologically planar graph `G`, then the subgraph
induced by their common neighborhood `R = {v | G.Adj u' v ∧ G.Adj u'' v}` is acyclic (otherwise
`G` has a $K_5$ minor). -/
theorem isAcyclic_induce_common_of_adj {V : Type*} [Finite V] {G : SimpleGraph V}
    (hG : G.IsTopologicallyPlanar) {u' u'' : V} (hadj : G.Adj u' u'') :
    (G.induce {v : V | G.Adj u' v ∧ G.Adj u'' v}).IsAcyclic :=
  not_isCycle_of_common_branch_sets hG (fun _ hv ↦ hv) {u''} rfl (fun h ↦ hadj.ne h)
    (Set.disjoint_left.mpr fun _ h hx ↦ by subst h; exact hx.2.ne rfl)
    (connected_singleton_induce G u'') ⟨u'', rfl, hadj⟩

end CommonNeighborhood

/-! ### 2. Bridge Addition and Leaf Re-Attachment ($G_1$) -/

section BridgeAndLeafSurgery

private lemma walk_isCycle_transfer {V : Type*} {G H : SimpleGraph V} {u : V} {p : G.Walk u u}
    (hp : p.IsCycle) (h : ∀ e, e ∈ p.edges → e ∈ H.edgeSet) : (p.transfer H h).IsCycle := by
  rw [Walk.isCycle_def] at hp ⊢
  refine ⟨⟨by rw [Walk.edges_transfer]; exact hp.1.edges_nodup⟩, ?_,
    by rw [Walk.support_transfer]; exact hp.2.2⟩
  intro hnil
  exact hp.2.1 (Walk.eq_nil_iff_nil.mpr (Walk.nil_transfer.mp (Walk.eq_nil_iff_nil.mp hnil)))

private lemma sup_edge_cycleGraph_free_of_not_reachable {V : Type*} {G : SimpleGraph V}
    {u v : V} {ℓ : ℕ} (hℓ : 3 ≤ ℓ) (hfree : (cycleGraph ℓ).Free G) (hnr : ¬ G.Reachable u v) :
    (cycleGraph ℓ).Free (G ⊔ fromEdgeSet {s(u, v)}) := by
  intro hcont
  obtain ⟨w, p, hp, hlen⟩ := (cycleGraph_isContained_iff (by omega : 2 < ℓ)).mp hcont
  have hbr : (G ⊔ fromEdgeSet {s(u, v)}).IsBridge s(u, v) := by
    rw [isBridge_iff]
    intro hr
    refine hnr (hr.mono fun a b hab ↦ ?_)
    rw [deleteEdges_adj, sup_adj, fromEdgeSet_adj, Set.mem_singleton_iff] at hab
    rcases hab with ⟨hab | ⟨heq, _⟩, hne⟩
    · exact hab
    · exact absurd heq hne
  have hnotMem : s(u, v) ∉ p.edges := hbr.notMem_edges_of_isCycle hp
  have hsub : ∀ e, e ∈ p.edges → e ∈ G.edgeSet := by
    intro e he
    induction e using Sym2.ind with | _ a b =>
    have he' := p.edges_subset_edgeSet he
    rw [mem_edgeSet, sup_adj, fromEdgeSet_adj, Set.mem_singleton_iff] at he'
    rcases he' with hab | ⟨heq, _⟩
    · exact hab
    · rw [heq] at he; exact absurd he hnotMem
  exact hfree ((cycleGraph_isContained_iff (by omega : 2 < ℓ)).mpr
    ⟨w, p.transfer G hsub, walk_isCycle_transfer hp hsub, by simp [hlen]⟩)

private lemma exists_two_cross_edges_of_bicoloring {W : Type*} [Fintype W] (H : SimpleGraph W)
    (hH_two : ∀ (A : Set W),
      A.Nonempty → Aᶜ.Nonempty →
        2 ≤ (by classical exact (Finset.univ.filter fun p : W × W ↦
          p.1 ∈ A ∧ p.2 ∉ A ∧ H.Adj p.1 p.2).card))
    {A : Set W} (hA : A.Nonempty) (hAc : Aᶜ.Nonempty) :
    ∃ (p₁ p₂ : W × W), p₁.1 ∈ A ∧ p₁.2 ∉ A ∧ H.Adj p₁.1 p₁.2 ∧
      p₂.1 ∈ A ∧ p₂.2 ∉ A ∧ H.Adj p₂.1 p₂.2 ∧ (p₁.1 ≠ p₂.1 ∨ p₁.2 ≠ p₂.2) := by
  classical
  have hcard : 1 < (Finset.univ.filter fun p : W × W ↦
      p.1 ∈ A ∧ p.2 ∉ A ∧ H.Adj p.1 p.2).card :=
    Nat.lt_of_lt_of_le (by decide) (hH_two A hA hAc)
  obtain ⟨p₁, hp₁, p₂, hp₂, hne⟩ := Finset.one_lt_card.mp hcard
  rw [Finset.mem_filter] at hp₁ hp₂
  exact ⟨p₁, p₂, hp₁.2.1, hp₁.2.2.1, hp₁.2.2.2, hp₂.2.1, hp₂.2.2.1, hp₂.2.2.2,
    by rw [ne_eq, Prod.ext_iff, not_and_or] at hne; exact hne⟩

private lemma k5_two_edge_connected (A : Set (Fin 5)) (hA : A.Nonempty) (hAc : Aᶜ.Nonempty) :
    2 ≤ (by classical exact (Finset.univ.filter fun p : Fin 5 × Fin 5 ↦
      p.1 ∈ A ∧ p.2 ∉ A ∧ (completeGraph (Fin 5)).Adj p.1 p.2).card) := by
  classical
  let SA := Finset.univ.filter (· ∈ A); let SAc := Finset.univ.filter (· ∉ A)
  rcases hA with ⟨x, hx⟩; rcases hAc with ⟨y, hy⟩
  have hSA_pos : 1 ≤ SA.card := Finset.card_pos.mpr ⟨x, by simp [SA, hx]⟩
  have hSAc_pos : 1 ≤ SAc.card := Finset.card_pos.mpr ⟨y, by simpa [SAc] using hy⟩
  have hsum : SA.card + SAc.card = 5 := by
    simpa [SA, SAc] using Finset.card_filter_add_card_filter_not (p := (· ∈ A)) (s := Finset.univ)
  have heq : (Finset.univ.filter fun p : Fin 5 × Fin 5 ↦
      p.1 ∈ A ∧ p.2 ∉ A ∧ (completeGraph (Fin 5)).Adj p.1 p.2) = SA ×ˢ SAc := by
    ext ⟨a, b⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product, SA, SAc,
      completeGraph_eq_top, top_adj]
    exact ⟨fun h ↦ ⟨h.1, h.2.1⟩, fun ⟨ha, hb⟩ ↦ ⟨ha, hb, fun hab ↦ hb (hab ▸ ha)⟩⟩
  rw [heq, Finset.card_product]; nlinarith

private lemma k33_two_edge_connected (A : Set (Fin 3 ⊕ Fin 3))
    (hA : A.Nonempty) (hAc : Aᶜ.Nonempty) :
    2 ≤ (by classical exact (Finset.univ.filter fun p : (Fin 3 ⊕ Fin 3) × (Fin 3 ⊕ Fin 3) ↦
      p.1 ∈ A ∧ p.2 ∉ A ∧ (completeBipartiteGraph (Fin 3) (Fin 3)).Adj p.1 p.2).card) := by
  classical
  let L1 := (Finset.univ : Finset (Fin 3)).filter (fun i ↦ Sum.inl i ∈ A)
  let L0 := (Finset.univ : Finset (Fin 3)).filter (fun i ↦ Sum.inl i ∉ A)
  let R1 := (Finset.univ : Finset (Fin 3)).filter (fun j ↦ Sum.inr j ∈ A)
  let R0 := (Finset.univ : Finset (Fin 3)).filter (fun j ↦ Sum.inr j ∉ A)
  have hL : L1.card + L0.card = 3 := by
    simpa [L1, L0] using
      Finset.card_filter_add_card_filter_not (s := Finset.univ) (p := fun i : Fin 3 ↦ Sum.inl i ∈ A)
  have hR : R1.card + R0.card = 3 := by
    simpa [R1, R0] using
      Finset.card_filter_add_card_filter_not (s := Finset.univ) (p := fun j : Fin 3 ↦ Sum.inr j ∈ A)
  have hA_card : 1 ≤ L1.card + R1.card := by
    rcases hA with ⟨a | b, hx⟩
    · have : 1 ≤ L1.card := Finset.card_pos.mpr ⟨a, by simp [L1, hx]⟩; omega
    · have : 1 ≤ R1.card := Finset.card_pos.mpr ⟨b, by simp [R1, hx]⟩; omega
  have hAc_card : 1 ≤ L0.card + R0.card := by
    rcases hAc with ⟨a | b, hx⟩
    · have : 1 ≤ L0.card := Finset.card_pos.mpr ⟨a, by simpa [L0] using hx⟩; omega
    · have : 1 ≤ R0.card := Finset.card_pos.mpr ⟨b, by simpa [R0] using hx⟩; omega
  let S1 : Finset ((Fin 3 ⊕ Fin 3) × (Fin 3 ⊕ Fin 3)) :=
    (L1 ×ˢ R0).map ⟨fun p ↦ (Sum.inl p.1, Sum.inr p.2), fun p q h ↦ by simp at h; ext <;> tauto⟩
  let S2 : Finset ((Fin 3 ⊕ Fin 3) × (Fin 3 ⊕ Fin 3)) :=
    (R1 ×ˢ L0).map ⟨fun p ↦ (Sum.inr p.1, Sum.inl p.2), fun p q h ↦ by simp at h; ext <;> tauto⟩
  have hdisj : Disjoint S1 S2 := Finset.disjoint_left.mpr fun ⟨_, _⟩ hx1 hx2 ↦ by
    rcases Finset.mem_map.mp hx1 with ⟨⟨_, _⟩, _, h1⟩
    rcases Finset.mem_map.mp hx2 with ⟨⟨_, _⟩, _, h2⟩
    exact absurd ((Prod.mk.inj h1).1.trans (Prod.mk.inj h2).1.symm) (by simp)
  have hsub : S1 ∪ S2 ⊆ Finset.univ.filter fun p : (Fin 3 ⊕ Fin 3) × (Fin 3 ⊕ Fin 3) ↦
      p.1 ∈ A ∧ p.2 ∉ A ∧ (completeBipartiteGraph (Fin 3) (Fin 3)).Adj p.1 p.2 := by
    intro p hp; rcases Finset.mem_union.mp hp with hp1 | hp2
    · rcases Finset.mem_map.mp hp1 with ⟨⟨i, j⟩, hij, rfl⟩
      rcases Finset.mem_product.mp hij with ⟨hi, hj⟩
      simp only [L1, R0, Finset.mem_filter, Finset.mem_univ, true_and] at hi hj
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi, hj, Or.inl ⟨rfl, rfl⟩⟩
    · rcases Finset.mem_map.mp hp2 with ⟨⟨i, j⟩, hij, rfl⟩
      rcases Finset.mem_product.mp hij with ⟨hi, hj⟩
      simp only [R1, L0, Finset.mem_filter, Finset.mem_univ, true_and] at hi hj
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi, hj, Or.inr ⟨rfl, rfl⟩⟩
  have hle := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hdisj, Finset.card_map, Finset.card_map,
    Finset.card_product, Finset.card_product] at hle
  have hmul : 2 ≤ L1.card * R0.card + R1.card * L0.card := by
    rw [show R0.card = 3 - R1.card by omega, show L0.card = 3 - L1.card by omega]
    have hl_le : L1.card ≤ 3 := by omega
    have hr_le : R1.card ≤ 3 := by omega
    interval_cases hl : L1.card <;> interval_cases hr : R1.card <;> omega
  exact hmul.trans hle

private lemma k5_vertex_delete_connected (w₀ : Fin 5) :
    ((completeGraph (Fin 5)).induce ({w₀}ᶜ : Set (Fin 5))).Connected where
  preconnected := fun ⟨a, _⟩ ⟨b, _⟩ ↦
    if h : a = b then h ▸ Reachable.refl _ else Adj.reachable h
  nonempty := match w₀ with
    | ⟨0, _⟩ => ⟨⟨1, by simp⟩⟩
    | ⟨_ + 1, _⟩ => ⟨⟨0, by simp [Fin.ext_iff]⟩⟩

private lemma k33_vertex_delete_connected (w₀ : Fin 3 ⊕ Fin 3) :
    ((completeBipartiteGraph (Fin 3) (Fin 3)).induce
      ({w₀}ᶜ : Set (Fin 3 ⊕ Fin 3))).Connected := by
  rcases w₀ with i₀ | j₀
  · obtain ⟨i₁, hi₁⟩ : ∃ i₁ : Fin 3, i₁ ≠ i₀ := match i₀ with
      | ⟨0, _⟩ => ⟨1, by simp⟩
      | ⟨_ + 1, _⟩ => ⟨0, by simp [Fin.ext_iff]⟩
    have hr : ∀ j : Fin 3,
        ((completeBipartiteGraph (Fin 3) (Fin 3)).induce ({Sum.inl i₀}ᶜ)).Reachable
          ⟨Sum.inl i₁, by simp [hi₁]⟩ ⟨Sum.inr j, by simp⟩ := fun _ ↦ Adj.reachable (by simp)
    have hl : ∀ (i : Fin 3) (hi : Sum.inl i ∈ ({Sum.inl i₀}ᶜ : Set (Fin 3 ⊕ Fin 3))),
        ((completeBipartiteGraph (Fin 3) (Fin 3)).induce ({Sum.inl i₀}ᶜ)).Reachable
          ⟨Sum.inl i₁, by simp [hi₁]⟩ ⟨Sum.inl i, hi⟩ :=
      fun _ _ ↦ (hr 0).trans (Adj.reachable (by simp))
    refine { preconnected := fun ⟨a, ha⟩ ⟨b, hb⟩ ↦ ?_, nonempty := ⟨⟨Sum.inr 0, by simp⟩⟩ }
    rcases a with a | a <;> rcases b with b | b
    · exact (hl a ha).symm.trans (hl b hb)
    · exact (hl a ha).symm.trans (hr b)
    · exact (hr a).symm.trans (hl b hb)
    · exact (hr a).symm.trans (hr b)
  · obtain ⟨j₁, hj₁⟩ : ∃ j₁ : Fin 3, j₁ ≠ j₀ := match j₀ with
      | ⟨0, _⟩ => ⟨1, by simp⟩
      | ⟨_ + 1, _⟩ => ⟨0, by simp [Fin.ext_iff]⟩
    have hl : ∀ i : Fin 3,
        ((completeBipartiteGraph (Fin 3) (Fin 3)).induce ({Sum.inr j₀}ᶜ)).Reachable
          ⟨Sum.inr j₁, by simp [hj₁]⟩ ⟨Sum.inl i, by simp⟩ := fun _ ↦ Adj.reachable (by simp)
    have hr : ∀ (j : Fin 3) (hj : Sum.inr j ∈ ({Sum.inr j₀}ᶜ : Set (Fin 3 ⊕ Fin 3))),
        ((completeBipartiteGraph (Fin 3) (Fin 3)).induce ({Sum.inr j₀}ᶜ)).Reachable
          ⟨Sum.inr j₁, by simp [hj₁]⟩ ⟨Sum.inr j, hj⟩ :=
      fun _ _ ↦ (hl 0).trans (Adj.reachable (by simp))
    refine { preconnected := fun ⟨a, ha⟩ ⟨b, hb⟩ ↦ ?_, nonempty := ⟨⟨Sum.inl 0, by simp⟩⟩ }
    rcases a with a | a <;> rcases b with b | b
    · exact (hl a).symm.trans (hl b)
    · exact (hl a).symm.trans (hr b hb)
    · exact (hr a ha).symm.trans (hl b)
    · exact (hr a ha).symm.trans (hr b hb)

private lemma walk_mem_support_of_nodup_boundary {V : Type*} {G : SimpleGraph V}
    {a b z : V} {p₁ : G.Walk a z} {p₂ : G.Walk z b} (hnodup : (p₁.support ++ p₂.support.tail).Nodup)
    (P : V → Prop) (ha : P a) (hz : ¬ P z) (hb : P b) :
    ∃ d₁ ∈ p₁.darts, ∃ d₂ ∈ p₂.darts,
      P d₁.fst ∧ ¬ P d₁.snd ∧ ¬ P d₂.fst ∧ P d₂.snd ∧ d₁.fst ≠ d₂.snd := by
  classical
  obtain ⟨d₁, hd₁_mem, hd₁_in, hd₁_out⟩ := p₁.exists_boundary_dart {x | P x} ha hz
  obtain ⟨d₂, hd₂_mem, hd₂_out, hd₂_in⟩ :=
    p₂.exists_boundary_dart {x | ¬ P x} hz (by simpa using hb)
  change P d₁.fst at hd₁_in
  change ¬ P d₁.snd at hd₁_out
  change ¬ P d₂.fst at hd₂_out
  have hd₂_in' : P d₂.snd := by simpa using hd₂_in
  have h1f := p₁.dart_fst_mem_support_of_mem_darts hd₁_mem
  have h2_mem_tail : ∀ x, x ∈ p₂.support → x ≠ z → x ∈ p₂.support.tail := fun x hx hxz ↦ by
    cases p₂ with
    | nil => simp only [Walk.support_nil, List.mem_singleton] at hx; exact absurd hx hxz
    | cons _ _ => exact (List.mem_cons.mp hx).resolve_left hxz
  have h2s_ne : d₂.snd ≠ z := fun h ↦ hz (by rw [← h]; exact hd₂_in')
  have h2s := h2_mem_tail _ (p₂.dart_snd_mem_support_of_mem_darts hd₂_mem) h2s_ne
  have hdisj := (List.nodup_append.mp hnodup).2.2
  exact ⟨d₁, hd₁_mem, d₂, hd₂_mem, hd₁_in, hd₁_out, hd₂_out, hd₂_in',
    fun h ↦ hdisj d₁.fst h1f d₂.snd h2s h⟩

private lemma not_isMinor_sup_bridge {V W : Type*} [Fintype W] {G : SimpleGraph V}
    {H : SimpleGraph W} {u v : V} (hnr : ¬ G.Reachable u v)
    (hH_mindeg : ∀ w : W, ∃ w' : W, H.Adj w w')
    (hH_del : ∀ w₀ : W, (H.induce ({w₀}ᶜ : Set W)).Connected)
    (hH_two : ∀ (A : Set W),
      A.Nonempty → Aᶜ.Nonempty →
        2 ≤ (by classical exact (Finset.univ.filter fun p : W × W ↦
          p.1 ∈ A ∧ p.2 ∉ A ∧ H.Adj p.1 p.2).card))
    (hnot : ¬ IsMinor H G) :
    ¬ IsMinor H (G ⊔ fromEdgeSet {s(u, v)}) := by
  classical
  rintro ⟨B, hB⟩
  let G' := G ⊔ fromEdgeSet {s(u, v)}
  let Cu : Set V := {x : V | G.Reachable u x}
  have huCu : u ∈ Cu := Reachable.refl u
  have hvCu : v ∉ Cu := hnr
  have hCu_edge : ∀ {x y : V}, x ∈ Cu → y ∉ Cu → G'.Adj x y → x = u ∧ y = v := by
    intro x y hx hy hadj
    rw [sup_adj, fromEdgeSet_adj, Set.mem_singleton_iff] at hadj
    rcases hadj with hGadj | ⟨hsym, _⟩
    · exact absurd (hx.trans hGadj.reachable) hy
    · rcases Sym2.eq_iff.mp hsym with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨rfl, rfl⟩
      · exact absurd hx hvCu
  have hG_adj_of_same : ∀ {x y : V}, ((x ∈ Cu ∧ y ∈ Cu) ∨ (x ∉ Cu ∧ y ∉ Cu)) →
      G'.Adj x y → G.Adj x y := by
    intro x y hsame hadj
    rw [sup_adj, fromEdgeSet_adj, Set.mem_singleton_iff] at hadj
    rcases hadj with hGadj | ⟨hsym, _⟩
    · exact hGadj
    · rcases Sym2.eq_iff.mp hsym with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        rcases hsame with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
        first | exact absurd h2 hvCu | exact absurd huCu h1 | exact absurd h1 hvCu
              | exact absurd huCu h2
  have hbag_split : ∀ w : W, (∃ x ∈ B w, x ∈ Cu) → (∃ y ∈ B w, y ∉ Cu) →
      u ∈ B w ∧ v ∈ B w := by
    rintro w ⟨x, hxB, hxCu⟩ ⟨y, hyB, hyCu⟩
    obtain ⟨q⟩ := (hB.connected w).preconnected ⟨x, hxB⟩ ⟨y, hyB⟩
    obtain ⟨d, _, hd1, hd2⟩ := q.exists_boundary_dart {z : B w | z.1 ∈ Cu} hxCu hyCu
    obtain ⟨h1, h2⟩ := hCu_edge hd1 hd2 d.adj
    exact ⟨h1 ▸ d.fst.2, h2 ▸ d.snd.2⟩
  have hind_conn_G : ∀ {S : Set V}, (G'.induce S).Preconnected →
      ((S ⊆ Cu) ∨ (S ⊆ Cuᶜ)) → (G.induce S).Preconnected := by
    intro S hconn hside a b
    obtain ⟨p, _⟩ := (hconn a b).exists_isPath
    have hpG : ∀ {x y : S} (q : (G'.induce S).Walk x y), (G.induce S).Reachable x y := fun q ↦ by
      induction q with
      | nil => exact Reachable.refl _
      | @cons z₁ z₂ _ hadj _ ih =>
        have hsame : (z₁.1 ∈ Cu ∧ z₂.1 ∈ Cu) ∨ (z₁.1 ∉ Cu ∧ z₂.1 ∉ Cu) :=
          hside.elim (fun h1 ↦ Or.inl ⟨h1 z₁.2, h1 z₂.2⟩) (fun h2 ↦ Or.inr ⟨h2 z₁.2, h2 z₂.2⟩)
        exact (Adj.reachable (show (G.induce S).Adj z₁ z₂ from hG_adj_of_same hsame hadj)).trans ih
    exact hpG p
  by_cases hcross_bag : ∃ w₀ : W, (∃ x ∈ B w₀, x ∈ Cu) ∧ (∃ y ∈ B w₀, y ∉ Cu)
  · rcases hcross_bag with ⟨w₀, h1, h2⟩
    obtain ⟨huB0, hvB0⟩ := hbag_split w₀ h1 h2
    have hother_pure : ∀ w ≠ w₀, B w ⊆ Cu ∨ B w ⊆ Cuᶜ := by
      intro w hw; by_contra hnot_or; rw [not_or, Set.not_subset, Set.not_subset] at hnot_or
      rcases hnot_or with ⟨⟨x, hxB, hxCu⟩, ⟨y, hyB, hyCu⟩⟩
      obtain ⟨huBw, _⟩ := hbag_split w ⟨y, hyB, by simpa using hyCu⟩ ⟨x, hxB, hxCu⟩
      exact Set.disjoint_left.mp (hB.disjoint hw) huBw huB0
    have hno_cross_other : ∀ {w₁ w₂ : W}, w₁ ≠ w₀ → w₂ ≠ w₀ → H.Adj w₁ w₂ →
        (B w₁ ⊆ Cu ↔ B w₂ ⊆ Cu) := by
      intro w₁ w₂ hw1 hw2 hadj
      obtain ⟨x, hxB, y, hyB, hxy⟩ := hB.exists_adj hadj
      constructor
      · intro hsub1 z hz
        rcases hother_pure w₂ hw2 with hsub2 | hsub2
        · exact hsub2 hz
        · obtain ⟨rfl, rfl⟩ := hCu_edge (hsub1 hxB) (hsub2 hyB) hxy
          exact absurd hxB (Set.disjoint_left.mp (hB.disjoint hw1) · huB0)
      · intro hsub2 z hz
        rcases hother_pure w₁ hw1 with hsub1 | hsub1
        · exact hsub1 hz
        · obtain ⟨rfl, rfl⟩ := hCu_edge (hsub2 hyB) (hsub1 hxB) hxy.symm
          exact absurd hyB (Set.disjoint_left.mp (hB.disjoint hw2) · huB0)
    obtain ⟨w₁, hw₁_adj⟩ := hH_mindeg w₀
    have hw₁_ne : w₁ ≠ w₀ := hw₁_adj.ne.symm
    have hall_same : (∀ w ≠ w₀, B w ⊆ Cu) ∨ (∀ w ≠ w₀, B w ⊆ Cuᶜ) := by
      rcases hother_pure w₁ hw₁_ne with h1Cu | h1Cuc
      · refine Or.inl fun w hw ↦ ?_
        obtain ⟨q⟩ := (hH_del w₀).preconnected ⟨w₁, hw₁_ne⟩ ⟨w, hw⟩
        have hprop : ∀ {a b : ↥({w₀}ᶜ : Set W)} (r : (H.induce ({w₀}ᶜ)).Walk a b),
            B a.1 ⊆ Cu → B b.1 ⊆ Cu := fun r ha ↦ by
          induction r with
          | nil => exact ha
          | @cons c₁ c₂ _ hadj _ ih => exact ih ((hno_cross_other c₁.2 c₂.2 hadj).mp ha)
        exact hprop q h1Cu
      · refine Or.inr fun w hw ↦ ?_
        obtain ⟨q⟩ := (hH_del w₀).preconnected ⟨w₁, hw₁_ne⟩ ⟨w, hw⟩
        have hprop : ∀ {a b : ↥({w₀}ᶜ : Set W)} (r : (H.induce ({w₀}ᶜ)).Walk a b),
            B a.1 ⊆ Cuᶜ → B b.1 ⊆ Cuᶜ := fun r ha ↦ by
          induction r with
          | nil => exact ha
          | @cons c₁ c₂ _ hadj _ ih =>
            rcases hother_pure c₂.1 c₂.2 with h2Cu | h2Cuc
            · obtain ⟨z, hz⟩ := hB.nonempty c₁.1
              exact absurd ((hno_cross_other c₁.2 c₂.2 hadj).mpr h2Cu hz) (ha hz)
            · exact ih h2Cuc
        exact hprop q h1Cuc
    have hside_path : ∀ {S : Set V}, (S = Cu ∨ S = Cuᶜ) →
        ∀ {a b : B w₀} (p : (G'.induce (B w₀)).Walk a b),
          p.IsPath → a.1 ∈ S → b.1 ∈ S → ∀ z ∈ p.support, z.1 ∈ S := by
      intro S hS_eq a b p hp haS hbS
      have hno_edge : ∀ {x y : B w₀}, x.1 ∈ S → y.1 ∉ S →
          (G'.induce (B w₀)).Adj x y → (x.1 = u ∧ y.1 = v) ∨ (x.1 = v ∧ y.1 = u) := by
        intro x y hxS hyS hadj
        rcases hS_eq with rfl | rfl
        · exact Or.inl (hCu_edge hxS hyS hadj)
        · obtain ⟨rfl, rfl⟩ := hCu_edge (by simpa using hyS) hxS hadj.symm; exact Or.inr ⟨rfl, rfl⟩
      by_contra hbad; push Not at hbad; rcases hbad with ⟨z, hz_mem, hz_notS⟩
      obtain ⟨p₁, p₂, _, _, happ⟩ := hp.mem_support_iff_exists_append.mp hz_mem
      have hnodup : (p₁.support ++ p₂.support.tail).Nodup := by
        rw [← Walk.support_append, ← happ]; exact hp.support_nodup
      obtain ⟨d₁, _, d₂, _, hd₁_in, hd₁_out, hd₂_out, hd₂_in, hne1⟩ :=
        walk_mem_support_of_nodup_boundary hnodup (fun x : B w₀ ↦ x.1 ∈ S) haS hz_notS hbS
      have hc₁ := hno_edge hd₁_in hd₁_out d₁.adj
      have hc₂ := hno_edge hd₂_in hd₂_out d₂.adj.symm
      rcases hc₁ with ⟨h1a, _⟩ | ⟨h1a, _⟩
      · rcases hc₂ with ⟨h2a, _⟩ | ⟨_, h2b⟩
        · exact hne1 (Subtype.ext (h1a.trans h2a.symm))
        · have huS : u ∈ S := by rw [← h1a]; exact hd₁_in
          exact absurd huS (by rw [← h2b]; exact hd₂_out)
      · rcases hc₂ with ⟨_, h2b⟩ | ⟨h2a, _⟩
        · have hvS : v ∈ S := by rw [← h1a]; exact hd₁_in
          exact absurd hvS (by rw [← h2b]; exact hd₂_out)
        · exact hne1 (Subtype.ext (h1a.trans h2a.symm))
    have hbuild_minor : ∀ (S : Set V), (S = Cu ∨ S = Cuᶜ) → (∀ w ≠ w₀, B w ⊆ S) → False := by
      intro S hS_eq hallS
      let B' : W → Set V := fun w ↦ if w = w₀ then B w₀ ∩ S else B w
      have hB'_subB : ∀ w : W, B' w ⊆ B w := fun w ↦ by
        by_cases hw : w = w₀
        · subst hw; dsimp only [B']; rw [ite_eq_left_of_eq_true _ _ (eq_true rfl)]
          exact Set.inter_subset_left
        · dsimp only [B']; rw [ite_eq_right_of_eq_false _ _ (eq_false hw)]
      have hB'0_ne : (B w₀ ∩ S).Nonempty := by
        rcases hS_eq with rfl | rfl
        · exact ⟨u, huB0, huCu⟩
        · exact ⟨v, hvB0, hvCu⟩
      have hB'0_conn : (G.induce (B w₀ ∩ S)).Connected := by
        have hconnG' : (G'.induce (B w₀ ∩ S)).Preconnected := by
          rintro ⟨a, haB, haS⟩ ⟨b, hbB, hbS⟩
          obtain ⟨p, hp⟩ := ((hB.connected w₀).preconnected ⟨a, haB⟩ ⟨b, hbB⟩).exists_isPath
          have hsupp := hside_path hS_eq p hp haS hbS
          have hwalk : ∀ {x y : B w₀} (q : (G'.induce (B w₀)).Walk x y)
              (hxS : x.1 ∈ S) (hyS : y.1 ∈ S), (∀ z ∈ q.support, z.1 ∈ S) →
                (G'.induce (B w₀ ∩ S)).Reachable ⟨x.1, x.2, hxS⟩ ⟨y.1, y.2, hyS⟩ := by
            intro x y q hxS hyS hq; induction q with
            | nil => exact Reachable.refl _
            | @cons z₁ z₂ _ hadj _ ih =>
              have hz₂ : z₂.1 ∈ S := hq z₂ (by simp)
              exact (Adj.reachable (show (G'.induce (B w₀ ∩ S)).Adj ⟨z₁.1, z₁.2, hxS⟩
                ⟨z₂.1, z₂.2, hz₂⟩ from hadj)).trans
                (ih hz₂ hyS fun z hz ↦ hq z (by simp [hz]))
          exact hwalk p haS hbS hsupp
        refine { preconnected := hind_conn_G hconnG' ?_, nonempty := ⟨⟨_, hB'0_ne.some_mem⟩⟩ }
        rcases hS_eq with rfl | rfl
        · exact Or.inl Set.inter_subset_right
        · exact Or.inr Set.inter_subset_right
      have hmodelG : IsMinorModel H G B' := by
        refine (isMinorModel_iff H G B').mpr ⟨?_, ?_, ?_, ?_⟩
        · intro w; by_cases hw : w = w₀
          · subst hw; dsimp only [B']; rw [ite_eq_left_of_eq_true _ _ (eq_true rfl)]
            exact hB'0_ne
          · dsimp only [B']; rw [ite_eq_right_of_eq_false _ _ (eq_false hw)]; exact hB.nonempty w
        · intro w; by_cases hw : w = w₀
          · subst hw; dsimp only [B']; rw [ite_eq_left_of_eq_true _ _ (eq_true rfl)]
            exact hB'0_conn
          · dsimp only [B']; rw [ite_eq_right_of_eq_false _ _ (eq_false hw)]
            refine { preconnected := hind_conn_G (hB.connected w).preconnected ?_,
                     nonempty := (hB.connected w).nonempty }
            rcases hS_eq with rfl | rfl
            · exact Or.inl (hallS w hw)
            · exact Or.inr (hallS w hw)
        · exact fun w₁ w₂ hne ↦ (hB.disjoint hne).mono (hB'_subB w₁) (hB'_subB w₂)
        · intro w₁ w₂ hadj
          obtain ⟨x, hxB, y, hyB, hxy⟩ := hB.exists_adj hadj
          have hne : w₁ ≠ w₂ := hadj.ne
          have hxS : x ∈ S := by
            by_cases hw1 : w₁ = w₀
            · subst hw1; have hyS := hallS w₂ hne.symm hyB
              by_contra hx_notS
              rcases hS_eq with rfl | rfl
              · obtain ⟨rfl, rfl⟩ := hCu_edge hyS hx_notS hxy.symm
                exact Set.disjoint_left.mp (hB.disjoint hne) huB0 hyB
              · obtain ⟨rfl, rfl⟩ := hCu_edge (by simpa using hx_notS) hyS hxy
                exact Set.disjoint_left.mp (hB.disjoint hne) hvB0 hyB
            · exact hallS w₁ hw1 hxB
          have hyS : y ∈ S := by
            by_cases hw2 : w₂ = w₀
            · subst hw2; have hxS' := hallS w₁ hne hxB
              by_contra hy_notS
              rcases hS_eq with rfl | rfl
              · obtain ⟨rfl, rfl⟩ := hCu_edge hxS' hy_notS hxy
                exact Set.disjoint_left.mp (hB.disjoint hne) hxB huB0
              · obtain ⟨rfl, rfl⟩ := hCu_edge (by simpa using hy_notS) hxS' hxy.symm
                exact Set.disjoint_left.mp (hB.disjoint hne) hxB hvB0
            · exact hallS w₂ hw2 hyB
          have hsame : (x ∈ Cu ∧ y ∈ Cu) ∨ (x ∉ Cu ∧ y ∉ Cu) := by
            rcases hS_eq with rfl | rfl
            · exact Or.inl ⟨hxS, hyS⟩
            · exact Or.inr ⟨hxS, hyS⟩
          refine ⟨x, ?_, y, ?_, hG_adj_of_same hsame hxy⟩
          · by_cases hw1 : w₁ = w₀
            · subst hw1; dsimp only [B']; rw [ite_eq_left_of_eq_true _ _ (eq_true rfl)]
              exact ⟨hxB, hxS⟩
            · dsimp only [B']; rw [ite_eq_right_of_eq_false _ _ (eq_false hw1)]; exact hxB
          · by_cases hw2 : w₂ = w₀
            · subst hw2; dsimp only [B']; rw [ite_eq_left_of_eq_true _ _ (eq_true rfl)]
              exact ⟨hyB, hyS⟩
            · dsimp only [B']; rw [ite_eq_right_of_eq_false _ _ (eq_false hw2)]; exact hyB
      exact hnot ⟨B', hmodelG⟩
    rcases hall_same with h1 | h2
    · exact hbuild_minor Cu (Or.inl rfl) h1
    · exact hbuild_minor Cuᶜ (Or.inr rfl) h2
  · have hpure : ∀ w : W, B w ⊆ Cu ∨ B w ⊆ Cuᶜ := by
      intro w; by_contra hnot_or; rw [not_or, Set.not_subset, Set.not_subset] at hnot_or
      rcases hnot_or with ⟨⟨x, hxB, hxCu⟩, ⟨y, hyB, hyCu⟩⟩
      exact hcross_bag ⟨w, ⟨y, hyB, by simpa using hyCu⟩, ⟨x, hxB, hxCu⟩⟩
    let A : Set W := {w : W | B w ⊆ Cu}
    have hAc_sub : ∀ w ∉ A, B w ⊆ Cuᶜ := fun w hw ↦ (hpure w).resolve_left hw
    by_cases hA_ne : A.Nonempty
    · by_cases hAc_ne : Aᶜ.Nonempty
      · obtain ⟨p₁, p₂, hp₁A, hp₁Ac, hadj1, hp₂A, hp₂Ac, hadj2, hdiff⟩ :=
          exists_two_cross_edges_of_bicoloring H hH_two hA_ne hAc_ne
        obtain ⟨x₁, hx₁B, y₁, hy₁B, hxy₁⟩ := hB.exists_adj hadj1
        obtain ⟨x₂, hx₂B, y₂, hy₂B, hxy₂⟩ := hB.exists_adj hadj2
        obtain ⟨rfl, rfl⟩ := hCu_edge (hp₁A hx₁B) (hAc_sub p₁.2 hp₁Ac hy₁B) hxy₁
        obtain ⟨hx₂u, hy₂v⟩ := hCu_edge (hp₂A hx₂B) (hAc_sub p₂.2 hp₂Ac hy₂B) hxy₂
        subst hx₂u hy₂v
        rcases hdiff with h1 | h2
        · exact Set.disjoint_left.mp (hB.disjoint h1) hx₁B hx₂B
        · exact Set.disjoint_left.mp (hB.disjoint h2) hy₁B hy₂B
      · have hallA : ∀ w : W, B w ⊆ Cu := fun w ↦ by by_contra hw; exact hAc_ne ⟨w, hw⟩
        refine hnot ⟨B, (isMinorModel_iff H G B).mpr ⟨hB.nonempty, fun w ↦ ?_,
          fun _ _ hne ↦ hB.disjoint hne, fun w₁ w₂ hadj ↦ ?_⟩⟩
        · exact { preconnected := hind_conn_G (hB.connected w).preconnected (Or.inl (hallA w)),
                  nonempty := (hB.connected w).nonempty }
        · obtain ⟨x, hxB, y, hyB, hxy⟩ := hB.exists_adj hadj
          exact ⟨x, hxB, y, hyB, hG_adj_of_same (Or.inl ⟨hallA w₁ hxB, hallA w₂ hyB⟩) hxy⟩
    · have hallAc : ∀ w : W, B w ⊆ Cuᶜ := fun w ↦ hAc_sub w fun hw ↦ hA_ne ⟨w, hw⟩
      refine hnot ⟨B, (isMinorModel_iff H G B).mpr ⟨hB.nonempty, fun w ↦ ?_,
        fun _ _ hne ↦ hB.disjoint hne, fun w₁ w₂ hadj ↦ ?_⟩⟩
      · exact { preconnected := hind_conn_G (hB.connected w).preconnected (Or.inr (hallAc w)),
                nonempty := (hB.connected w).nonempty }
      · obtain ⟨x, hxB, y, hyB, hxy⟩ := hB.exists_adj hadj
        exact ⟨x, hxB, y, hyB, hG_adj_of_same (Or.inr ⟨hallAc w₁ hxB, hallAc w₂ hyB⟩) hxy⟩

/-- Adding an edge between two vertices in distinct connected components of a finite topologically
planar graph preserves topological planarity. -/
theorem sup_edge_isTopologicallyPlanar_of_not_reachable {V : Type*} [Finite V] {G : SimpleGraph V}
    {u v : V} (hG : G.IsTopologicallyPlanar) (hnr : ¬ G.Reachable u v) :
    (G ⊔ fromEdgeSet {s(u, v)}).IsTopologicallyPlanar := by
  have hW := (isTopologicallyPlanar_iff_isWagnerPlanar G).mp hG
  rw [isTopologicallyPlanar_iff_isWagnerPlanar, isWagnerPlanar_iff]
  refine ⟨not_isMinor_sup_bridge hnr (fun w ↦ ?_) k5_vertex_delete_connected
      (fun A hA hAc ↦ by convert k5_two_edge_connected A hA hAc)
      hW.not_isMinor_completeGraph_fin5,
    not_isMinor_sup_bridge hnr (fun w ↦ ?_) k33_vertex_delete_connected
      (fun A hA hAc ↦ by convert k33_two_edge_connected A hA hAc)
      hW.not_isMinor_completeBipartiteGraph_fin3⟩
  · exact match w with
      | ⟨0, _⟩ => ⟨1, by simp⟩
      | ⟨_ + 1, _⟩ => ⟨0, by simp [Fin.ext_iff]⟩
  · rcases w with _ | _
    · exact ⟨Sum.inr 0, by simp⟩
    · exact ⟨Sum.inl 0, by simp⟩

/-- Adding a bridge `s(u, v)` between two unreachable vertices of a finite $C_\ell$-free planar
graph (`3 ≤ ℓ`) preserves `IsCycleFreePlanar ℓ`. -/
theorem sup_edge_isCycleFreePlanar_of_not_reachable {V : Type*} [Finite V] {G : SimpleGraph V}
    {u v : V} {ℓ : ℕ} (hℓ : 3 ≤ ℓ) (hG : IsCycleFreePlanar ℓ G) (hnr : ¬ G.Reachable u v) :
    IsCycleFreePlanar ℓ (G ⊔ fromEdgeSet {s(u, v)}) :=
  isCycleFreePlanar_iff.mpr
    ⟨sup_edge_isTopologicallyPlanar_of_not_reachable (isCycleFreePlanar_iff.mp hG).1 hnr,
     sup_edge_cycleGraph_free_of_not_reachable hℓ (isCycleFreePlanar_iff.mp hG).2 hnr⟩

/-- Surgical graph $G_1$ from Claim 4 of Lemma `\label{spanning}`: deleting all edges incident to
`u` in `G` and adding the single pendant edge `s(u, u')`. -/
def reattachLeafGraph {V : Type*} (G : SimpleGraph V) (u u' : V) : SimpleGraph V where
  Adj a b := (G.Adj a b ∧ a ≠ u ∧ b ≠ u) ∨ (a ≠ b ∧ ((a = u ∧ b = u') ∨ (a = u' ∧ b = u)))
  symm :=
    ⟨@fun a b h ↦ by
      rcases h with ⟨h1, h2, h3⟩ | ⟨hne, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
      · exact Or.inl ⟨h1.symm, h3, h2⟩
      · exact Or.inr ⟨hne.symm, Or.inr ⟨rfl, rfl⟩⟩
      · exact Or.inr ⟨hne.symm, Or.inl ⟨rfl, rfl⟩⟩⟩
  loopless :=
    ⟨@fun a h ↦ by
      rcases h with ⟨h1, _⟩ | ⟨hne, _⟩
      · exact h1.ne rfl
      · exact hne rfl⟩

/-- Adjacency characterization for `reattachLeafGraph`. -/
@[simp]
theorem reattachLeafGraph_adj {V : Type*} {G : SimpleGraph V} {u u' a b : V} :
    (reattachLeafGraph G u u').Adj a b ↔
      (G.Adj a b ∧ a ≠ u ∧ b ≠ u) ∨ (a ≠ b ∧ ((a = u ∧ b = u') ∨ (a = u' ∧ b = u))) := by
  rfl

/-- Re-attaching a vertex `u ≠ u'` as a pendant leaf at `u'` preserves `IsCycleFreePlanar ℓ`
(`3 ≤ ℓ`, Claim 4 of Lemma `\label{spanning}`). -/
theorem reattachLeaf_isCycleFreePlanar {V : Type*} [Finite V] {G : SimpleGraph V} {u u' : V}
    {ℓ : ℕ} (hℓ : 3 ≤ ℓ) (hu : u ≠ u') (hG : IsCycleFreePlanar ℓ G) :
    IsCycleFreePlanar ℓ (reattachLeafGraph G u u') := by
  let G₀ : SimpleGraph V :=
    { Adj := fun a b ↦ G.Adj a b ∧ a ≠ u ∧ b ≠ u
      symm := ⟨@fun _ _ h ↦ ⟨h.1.symm, h.2.2, h.2.1⟩⟩
      loopless := ⟨@fun _ h ↦ h.1.ne rfl⟩ }
  have hle : G₀ ≤ G := fun _ _ h ↦ h.1
  have hG₀ : IsCycleFreePlanar ℓ G₀ := isCycleFreePlanar_iff.mpr
    ⟨(isCycleFreePlanar_iff.mp hG).1.mono hle,
     fun ⟨f⟩ ↦ (isCycleFreePlanar_iff.mp hG).2 ⟨(Copy.ofLE G₀ G hle).comp f⟩⟩
  have hnr : ¬ G₀.Reachable u u' := by
    rintro ⟨p⟩; cases p with | nil => exact hu rfl | cons hadj _ => exact hadj.2.1 rfl
  have heq : reattachLeafGraph G u u' = G₀ ⊔ fromEdgeSet {s(u, u')} := by
    ext a b
    rw [reattachLeafGraph_adj, sup_adj, fromEdgeSet_adj, Set.mem_singleton_iff, Sym2.eq_iff]
    exact ⟨fun h ↦ h.imp_right fun ⟨hne, h'⟩ ↦ ⟨h', hne⟩,
      fun h ↦ h.imp_right fun ⟨h', hne⟩ ↦ ⟨hne, h'⟩⟩
  rw [heq]
  exact sup_edge_isCycleFreePlanar_of_not_reachable hℓ hG₀ hnr

end BridgeAndLeafSurgery

end Papers.arxiv_2601_00621
