module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Victor N. Schvöllner, Adrián Pastine,
   Daniel A. Jaume, "2-switch: transition and stability on forests and pseudoforests",
   arXiv:2603.07439 (v1), https://arxiv.org/abs/2603.07439. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2603_07439.Defs
public import Papers.arxiv_2603_07439.Forests
public import Papers.arxiv_2603_07439.BergeTaylor

import PaperLib.Combinatorics.SimpleGraph.GallaiTree
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.Paths

/-!
# Cycle/Forest Decomposition and U-Switches on Unicyclic Graphs

This module formalizes Section 4 of `arXiv:2603.07439v3` (*2-switch:
transition and stability on forests and pseudoforests* by Victor N. Schvöllner, Adrián Pastine,
and Daniel A. Jaume) on canonical `Mathlib` and `PaperLib` carriers under standard Lean axioms.

## Main declarations

- **Cycle/forest decomposition**: `cyclesSpanning_le`, `forestSubgraph_le`,
  `edgeSet_cyclesSpanning_union_forestSubgraph`, `disjoint_edgeSet_cyclesSpanning_forestSubgraph`,
  `mem_edgeSet_cyclesSpanning_of_isCycle`, `SimpleCycle.edges_subset_cyclesSpanning`,
  `isAcyclic_forestSubgraph`, `unicyclic_cyclesSpanning_edgeSet_eq`,
  `unicyclic_deleteEdge_isTree_of_mem_cyclesSpanning`,
  `unicyclic_isBridge_iff_mem_forestSubgraph`, `unicyclic_cyclesSubgraph_connected`,
  `unicyclic_cyclesSubgraph_isRegularOfDegree_two`.
- **Switch lifting and edge-reattachment**: `TwoSwitch.IsValid.induce`, `TwoSwitch.swapRows`,
  `TwoSwitch.swapRows_isValid_iff`, `TwoSwitch.swapRows_apply`,
  `TwoSwitch.apply_eq_apply_deleteEdges_sup_fromEdgeSet`, `isUnicyclic_sup_fromEdgeSet_of_isTree`.
- **Section 4 lemmas and Theorem `\label{uswitchcaract}`**: `lem_tswitch_U_sub_e`,
  `lem2_tswitch_U_sub_e`, `uswitchcaract_part1`, `uswitchcaract_part2`, `uswitchcaract_part3`,
  `uswitchcaract_part3_spanning`, and `uswitchcaract`.

## Source correspondence

- Section 4 (`\label{sec-u-switch}`, L541–607): cycle-forest decomposition (`\mathrm{Cyc}(U)`,
  `\mathrm{For}(U)`), Lemma `\label{lem.tswitch.U-e}`, Lemma `\label{lem2.tswitch.U-e}`, and
  Theorem `\label{uswitchcaract}` (1)–(3).

## Formalization Notes

None in Section 4.
-/

public section

namespace Papers.arxiv_2603_07439

open SimpleGraph

/-! ### 1. Cycle/Forest Decomposition and Section 4 -/

section CycleForestDecomposition

variable {V : Type*}

/-- Spanning cycle subgraph `cyclesSpanning G` is a subgraph of `G`. -/
theorem cyclesSpanning_le (G : SimpleGraph V) : cyclesSpanning G ≤ G :=
  fun _ _ h ↦ ((cyclesSpanning_adj G _ _).mp h).1

/-- Spanning forest subgraph `forestSubgraph G` is a subgraph of `G`. -/
theorem forestSubgraph_le (G : SimpleGraph V) : forestSubgraph G ≤ G :=
  fun _ _ h ↦ ((forestSubgraph_adj G _ _).mp h).1

/-- Every edge of `G` belongs to either `cyclesSpanning G` or `forestSubgraph G`. -/
theorem edgeSet_cyclesSpanning_union_forestSubgraph (G : SimpleGraph V) :
    G.edgeSet = (cyclesSpanning G).edgeSet ∪ (forestSubgraph G).edgeSet := by
  ext e
  induction e using Sym2.ind with | _ u v =>
    simp only [Set.mem_union, mem_edgeSet, cyclesSpanning_adj, forestSubgraph_adj]
    tauto

/-- `cyclesSpanning G` and `forestSubgraph G` are edge-disjoint. -/
theorem disjoint_edgeSet_cyclesSpanning_forestSubgraph (G : SimpleGraph V) :
    Disjoint (cyclesSpanning G).edgeSet (forestSubgraph G).edgeSet := by
  rw [Set.disjoint_left]
  intro e he₁ he₂
  induction e using Sym2.ind with | _ u v =>
    exact ((forestSubgraph_adj G u v).mp he₂).2 ((cyclesSpanning_adj G u v).mp he₁).2

/-- Every edge of a cycle walk in `G` belongs to `(cyclesSpanning G).edgeSet`. -/
theorem mem_edgeSet_cyclesSpanning_of_isCycle {G : SimpleGraph V} {u : V} {c : G.Walk u u}
    (hc : c.IsCycle) {e : Sym2 V} (he : e ∈ c.edges) :
    e ∈ (cyclesSpanning G).edgeSet := by
  induction e using Sym2.ind with | _ x y =>
    exact (cyclesSpanning_adj G x y).mpr ⟨c.adj_of_mem_edges he,
      (mem_cycleVerts G x).mpr ⟨u, c, hc, c.fst_mem_support_of_mem_edges he⟩,
      (mem_cycleVerts G y).mpr ⟨u, c, hc, c.snd_mem_support_of_mem_edges he⟩⟩

/-- Every edge of a `SimpleCycle G` belongs to `(cyclesSpanning G).edgeSet`. -/
theorem SimpleCycle.edges_subset_cyclesSpanning {G : SimpleGraph V} (γ : SimpleCycle G) :
    (γ.edges : Set (Sym2 V)) ⊆ (cyclesSpanning G).edgeSet := by
  intro e he
  obtain ⟨_, c, hc, rfl⟩ := γ.exists_ofWalk_eq
  exact mem_edgeSet_cyclesSpanning_of_isCycle hc ((SimpleCycle.mem_edges_ofWalk_iff c hc e).mp he)

/-- For every graph `G`, `forestSubgraph G = G - E(Cyc(G))` is acyclic (Section 4, L549). -/
theorem isAcyclic_forestSubgraph (G : SimpleGraph V) : (forestSubgraph G).IsAcyclic := by
  intro v c hc
  have hcG : (c.map (Hom.ofLE (forestSubgraph_le G))).IsCycle := hc.map Function.injective_id
  cases c with
  | nil => exact absurd rfl hc.ne_nil
  | @cons _ w _ hadj rest =>
    have hv : v ∈ cycleVerts G :=
      (mem_cycleVerts G v).mpr ⟨v, _, hcG, Walk.start_mem_support _⟩
    have hw : w ∈ cycleVerts G := by
      refine (mem_cycleVerts G w).mpr ⟨v, _, hcG, ?_⟩
      simp only [Walk.support_map, List.mem_map]
      exact ⟨w, List.mem_cons_of_mem _ (Walk.start_mem_support rest), rfl⟩
    exact ((forestSubgraph_adj G v w).mp hadj).2 ⟨hv, hw⟩

private lemma isUnicyclic_iff_ncard_edgeSet [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] :
    G.IsUnicyclic ↔ G.Connected ∧ G.edgeSet.ncard = Fintype.card V := by
  rw [SimpleGraph.isUnicyclic_iff, ← G.coe_edgeFinset, Set.ncard_coe_finset]

private lemma simpleCycle_edges_nonempty {G : SimpleGraph V} (γ : SimpleCycle G) :
    γ.edges.Nonempty := by
  rw [Finset.nonempty_iff_ne_empty]
  intro hemp
  have h3 := γ.three_le_length
  rw [SimpleCycle.length_def, hemp, Finset.card_empty] at h3; omega

private lemma exists_edge_mem_of_mem_support {G : SimpleGraph V} {u v x : V} {w : G.Walk u v}
    (hne : ¬ w.Nil) (hx : x ∈ w.support) : ∃ e ∈ w.edges, x ∈ e := by
  induction w with
  | nil => exact absurd Walk.Nil.nil hne
  | @cons a b _ _ r ih =>
    rcases List.mem_cons.mp hx with hxa | hxr
    · exact ⟨s(a, b), by simp, by simp [hxa]⟩
    · cases r with
      | nil => exact ⟨s(a, b), by simp, by simp [List.mem_singleton.mp hxr]⟩
      | cons h' r' =>
        obtain ⟨e, he, hxe⟩ := ih (by simp) hxr
        exact ⟨e, List.mem_cons_of_mem _ he, hxe⟩

private lemma unicyclic_mem_cycleVerts_of_simpleCycle [Fintype V] {U : SimpleGraph V}
    [DecidableRel U.Adj] (hU : U.IsUnicyclic) (γ : SimpleCycle U) {v : V} :
    v ∈ cycleVerts U ↔ ∃ e ∈ γ.edges, v ∈ e := by
  classical
  obtain ⟨γ₀, _, huniq⟩ := hU.existsUnique_simpleCycle
  have hγγ₀ : γ = γ₀ := (huniq γ trivial).trans (huniq γ₀ trivial).symm
  subst γ
  constructor
  · intro hv
    obtain ⟨u, c, hc, hvc⟩ := (mem_cycleVerts U v).mp hv
    have heq : SimpleCycle.ofWalk c hc = γ₀ := (huniq _ trivial).trans (huniq γ₀ trivial).symm
    obtain ⟨e, he, hve⟩ := exists_edge_mem_of_mem_support hc.not_nil hvc
    exact ⟨e, heq ▸ (SimpleCycle.mem_edges_ofWalk_iff c hc e).mpr he, hve⟩
  · rintro ⟨e, he, hve⟩
    obtain ⟨u, c, hc, rfl⟩ := γ₀.exists_ofWalk_eq
    rw [SimpleCycle.mem_edges_ofWalk_iff] at he
    refine (mem_cycleVerts U v).mpr ⟨u, c, hc, ?_⟩
    induction e using Sym2.ind with | _ a b =>
      rcases Sym2.mem_iff.mp hve with rfl | rfl
      · exact c.fst_mem_support_of_mem_edges he
      · exact c.snd_mem_support_of_mem_edges he

private lemma mem_support_of_mem_cycleVerts [Fintype V] {U : SimpleGraph V}
    [DecidableRel U.Adj] (hU : U.IsUnicyclic) {u₀ x : V} {c₀ : U.Walk u₀ u₀}
    (hc₀ : c₀.IsCycle) (hx : x ∈ cycleVerts U) : x ∈ c₀.support := by
  obtain ⟨e, he, hxe⟩ :=
    (unicyclic_mem_cycleVerts_of_simpleCycle hU (SimpleCycle.ofWalk c₀ hc₀)).mp hx
  rw [SimpleCycle.mem_edges_ofWalk_iff] at he
  induction e using Sym2.ind with | _ a b =>
    rcases Sym2.mem_iff.mp hxe with rfl | rfl
    · exact c₀.fst_mem_support_of_mem_edges he
    · exact c₀.snd_mem_support_of_mem_edges he

/-- In a unicyclic graph `U` with unique simple cycle `γ`, the cycle subgraph `cyclesSpanning U`
has edge set equal to `γ.edges` (every cycle edge and no chord between cycle vertices). -/
theorem unicyclic_cyclesSpanning_edgeSet_eq [Fintype V] {U : SimpleGraph V} [DecidableRel U.Adj]
    (hU : U.IsUnicyclic) (γ : SimpleCycle U) :
    (cyclesSpanning U).edgeSet = (γ.edges : Set (Sym2 V)) := by
  classical
  refine Set.Subset.antisymm ?_ (SimpleCycle.edges_subset_cyclesSpanning γ)
  intro e he
  induction e using Sym2.ind with | _ x y =>
    rcases (cyclesSpanning_adj U x y).mp he with ⟨hxy, hx, hy⟩
    by_contra hnot
    obtain ⟨γ₀, _, huniq⟩ := hU.existsUnique_simpleCycle
    have hγγ₀ : γ = γ₀ := (huniq γ trivial).trans (huniq γ₀ trivial).symm
    subst γ
    obtain ⟨u₀, c₀, hc₀, rfl⟩ := γ₀.exists_ofWalk_eq
    have hx_supp := mem_support_of_mem_cycleVerts hU hc₀ hx
    have hy_supp := mem_support_of_mem_cycleVerts hU hc₀ hy
    let c₁ := c₀.rotate x hx_supp
    have hy₁ : y ∈ c₁.support := (c₀.mem_support_rotate_iff x hx_supp).mpr hy_supp
    let p : U.Path x y := ⟨c₁.takeUntil y hy₁, (hc₀.rotate hx_supp).isPath_takeUntil hy₁⟩
    have hnot_p : s(y, x) ∉ p.1.edges := fun hmem ↦ hnot <| by
      rw [Sym2.eq_swap] at hmem
      exact (SimpleCycle.mem_edges_ofWalk_iff c₀ hc₀ _).mpr
        ((c₀.rotate_edges x hx_supp).mem_iff.mp (Walk.edges_takeUntil_subset_edges c₁ hy₁ hmem))
    let c' : U.Walk y y := Walk.cons hxy.symm p.1
    have hc' : c'.IsCycle := p.cons_isCycle hxy.symm hnot_p
    have heq : SimpleCycle.ofWalk c' hc' = SimpleCycle.ofWalk c₀ hc₀ :=
      (huniq _ trivial).trans (huniq _ trivial).symm
    have hmem' : s(x, y) ∈ (SimpleCycle.ofWalk c' hc').edges := by
      rw [SimpleCycle.mem_edges_ofWalk_iff, Sym2.eq_swap]; simp [c']
    exact hnot (heq ▸ hmem')

/-- In a unicyclic graph `U`, deleting any edge of `cyclesSpanning U` yields a tree. -/
theorem unicyclic_deleteEdge_isTree_of_mem_cyclesSpanning [Fintype V] {U : SimpleGraph V}
    [DecidableRel U.Adj] (hU : U.IsUnicyclic) {e : Sym2 V}
    (he : e ∈ (cyclesSpanning U).edgeSet) : (U.deleteEdges {e}).IsTree := by
  obtain ⟨γ, _, _⟩ := hU.existsUnique_simpleCycle
  have heγ : e ∈ γ.edges := by
    change e ∈ (γ.edges : Set (Sym2 V))
    rwa [← unicyclic_cyclesSpanning_edgeSet_eq hU γ]
  exact hU.deleteEdge_isTree_of_mem heγ

/-- In a unicyclic graph `U`, the edges of `forestSubgraph U` are precisely the bridges of `U`. -/
theorem unicyclic_isBridge_iff_mem_forestSubgraph [Fintype V] {U : SimpleGraph V}
    [DecidableRel U.Adj] (hU : U.IsUnicyclic) {e : Sym2 V} (he : e ∈ U.edgeSet) :
    U.IsBridge e ↔ e ∈ (forestSubgraph U).edgeSet := by
  obtain ⟨γ, _, _⟩ := hU.existsUnique_simpleCycle
  constructor
  · intro hbr
    have hnot : e ∉ (cyclesSpanning U).edgeSet := fun hcyc ↦ by
      rw [unicyclic_cyclesSpanning_edgeSet_eq hU γ] at hcyc
      obtain ⟨_, c, hc, rfl⟩ := γ.exists_ofWalk_eq
      exact hbr.notMem_edges_of_isCycle hc ((SimpleCycle.mem_edges_ofWalk_iff c hc e).mp hcyc)
    rw [edgeSet_cyclesSpanning_union_forestSubgraph U, Set.mem_union] at he
    exact he.resolve_left hnot
  · intro hfor
    have hnot := Set.disjoint_right.mp (disjoint_edgeSet_cyclesSpanning_forestSubgraph U) hfor
    rw [isBridge_iff_forall_cycle_notMem he]
    intro u c hc hec
    exact hnot (mem_edgeSet_cyclesSpanning_of_isCycle hc hec)

/-- In a unicyclic graph `U`, `cyclesSubgraph U` is connected. -/
theorem unicyclic_cyclesSubgraph_connected [Fintype V] {U : SimpleGraph V} [DecidableRel U.Adj]
    (hU : U.IsUnicyclic) : (cyclesSubgraph U).Connected := by
  classical
  obtain ⟨γ, _, _⟩ := hU.existsUnique_simpleCycle
  obtain ⟨u₀, c₀, hc₀, rfl⟩ := γ.exists_ofWalk_eq
  have hu₀ : u₀ ∈ cycleVerts U :=
    (mem_cycleVerts U u₀).mpr ⟨u₀, c₀, hc₀, c₀.start_mem_support⟩
  have : Nonempty (cycleVerts U) := ⟨⟨u₀, hu₀⟩⟩
  refine ⟨fun x y ↦ ?_⟩
  have hreach_base : ∀ z : cycleVerts U, (cyclesSubgraph U).Reachable ⟨u₀, hu₀⟩ z := fun z ↦ by
    have hz_supp := mem_support_of_mem_cycleVerts hU hc₀ z.2
    let w := c₀.takeUntil z.1 hz_supp
    have hsupp : ∀ v ∈ w.support, v ∈ cycleVerts U := fun v hv ↦
      (mem_cycleVerts U v).mpr ⟨u₀, c₀, hc₀, Walk.support_takeUntil_subset_support _ _ hv⟩
    exact ⟨(w.induce (cycleVerts U) hsupp).copy (Subtype.ext rfl) (Subtype.ext rfl)⟩
  exact (hreach_base x).symm.trans (hreach_base y)

/-- In a unicyclic graph `U`, `cyclesSubgraph U` is 2-regular. -/
theorem unicyclic_cyclesSubgraph_isRegularOfDegree_two [Fintype V] {U : SimpleGraph V}
    [DecidableRel U.Adj] (hU : U.IsUnicyclic) [Fintype (cycleVerts U)]
    [DecidableRel (cyclesSubgraph U).Adj] :
    (cyclesSubgraph U).IsRegularOfDegree 2 := by
  classical
  obtain ⟨γ, _, _⟩ := hU.existsUnique_simpleCycle
  intro v
  rw [← card_neighborFinset_eq_degree]
  rw [← γ.card_edges_incident_of_mem ((unicyclic_mem_cycleVerts_of_simpleCycle hU γ).mp v.2)]
  refine Finset.card_bij (fun w _ ↦ s(v.1, w.1)) ?_ ?_ ?_
  · intro w hw
    have hadj : U.Adj v.1 w.1 := (mem_neighborFinset (cyclesSubgraph U) v w).mp hw
    have hcyc : s(v.1, w.1) ∈ (cyclesSpanning U).edgeSet :=
      (cyclesSpanning_adj U v.1 w.1).mpr ⟨hadj, v.2, w.2⟩
    rw [unicyclic_cyclesSpanning_edgeSet_eq hU γ] at hcyc
    exact Finset.mem_filter.mpr ⟨hcyc, Sym2.mem_mk_left v.1 w.1⟩
  · intro w₁ hw₁ w₂ _ heq
    rcases Sym2.eq_iff.mp heq with ⟨_, h⟩ | ⟨_, h'⟩
    · exact Subtype.ext h
    · exact absurd (Subtype.ext h'.symm) ((mem_neighborFinset (cyclesSubgraph U) v w₁).mp hw₁).ne
  · intro e he
    rcases Finset.mem_filter.mp he with ⟨heγ, hve⟩
    have hecyc : e ∈ (cyclesSpanning U).edgeSet := by
      rw [unicyclic_cyclesSpanning_edgeSet_eq hU γ]; exact heγ
    obtain ⟨w, _, rfl⟩ := Sym2.mem_iff_exists.mp hve
    have hspec := (cyclesSpanning_adj U v.1 w).mp hecyc
    exact ⟨⟨w, hspec.2.2⟩, (mem_neighborFinset (cyclesSubgraph U) v ⟨w, hspec.2.2⟩).mpr hspec.1,
      rfl⟩

/-- Inline observation (Section 4, L576): if `τ.IsValid G` and `e ∈ G.edgeSet` avoids both the
removed and added edges of `τ`, then `τ.IsValid (G.deleteEdges {e})` and
`τ.apply G = τ.apply (G.deleteEdges {e}) ⊔ SimpleGraph.fromEdgeSet {e}`. -/
theorem TwoSwitch.apply_eq_apply_deleteEdges_sup_fromEdgeSet {G : SimpleGraph V} {τ : TwoSwitch V}
    (hτ : τ.IsValid G) {e : Sym2 V} (he : e ∈ G.edgeSet)
    (hrem : e ∉ τ.removedEdges) (hadd : e ∉ τ.addedEdges) :
    τ.IsValid (G.deleteEdges {e}) ∧
      τ.apply G = τ.apply (G.deleteEdges {e}) ⊔ SimpleGraph.fromEdgeSet {e} := by
  rcases (τ.isValid_iff G).mp hτ with ⟨hab, hac, had, hbc, hbd, hcd, eab, ecd, nac, nbd⟩
  have hne_ab : s(τ.a, τ.b) ≠ e := fun h ↦ hrem (h ▸ (τ.mem_removedEdges _).mpr (Or.inl rfl))
  have hne_cd : s(τ.c, τ.d) ≠ e := fun h ↦ hrem (h ▸ (τ.mem_removedEdges _).mpr (Or.inr rfl))
  have hval_del : τ.IsValid (G.deleteEdges {e}) := by
    rw [τ.isValid_iff]
    exact ⟨hab, hac, had, hbc, hbd, hcd,
      deleteEdges_adj.mpr ⟨eab, hne_ab⟩, deleteEdges_adj.mpr ⟨ecd, hne_cd⟩,
      fun h ↦ nac (deleteEdges_le _ h), fun h ↦ nbd (deleteEdges_le _ h)⟩
  refine ⟨hval_del, ?_⟩
  ext u v
  rw [sup_adj, fromEdgeSet_adj, τ.adj_apply_of_isValid hτ, τ.adj_apply_of_isValid hval_del]
  simp only [deleteEdges_adj, Set.mem_singleton_iff]
  constructor
  · rintro (⟨huv, h1, h2⟩ | h | h)
    · by_cases he_uv : s(u, v) = e
      · exact Or.inr ⟨he_uv, huv.ne⟩
      · exact Or.inl (Or.inl ⟨⟨huv, he_uv⟩, h1, h2⟩)
    · exact Or.inl (Or.inr (Or.inl h))
    · exact Or.inl (Or.inr (Or.inr h))
  · rintro ((⟨⟨huv, _⟩, h1, h2⟩ | h | h) | ⟨rfl, _⟩)
    · exact Or.inl ⟨huv, h1, h2⟩
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
    · exact Or.inl ⟨he, fun h ↦ hrem (h ▸ (τ.mem_removedEdges _).mpr (Or.inl rfl)),
        fun h ↦ hrem (h ▸ (τ.mem_removedEdges _).mpr (Or.inr rfl))⟩

/-- Adding one non-loop non-present edge `e` to a finite tree `T` produces a unicyclic graph. -/
theorem isUnicyclic_sup_fromEdgeSet_of_isTree [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) {e : Sym2 V} (hnd : ¬ e.IsDiag) (he : e ∉ T.edgeSet)
    [DecidableRel (T ⊔ SimpleGraph.fromEdgeSet {e}).Adj] :
    (T ⊔ SimpleGraph.fromEdgeSet {e}).IsUnicyclic := by
  classical
  rw [isUnicyclic_iff_ncard_edgeSet]
  have hedge : (T ⊔ SimpleGraph.fromEdgeSet {e}).edgeSet = insert e T.edgeSet := by
    ext x; induction x using Sym2.ind with | _ u v =>
      rw [mem_edgeSet, sup_adj, fromEdgeSet_adj, Set.mem_insert_iff, mem_edgeSet]
      refine ⟨fun h ↦ h.elim Or.inr (fun ⟨h1, _⟩ ↦ Or.inl h1),
        fun h ↦ h.elim (fun h1 ↦ Or.inr ⟨h1, fun huv ↦ hnd (h1 ▸ huv ▸ rfl)⟩) Or.inl⟩
  have hTcard := hT.ncard_edgeSet_add_one
  rw [Nat.card_eq_fintype_card] at hTcard
  refine ⟨hT.connected.mono le_sup_left, ?_⟩
  rw [hedge, Set.ncard_insert_of_notMem he (Set.toFinite _)]
  exact hTcard

/-- **Lemma `\label{lem.tswitch.U-e}`** (Section 4, L557–563): if `U` is unicyclic, `e ∈ E(Cyc(U))`,
and `τ` is a t-switch on `U - e` between two edges of `For(U)`, then `e ∉ τ(U - e)` (and `τ` is
valid on `U`). -/
theorem lem_tswitch_U_sub_e [Fintype V] {U : SimpleGraph V} [DecidableRel U.Adj]
    (hU : U.IsUnicyclic) {e : Sym2 V} (_he : e ∈ (cyclesSpanning U).edgeSet)
    {τ : TwoSwitch V}
    (hab : s(τ.a, τ.b) ∈ (forestSubgraph U).edgeSet)
    (hcd : s(τ.c, τ.d) ∈ (forestSubgraph U).edgeSet)
    (ht : IsTSwitch τ (U.deleteEdges {e})) :
    e ∉ (τ.apply (U.deleteEdges {e})).edgeSet ∧ τ.IsValid U := by
  obtain ⟨_, hval_del, hT'⟩ := (isTSwitch_iff τ _).mp ht
  have hdisj := disjoint_edgeSet_cyclesSpanning_forestSubgraph U
  have hnot_ab : s(τ.a, τ.b) ∉ (cyclesSpanning U).edgeSet := Set.disjoint_right.mp hdisj hab
  have hnot_cd : s(τ.c, τ.d) ∉ (cyclesSpanning U).edgeSet := Set.disjoint_right.mp hdisj hcd
  have hnot_e : e ∉ (τ.apply (U.deleteEdges {e})).edgeSet := by
    intro he_apply
    have hle : cyclesSpanning U ≤ τ.apply (U.deleteEdges {e}) := fun u v huv ↦ by
      by_cases he_uv : s(u, v) = e
      · exact he_uv ▸ he_apply
      · rw [τ.adj_apply_of_isValid hval_del]
        exact Or.inl ⟨deleteEdges_adj.mpr ⟨cyclesSpanning_le U huv, he_uv⟩,
          fun h ↦ hnot_ab (h ▸ huv), fun h ↦ hnot_cd (h ▸ huv)⟩
    obtain ⟨γ, _, _⟩ := hU.existsUnique_simpleCycle
    obtain ⟨u, c, hc, _⟩ := γ.exists_ofWalk_eq
    let c_span : (cyclesSpanning U).Walk u u :=
      c.transfer (cyclesSpanning U) fun _ h ↦ mem_edgeSet_cyclesSpanning_of_isCycle hc h
    exact hT'.isAcyclic (c_span.map (Hom.ofLE hle))
      (((Walk.isCycle_transfer _).mpr hc).map Function.injective_id)
  have hval_U : τ.IsValid U := by
    rcases (τ.isValid_iff (U.deleteEdges {e})).mp hval_del with
      ⟨h1, h2, h3, h4, h5, h6, eab, ecd, nac, nbd⟩
    rw [τ.isValid_iff]
    refine ⟨h1, h2, h3, h4, h5, h6, deleteEdges_le _ eab, deleteEdges_le _ ecd, ?_, ?_⟩
    · intro hac_U; apply nac; refine deleteEdges_adj.mpr ⟨hac_U, fun he_ac ↦ hnot_e ?_⟩
      have h_in : s(τ.a, τ.c) ∈ (τ.apply (U.deleteEdges {e})).edgeSet := by
        rw [mem_edgeSet, τ.adj_apply_of_isValid hval_del]; exact Or.inr (Or.inl rfl)
      exact Set.mem_singleton_iff.mp he_ac ▸ h_in
    · intro hbd_U; apply nbd; refine deleteEdges_adj.mpr ⟨hbd_U, fun he_bd ↦ hnot_e ?_⟩
      have h_in : s(τ.b, τ.d) ∈ (τ.apply (U.deleteEdges {e})).edgeSet := by
        rw [mem_edgeSet, τ.adj_apply_of_isValid hval_del]; exact Or.inr (Or.inr rfl)
      exact Set.mem_singleton_iff.mp he_bd ▸ h_in
  exact ⟨hnot_e, hval_U⟩

/-- **Lemma `\label{lem2.tswitch.U-e}`** (Section 4, L565–574): if `U` is unicyclic,
`ab ∈ E(Cyc(U))`, `cd ∈ E(For(U))`, and `τ` is valid on `U`, then there exists an edge
`e ∈ E(Cyc(U))` with `e ≠ ab` such that `τ` is valid on `U - e` and `e ∉ τ(U - e)`. -/
theorem lem2_tswitch_U_sub_e [Fintype V] {U : SimpleGraph V} [DecidableRel U.Adj]
    (hU : U.IsUnicyclic) {τ : TwoSwitch V} (hτ : τ.IsValid U)
    (hab : s(τ.a, τ.b) ∈ (cyclesSpanning U).edgeSet)
    (hcd : s(τ.c, τ.d) ∈ (forestSubgraph U).edgeSet) :
    ∃ e ∈ (cyclesSpanning U).edgeSet,
      e ≠ s(τ.a, τ.b) ∧ τ.IsValid (U.deleteEdges {e}) ∧
        e ∉ (τ.apply (U.deleteEdges {e})).edgeSet := by
  classical
  obtain ⟨γ, _, _⟩ := hU.existsUnique_simpleCycle
  have hstep : ∀ σ : TwoSwitch V, σ.IsValid U → s(σ.a, σ.b) ∈ (cyclesSpanning U).edgeSet →
      s(σ.c, σ.d) ∈ (forestSubgraph U).edgeSet → σ.d ∉ cycleVerts U →
      ∃ e ∈ (cyclesSpanning U).edgeSet, e ≠ s(σ.a, σ.b) ∧ σ.IsValid (U.deleteEdges {e}) ∧
        e ∉ (σ.apply (U.deleteEdges {e})).edgeSet := by
    intro σ hσ hab_σ _ hd_ncyc
    rcases (σ.isValid_iff U).mp hσ with ⟨h_ab, _, _, h_bc, h_bd, _, _, _, _, _⟩
    have hb_cyc : σ.b ∈ cycleVerts U := ((cyclesSpanning_adj U σ.a σ.b).mp hab_σ).2.2
    have hba_γ : s(σ.b, σ.a) ∈ γ.edges := by
      change s(σ.b, σ.a) ∈ (γ.edges : Set (Sym2 V))
      rw [← unicyclic_cyclesSpanning_edgeSet_eq hU γ, Sym2.eq_swap]; exact hab_σ
    have h2 := γ.card_edges_incident_of_mem
      ((unicyclic_mem_cycleVerts_of_simpleCycle hU γ).mp hb_cyc)
    have hmem_filt : s(σ.b, σ.a) ∈ γ.edges.filter fun e ↦ σ.b ∈ e :=
      Finset.mem_filter.mpr ⟨hba_γ, Sym2.mem_mk_left _ _⟩
    have hcard_er : ((γ.edges.filter fun e ↦ σ.b ∈ e).erase s(σ.b, σ.a)).card = 1 := by
      rw [Finset.card_erase_of_mem hmem_filt, h2]
    have hne_pair : ((γ.edges.filter fun e ↦ σ.b ∈ e).erase s(σ.b, σ.a)).Nonempty :=
      Finset.card_pos.mp (by omega)
    obtain ⟨e, he⟩ := hne_pair
    rcases Finset.mem_erase.mp he with ⟨hne_ba, he_filt⟩
    rcases Finset.mem_filter.mp he_filt with ⟨heγ, hbe⟩
    obtain ⟨v, _, rfl⟩ := Sym2.mem_iff_exists.mp hbe
    have he_cyc : s(σ.b, v) ∈ (cyclesSpanning U).edgeSet := by
      rw [unicyclic_cyclesSpanning_edgeSet_eq hU γ]; exact heγ
    have hne_ab : s(σ.b, v) ≠ s(σ.a, σ.b) := by simpa [Sym2.eq_swap] using hne_ba
    have hvd : v ≠ σ.d := fun h ↦ hd_ncyc (h ▸ ((cyclesSpanning_adj U σ.b v).mp he_cyc).2.2)
    have hrem : s(σ.b, v) ∉ σ.removedEdges := by
      rw [σ.mem_removedEdges]; rintro (h | h)
      · exact hne_ab h
      · rw [Sym2.eq_iff] at h; rcases h with ⟨h1, _⟩ | ⟨h1, _⟩ <;> [exact h_bc h1; exact h_bd h1]
    have hadd : s(σ.b, v) ∉ σ.addedEdges := by
      rw [σ.mem_addedEdges]
      rintro (h | h) <;> rw [Sym2.eq_iff] at h
      · rcases h with ⟨h1, _⟩ | ⟨h1, _⟩ <;> [exact h_ab h1.symm; exact h_bc h1]
      · rcases h with ⟨_, h2⟩ | ⟨h1, _⟩ <;> [exact hvd h2; exact h_bd h1]
    have hval_del := (σ.apply_eq_apply_deleteEdges_sup_fromEdgeSet hσ
      (edgeSet_mono (cyclesSpanning_le U) he_cyc) hrem hadd).1
    refine ⟨s(σ.b, v), he_cyc, hne_ab, hval_del, ?_⟩
    rw [σ.edgeSet_apply_of_isValid hval_del, Set.mem_union, Set.mem_sdiff]
    rintro (⟨he_del, _⟩ | h)
    · rw [edgeSet_deleteEdges, Set.mem_sdiff, Set.mem_singleton_iff] at he_del; exact he_del.2 rfl
    · exact hadd ((σ.mem_addedEdges _).mpr (by simpa using h))
  by_cases hd_ncyc : τ.d ∉ cycleVerts U
  · exact hstep τ hτ hab hcd hd_ncyc
  · push Not at hd_ncyc
    have hc_ncyc : τ.c ∉ cycleVerts U := fun hc ↦
      ((forestSubgraph_adj U τ.c τ.d).mp hcd).2 ⟨hc, hd_ncyc⟩
    let τ' : TwoSwitch V := ⟨τ.b, τ.a, τ.d, τ.c⟩
    have heq_val : ∀ G : SimpleGraph V, τ'.IsValid G ↔ τ.IsValid G := fun G ↦ by
      rw [TwoSwitch.isValid_iff, TwoSwitch.isValid_iff]; dsimp only [τ']
      exact ⟨fun ⟨h1, h2, h3, h4, h5, h6, e1, e2, n1, n2⟩ ↦
          ⟨h1.symm, h5, h4, h3, h2, h6.symm, e1.symm, e2.symm, n2, n1⟩,
        fun ⟨h1, h2, h3, h4, h5, h6, e1, e2, n1, n2⟩ ↦
          ⟨h1.symm, h5, h4, h3, h2, h6.symm, e1.symm, e2.symm, n2, n1⟩⟩
    have hτ' : τ'.IsValid U := (heq_val U).mpr hτ
    obtain ⟨e, he_cyc, hne', hval', hnot'⟩ := hstep τ' hτ'
      (by simpa [τ', Sym2.eq_swap] using hab) (by simpa [τ', Sym2.eq_swap] using hcd) hc_ncyc
    have heq_app : τ'.apply (U.deleteEdges {e}) = τ.apply (U.deleteEdges {e}) := by
      ext u v; rw [τ'.adj_apply_of_isValid hval', τ.adj_apply_of_isValid ((heq_val _).mp hval')]
      dsimp only [τ']; simp only [Sym2.eq_swap]; tauto
    exact ⟨e, he_cyc, by simpa [τ', Sym2.eq_swap] using hne', (heq_val _).mp hval',
      heq_app ▸ hnot'⟩

private lemma removedEdges_mem_of_isBetween {G : SimpleGraph V} {τ : TwoSwitch V} {e₁ e₂ : Sym2 V}
    (hbet : τ.IsBetween G e₁ e₂) {P : Sym2 V → Prop} (h₁ : P e₁) (h₂ : P e₂) :
    P s(τ.a, τ.b) ∧ P s(τ.c, τ.d) := by
  rcases (τ.isBetween_iff G e₁ e₂).mp hbet with ⟨_, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
  · exact ⟨h₁, h₂⟩
  · exact ⟨h₂, h₁⟩

/-- Restricting a valid 2-switch `τ` on `G` to a vertex subset `S` containing all four active
vertices preserves validity on `G.induce S`. -/
lemma TwoSwitch.IsValid.induce {G : SimpleGraph V} {S : Set V} {τ : TwoSwitch V}
    (hτ : τ.IsValid G) (ha : τ.a ∈ S) (hb : τ.b ∈ S) (hc : τ.c ∈ S) (hd : τ.d ∈ S) :
    (⟨⟨τ.a, ha⟩, ⟨τ.b, hb⟩, ⟨τ.c, hc⟩, ⟨τ.d, hd⟩⟩ : TwoSwitch S).IsValid (G.induce S) := by
  rcases (τ.isValid_iff G).mp hτ with ⟨h1, h2, h3, h4, h5, h6, e1, e2, n1, n2⟩
  rw [TwoSwitch.isValid_iff]
  exact ⟨Subtype.coe_ne_coe.mp h1, Subtype.coe_ne_coe.mp h2, Subtype.coe_ne_coe.mp h3,
    Subtype.coe_ne_coe.mp h4, Subtype.coe_ne_coe.mp h5, Subtype.coe_ne_coe.mp h6,
    e1, e2, n1, n2⟩

/-- Swapping the two rows of a 2-switch $\binom{a\ b}{c\ d} \mapsto \binom{c\ d}{a\ b}$. -/
def TwoSwitch.swapRows (τ : TwoSwitch V) : TwoSwitch V :=
  ⟨τ.c, τ.d, τ.a, τ.b⟩

@[simp] lemma TwoSwitch.swapRows_a (τ : TwoSwitch V) : τ.swapRows.a = τ.c := by rfl
@[simp] lemma TwoSwitch.swapRows_b (τ : TwoSwitch V) : τ.swapRows.b = τ.d := by rfl
@[simp] lemma TwoSwitch.swapRows_c (τ : TwoSwitch V) : τ.swapRows.c = τ.a := by rfl
@[simp] lemma TwoSwitch.swapRows_d (τ : TwoSwitch V) : τ.swapRows.d = τ.b := by rfl

/-- Row-swapping preserves validity of a 2-switch on any simple graph. -/
lemma TwoSwitch.swapRows_isValid_iff {G : SimpleGraph V} (τ : TwoSwitch V) :
    τ.swapRows.IsValid G ↔ τ.IsValid G := by
  rw [TwoSwitch.isValid_iff, TwoSwitch.isValid_iff]
  dsimp only [TwoSwitch.swapRows]
  refine ⟨fun ⟨h1, h2, h3, h4, h5, h6, e1, e2, n1, n2⟩ ↦
      ⟨h6, h2.symm, h4.symm, h3.symm, h5.symm, h1, e2, e1,
        fun h ↦ n1 h.symm, fun h ↦ n2 h.symm⟩,
    fun ⟨h1, h2, h3, h4, h5, h6, e1, e2, n1, n2⟩ ↦
      ⟨h6, h2.symm, h4.symm, h3.symm, h5.symm, h1, e2, e1,
        fun h ↦ n1 h.symm, fun h ↦ n2 h.symm⟩⟩

/-- Row-swapping produces the exact same graph when applied to `G`. -/
lemma TwoSwitch.swapRows_apply {G : SimpleGraph V} {τ : TwoSwitch V} (hτ : τ.IsValid G) :
    τ.swapRows.apply G = τ.apply G := by
  have hτ' : τ.swapRows.IsValid G := τ.swapRows_isValid_iff.mpr hτ
  ext u v
  rw [TwoSwitch.adj_apply_of_isValid hτ', TwoSwitch.adj_apply_of_isValid hτ]
  dsimp only [TwoSwitch.swapRows]
  rw [Sym2.eq_swap (a := τ.c) (b := τ.a), Sym2.eq_swap (a := τ.d) (b := τ.b)]
  tauto

/-- **Theorem `\label{uswitchcaract}` (1)** (Section 4, L582): if `τ` is a 2-switch between two
disjoint edges `e₁, e₂ ∈ E(For(U))` of a unicyclic graph `U`, then `τ` is a u-switch on `U` if
and only if `τ` is a t-switch on `U - e` for every `e ∈ E(Cyc(U))`. -/
theorem uswitchcaract_part1 [Fintype V] {U : SimpleGraph V} [DecidableRel U.Adj]
    (hU : U.IsUnicyclic) {τ : TwoSwitch V} {e₁ e₂ : Sym2 V} (hbet : τ.IsBetween U e₁ e₂)
    (he₁ : e₁ ∈ (forestSubgraph U).edgeSet) (he₂ : e₂ ∈ (forestSubgraph U).edgeSet) :
    IsUSwitch τ U ↔ ∀ e ∈ (cyclesSpanning U).edgeSet, IsTSwitch τ (U.deleteEdges {e}) := by
  classical
  have hval : τ.IsValid U := ((τ.isBetween_iff U e₁ e₂).mp hbet).1
  obtain ⟨hab, hcd⟩ := removedEdges_mem_of_isBetween hbet he₁ he₂
  have hdisj := disjoint_edgeSet_cyclesSpanning_forestSubgraph U
  have hnot_ab : s(τ.a, τ.b) ∉ (cyclesSpanning U).edgeSet := Set.disjoint_right.mp hdisj hab
  have hnot_cd : s(τ.c, τ.d) ∉ (cyclesSpanning U).edgeSet := Set.disjoint_right.mp hdisj hcd
  rw [isUSwitch_iff]
  constructor
  · intro ⟨_, _, hU'⟩ e he_cyc
    have hT : (U.deleteEdges {e}).IsTree :=
      unicyclic_deleteEdge_isTree_of_mem_cyclesSpanning hU he_cyc
    have hrem : e ∉ τ.removedEdges := by
      rw [τ.mem_removedEdges]; rintro (rfl | rfl) <;> [exact hnot_ab he_cyc; exact hnot_cd he_cyc]
    have hadd : e ∉ τ.addedEdges := by
      rw [τ.mem_addedEdges]
      have heU : e ∈ U.edgeSet := edgeSet_mono (cyclesSpanning_le U) he_cyc
      rcases (τ.isValid_iff U).mp hval with ⟨_, _, _, _, _, _, _, _, nac, nbd⟩
      induction e using Sym2.ind with | _ x y =>
        rintro (h | h) <;> rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact nac heU
        · exact nac heU.symm
        · exact nbd heU
        · exact nbd heU.symm
    obtain ⟨hval_del, happly⟩ := τ.apply_eq_apply_deleteEdges_sup_fromEdgeSet hval
      (edgeSet_mono (cyclesSpanning_le U) he_cyc) hrem hadd
    have hdel_eq : τ.apply (U.deleteEdges {e}) = (τ.apply U).deleteEdges {e} := by
      ext u v; rw [deleteEdges_adj, happly, sup_adj, fromEdgeSet_adj]
      refine ⟨fun huv ↦ ⟨Or.inl huv, fun heq ↦ hadd (heq ▸ ?_)⟩,
        fun ⟨huv, hne⟩ ↦ huv.elim id fun ⟨h1, _⟩ ↦ absurd h1 hne⟩
      rw [← mem_edgeSet, τ.edgeSet_apply_of_isValid hval_del, Set.mem_union, Set.mem_sdiff,
        edgeSet_deleteEdges, Set.mem_sdiff, Set.mem_singleton_iff] at huv
      rcases huv with ⟨⟨_, hne⟩, _⟩ | h_in
      · exact absurd heq hne
      · simpa [TwoSwitch.mem_addedEdges] using h_in
    have hle_cyc : cyclesSpanning U ≤ τ.apply U := fun u v huv ↦ by
      rw [τ.adj_apply_of_isValid hval]
      exact Or.inl ⟨cyclesSpanning_le U huv, fun h ↦ hnot_ab (h ▸ huv), fun h ↦ hnot_cd (h ▸ huv)⟩
    obtain ⟨γ, _, _⟩ := hU.existsUnique_simpleCycle
    obtain ⟨u₀, c₀, hc₀, rfl⟩ := γ.exists_ofWalk_eq
    let c' : (τ.apply U).Walk u₀ u₀ :=
      (c₀.transfer (cyclesSpanning U) fun _ h ↦
        mem_edgeSet_cyclesSpanning_of_isCycle hc₀ h).map (Hom.ofLE hle_cyc)
    have hc' : c'.IsCycle := ((Walk.isCycle_transfer _).mpr hc₀).map Function.injective_id
    have heγ' : e ∈ (SimpleCycle.ofWalk c' hc').edges := by
      rw [SimpleCycle.mem_edges_ofWalk_iff]
      have he_c₀ : e ∈ c₀.edges := by
        change e ∈ ((SimpleCycle.ofWalk c₀ hc₀).edges : Set (Sym2 V))
        rw [← unicyclic_cyclesSpanning_edgeSet_eq hU (SimpleCycle.ofWalk c₀ hc₀)]; exact he_cyc
      simpa [c'] using he_c₀
    refine (isTSwitch_iff τ _).mpr ⟨hT, hval_del, ?_⟩
    rw [hdel_eq]; exact hU'.deleteEdge_isTree_of_mem heγ'
  · intro hall
    obtain ⟨γ, _, _⟩ := hU.existsUnique_simpleCycle
    obtain ⟨e, heγ⟩ := simpleCycle_edges_nonempty γ
    have he_cyc : e ∈ (cyclesSpanning U).edgeSet := SimpleCycle.edges_subset_cyclesSpanning γ heγ
    have ht := hall e he_cyc
    obtain ⟨_, hval_del, hT'⟩ := (isTSwitch_iff τ _).mp ht
    obtain ⟨hnot_e, _⟩ := lem_tswitch_U_sub_e hU he_cyc hab hcd ht
    have hrem : e ∉ τ.removedEdges := by
      rw [τ.mem_removedEdges]; rintro (rfl | rfl) <;> [exact hnot_ab he_cyc; exact hnot_cd he_cyc]
    have hadd : e ∉ τ.addedEdges := by
      rw [τ.mem_addedEdges]
      rintro (rfl | rfl) <;> apply hnot_e <;> rw [mem_edgeSet, τ.adj_apply_of_isValid hval_del]
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
    have happly := (τ.apply_eq_apply_deleteEdges_sup_fromEdgeSet hval
      (edgeSet_mono (cyclesSpanning_le U) he_cyc) hrem hadd).2
    refine ⟨hU, hval, ?_⟩
    have huni := isUnicyclic_sup_fromEdgeSet_of_isTree hT'
      (U.not_isDiag_of_mem_edgeSet (edgeSet_mono (cyclesSpanning_le U) he_cyc)) hnot_e
    rw [isUnicyclic_iff_ncard_edgeSet] at huni ⊢; rwa [happly]

/-- **Theorem `\label{uswitchcaract}` (2)** (Section 4, L583): if `τ` is a 2-switch between
`e₁ ∈ E(Cyc(U))` and `e₂ ∈ E(For(U))` on a unicyclic graph `U`, then `τ` is a u-switch on `U`. -/
theorem uswitchcaract_part2 [Fintype V] {U : SimpleGraph V} [DecidableRel U.Adj]
    (hU : U.IsUnicyclic) {τ : TwoSwitch V} {e₁ e₂ : Sym2 V} (hbet : τ.IsBetween U e₁ e₂)
    (he₁ : e₁ ∈ (cyclesSpanning U).edgeSet) (he₂ : e₂ ∈ (forestSubgraph U).edgeSet) :
    IsUSwitch τ U := by
  classical
  have hval : τ.IsValid U := ((τ.isBetween_iff U e₁ e₂).mp hbet).1
  have hcard : (τ.apply U).edgeFinset.card = Fintype.card V := by
    let d : V → ℕ := fun v ↦ (U.neighborSet v).ncard
    exact (card_edgeFinset_eq_of_hasDegreeSeq (τ.hasDegreeSeq_apply ((hasDegreeSeq_iff d U).mpr
      fun _ ↦ rfl)) ((hasDegreeSeq_iff d U).mpr fun _ ↦ rfl)).trans hU.2
  suffices hmain : ∀ (σ : TwoSwitch V), σ.IsValid U →
      s(σ.a, σ.b) ∈ (cyclesSpanning U).edgeSet → s(σ.c, σ.d) ∈ (forestSubgraph U).edgeSet →
      (σ.apply U).Connected by
    rw [isUSwitch_iff, SimpleGraph.isUnicyclic_iff]
    refine ⟨hU, hval, ?_, hcard⟩
    rcases (τ.isBetween_iff U e₁ e₂).mp hbet with ⟨_, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
    · exact hmain τ hval (h1 ▸ he₁) (h2 ▸ he₂)
    · rw [← τ.swapRows_apply hval]
      exact hmain τ.swapRows (τ.swapRows_isValid_iff.mpr hval) (h2 ▸ he₁) (h1 ▸ he₂)
  intro σ hσ hab_cyc hcd_for
  have hT₁ : (U.deleteEdges {s(σ.a, σ.b)}).IsTree :=
    unicyclic_deleteEdge_isTree_of_mem_cyclesSpanning hU hab_cyc
  let T₁ := U.deleteEdges {s(σ.a, σ.b)}
  let U₀ := U.deleteEdges {s(σ.a, σ.b), s(σ.c, σ.d)}
  have hU₀_eq : T₁.deleteEdges {s(σ.c, σ.d)} = U₀ := by
    rw [deleteEdges_deleteEdges, Set.union_singleton, Set.pair_comm]
  have hU₀_le : U₀ ≤ σ.apply U := fun u v huv ↦ by
    rw [σ.adj_apply_of_isValid hσ]
    rcases deleteEdges_adj.mp huv with ⟨huvU, hnot⟩
    rw [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hnot
    exact Or.inl ⟨huvU, hnot.1, hnot.2⟩
  have hreach_ab_U₀ : U₀.Reachable σ.a σ.b := by
    obtain ⟨γ, _, _⟩ := hU.existsUnique_simpleCycle
    obtain ⟨u₀, c₀, hc₀, rfl⟩ := γ.exists_ofWalk_eq
    have habγ : s(σ.a, σ.b) ∈ c₀.edges := by
      change s(σ.a, σ.b) ∈ ((SimpleCycle.ofWalk c₀ hc₀).edges : Set (Sym2 V))
      rw [← unicyclic_cyclesSpanning_edgeSet_eq hU (SimpleCycle.ofWalk c₀ hc₀)]; exact hab_cyc
    have hnot_cd : s(σ.c, σ.d) ∉ (cyclesSpanning U).edgeSet :=
      Set.disjoint_right.mp (disjoint_edgeSet_cyclesSpanning_forestSubgraph U) hcd_for
    let U₁ := U.deleteEdges {s(σ.c, σ.d)}
    have hc₁_map : ∀ e ∈ c₀.edges, e ∈ U₁.edgeSet := fun e he ↦ by
      rw [edgeSet_deleteEdges]
      exact ⟨c₀.edges_subset_edgeSet he, fun hmem ↦
        hnot_cd ((Set.mem_singleton_iff.mp hmem) ▸ mem_edgeSet_cyclesSpanning_of_isCycle hc₀ he)⟩
    let c₁ : U₁.Walk u₀ u₀ := c₀.transfer U₁ hc₁_map
    have hreach_del := (adj_and_reachable_delete_edges_iff_exists_cycle.mpr
      ⟨u₀, c₁, (Walk.isCycle_transfer _).mpr hc₀, by simpa [c₁] using habγ⟩).2
    rwa [deleteEdges_deleteEdges, Set.union_singleton] at hreach_del
  have hreach_cd_apply : (σ.apply U).Reachable σ.c σ.d := by
    have hac' : (σ.apply U).Adj σ.a σ.c := by simp [σ.adj_apply_of_isValid hσ]
    have hbd' : (σ.apply U).Adj σ.b σ.d := by simp [σ.adj_apply_of_isValid hσ]
    exact hac'.symm.reachable.trans ((hreach_ab_U₀.mono hU₀_le).trans hbd'.reachable)
  have hall_to_c : ∀ x : V, (σ.apply U).Reachable x σ.c := fun x ↦ by
    obtain ⟨w⟩ := hT₁.connected x σ.c
    refine w.recOn (motive := fun u v _ ↦ (σ.apply U).Reachable u v) .rfl ?_
    intro u v _ huv _ ih
    refine .trans ?_ ih
    by_cases hcd_uv : s(u, v) = s(σ.c, σ.d)
    · rcases Sym2.eq_iff.mp hcd_uv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hreach_cd_apply
      · exact hreach_cd_apply.symm
    · exact (hU₀_le (hU₀_eq ▸ deleteEdges_adj.mpr ⟨huv, hcd_uv⟩)).reachable
  have : Nonempty V := ⟨σ.c⟩
  exact ⟨fun x y ↦ (hall_to_c x).trans (hall_to_c y).symm⟩

private lemma unicyclic_forest_root_unique [Fintype V] {U : SimpleGraph V} [DecidableRel U.Adj]
    (hU : U.IsUnicyclic) {r₁ r₂ : V} (hr₁ : r₁ ∈ cycleVerts U) (hr₂ : r₂ ∈ cycleVerts U)
    (hr : (forestSubgraph U).Reachable r₁ r₂) : r₁ = r₂ := by
  classical
  by_contra hne
  obtain ⟨γ, _, _⟩ := hU.existsUnique_simpleCycle
  obtain ⟨e₀, he₀⟩ := simpleCycle_edges_nonempty γ
  have hT : (U.deleteEdges {e₀}).IsTree := hU.deleteEdge_isTree_of_mem he₀
  have hdisj := disjoint_edgeSet_cyclesSpanning_forestSubgraph U
  have he₀_cyc := SimpleCycle.edges_subset_cyclesSpanning γ he₀
  obtain ⟨p, hp⟩ := hr.exists_isPath
  let pT : (U.deleteEdges {e₀}).Path r₁ r₂ :=
    ⟨p.transfer (U.deleteEdges {e₀}) fun e he ↦ by
      rw [edgeSet_deleteEdges]
      exact ⟨edgeSet_mono (forestSubgraph_le U) (p.edges_subset_edgeSet he),
        fun h ↦ Set.disjoint_left.mp hdisj (Set.mem_singleton_iff.mp h ▸ he₀_cyc)
          (p.edges_subset_edgeSet he)⟩, (Walk.isPath_transfer _).mpr hp⟩
  obtain ⟨u₀, c₀, hc₀, rfl⟩ := γ.exists_ofWalk_eq
  have hr₁_c := mem_support_of_mem_cycleVerts hU hc₀ hr₁
  let c₁ := c₀.rotate r₁ hr₁_c
  have hc₁ : c₁.IsCycle := hc₀.rotate hr₁_c
  have hr₂_c := (c₀.mem_support_rotate_iff r₁ hr₁_c).mpr (mem_support_of_mem_cycleVerts hU hc₀ hr₂)
  have he_app : c₁.edges = (c₁.takeUntil r₂ hr₂_c).edges ++ (c₁.dropUntil r₂ hr₂_c).edges := by
    rw [← Walk.edges_append, c₁.take_spec hr₂_c]
  have hc_app : ((c₁.takeUntil r₂ hr₂_c).append (c₁.dropUntil r₂ hr₂_c)).IsCycle := by
    simpa [c₁.take_spec hr₂_c] using hc₁
  let q_walk : U.Walk r₁ r₂ :=
    if e₀ ∈ (c₁.takeUntil r₂ hr₂_c).edges
    then (c₁.dropUntil r₂ hr₂_c).reverse else c₁.takeUntil r₂ hr₂_c
  have hq_path : q_walk.IsPath := by
    dsimp only [q_walk]; split_ifs
    · exact (hc_app.isPath_of_append_right (Walk.not_nil_of_ne hne)).reverse
    · exact hc₁.isPath_takeUntil hr₂_c
  have hq_edges : ∀ e ∈ q_walk.edges, e ∈ (cyclesSpanning U).edgeSet ∧ e ≠ e₀ := fun e he ↦ by
    have he_c₁ : e ∈ c₁.edges := by
      rw [he_app, List.mem_append]
      dsimp only [q_walk] at he; split_ifs at he
      · rw [Walk.edges_reverse, List.mem_reverse] at he; exact Or.inr he
      · exact Or.inl he
    refine ⟨mem_edgeSet_cyclesSpanning_of_isCycle hc₁ he_c₁, fun heq ↦ ?_⟩
    subst heq
    have hnodup := hc₁.isTrail.edges_nodup; rw [he_app] at hnodup
    dsimp only [q_walk] at he; split_ifs at he with hmem
    · rw [Walk.edges_reverse, List.mem_reverse] at he
      exact List.disjoint_of_nodup_append hnodup hmem he
    · exact hmem he
  let qT : (U.deleteEdges {e₀}).Path r₁ r₂ :=
    ⟨q_walk.transfer _ fun e he ↦ by
      rw [edgeSet_deleteEdges]
      exact ⟨edgeSet_mono (cyclesSpanning_le U) (hq_edges e he).1, (hq_edges e he).2⟩,
      (Walk.isPath_transfer _).mpr hq_path⟩
  have hnil : pT.1.edges ≠ [] := by
    cases h : pT.1 with
    | nil => exact absurd rfl hne
    | cons _ _ => simp
  obtain ⟨e₁, he₁⟩ := List.exists_mem_of_ne_nil pT.1.edges hnil
  have heq : pT = qT := hT.isAcyclic.subsingleton_path r₁ r₂ |>.elim _ _
  have he₁_q : e₁ ∈ qT.1.edges := by rw [← heq]; exact he₁
  have he₁_for : e₁ ∈ (forestSubgraph U).edgeSet := p.edges_subset_edgeSet (by simpa [pT] using he₁)
  have he₁_cyc : e₁ ∈ (cyclesSpanning U).edgeSet := (hq_edges e₁ (by simpa [qT] using he₁_q)).1
  exact Set.disjoint_left.mp hdisj he₁_cyc he₁_for

private lemma unicyclic_adj_eq_sub_cyclesSubgraph {V : Type*} {U : SimpleGraph V}
    {τ : TwoSwitch V} (hval : τ.IsValid U)
    (ha : τ.a ∈ cycleVerts U) (hb : τ.b ∈ cycleVerts U)
    (hc : τ.c ∈ cycleVerts U) (hd : τ.d ∈ cycleVerts U) :
    let S := cycleVerts U
    let τC : TwoSwitch S := ⟨⟨τ.a, ha⟩, ⟨τ.b, hb⟩, ⟨τ.c, hc⟩, ⟨τ.d, hd⟩⟩
    τC.IsValid (cyclesSubgraph U) ∧ (τ.apply U).induce S = τC.apply (cyclesSubgraph U) := by
  intro S τC
  have hvalC : τC.IsValid (cyclesSubgraph U) := hval.induce ha hb hc hd
  refine ⟨hvalC, ?_⟩
  ext ⟨u, hu⟩ ⟨v, hv⟩
  have sym2_sub (x y : S) : s(⟨u, hu⟩, ⟨v, hv⟩) = s(x, y) ↔ s(u, v) = s(x.1, y.1) := by
    simp only [Sym2.eq_iff, Subtype.ext_iff]
  rw [induce_adj, τ.adj_apply_of_isValid hval, τC.adj_apply_of_isValid hvalC, induce_adj]
  dsimp only [τC]; simp only [ne_eq, sym2_sub]

/-- **Theorem `\label{uswitchcaract}` (3)** (Section 4, L584): if `τ` is a 2-switch between two
disjoint edges `e₁, e₂ ∈ E(Cyc(U))` of a unicyclic graph `U`, then `τ` is a u-switch on `U` if
and only if `τ(Cyc(U)) ≃g Cyc(U)` (as induced subgraphs on `cycleVerts U`). -/
theorem uswitchcaract_part3 [Fintype V] {U : SimpleGraph V} [DecidableRel U.Adj]
    (hU : U.IsUnicyclic) {τ : TwoSwitch V} {e₁ e₂ : Sym2 V} (hbet : τ.IsBetween U e₁ e₂)
    (he₁ : e₁ ∈ (cyclesSpanning U).edgeSet) (he₂ : e₂ ∈ (cyclesSpanning U).edgeSet) :
    IsUSwitch τ U ↔
      ∃ (ha : τ.a ∈ cycleVerts U) (hb : τ.b ∈ cycleVerts U)
        (hc : τ.c ∈ cycleVerts U) (hd : τ.d ∈ cycleVerts U),
        Nonempty
          ((⟨⟨τ.a, ha⟩, ⟨τ.b, hb⟩, ⟨τ.c, hc⟩, ⟨τ.d, hd⟩⟩ :
            TwoSwitch (cycleVerts U)).apply (cyclesSubgraph U) ≃g cyclesSubgraph U) := by
  classical
  have hval : τ.IsValid U := ((τ.isBetween_iff U e₁ e₂).mp hbet).1
  obtain ⟨hab, hcd⟩ := removedEdges_mem_of_isBetween hbet he₁ he₂
  have ha : τ.a ∈ cycleVerts U := ((cyclesSpanning_adj U τ.a τ.b).mp hab).2.1
  have hb : τ.b ∈ cycleVerts U := ((cyclesSpanning_adj U τ.a τ.b).mp hab).2.2
  have hc : τ.c ∈ cycleVerts U := ((cyclesSpanning_adj U τ.c τ.d).mp hcd).2.1
  have hd : τ.d ∈ cycleVerts U := ((cyclesSpanning_adj U τ.c τ.d).mp hcd).2.2
  let S := cycleVerts U
  let τC : TwoSwitch S := ⟨⟨τ.a, ha⟩, ⟨τ.b, hb⟩, ⟨τ.c, hc⟩, ⟨τ.d, hd⟩⟩
  obtain ⟨_, hind_eq⟩ := unicyclic_adj_eq_sub_cyclesSubgraph hval ha hb hc hd
  have hC_conn : (cyclesSubgraph U).Connected := unicyclic_cyclesSubgraph_connected hU
  have hC_reg : (cyclesSubgraph U).IsRegularOfDegree 2 :=
    unicyclic_cyclesSubgraph_isRegularOfDegree_two hU
  have hC'_reg : (τC.apply (cyclesSubgraph U)).IsRegularOfDegree 2 := by
    let dC : S → ℕ := fun _ ↦ 2
    exact (hasDegreeSeq_iff_degree dC _).mp
      (τC.hasDegreeSeq_apply ((hasDegreeSeq_iff_degree dC (cyclesSubgraph U)).mpr hC_reg))
  have hcard_eq : (τ.apply U).edgeFinset.card = Fintype.card V := by
    let d : V → ℕ := fun v ↦ (U.neighborSet v).ncard
    exact (card_edgeFinset_eq_of_hasDegreeSeq (τ.hasDegreeSeq_apply ((hasDegreeSeq_iff d U).mpr
      fun _ ↦ rfl)) ((hasDegreeSeq_iff d U).mpr fun _ ↦ rfl)).trans hU.2
  have hfor_le : forestSubgraph U ≤ τ.apply U := fun u v huv ↦ by
    rw [τ.adj_apply_of_isValid hval]
    have hdisj := disjoint_edgeSet_cyclesSpanning_forestSubgraph U
    exact Or.inl ⟨forestSubgraph_le U huv,
      fun heq ↦ Set.disjoint_left.mp hdisj (heq ▸ hab) huv,
      fun heq ↦ Set.disjoint_left.mp hdisj (heq ▸ hcd) huv⟩
  have hreach_S : ∀ v : V, ∃ w ∈ S, (forestSubgraph U).Reachable v w := fun v ↦ by
    obtain ⟨p⟩ := hU.1 v τ.a
    refine p.recOn (motive := fun x r _ ↦ r ∈ S → ∃ w ∈ S, (forestSubgraph U).Reachable x w)
      (fun h ↦ ⟨_, h, .rfl⟩) ?_ ha
    intro x y _ hxy _ ih hr
    by_cases hxS : x ∈ S
    · exact ⟨x, hxS, .rfl⟩
    · obtain ⟨w, hwS, hrw⟩ := ih hr
      exact ⟨w, hwS, ((forestSubgraph_adj U x y).mpr ⟨hxy, fun h ↦ hxS h.1⟩).reachable.trans hrw⟩
  rw [isUSwitch_iff, SimpleGraph.isUnicyclic_iff]
  constructor
  · rintro ⟨_, _, hConn', _⟩
    refine ⟨ha, hb, hc, hd, ?_⟩
    have hC'_conn : (τC.apply (cyclesSubgraph U)).Connected := by
      rw [← hind_eq]
      have : Nonempty S := ⟨⟨τ.a, ha⟩⟩
      let proj : V → S := fun v ↦ ⟨(hreach_S v).choose, (hreach_S v).choose_spec.1⟩
      have hproj_for : ∀ v : V, (forestSubgraph U).Reachable v (proj v).1 :=
        fun v ↦ (hreach_S v).choose_spec.2
      have hproj_S : ∀ {v : V} (hv : v ∈ S), proj v = ⟨v, hv⟩ := fun {v} hv ↦
        Subtype.ext (unicyclic_forest_root_unique hU (hreach_S v).choose_spec.1 hv
          (hproj_for v).symm)
      have hstep : ∀ {u v : V}, (τ.apply U).Adj u v →
          ((τ.apply U).induce S).Reachable (proj u) (proj v) := by
        intro u v huv
        by_cases hboth : u ∈ S ∧ v ∈ S
        · rw [hproj_S hboth.1, hproj_S hboth.2]
          have hadjS : ((τ.apply U).induce S).Adj ⟨u, hboth.1⟩ ⟨v, hboth.2⟩ := huv
          exact hadjS.reachable
        · have huv_for : (forestSubgraph U).Adj u v := by
            rw [τ.adj_apply_of_isValid hval] at huv
            rcases huv with ⟨huvU, _, _⟩ | h1 | h2
            · exact (forestSubgraph_adj U u v).mpr ⟨huvU, hboth⟩
            · rcases Sym2.eq_iff.mp h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact absurd ⟨ha, hc⟩ hboth
              · exact absurd ⟨hc, ha⟩ hboth
            · rcases Sym2.eq_iff.mp h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact absurd ⟨hb, hd⟩ hboth
              · exact absurd ⟨hd, hb⟩ hboth
          have hpeq : proj u = proj v := Subtype.ext
            (unicyclic_forest_root_unique hU (proj u).2 (proj v).2
              ((hproj_for u).symm.trans (huv_for.reachable.trans (hproj_for v))))
          exact hpeq ▸ .rfl
      refine ⟨fun x y ↦ ?_⟩
      obtain ⟨w⟩ := hConn' x.1 y.1
      have hwalk_proj : ∀ {u v : V} (q : (τ.apply U).Walk u v),
          ((τ.apply U).induce S).Reachable (proj u) (proj v) := by
        intro u v q; induction q with
        | nil => exact .rfl
        | @cons a b _ hadj _ ih => exact (hstep hadj).trans ih
      simpa [hproj_S x.2, hproj_S y.2] using hwalk_proj w
    obtain ⟨_, ⟨φ₁⟩⟩ :=
      nonempty_iso_cycleGraph_of_connected_of_isRegularOfDegree_two hC'_conn hC'_reg
    obtain ⟨_, ⟨φ₂⟩⟩ := nonempty_iso_cycleGraph_of_connected_of_isRegularOfDegree_two hC_conn hC_reg
    exact ⟨φ₁.trans φ₂.symm⟩
  · rintro ⟨ha', hb', hc', hd', ⟨φ⟩⟩
    have hτC_eq : (⟨⟨τ.a, ha'⟩, ⟨τ.b, hb'⟩, ⟨τ.c, hc'⟩, ⟨τ.d, hd'⟩⟩ : TwoSwitch S) = τC := rfl
    rw [hτC_eq] at φ
    have hC'_conn : ((τ.apply U).induce S).Connected := by
      rw [hind_eq]; exact φ.symm.connected_iff.mp hC_conn
    have : Nonempty V := ⟨τ.a⟩
    refine ⟨hU, hval, ⟨fun x y ↦ ?_⟩, hcard_eq⟩
    obtain ⟨wx, hwx, hrx⟩ := hreach_S x
    obtain ⟨wy, hwy, hry⟩ := hreach_S y
    exact ((hrx.mono hfor_le).trans ((hC'_conn ⟨wx, hwx⟩ ⟨wy, hwy⟩).map
      (Embedding.induce S).toHom)).trans (hry.mono hfor_le).symm

/-- Spanning-graph version of `\label{uswitchcaract}` (3): `IsUSwitch τ U ↔ Nonempty (τ.apply
(cyclesSpanning U) ≃g cyclesSpanning U)`. -/
theorem uswitchcaract_part3_spanning [Fintype V] {U : SimpleGraph V} [DecidableRel U.Adj]
    (hU : U.IsUnicyclic) {τ : TwoSwitch V} {e₁ e₂ : Sym2 V} (hbet : τ.IsBetween U e₁ e₂)
    (he₁ : e₁ ∈ (cyclesSpanning U).edgeSet) (he₂ : e₂ ∈ (cyclesSpanning U).edgeSet) :
    IsUSwitch τ U ↔ Nonempty (τ.apply (cyclesSpanning U) ≃g cyclesSpanning U) := by
  classical
  have hval : τ.IsValid U := ((τ.isBetween_iff U e₁ e₂).mp hbet).1
  obtain ⟨hab, hcd⟩ := removedEdges_mem_of_isBetween hbet he₁ he₂
  have ha : τ.a ∈ cycleVerts U := ((cyclesSpanning_adj U τ.a τ.b).mp hab).2.1
  have hb : τ.b ∈ cycleVerts U := ((cyclesSpanning_adj U τ.a τ.b).mp hab).2.2
  have hc : τ.c ∈ cycleVerts U := ((cyclesSpanning_adj U τ.c τ.d).mp hcd).2.1
  have hd : τ.d ∈ cycleVerts U := ((cyclesSpanning_adj U τ.c τ.d).mp hcd).2.2
  let S := cycleVerts U
  let τC : TwoSwitch S := ⟨⟨τ.a, ha⟩, ⟨τ.b, hb⟩, ⟨τ.c, hc⟩, ⟨τ.d, hd⟩⟩
  have hval_span : τ.IsValid (cyclesSpanning U) := by
    rcases (τ.isValid_iff U).mp hval with ⟨h1, h2, h3, h4, h5, h6, _, _, nac, nbd⟩
    rw [TwoSwitch.isValid_iff]
    exact ⟨h1, h2, h3, h4, h5, h6, hab, hcd,
      fun h ↦ nac (cyclesSpanning_le U h), fun h ↦ nbd (cyclesSpanning_le U h)⟩
  obtain ⟨hvalC, _⟩ := unicyclic_adj_eq_sub_cyclesSubgraph hval ha hb hc hd
  have hadj_sub : ∀ x y : S,
      (τ.apply (cyclesSpanning U)).Adj x.1 y.1 ↔ (τC.apply (cyclesSubgraph U)).Adj x y := by
    intro ⟨u, hu⟩ ⟨v, hv⟩
    have sym2_sub (p q : S) : s(⟨u, hu⟩, ⟨v, hv⟩) = s(p, q) ↔ s(u, v) = s(p.1, q.1) := by
      simp only [Sym2.eq_iff, Subtype.ext_iff]
    rw [τ.adj_apply_of_isValid hval_span, τC.adj_apply_of_isValid hvalC, induce_adj,
      cyclesSpanning_adj]
    dsimp only [τC]; simp only [ne_eq, sym2_sub]; tauto
  have hspan_S : ∀ {u v : V}, (cyclesSpanning U).Adj u v → u ∈ S ∧ v ∈ S :=
    fun h ↦ ((cyclesSpanning_adj U _ _).mp h).2
  have happly_S : ∀ {u v : V}, (τ.apply (cyclesSpanning U)).Adj u v → u ∈ S ∧ v ∈ S := by
    intro u v huv
    rw [τ.adj_apply_of_isValid hval_span] at huv
    rcases huv with ⟨h', _, _⟩ | h1 | h2
    · exact hspan_S h'
    · rcases Sym2.eq_iff.mp h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [exact ⟨ha, hc⟩; exact ⟨hc, ha⟩]
    · rcases Sym2.eq_iff.mp h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [exact ⟨hb, hd⟩; exact ⟨hd, hb⟩]
  have hiso_iff : Nonempty (τC.apply (cyclesSubgraph U) ≃g cyclesSubgraph U) ↔
      Nonempty (τ.apply (cyclesSpanning U) ≃g cyclesSpanning U) := by
    constructor
    · rintro ⟨φ⟩
      let f : V → V := fun v ↦ if hv : v ∈ S then (φ ⟨v, hv⟩).1 else v
      let g : V → V := fun v ↦ if hv : v ∈ S then (φ.symm ⟨v, hv⟩).1 else v
      have hfg : ∀ v, g (f v) = v := fun v ↦ by
        dsimp only [f, g]; split_ifs with hv hfv
        · exact congrArg Subtype.val (φ.symm_apply_apply ⟨v, hv⟩)
        · exact absurd (φ ⟨v, hv⟩).2 hfv
        · rfl
      have hgf : ∀ v, f (g v) = v := fun v ↦ by
        dsimp only [f, g]; split_ifs with hv hgv
        · exact congrArg Subtype.val (φ.apply_symm_apply ⟨v, hv⟩)
        · exact absurd (φ.symm ⟨v, hv⟩).2 hgv
        · rfl
      have hf_mem : ∀ v, f v ∈ S ↔ v ∈ S := fun v ↦ by
        dsimp only [f]; split_ifs with hv
        · exact iff_of_true (φ ⟨v, hv⟩).2 hv
        · exact iff_of_false hv hv
      refine ⟨{ toFun := f, invFun := g, left_inv := hfg, right_inv := hgf, map_rel_iff' := ?_ }⟩
      intro u v
      change (cyclesSpanning U).Adj (f u) (f v) ↔ (τ.apply (cyclesSpanning U)).Adj u v
      by_cases hboth : u ∈ S ∧ v ∈ S
      · have h1 : (cyclesSpanning U).Adj (f u) (f v) ↔
            (cyclesSubgraph U).Adj (φ ⟨u, hboth.1⟩) (φ ⟨v, hboth.2⟩) := by
          dsimp only [f]; simp only [hboth.1, hboth.2, ↓reduceDIte, cyclesSpanning_adj, induce_adj]
          exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, (φ ⟨u, hboth.1⟩).2, (φ ⟨v, hboth.2⟩).2⟩⟩
        rw [h1, φ.map_rel_iff, ← hadj_sub ⟨u, hboth.1⟩ ⟨v, hboth.2⟩]
      · refine iff_of_false (fun h ↦ hboth ?_) (fun h ↦ hboth (happly_S h))
        exact ⟨(hf_mem u).mp (hspan_S h).1, (hf_mem v).mp (hspan_S h).2⟩
    · rintro ⟨ψ⟩
      obtain ⟨γ, _, _⟩ := hU.existsUnique_simpleCycle
      have hS_pos : ∀ v : V, v ∈ S ↔ 0 < ((cyclesSpanning U).neighborSet v).ncard := fun v ↦ by
        constructor
        · intro hv
          obtain ⟨e, he, hve⟩ := (unicyclic_mem_cycleVerts_of_simpleCycle hU γ).mp hv
          obtain ⟨w, _, rfl⟩ := Sym2.mem_iff_exists.mp hve
          exact (Set.ncard_pos (Set.toFinite _)).mpr
            ⟨w, (SimpleCycle.edges_subset_cyclesSpanning γ he :
              s(v, w) ∈ (cyclesSpanning U).edgeSet)⟩
        · intro hpos
          obtain ⟨w, hw⟩ := (Set.ncard_pos (Set.toFinite _)).mp hpos
          exact (hspan_S hw).1
      have hdeg_eq : ∀ v : V, ((τ.apply (cyclesSpanning U)).neighborSet v).ncard =
          ((cyclesSpanning U).neighborSet v).ncard :=
        (hasDegreeSeq_iff _ _).mp (τ.hasDegreeSeq_apply
          (d := fun x ↦ ((cyclesSpanning U).neighborSet x).ncard)
          ((hasDegreeSeq_iff _ _).mpr fun _ ↦ rfl))
      have hS_pres : ∀ v : V, ψ v ∈ S ↔ v ∈ S := fun v ↦ by
        rw [hS_pos (ψ v), hS_pos v, ← hdeg_eq v,
          Set.ncard_pos (Set.toFinite _), Set.ncard_pos (Set.toFinite _)]
        exact ⟨fun ⟨w, hw⟩ ↦ ⟨ψ.symm w, by simpa using ψ.map_rel_iff.mp (by simpa using hw)⟩,
          fun ⟨w, hw⟩ ↦ ⟨ψ w, ψ.map_rel_iff.mpr hw⟩⟩
      refine ⟨{
        toFun := fun x ↦ ⟨ψ x.1, (hS_pres x.1).mpr x.2⟩
        invFun := fun y ↦ ⟨ψ.symm y.1,
          (hS_pres (ψ.symm y.1)).mp (by rw [ψ.apply_symm_apply]; exact y.2)⟩
        left_inv := fun x ↦ Subtype.ext (ψ.symm_apply_apply x.1)
        right_inv := fun y ↦ Subtype.ext (ψ.apply_symm_apply y.1)
        map_rel_iff' := by
          intro ⟨u, hu⟩ ⟨v, hv⟩
          change (cyclesSubgraph U).Adj ⟨ψ u, _⟩ ⟨ψ v, _⟩ ↔ (τC.apply (cyclesSubgraph U)).Adj _ _
          have h1 : (cyclesSubgraph U).Adj ⟨ψ u, (hS_pres u).mpr hu⟩
              ⟨ψ v, (hS_pres v).mpr hv⟩ ↔ (cyclesSpanning U).Adj (ψ u) (ψ v) := by
            simp only [induce_adj, cyclesSpanning_adj]
            exact ⟨fun h ↦ ⟨h, (hS_pres u).mpr hu, (hS_pres v).mpr hv⟩, fun h ↦ h.1⟩
          rw [h1, ψ.map_rel_iff, hadj_sub ⟨u, hu⟩ ⟨v, hv⟩] }⟩
  rw [uswitchcaract_part3 hU hbet he₁ he₂]
  exact ⟨fun ⟨_, _, _, _, h⟩ ↦ hiso_iff.mp h, fun h ↦ ⟨ha, hb, hc, hd, hiso_iff.mpr h⟩⟩

/-- **Theorem `\label{uswitchcaract}`** (Section 4, L578–586): combined statement of all three
parts characterizing u-switches on a unicyclic graph `U`. -/
theorem uswitchcaract [Fintype V] {U : SimpleGraph V} [DecidableRel U.Adj]
    (hU : U.IsUnicyclic) {τ : TwoSwitch V} {e₁ e₂ : Sym2 V} (hbet : τ.IsBetween U e₁ e₂) :
    (e₁ ∈ (forestSubgraph U).edgeSet → e₂ ∈ (forestSubgraph U).edgeSet →
      (IsUSwitch τ U ↔ ∀ e ∈ (cyclesSpanning U).edgeSet, IsTSwitch τ (U.deleteEdges {e}))) ∧
    (e₁ ∈ (cyclesSpanning U).edgeSet → e₂ ∈ (forestSubgraph U).edgeSet → IsUSwitch τ U) ∧
    (e₁ ∈ (cyclesSpanning U).edgeSet → e₂ ∈ (cyclesSpanning U).edgeSet →
      (IsUSwitch τ U ↔ Nonempty (τ.apply (cyclesSpanning U) ≃g cyclesSpanning U))) :=
  ⟨fun h₁ h₂ ↦ uswitchcaract_part1 hU hbet h₁ h₂,
   fun h₁ h₂ ↦ uswitchcaract_part2 hU hbet h₁ h₂,
   fun h₁ h₂ ↦ uswitchcaract_part3_spanning hU hbet h₁ h₂⟩

end CycleForestDecomposition

end Papers.arxiv_2603_07439
