module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pei Heng, Yi Sun, Jianhua Guo, "An
   efficient recursive decomposition algorithm for undirected graphs", arXiv:2602.19189 (v1),
   https://arxiv.org/abs/2602.19189. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_19189.Complexity
public import Papers.arxiv_2602_19189.ComputableRDA

import Mathlib.Tactic.FinCases
import Papers.arxiv_2602_19189.ExampleHelpers

/-!
# Worked Example: Six-Vertex Parallel PRDA Branching & Non-Vacuity Witnesses

This module formalizes the six-vertex parallel branching example from Section 3
of Pei Heng, Yi Sun, and Jianhua Guo, *An efficient recursive decomposition algorithm for undirected
graphs* (`arXiv:2602.19189v1`), together with explicit non-vacuity witnesses for the main structural
and complexity results:

- The connected 6-vertex, 6-edge graph `fig2Graph` from Figure 3 (lines 498–522)
  with vertices `a = 0, b = 1, c = 2, d = 3, e = 4, f = 5` and MCS ordering
  `α = {e, f, d, c, b, a}` (`fig2Alpha = ![6, 5, 4, 3, 1, 2]`).
- Verification that the first RDA/PRDA step selects `e = 4`, expands `fig2Graph.closedNeighborSet 4
  = {1, 4, 5}` to its monophonic convex hull `fig2Atom1 = {1, 2, 4, 5}`, and splits the complement
  `fig2Atom1ᶜ = {0, 3}` into two distinct connected components `M₁ = {0}` and `M₂ = {3}` with
  clique minimal separators `{1}` and `{2}` and parallel PRDA branch subgraphs `fig2Atom2 = {0, 1}`
  and `fig2Atom3 = {2, 3}`, yielding all three atoms of `fig2Graph` (`fig2_prdaAtoms`,
  `fig2_rdaAtoms`, `isAtom_fig2Graph_iff`).
- Non-degenerate standing-hypothesis witnesses instantiating Proposition 3.1 (`prop_1`),
  Proposition 3.2 (`prop_2_atom`), Corollary 3.6 (`cor_lem_1`), Proposition 3.4
  (`prop_rda_complexity`, `prop_rda_complexity_trace_unguarded`), the prime four-cycle worst-case
  bound (`prop_rda_complexity_worst_case`), and the concrete computable `TimeM ℕ` /
  `Cslib.CostIsBigO` complexity theorems (`rdaExecHull_atoms_eq_rdaAtoms`, `rdaExecHull_time_le`,
  `prop_rda_complexity_computable`, `prop_rda_complexity_worst_case_computable`).

## Main declarations

- `Papers.arxiv_2602_19189.fig2Graph`, `Papers.arxiv_2602_19189.fig2Alpha`,
  `Papers.arxiv_2602_19189.connected_fig2Graph`, `Papers.arxiv_2602_19189.isMCSOrdering_fig2`
- `Papers.arxiv_2602_19189.fig2Atom1`, `Papers.arxiv_2602_19189.fig2Atom2`,
  `Papers.arxiv_2602_19189.fig2Atom3`
- `Papers.arxiv_2602_19189.fig2_iter1_argmin`,
  `Papers.arxiv_2602_19189.fig2_closedNeighborSet_e`,
  `Papers.arxiv_2602_19189.fig2_convexHull_closedNeighborSet_e`,
  `Papers.arxiv_2602_19189.fig2_compl_fig2Atom1`
- `Papers.arxiv_2602_19189.isConnectedComponentOf_fig2_comp1`,
  `Papers.arxiv_2602_19189.isConnectedComponentOf_fig2_comp2`,
  `Papers.arxiv_2602_19189.isConnectedComponentOf_fig2_compl_iff`,
  `Papers.arxiv_2602_19189.fig2_externalNeighborSet_comp1`,
  `Papers.arxiv_2602_19189.fig2_externalNeighborSet_comp2`,
  `Papers.arxiv_2602_19189.fig2_setClosedNeighborSet_comp1`,
  `Papers.arxiv_2602_19189.fig2_setClosedNeighborSet_comp2`
- `Papers.arxiv_2602_19189.isCliqueMinimalSeparator_fig2_b`,
  `Papers.arxiv_2602_19189.isCliqueMinimalSeparator_fig2_c`,
  `Papers.arxiv_2602_19189.isAtom_fig2Atom1`, `Papers.arxiv_2602_19189.isAtom_fig2Atom2`,
  `Papers.arxiv_2602_19189.isAtom_fig2Atom3`, `Papers.arxiv_2602_19189.isAtom_fig2Graph_iff`,
  `Papers.arxiv_2602_19189.fig2_rdaAtoms`, `Papers.arxiv_2602_19189.fig2_prdaAtoms`
- `Papers.arxiv_2602_19189.fig2_prop_1_witness`,
  `Papers.arxiv_2602_19189.fig2_prop_2_witness`,
  `Papers.arxiv_2602_19189.fig2_cor_lem_1_witness`,
  `Papers.arxiv_2602_19189.fig2_prop_rda_complexity_witness`
- `Papers.arxiv_2602_19189.c4Graph`, `Papers.arxiv_2602_19189.c4Alpha`,
  `Papers.arxiv_2602_19189.connected_c4Graph`, `Papers.arxiv_2602_19189.not_isClique_c4Graph`,
  `Papers.arxiv_2602_19189.isPrimeSubgraph_c4Graph`,
  `Papers.arxiv_2602_19189.isMCSOrdering_c4Graph`,
  `Papers.arxiv_2602_19189.c4_worstCase_witness`
- `Papers.arxiv_2602_19189.fig2ConnectedMCSInput`,
  `Papers.arxiv_2602_19189.fig2_rdaExecHull_atoms`,
  `Papers.arxiv_2602_19189.fig2_rdaExecHull_time_witness`,
  `Papers.arxiv_2602_19189.fig2_prop_rda_complexity_computable_witness`,
  `Papers.arxiv_2602_19189.c4PrimeConnectedMCSInput`,
  `Papers.arxiv_2602_19189.c4_worstCase_computable_witness`

## Source correspondence

- `main.tex`, Section 3 (lines 266–541):
  Proposition 3.1, Proposition 3.2, Proposition 3.4,
  Corollary 3.6, Figure 3, and Algorithm 3.
-/

public section

namespace Papers.arxiv_2602_19189

open SimpleGraph

/-! ### 1. Six-Vertex Parallel PRDA Branching Example (Figure 3 & Algorithm 3) -/

section SixVertexExample

/-- The six-vertex undirected graph with vertex encoding
`a = 0, b = 1, c = 2, d = 3, e = 4, f = 5` and six edges
`(a, b), (b, c), (c, d), (b, e), (e, f), (f, c)`. -/
@[expose, nolint defsWithUnderscore] def fig2Graph : SimpleGraph (Fin 6) :=
  SimpleGraph.fromRel fun u v ↦
    (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 3) ∨
      (u = 1 ∧ v = 4) ∨ (u = 4 ∧ v = 5) ∨ (u = 5 ∧ v = 2)

@[nolint defsWithUnderscore]
instance : DecidableRel fig2Graph.Adj := fun u v ↦ by
  unfold fig2Graph SimpleGraph.fromRel; infer_instance

/-- The MCS node ordering `α = {e, f, d, c, b, a}` on `fig2Graph`, assigning
`α(e) = 1, α(f) = 2, α(d) = 3, α(c) = 4, α(b) = 5, α(a) = 6`. -/
@[expose, nolint defsWithUnderscore] def fig2Alpha : Fin 6 → ℕ := ![6, 5, 4, 3, 1, 2]

/-- The six-vertex graph `fig2Graph` is connected. -/
theorem connected_fig2Graph : fig2Graph.Connected := by
  rw [connected_iff]
  refine ⟨fun u v ↦ ?_, ⟨1⟩⟩
  have h1 (w : Fin 6) : fig2Graph.Reachable 1 w := by
    fin_cases w
    · exact Adj.reachable (by decide)
    · exact .refl 1
    · exact Adj.reachable (by decide)
    · exact (Adj.reachable (v := 2) (by decide)).trans (Adj.reachable (by decide))
    · exact Adj.reachable (by decide)
    · exact (Adj.reachable (v := 2) (by decide)).trans (Adj.reachable (by decide))
  exact (h1 u).symm.trans (h1 v)

private lemma fig2_mcsWeightBefore_val (u v : Fin 6) :
    mcsWeightBefore fig2Graph fig2Alpha u v =
      (Finset.univ.filter fun w : Fin 6 ↦
        fig2Graph.Adj v w ∧ fig2Alpha u < fig2Alpha w).card := by
  rw [mcsWeightBefore_def, ← Set.ncard_coe_finset]; congr 1; ext w; simp [mem_mcsBefore_iff]

/-- The node ordering `fig2Alpha` is a valid MCS ordering of `fig2Graph`. -/
theorem isMCSOrdering_fig2 : IsMCSOrdering fig2Graph fig2Alpha := by
  refine isMCSOrdering_iff.mpr ⟨isNodeOrdering_iff.mpr ⟨?_, ?_⟩, ?_⟩
  · intro u v; fin_cases u <;> fin_cases v <;> decide
  · intro v; fin_cases v <;> decide
  · intro u v
    rw [fig2_mcsWeightBefore_val u v, fig2_mcsWeightBefore_val u u]
    fin_cases u <;> fin_cases v <;> decide

/-- First atom $H = \{b, c, e, f\} = \{1, 2, 4, 5\}$ identified in `fig2Graph`. -/
@[expose, nolint defsWithUnderscore] def fig2Atom1 : Set (Fin 6) := {1, 2, 4, 5}

lemma fig2Atom1_def : fig2Atom1 = ({1, 2, 4, 5} : Set (Fin 6)) := by rfl

/-- First parallel branch atom $\{a, b\} = \{0, 1\}$ of `fig2Graph`. -/
@[expose, nolint defsWithUnderscore] def fig2Atom2 : Set (Fin 6) := {0, 1}

lemma fig2Atom2_def : fig2Atom2 = ({0, 1} : Set (Fin 6)) := by rfl

/-- Second parallel branch atom $\{c, d\} = \{2, 3\}$ of `fig2Graph`. -/
@[expose, nolint defsWithUnderscore] def fig2Atom3 : Set (Fin 6) := {2, 3}

lemma fig2Atom3_def : fig2Atom3 = ({2, 3} : Set (Fin 6)) := by rfl

/-- Vertex `e = 4` attains the minimum label of `fig2Alpha` on `Set.univ`. -/
theorem fig2_iter1_argmin :
    (4 : Fin 6) ∈ (Set.univ : Set (Fin 6)) ∧
      ∀ w ∈ (Set.univ : Set (Fin 6)), fig2Alpha 4 ≤ fig2Alpha w := by
  refine ⟨Set.mem_univ 4, fun w _ ↦ ?_⟩
  fin_cases w <;> decide

/-- The closed neighborhood of `e = 4` in `fig2Graph` is `{b, e, f} = {1, 4, 5}`. -/
theorem fig2_closedNeighborSet_e :
    fig2Graph.closedNeighborSet 4 = ({1, 4, 5} : Set (Fin 6)) := by
  ext w; simp only [SimpleGraph.mem_closedNeighborSet]; fin_cases w <;> decide

private lemma isConvexSubgraph_fig2Atom1 : IsConvexSubgraph fig2Graph fig2Atom1 := by
  have hEq : fig2Atom1 = ({4, 5} : Set (Fin 6)) ∪ ({1, 2} : Set (Fin 6)) := by
    ext w; simp only [fig2Atom1_def, Set.mem_union]; fin_cases w <;> decide
  rw [hEq]
  refine isConvexSubgraph_union_of_isClique_of_isAntiCompleteBetween ?_ ?_
  · intro u hu v hv; revert hu hv; fin_cases u <;> fin_cases v <;> decide
  · intro u hu v hv; revert hu hv
    simp only [Set.mem_compl_iff, Set.mem_union]
    fin_cases u <;> fin_cases v <;> decide

/-- The monophonic convex hull of `fig2Graph.closedNeighborSet 4 = {1, 4, 5}` in `fig2Graph`
strictly expands `{1, 4, 5}` by absorbing `c = 2` to form `fig2Atom1 = {1, 2, 4, 5}`. -/
theorem fig2_convexHull_closedNeighborSet_e :
    fig2Graph.monophonicHull (fig2Graph.closedNeighborSet 4) = fig2Atom1 := by
  let R := fig2Graph.closedNeighborSet 4
  have h1R : (1 : Fin 6) ∈ R := (SimpleGraph.mem_closedNeighborSet fig2Graph 4 1).mpr
    (Or.inr (by decide))
  have h5R : (5 : Fin 6) ∈ R := (SimpleGraph.mem_closedNeighborSet fig2Graph 4 5).mpr
    (Or.inr (by decide))
  have h2_hull : (2 : Fin 6) ∈ fig2Graph.monophonicHull R :=
    mem_monophonicHull_of_adj_of_adj h1R h5R (by decide) (by decide) (by decide) (by decide)
  have hEq : fig2Atom1 = insert (2 : Fin 6) R := by
    dsimp only [R]
    rw [fig2_closedNeighborSet_e, fig2Atom1_def]
    ext w; fin_cases w <;> decide
  refine Set.Subset.antisymm (monophonicHull_min_of_isConvexSubgraph ?_ isConvexSubgraph_fig2Atom1)
    ?_
  · rw [hEq]; exact Set.subset_insert 2 R
  · rw [hEq]; exact Set.insert_subset h2_hull (fig2Graph.subset_monophonicHull R)

/-- The complement of `fig2Atom1` in `fig2Graph` is `{a, d} = {0, 3}`. -/
theorem fig2_compl_fig2Atom1 :
    fig2Atom1ᶜ = ({0, 3} : Set (Fin 6)) := by
  ext w; simp only [Set.mem_compl_iff, fig2Atom1_def]; fin_cases w <;> decide

/-- The singleton `M₁ = {0}` (`{a}`) is a connected component of `fig2Atom1ᶜ` in `fig2Graph`. -/
theorem isConnectedComponentOf_fig2_comp1 :
    IsConnectedComponentOf fig2Graph fig2Atom1ᶜ ({0} : Set (Fin 6)) :=
  isConnectedComponentOf_singleton (by simp [fig2Atom1_def])
    (by intro y hy; revert hy; simp only [Set.mem_compl_iff, fig2Atom1_def]
        fin_cases y <;> decide)

/-- The singleton `M₂ = {3}` (`{d}`) is a connected component of `fig2Atom1ᶜ` in `fig2Graph`. -/
theorem isConnectedComponentOf_fig2_comp2 :
    IsConnectedComponentOf fig2Graph fig2Atom1ᶜ ({3} : Set (Fin 6)) :=
  isConnectedComponentOf_singleton (by simp [fig2Atom1_def])
    (by intro y hy; revert hy; simp only [Set.mem_compl_iff, fig2Atom1_def]
        fin_cases y <;> decide)

/-- The connected components of `fig2Atom1ᶜ` in `fig2Graph` are precisely `{0}` and `{3}`. -/
theorem isConnectedComponentOf_fig2_compl_iff {M : Set (Fin 6)} :
    IsConnectedComponentOf fig2Graph fig2Atom1ᶜ M ↔
      M = ({0} : Set (Fin 6)) ∨ M = ({3} : Set (Fin 6)) := by
  refine ⟨fun hM ↦ ?_, fun h ↦
    h.elim (fun h0 ↦ h0 ▸ isConnectedComponentOf_fig2_comp1)
      (fun h3 ↦ h3 ▸ isConnectedComponentOf_fig2_comp2)⟩
  obtain ⟨x, hxM⟩ := hM.nonempty
  have hxC : x ∈ fig2Atom1ᶜ := hM.subset hxM
  have hcases : x ∈ ({0} : Set (Fin 6)) ∨ x ∈ ({3} : Set (Fin 6)) := by
    revert hxC; simp only [Set.mem_compl_iff, fig2Atom1_def]; fin_cases x <;> decide
  rcases hcases with hx0 | hx3
  · exact Or.inl (hM.eq_of_mem isConnectedComponentOf_fig2_comp1 hxM hx0)
  · exact Or.inr (hM.eq_of_mem isConnectedComponentOf_fig2_comp2 hxM hx3)

/-- The external neighborhood of the first complement component `{0}` (`{a}`) in `fig2Graph` is
`{1}` (`{b}`). -/
theorem fig2_externalNeighborSet_comp1 :
    fig2Graph.externalNeighborSet ({0} : Set (Fin 6)) = ({1} : Set (Fin 6)) := by
  ext w; simp only [mem_externalNeighborSet_iff']; fin_cases w <;> decide

/-- The external neighborhood of the second complement component `{3}` (`{d}`) in `fig2Graph` is
`{2}` (`{c}`). -/
theorem fig2_externalNeighborSet_comp2 :
    fig2Graph.externalNeighborSet ({3} : Set (Fin 6)) = ({2} : Set (Fin 6)) := by
  ext w; simp only [mem_externalNeighborSet_iff']; fin_cases w <;> decide

/-- The closed neighborhood `N_G[M₁]` of the first complement component `M₁ = {0}` in `fig2Graph` is
the first parallel PRDA branch vertex set `fig2Atom2 = {0, 1}`. -/
theorem fig2_setClosedNeighborSet_comp1 :
    fig2Graph.setClosedNeighborSet ({0} : Set (Fin 6)) = ({0, 1} : Set (Fin 6)) := by
  ext w; simp only [SimpleGraph.mem_setClosedNeighborSet]; fin_cases w <;> decide

/-- The closed neighborhood `N_G[M₂]` of the second complement component `M₂ = {3}` in `fig2Graph`
is the second parallel PRDA branch vertex set `fig2Atom3 = {2, 3}`. -/
theorem fig2_setClosedNeighborSet_comp2 :
    fig2Graph.setClosedNeighborSet ({3} : Set (Fin 6)) = ({2, 3} : Set (Fin 6)) := by
  ext w; simp only [SimpleGraph.mem_setClosedNeighborSet]; fin_cases w <;> decide

/-- The singleton `{1}` (`{b}`) is a clique minimal separator of `fig2Graph`. -/
theorem isCliqueMinimalSeparator_fig2_b :
    IsCliqueMinimalSeparator fig2Graph ({1} : Set (Fin 6)) := by
  refine isCliqueMinimalSeparator_iff.mpr
    ⟨isMinimalSeparator_iff_exists_isConnectedComponentOf_externalNeighborSet_eq.mpr ?_,
      Set.pairwise_singleton 1 fig2Graph.Adj⟩
  refine ⟨{0}, {2, 3, 4, 5},
    isConnectedComponentOf_singleton (by decide)
      (by intro y hy; revert hy; fin_cases y <;> decide), ?_,
    fig2_externalNeighborSet_comp1,
    by ext w; simp only [mem_externalNeighborSet_iff']; fin_cases w <;> decide,
    by rw [Set.disjoint_left]; intro u hu; revert hu; fin_cases u <;> decide⟩
  refine isConnectedComponentOf_iff.mpr
    ⟨by intro u hu; revert hu; fin_cases u <;> decide, ?_, ?_⟩
  · rw [connected_iff]
    let c2 : ({2, 3, 4, 5} : Set (Fin 6)) := ⟨2, by simp⟩
    let c3 : ({2, 3, 4, 5} : Set (Fin 6)) := ⟨3, by simp⟩
    let c4 : ({2, 3, 4, 5} : Set (Fin 6)) := ⟨4, by simp⟩
    let c5 : ({2, 3, 4, 5} : Set (Fin 6)) := ⟨5, by simp⟩
    refine ⟨fun u v ↦ ?_, ⟨c2⟩⟩
    have hreach (z : ({2, 3, 4, 5} : Set (Fin 6))) :
        (fig2Graph.induce {2, 3, 4, 5}).Reachable c2 z := by
      rcases z with ⟨z, rfl | rfl | rfl | rfl⟩
      · exact .refl c2
      · exact Adj.reachable (v := c3) (by decide)
      · exact (Adj.reachable (v := c5) (by decide)).trans
          (Adj.reachable (v := c4) (by decide))
      · exact Adj.reachable (v := c5) (by decide)
    exact (hreach u).symm.trans (hreach v)
  · intro u hu v hv; revert hu hv; simp only [Set.mem_sdiff, Set.mem_compl_iff]
    fin_cases u <;> fin_cases v <;> decide

/-- The singleton `{2}` (`{c}`) is a clique minimal separator of `fig2Graph`. -/
theorem isCliqueMinimalSeparator_fig2_c :
    IsCliqueMinimalSeparator fig2Graph ({2} : Set (Fin 6)) := by
  refine isCliqueMinimalSeparator_iff.mpr
    ⟨isMinimalSeparator_iff_exists_isConnectedComponentOf_externalNeighborSet_eq.mpr ?_,
      Set.pairwise_singleton 2 fig2Graph.Adj⟩
  refine ⟨{3}, {0, 1, 4, 5},
    isConnectedComponentOf_singleton (by decide)
      (by intro y hy; revert hy; fin_cases y <;> decide), ?_,
    fig2_externalNeighborSet_comp2,
    by ext w; simp only [mem_externalNeighborSet_iff']; fin_cases w <;> decide,
    by rw [Set.disjoint_left]; intro u hu; revert hu; fin_cases u <;> decide⟩
  refine isConnectedComponentOf_iff.mpr
    ⟨by intro u hu; revert hu; fin_cases u <;> decide, ?_, ?_⟩
  · rw [connected_iff]
    let c0 : ({0, 1, 4, 5} : Set (Fin 6)) := ⟨0, by simp⟩
    let c1 : ({0, 1, 4, 5} : Set (Fin 6)) := ⟨1, by simp⟩
    let c4 : ({0, 1, 4, 5} : Set (Fin 6)) := ⟨4, by simp⟩
    let c5 : ({0, 1, 4, 5} : Set (Fin 6)) := ⟨5, by simp⟩
    refine ⟨fun u v ↦ ?_, ⟨c1⟩⟩
    have hreach (z : ({0, 1, 4, 5} : Set (Fin 6))) :
        (fig2Graph.induce {0, 1, 4, 5}).Reachable c1 z := by
      rcases z with ⟨z, rfl | rfl | rfl | rfl⟩
      · exact Adj.reachable (v := c0) (by decide)
      · exact .refl c1
      · exact Adj.reachable (v := c4) (by decide)
      · exact (Adj.reachable (v := c4) (by decide)).trans
          (Adj.reachable (v := c5) (by decide))
    exact (hreach u).symm.trans (hreach v)
  · intro u hu v hv; revert hu hv; simp only [Set.mem_sdiff, Set.mem_compl_iff]
    fin_cases u <;> fin_cases v <;> decide

/-- The four-cycle `fig2Atom1 = {1, 2, 4, 5}` (`{b, c, e, f}`) is an atom of `fig2Graph`. -/
theorem isAtom_fig2Atom1 : IsAtom fig2Graph fig2Atom1 := by
  have hprime : IsPrimeSubgraph fig2Graph fig2Atom1 := by
    have hEq : fig2Atom1 = ({1, 2, 5, 4} : Set (Fin 6)) := by
      ext w; simp only [fig2Atom1_def]; fin_cases w <;> decide
    rw [hEq]
    exact isPrimeSubgraph_four_cycle (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide)
  refine isAtom_iff.mpr ⟨hprime, fun H' hH' hsub ↦ ?_⟩
  by_contra hne
  have hv : fig2Graph.closedNeighborSet 4 ⊆ fig2Atom1 := by
    rw [← fig2_convexHull_closedNeighborSet_e]
    exact fig2Graph.subset_monophonicHull (fig2Graph.closedNeighborSet 4)
  exact hH'.not_hasCliqueMinimalSeparatorIn
    (hasCliqueMinimalSeparatorIn_of_isConvexSubgraph_of_ssubset
      isConvexSubgraph_fig2Atom1 hv (Set.ssubset_iff_subset_ne.mpr ⟨hsub, Ne.symm hne⟩))

/-- The first parallel PRDA branch set `fig2Atom2 = {0, 1}` (`{a, b}`) is an atom of `fig2Graph`. -/
theorem isAtom_fig2Atom2 : IsAtom fig2Graph ({0, 1} : Set (Fin 6)) := by
  refine isAtom_of_isClique_of_closedNeighborSet_subset (v := 0) ?_ ?_
  · intro u hu v hv; revert hu hv; fin_cases u <;> fin_cases v <;> decide
  · intro w hw; revert hw; simp only [SimpleGraph.mem_closedNeighborSet]; fin_cases w <;> decide

/-- The second parallel PRDA branch set `fig2Atom3 = {2, 3}` (`{c, d}`) is an atom of `fig2Graph`.
-/
theorem isAtom_fig2Atom3 : IsAtom fig2Graph ({2, 3} : Set (Fin 6)) := by
  refine isAtom_of_isClique_of_closedNeighborSet_subset (v := 3) ?_ ?_
  · intro u hu v hv; revert hu hv; fin_cases u <;> fin_cases v <;> decide
  · intro w hw; revert hw; simp only [SimpleGraph.mem_closedNeighborSet]; fin_cases w <;> decide

/-- Exhaustive classification of the atoms of `fig2Graph`: a subset `H ⊆ Fin 6` is an atom of
`fig2Graph` if and only if `H` is one of `fig2Atom1`, `fig2Atom2`, or `fig2Atom3`. -/
theorem isAtom_fig2Graph_iff {H : Set (Fin 6)} :
    IsAtom fig2Graph H ↔ H = fig2Atom1 ∨ H = fig2Atom2 ∨ H = fig2Atom3 := by
  refine ⟨fun hH ↦ ?_, fun h ↦ ?_⟩
  · by_cases hsub : H ⊆ fig2Atom1
    · exact Or.inl (hH.eq_of_isPrimeSubgraph_of_subset isAtom_fig2Atom1.isPrimeSubgraph hsub).symm
    · rw [Set.not_subset] at hsub
      obtain ⟨y, hyH, hyHc⟩ := hsub
      have hsub_M :=
        hH.isPrimeSubgraph.subset_setClosedNeighborSet_of_isConvexSubgraph
          isConvexSubgraph_fig2Atom1 hyH hyHc
      have hcomp := isConnectedComponentOf_connectedComponentOf fig2Graph fig2Atom1ᶜ hyHc
      rcases isConnectedComponentOf_fig2_compl_iff.mp hcomp with hM0 | hM3
      · rw [hM0, fig2_setClosedNeighborSet_comp1, ← fig2Atom2_def] at hsub_M
        exact Or.inr (Or.inl
          (hH.eq_of_isPrimeSubgraph_of_subset isAtom_fig2Atom2.isPrimeSubgraph hsub_M).symm)
      · rw [hM3, fig2_setClosedNeighborSet_comp2, ← fig2Atom3_def] at hsub_M
        exact Or.inr (Or.inr
          (hH.eq_of_isPrimeSubgraph_of_subset isAtom_fig2Atom3.isPrimeSubgraph hsub_M).symm)
  · rcases h with rfl | rfl | rfl
    · exact isAtom_fig2Atom1
    · exact isAtom_fig2Atom2
    · exact isAtom_fig2Atom3

/-- The Recursive Decomposition Algorithm (RDA) on `fig2Graph` with ordering `fig2Alpha` returns
`{fig2Atom1, fig2Atom2, fig2Atom3}`. -/
theorem fig2_rdaAtoms :
    rdaAtoms fig2Graph fig2Alpha = {fig2Atom1, fig2Atom2, fig2Atom3} := by
  ext H
  rw [thm_rda_atoms isMCSOrdering_fig2, isAtom_fig2Graph_iff]
  simp

/-- The Parallel Recursive Decomposition Algorithm (PRDA) on `fig2Graph` with ordering `fig2Alpha`
returns `{fig2Atom1, fig2Atom2, fig2Atom3}`. -/
theorem fig2_prdaAtoms :
    prdaAtoms fig2Graph fig2Alpha = {fig2Atom1, fig2Atom2, fig2Atom3} := by
  rw [prdaAtoms_eq_rdaAtoms isMCSOrdering_fig2, fig2_rdaAtoms]

end SixVertexExample

/-! ### 2. Non-Vacuity Witnesses -/

section NonVacuityWitnesses

/-- Non-vacuity witness for Proposition 3.1 (`prop_1`): on the connected six-vertex graph
`fig2Graph` with MCS ordering `fig2Alpha`, the monophonic hull of `fig2Graph.closedNeighborSet 4`
is the non-singleton atom `fig2Atom1 = {1, 2, 4, 5}`. -/
theorem fig2_prop_1_witness :
    IsAtom fig2Graph (fig2Graph.monophonicHull (fig2Graph.closedNeighborSet 4)) :=
  prop_1 isMCSOrdering_fig2 fun w ↦ fig2_iter1_argmin.2 w (Set.mem_univ w)

/-- Non-vacuity witness for Proposition 3.2 (`prop_2_atom`): at the second RDA step on `fig2Graph`,
selecting `u = 3` (`d`) in `V' = fig2Graph.setClosedNeighborSet (fig2Graph.monophonicHull
(fig2Graph.closedNeighborSet 4))ᶜ = {0, 1, 2, 3}` produces an atom of `fig2Graph`. -/
theorem fig2_prop_2_witness :
    let H_v := fig2Graph.monophonicHull (fig2Graph.closedNeighborSet 4)
    let V' := fig2Graph.setClosedNeighborSet H_vᶜ
    have h3 : (3 : Fin 6) ∈ V' := by
      dsimp only [V', H_v]
      rw [fig2_convexHull_closedNeighborSet_e, fig2_compl_fig2Atom1]
      simp only [SimpleGraph.mem_setClosedNeighborSet]
      exact Or.inl (by simp)
    let G' := SimpleGraph.induce V' fig2Graph
    IsAtom fig2Graph (Subtype.val '' G'.monophonicHull (G'.closedNeighborSet ⟨3, h3⟩)) := by
  have hV' :
      fig2Graph.setClosedNeighborSet (fig2Graph.monophonicHull (fig2Graph.closedNeighborSet 4))ᶜ =
        ({0, 1, 2, 3} : Set (Fin 6)) := by
    rw [fig2_convexHull_closedNeighborSet_e, fig2_compl_fig2Atom1]
    ext w; simp only [SimpleGraph.mem_setClosedNeighborSet]; fin_cases w <;> decide
  have h3 :
      (3 : Fin 6) ∈
        fig2Graph.setClosedNeighborSet
          (fig2Graph.monophonicHull (fig2Graph.closedNeighborSet 4))ᶜ := by
    rw [hV']; simp
  refine prop_2_atom isMCSOrdering_fig2 (v := 4) (u := 3) h3 fun x hx ↦ ?_
  rw [hV'] at hx
  revert hx; fin_cases x <;> decide

/-- Non-vacuity witness for Corollary 3.6 (`cor_lem_1`): for the atom `fig2Atom1` and complement
component `{0}` (`{a}`) of `fig2Graph`, `S = fig2Graph.externalNeighborSet {0} = {1}` is a clique,
`fig2Atom1 \ S` is nonempty, and `S` is a minimal `x`–`y` vertex separator for every
`x ∈ fig2Atom1 \ S` and `y ∈ {0}`. -/
theorem fig2_cor_lem_1_witness :
    let S := fig2Graph.externalNeighborSet ({0} : Set (Fin 6))
    fig2Graph.IsClique S ∧ (fig2Atom1 \ S).Nonempty ∧
      ∀ x ∈ fig2Atom1 \ S, ∀ y ∈ ({0} : Set (Fin 6)), fig2Graph.IsMinVertexSep x y S :=
  cor_lem_1 isAtom_fig2Atom1 isConnectedComponentOf_fig2_comp1

/-- Non-vacuity witness for Proposition 3.4 (`prop_rda_complexity`): on the connected six-vertex
graph `fig2Graph` (`2 ≤ Fintype.card (Fin 6)`) with MCS ordering `fig2Alpha`, all five RDA trace
length, edge-work, removed-edge-work, and scan-work bounds hold unconditionally. -/
theorem fig2_prop_rda_complexity_witness :
    (rdaTraceStates fig2Graph fig2Alpha).length ≤ Fintype.card (Fin 6) ∧
      (rdaStepHulls fig2Graph fig2Alpha).length ≤ Fintype.card (Fin 6) ∧
        rdaTraceEdgeWork fig2Graph fig2Alpha ≤ Fintype.card (Fin 6) * fig2Graph.edgeSet.ncard ∧
          rdaTraceRemovedEdgeWork fig2Graph fig2Alpha ≤
            Fintype.card (Fin 6) * fig2Graph.edgeSet.ncard ∧
            rdaTraceScanWork fig2Graph fig2Alpha ≤
              3 * (Fintype.card (Fin 6) * fig2Graph.edgeSet.ncard) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := prop_rda_complexity (G := fig2Graph) fig2Alpha
  exact ⟨h1, h2, h3, h4, h5 connected_fig2Graph (by decide)⟩

/-- The four-vertex cycle graph $C_4$ on `Fin 4` with edges `(0, 1), (1, 2), (2, 3), (3, 0)`. -/
@[expose, nolint defsWithUnderscore] def c4Graph : SimpleGraph (Fin 4) :=
  SimpleGraph.fromRel fun u v ↦
    (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 0)

@[nolint defsWithUnderscore]
instance : DecidableRel c4Graph.Adj := fun u v ↦ by
  unfold c4Graph SimpleGraph.fromRel; infer_instance

/-- A valid MCS node ordering `![4, 3, 2, 1]` on the four-cycle `c4Graph`. -/
@[expose, nolint defsWithUnderscore] def c4Alpha : Fin 4 → ℕ := ![4, 3, 2, 1]

/-- The four-cycle `c4Graph` is connected. -/
theorem connected_c4Graph : c4Graph.Connected := by
  rw [connected_iff]
  refine ⟨fun u v ↦ ?_, ⟨0⟩⟩
  have h0 (w : Fin 4) : c4Graph.Reachable 0 w := by
    fin_cases w
    · exact .refl 0
    · exact Adj.reachable (by decide)
    · exact (Adj.reachable (v := 1) (by decide)).trans (Adj.reachable (by decide))
    · exact Adj.reachable (by decide)
  exact (h0 u).symm.trans (h0 v)

/-- The four-cycle `c4Graph` is not a complete graph (`Set.univ` is not a clique). -/
theorem not_isClique_c4Graph : ¬ c4Graph.IsClique (Set.univ : Set (Fin 4)) := by
  intro hcl
  exact (by decide : ¬ c4Graph.Adj 0 2) (hcl (Set.mem_univ 0) (Set.mem_univ 2) (by decide))

/-- The four-cycle `c4Graph` is a prime graph (`IsPrimeSubgraph c4Graph Set.univ`). -/
theorem isPrimeSubgraph_c4Graph : IsPrimeSubgraph c4Graph (Set.univ : Set (Fin 4)) := by
  have hUniv : (Set.univ : Set (Fin 4)) = ({0, 1, 2, 3} : Set (Fin 4)) := by
    ext w; fin_cases w <;> decide
  rw [hUniv]
  exact isPrimeSubgraph_four_cycle (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)

private lemma c4_mcsWeightBefore_val (u v : Fin 4) :
    mcsWeightBefore c4Graph c4Alpha u v =
      (Finset.univ.filter fun w : Fin 4 ↦
        c4Graph.Adj v w ∧ c4Alpha u < c4Alpha w).card := by
  rw [mcsWeightBefore_def, ← Set.ncard_coe_finset]; congr 1; ext w; simp [mem_mcsBefore_iff]

/-- The node ordering `c4Alpha` is a valid MCS ordering of `c4Graph`. -/
theorem isMCSOrdering_c4Graph : IsMCSOrdering c4Graph c4Alpha := by
  refine isMCSOrdering_iff.mpr ⟨isNodeOrdering_iff.mpr ⟨?_, ?_⟩, ?_⟩
  · intro u v; fin_cases u <;> fin_cases v <;> decide
  · intro v; fin_cases v <;> decide
  · intro u v
    rw [c4_mcsWeightBefore_val u v, c4_mcsWeightBefore_val u u]
    fin_cases u <;> fin_cases v <;> decide

/-- Non-vacuity witness for Proposition 3.4 worst-case complexity
(`prop_rda_complexity_worst_case`): on the connected, non-complete, prime four-cycle `c4Graph`
(`2 ≤ Fintype.card (Fin 4)`) with MCS ordering `c4Alpha`, RDA terminates in a single step on
`Set.univ`, removes `Fintype.card (Fin 4) * c4Graph.edgeSet.ncard` edge-steps, and returns
`{Set.univ}`. -/
theorem c4_worstCase_witness :
    rdaTraceStates c4Graph c4Alpha = [Set.univ] ∧
      rdaRemovedSets c4Graph c4Alpha = [Set.univ] ∧
        rdaTraceRemovedEdgeWork c4Graph c4Alpha =
          Fintype.card (Fin 4) * c4Graph.edgeSet.ncard ∧
          rdaAtoms c4Graph c4Alpha = {Set.univ} :=
  prop_rda_complexity_worst_case isMCSOrdering_c4Graph isPrimeSubgraph_c4Graph

/-- Concrete `ConnectedMCSGraphInput` witness constructed from `fig2Graph` and `fig2Alpha`. -/
@[expose, nolint defsWithUnderscore]
def fig2ConnectedMCSInput : ConnectedMCSGraphInput where
  numVerts := 6
  graph := toAdjGraph fig2Graph
  alpha := fig2Alpha
  connected := by simpa using connected_fig2Graph
  isMCS := by simpa using isMCSOrdering_fig2

/-- Exactness witness for the concrete executable `rdaExecHull` on `toAdjGraph fig2Graph`: every
returned vertex list is duplicate-free and the returned atom family coincides with
`{fig2Atom1, fig2Atom2, fig2Atom3}`. -/
theorem fig2_rdaExecHull_atoms :
    (∀ W ∈ (rdaExecHull (toAdjGraph fig2Graph) fig2Alpha).ret, W.Nodup) ∧
      {A : Set (Fin 6) |
          ∃ W ∈ (rdaExecHull (toAdjGraph fig2Graph) fig2Alpha).ret, A = {z : Fin 6 | z ∈ W}} =
        {fig2Atom1, fig2Atom2, fig2Atom3} := by
  obtain ⟨hnd, heq⟩ :=
    rdaExecHull_atoms_eq_rdaAtoms (toAdjGraph fig2Graph) isMCSOrdering_fig2.isNodeOrdering.injective
  refine ⟨hnd, heq.trans ?_⟩
  simpa using fig2_rdaAtoms

/-- Unconditional concrete RAM-operation bound and `CostIsBigO` polynomial witness for
`rdaExecHull` instantiated on `toAdjGraph fig2Graph` and `fig2Alpha`. -/
theorem fig2_rdaExecHull_time_witness :
    (rdaExecHull fig2ConnectedMCSInput.graph fig2ConnectedMCSInput.alpha).time ≤
        66 * 6 * 6 * 6 + 36 * 6 * 6 * fig2ConnectedMCSInput.graph.numEdges +
          94 * 6 * 6 + 16 * 6 * fig2ConnectedMCSInput.graph.numEdges + 31 * 6 + 2 ∧
      Cslib.CostIsBigO Filter.atTop
        (fun p : ℕ × ℕ ↦ ((p.1 : ℝ) ^ 2) * ((p.1 : ℝ) + (p.2 : ℝ)))
        (fun x : AdjGraphInput ↦ (x.numVerts, x.graph.numEdges))
        (fun x : AdjGraphInput ↦ (rdaExecHull x.graph x.alpha).time) :=
  ⟨rdaExecHull_time_le fig2ConnectedMCSInput.graph fig2ConnectedMCSInput.alpha,
    rdaExecHull_costIsBigO_poly⟩

/-- Non-vacuity witness for `prop_rda_complexity_computable` on `fig2ConnectedMCSInput`: for any
correct CMSA subroutine satisfying `CMSACostHypothesis`, both the per-instance `O(nm)` time bound
and the global `Cslib.CostIsBigO` bound hold. -/
theorem fig2_prop_rda_complexity_computable_witness
    {cmsa : {m : ℕ} → AdjGraph m → List (Fin m) → List (Fin m) →
      Cslib.Algorithms.Lean.TimeM ℕ (List (Fin m))}
    (hcmsa : IsCMSACorrect cmsa) (hcost : CMSACostHypothesis cmsa) :
    (∃ C : ℕ,
        (rdaExec cmsa fig2ConnectedMCSInput.graph fig2ConnectedMCSInput.alpha).time ≤
          C * (max 1 fig2ConnectedMCSInput.numVerts *
            max 1 fig2ConnectedMCSInput.graph.numEdges)) ∧
      Cslib.CostIsBigO Filter.atTop (fun p : ℕ × ℕ ↦ (p.1 : ℝ) * (p.2 : ℝ))
        (fun x : ConnectedMCSGraphInput ↦ (x.numVerts, x.graph.numEdges))
        (fun x : ConnectedMCSGraphInput ↦ (rdaExec cmsa x.graph x.alpha).time) := by
  have ⟨C, hC⟩ := hcost
  refine ⟨⟨96 + 6 * C, ?_⟩, prop_rda_complexity_computable hcmsa hcost⟩
  exact rdaExec_time_le_connected hcmsa (fun G U seed hU hs hsub ↦ hC G U seed hU hs hsub)
    fig2ConnectedMCSInput.graph fig2ConnectedMCSInput.connected fig2ConnectedMCSInput.isMCS

/-- Concrete `PrimeConnectedMCSGraphInput` witness constructed from the prime four-cycle
`c4Graph` and MCS ordering `c4Alpha`. -/
@[expose, nolint defsWithUnderscore]
def c4PrimeConnectedMCSInput : PrimeConnectedMCSGraphInput where
  numVerts := 4
  graph := toAdjGraph c4Graph
  alpha := c4Alpha
  connected := by simpa using connected_c4Graph
  isMCS := by simpa using isMCSOrdering_c4Graph
  isPrime := by simpa using isPrimeSubgraph_c4Graph

/-- Unconditional worst-case computable complexity witness on `c4PrimeConnectedMCSInput`:
`rdaExecHull` satisfies the explicit `302 * (max 1 n * max 1 m)` RAM-operation bound and the global
unconditional `Cslib.CostIsBigO` `O(nm)` worst-case theorem. -/
theorem c4_worstCase_computable_witness :
    (rdaExecHull c4PrimeConnectedMCSInput.graph c4PrimeConnectedMCSInput.alpha).time ≤
        302 * (max 1 4 * max 1 c4PrimeConnectedMCSInput.graph.numEdges) ∧
      Cslib.CostIsBigO Filter.atTop (fun p : ℕ × ℕ ↦ (p.1 : ℝ) * (p.2 : ℝ))
        (fun x : PrimeConnectedMCSGraphInput ↦ (x.numVerts, x.graph.numEdges))
        (fun x : PrimeConnectedMCSGraphInput ↦ (rdaExecHull x.graph x.alpha).time) :=
  ⟨rdaExecHull_time_le_prime c4PrimeConnectedMCSInput.graph c4PrimeConnectedMCSInput.connected
      c4PrimeConnectedMCSInput.isMCS c4PrimeConnectedMCSInput.isPrime,
    prop_rda_complexity_worst_case_computable⟩

end NonVacuityWitnesses

end Papers.arxiv_2602_19189
