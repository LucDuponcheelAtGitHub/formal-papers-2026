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

public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Papers.arxiv_2602_19189.Algorithms

import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-!
# RDA Trace Complexity (Proposition 3.4)

This module formalizes Proposition 3.4 from Section 3 (lines 338–343) of Pei Heng,
Yi Sun, and Jianhua Guo, *An efficient recursive decomposition algorithm for undirected graphs*
(`arXiv:2602.19189v1`), proving `O(|V| * |E|)` trace complexity bounds for the Recursive
Decomposition Algorithm (Algorithm 2, RDA) together with its single-atom prime worst-case analysis
under standard Lean axioms. For the concrete computable `AdjGraph` + `TimeM ℕ` RAM-model
implementation and `Cslib.CostIsBigO` `O(nm)` bounds, see `ComputableRDA.lean`.

## Main declarations

- `Papers.arxiv_2602_19189.rdaTraceStatesAux`,
  `Papers.arxiv_2602_19189.rdaTraceStatesAux_of_nonempty`,
  `Papers.arxiv_2602_19189.rdaTraceStatesAux_of_not_nonempty`,
  `Papers.arxiv_2602_19189.rdaTraceStates`, `Papers.arxiv_2602_19189.rdaTraceStates_def`
- `Papers.arxiv_2602_19189.rdaRemovedSetsAux`,
  `Papers.arxiv_2602_19189.rdaRemovedSetsAux_of_nonempty`,
  `Papers.arxiv_2602_19189.rdaRemovedSetsAux_of_not_nonempty`,
  `Papers.arxiv_2602_19189.rdaRemovedSets`, `Papers.arxiv_2602_19189.rdaRemovedSets_def`
- `Papers.arxiv_2602_19189.edgeSet_ncard_eq_edgeFinset_card`,
  `Papers.arxiv_2602_19189.rdaTraceEdgeWork`, `Papers.arxiv_2602_19189.rdaTraceEdgeWork_def`,
  `Papers.arxiv_2602_19189.rdaTraceRemovedEdgeWork`,
  `Papers.arxiv_2602_19189.rdaTraceRemovedEdgeWork_def`,
  `Papers.arxiv_2602_19189.rdaTraceScanWork`, `Papers.arxiv_2602_19189.rdaTraceScanWork_def`
- `Papers.arxiv_2602_19189.rdaTraceStates_length_eq_rdaStepHulls_length`,
  `Papers.arxiv_2602_19189.rdaTraceStates_length_le_card`,
  `Papers.arxiv_2602_19189.rdaStepHulls_length_le_card`,
  `Papers.arxiv_2602_19189.rda_iterations_le_card`,
  `Papers.arxiv_2602_19189.rdaRemovedSets_pairwise_disjoint`,
  `Papers.arxiv_2602_19189.sum_ncard_rdaRemovedSets_eq_card`
- `Papers.arxiv_2602_19189.induce_edgeSet_ncard_le`,
  `Papers.arxiv_2602_19189.rdaTraceEdgeWork_le`,
  `Papers.arxiv_2602_19189.rdaTraceRemovedEdgeWork_le`,
  `Papers.arxiv_2602_19189.rdaTraceScanWork_le`,
  `Papers.arxiv_2602_19189.card_le_two_mul_edgeSet_ncard_of_connected`,
  `Papers.arxiv_2602_19189.rdaTraceScanWork_le_connected`,
  `Papers.arxiv_2602_19189.rdaTraceScanWork_le_connected_max`
- `Papers.arxiv_2602_19189.rdaStepHull_univ_eq_univ_of_isPrimeSubgraph_univ`,
  `Papers.arxiv_2602_19189.rdaTraceStates_eq_singleton_of_isPrimeSubgraph_univ`,
  `Papers.arxiv_2602_19189.rdaRemovedSets_eq_singleton_of_isPrimeSubgraph_univ`,
  `Papers.arxiv_2602_19189.rdaTraceRemovedEdgeWork_eq_of_isPrimeSubgraph_univ`,
  `Papers.arxiv_2602_19189.rdaAtoms_eq_singleton_univ_of_isPrimeSubgraph_univ`
- `Papers.arxiv_2602_19189.prop_rda_complexity`,
  `Papers.arxiv_2602_19189.prop_rda_complexity_trace_unguarded`,
  `Papers.arxiv_2602_19189.prop_rda_complexity_worst_case`

## Source correspondence

- `main.tex`, Section 3 (lines 338–343):
  Proposition 3.4 and its single-atom worst-case analysis.
-/

public section

namespace Papers.arxiv_2602_19189

open SimpleGraph

/-! ### 1. RDA Execution Trace, Work Measures, and Proposition 3.4 -/

section RDAComplexity

variable {V : Type*} {G : SimpleGraph V}

/-- Auxiliary list of active vertex sets `U` visited across iterations of the Recursive
Decomposition Algorithm (Algorithm 2, RDA) starting from `U`. -/
@[nolint defsWithUnderscore]
noncomputable def rdaTraceStatesAux (G : SimpleGraph V) [Finite V] (α : V → ℕ)
    (U : Set V) : List (Set V) := by
  classical
  exact if hU : U.Nonempty then
    U :: rdaTraceStatesAux G α (rdaNextVerts G U (rdaStepHull G U (mcsMinVert α U hU)))
  else []
termination_by U.ncard
decreasing_by exact ncard_rdaNextVerts_rdaStepHull_lt (mcsMinVert α U hU)

theorem rdaTraceStatesAux_of_nonempty [Finite V] (α : V → ℕ) {U : Set V} (hU : U.Nonempty) :
    rdaTraceStatesAux G α U =
      U :: rdaTraceStatesAux G α (rdaNextVerts G U (rdaStepHull G U (mcsMinVert α U hU))) := by
  conv_lhs => rw [rdaTraceStatesAux]
  simp only [hU, ↓reduceDIte]

theorem rdaTraceStatesAux_of_not_nonempty [Finite V] (α : V → ℕ) {U : Set V}
    (hU : ¬ U.Nonempty) : rdaTraceStatesAux G α U = [] := by
  conv_lhs => rw [rdaTraceStatesAux]
  simp only [hU, ↓reduceDIte]

/-- The list of active vertex sets visited across all iterations of RDA on `G`. -/
@[nolint defsWithUnderscore]
noncomputable def rdaTraceStates (G : SimpleGraph V) [Finite V] (α : V → ℕ) : List (Set V) :=
  rdaTraceStatesAux G α Set.univ

lemma rdaTraceStates_def (G : SimpleGraph V) [Finite V] (α : V → ℕ) :
    rdaTraceStates G α = rdaTraceStatesAux G α Set.univ := by rfl

/-- Auxiliary list of vertex sets `U \ U'` permanently removed at each iteration of RDA starting
from `U`. -/
@[nolint defsWithUnderscore]
noncomputable def rdaRemovedSetsAux (G : SimpleGraph V) [Finite V] (α : V → ℕ)
    (U : Set V) : List (Set V) := by
  classical
  exact if hU : U.Nonempty then
    (U \ rdaNextVerts G U (rdaStepHull G U (mcsMinVert α U hU))) ::
      rdaRemovedSetsAux G α (rdaNextVerts G U (rdaStepHull G U (mcsMinVert α U hU)))
  else []
termination_by U.ncard
decreasing_by exact ncard_rdaNextVerts_rdaStepHull_lt (mcsMinVert α U hU)

theorem rdaRemovedSetsAux_of_nonempty [Finite V] (α : V → ℕ) {U : Set V} (hU : U.Nonempty) :
    rdaRemovedSetsAux G α U =
      (U \ rdaNextVerts G U (rdaStepHull G U (mcsMinVert α U hU))) ::
        rdaRemovedSetsAux G α (rdaNextVerts G U (rdaStepHull G U (mcsMinVert α U hU))) := by
  conv_lhs => rw [rdaRemovedSetsAux]
  simp only [hU, ↓reduceDIte]

theorem rdaRemovedSetsAux_of_not_nonempty [Finite V] (α : V → ℕ) {U : Set V}
    (hU : ¬ U.Nonempty) : rdaRemovedSetsAux G α U = [] := by
  conv_lhs => rw [rdaRemovedSetsAux]
  simp only [hU, ↓reduceDIte]

/-- The list of permanently removed vertex sets across all iterations of RDA on `G`. -/
@[nolint defsWithUnderscore]
noncomputable def rdaRemovedSets (G : SimpleGraph V) [Finite V] (α : V → ℕ) : List (Set V) :=
  rdaRemovedSetsAux G α Set.univ

lemma rdaRemovedSets_def (G : SimpleGraph V) [Finite V] (α : V → ℕ) :
    rdaRemovedSets G α = rdaRemovedSetsAux G α Set.univ := by rfl

/-- Bridge between the instance-free edge count `G.edgeSet.ncard` and `G.edgeFinset.card`. -/
theorem edgeSet_ncard_eq_edgeFinset_card [Fintype V] [DecidableRel G.Adj] :
    G.edgeSet.ncard = G.edgeFinset.card := by
  rw [Set.ncard_eq_toFinset_card' G.edgeSet, SimpleGraph.edgeFinset]

/-- Total induced-edge count summed over all RDA iterations. -/
@[nolint defsWithUnderscore]
noncomputable def rdaTraceEdgeWork (G : SimpleGraph V) [Finite V] (α : V → ℕ) : ℕ :=
  ((rdaTraceStates G α).map fun U ↦ (G.induce U).edgeSet.ncard).sum

lemma rdaTraceEdgeWork_def (G : SimpleGraph V) [Finite V] (α : V → ℕ) :
    rdaTraceEdgeWork G α = ((rdaTraceStates G α).map fun U ↦ (G.induce U).edgeSet.ncard).sum := by
  rfl

/-- Total removed-vertex-weighted induced-edge work summed over all RDA iterations. -/
@[nolint defsWithUnderscore]
noncomputable def rdaTraceRemovedEdgeWork (G : SimpleGraph V) [Finite V] (α : V → ℕ) : ℕ :=
  (((rdaTraceStates G α).zip (rdaRemovedSets G α)).map
    fun p ↦ p.2.ncard * (G.induce p.1).edgeSet.ncard).sum

lemma rdaTraceRemovedEdgeWork_def (G : SimpleGraph V) [Finite V] (α : V → ℕ) :
    rdaTraceRemovedEdgeWork G α =
      (((rdaTraceStates G α).zip (rdaRemovedSets G α)).map
        fun p ↦ p.2.ncard * (G.induce p.1).edgeSet.ncard).sum := by rfl

/-- Total linear graph-scan work `|U| + |E(G_U)|` summed over all RDA iterations. -/
@[nolint defsWithUnderscore]
noncomputable def rdaTraceScanWork (G : SimpleGraph V) [Finite V] (α : V → ℕ) : ℕ :=
  ((rdaTraceStates G α).map fun U ↦ U.ncard + (G.induce U).edgeSet.ncard).sum

lemma rdaTraceScanWork_def (G : SimpleGraph V) [Finite V] (α : V → ℕ) :
    rdaTraceScanWork G α =
      ((rdaTraceStates G α).map fun U ↦ U.ncard + (G.induce U).edgeSet.ncard).sum := by rfl

private lemma rda_ind [Finite V] (α : V → ℕ) (P : Set V → Prop)
    (h0 : ∀ U : Set V, ¬ U.Nonempty → P U)
    (hstep : ∀ (U : Set V) (hU : U.Nonempty),
      P (rdaNextVerts G U (rdaStepHull G U (mcsMinVert α U hU))) → P U)
    (U : Set V) : P U := by
  have aux : ∀ (n : ℕ) (U : Set V), U.ncard ≤ n → P U := by
    intro n; induction n with
    | zero =>
      intro U hU0; apply h0
      rw [Set.not_nonempty_iff_eq_empty]
      exact (Set.ncard_eq_zero (Set.toFinite U)).mp (Nat.le_zero.mp hU0)
    | succ n ih =>
      intro U hUn; by_cases hU : U.Nonempty
      · have hlt := ncard_rdaNextVerts_rdaStepHull_lt (G := G) (mcsMinVert α U hU)
        exact hstep U hU (ih _ (by omega))
      · exact h0 U hU
  exact aux U.ncard U le_rfl

/-- The list of active states and the list of step hulls examined by RDA have equal length. -/
theorem rdaTraceStates_length_eq_rdaStepHulls_length [Finite V] (α : V → ℕ) :
    (rdaTraceStates G α).length = (rdaStepHulls G α).length := by
  rw [rdaTraceStates_def, rdaStepHulls_def]
  refine rda_ind (G := G) α (fun U ↦ (rdaTraceStatesAux G α U).length =
      (rdaStepHullsAux G α U).length) (fun U hU ↦ ?_) (fun U hU ih ↦ ?_) Set.univ
  · rw [rdaTraceStatesAux_of_not_nonempty α hU, rdaStepHullsAux_of_not_nonempty α hU]
  · rw [rdaTraceStatesAux_of_nonempty α hU, rdaStepHullsAux_of_nonempty α hU]
    simp only [List.length_cons, ih]

/-- RDA terminates in at most `|V|` iterations. -/
theorem rdaTraceStates_length_le_card [Fintype V] (α : V → ℕ) :
    (rdaTraceStates G α).length ≤ Fintype.card V := by
  have h : (rdaTraceStatesAux G α Set.univ).length ≤ (Set.univ : Set V).ncard := by
    refine rda_ind (G := G) α (fun U ↦ (rdaTraceStatesAux G α U).length ≤ U.ncard)
      (fun U hU ↦ by rw [rdaTraceStatesAux_of_not_nonempty α hU]; simp) (fun U hU ih ↦ ?_) Set.univ
    rw [rdaTraceStatesAux_of_nonempty α hU, List.length_cons]
    have hlt := ncard_rdaNextVerts_rdaStepHull_lt (G := G) (mcsMinVert α U hU)
    omega
  rw [rdaTraceStates_def]; simpa [Set.ncard_univ] using h

/-- The number of step hulls examined by RDA is at most `|V|`. -/
theorem rdaStepHulls_length_le_card [Fintype V] (α : V → ℕ) :
    (rdaStepHulls G α).length ≤ Fintype.card V := by
  rw [← rdaTraceStates_length_eq_rdaStepHulls_length]; exact rdaTraceStates_length_le_card α

/-- Combined iteration bound for RDA: both active states and step hulls have length `≤ |V|`. -/
theorem rda_iterations_le_card [Fintype V] (α : V → ℕ) :
    (rdaTraceStates G α).length ≤ Fintype.card V ∧ (rdaStepHulls G α).length ≤ Fintype.card V :=
  ⟨rdaTraceStates_length_le_card α, rdaStepHulls_length_le_card α⟩

private lemma rdaRemovedSetsAux_subset [Finite V] (α : V → ℕ) (U : Set V) :
    ∀ R ∈ rdaRemovedSetsAux G α U, R ⊆ U := by
  refine rda_ind (G := G) α (fun U ↦ ∀ R ∈ rdaRemovedSetsAux G α U, R ⊆ U)
    (fun U hU R hR ↦ by rw [rdaRemovedSetsAux_of_not_nonempty α hU] at hR; simp at hR)
    (fun U hU ih R hR ↦ ?_) U
  rw [rdaRemovedSetsAux_of_nonempty α hU, List.mem_cons] at hR
  rcases hR with rfl | hR'
  · exact Set.sdiff_subset
  · exact (ih R hR').trans (rdaNextVerts_subset G U _)

/-- The vertex sets permanently removed across RDA iterations are pairwise disjoint. -/
theorem rdaRemovedSets_pairwise_disjoint [Finite V] (α : V → ℕ) :
    (rdaRemovedSets G α).Pairwise Disjoint := by
  rw [rdaRemovedSets_def]
  refine rda_ind (G := G) α (fun U ↦ (rdaRemovedSetsAux G α U).Pairwise Disjoint)
    (fun U hU ↦ by rw [rdaRemovedSetsAux_of_not_nonempty α hU]; exact List.Pairwise.nil)
    (fun U hU ih ↦ ?_) Set.univ
  rw [rdaRemovedSetsAux_of_nonempty α hU, List.pairwise_cons]
  exact ⟨fun R hR ↦ Set.disjoint_left.mpr fun _ hx hxR ↦
    hx.2 (rdaRemovedSetsAux_subset α _ R hR hxR), ih⟩

/-- The sizes of the vertex sets removed across all RDA iterations sum to `|V|`. -/
theorem sum_ncard_rdaRemovedSets_eq_card [Fintype V] (α : V → ℕ) :
    ((rdaRemovedSets G α).map Set.ncard).sum = Fintype.card V := by
  have h : ((rdaRemovedSetsAux G α Set.univ).map Set.ncard).sum = (Set.univ : Set V).ncard := by
    refine rda_ind (G := G) α (fun U ↦ ((rdaRemovedSetsAux G α U).map Set.ncard).sum = U.ncard)
      (fun U hU ↦ by
        rw [rdaRemovedSetsAux_of_not_nonempty α hU, Set.not_nonempty_iff_eq_empty.mp hU]; simp)
      (fun U hU ih ↦ ?_) Set.univ
    rw [rdaRemovedSetsAux_of_nonempty α hU, List.map_cons, List.sum_cons, ih]
    exact Set.ncard_sdiff_add_ncard_of_subset (rdaNextVerts_subset G U _) (Set.toFinite U)
  rw [rdaRemovedSets_def, h]; simp [Set.ncard_univ]

/-- Any induced subgraph `G.induce U` has at most as many edges as `G`. -/
theorem induce_edgeSet_ncard_le [Finite V] (U : Set V) :
    (G.induce U).edgeSet.ncard ≤ G.edgeSet.ncard := by
  have hinj : Function.Injective (Sym2.map (Subtype.val : U → V)) :=
    Sym2.map.injective Subtype.val_injective
  rw [← Set.ncard_image_of_injective _ hinj]
  refine Set.ncard_le_ncard ?_ (Set.toFinite G.edgeSet)
  rintro _ ⟨e, he, rfl⟩
  induction e using Sym2.ind with
  | _ x y => exact he

private lemma induce_univ_edgeSet_ncard_eq :
    (G.induce (Set.univ : Set V)).edgeSet.ncard = G.edgeSet.ncard := by
  have hinj : Function.Injective (Sym2.map (Subtype.val : ↥(Set.univ : Set V) → V)) :=
    Sym2.map.injective Subtype.val_injective
  rw [← Set.ncard_image_of_injective _ hinj]
  congr 1; ext e
  induction e using Sym2.ind with
  | _ x y =>
    refine ⟨?_, fun h ↦ ⟨s(⟨x, trivial⟩, ⟨y, trivial⟩), h, rfl⟩⟩
    rintro ⟨e', he', heq⟩
    induction e' using Sym2.ind with
    | _ a b => change s(a.1, b.1) = s(x, y) at heq; rw [← heq]; exact he'

/-- Total induced-edge count over all RDA iterations is at most `|V| * |E|`. -/
theorem rdaTraceEdgeWork_le [Fintype V] (α : V → ℕ) :
    rdaTraceEdgeWork G α ≤ Fintype.card V * G.edgeSet.ncard := by
  rw [rdaTraceEdgeWork_def]
  have h1 : ((rdaTraceStates G α).map fun U ↦ (G.induce U).edgeSet.ncard).sum ≤
      (rdaTraceStates G α).length * G.edgeSet.ncard := by
    induction (rdaTraceStates G α) with
    | nil => simp
    | cons U Us ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
      have hU := induce_edgeSet_ncard_le (G := G) U; omega
  exact h1.trans (Nat.mul_le_mul_right _ (rdaTraceStates_length_le_card α))

/-- Total removed-vertex-weighted induced-edge work across all RDA iterations is at most
`|V| * |E|`. -/
theorem rdaTraceRemovedEdgeWork_le [Fintype V] (α : V → ℕ) :
    rdaTraceRemovedEdgeWork G α ≤ Fintype.card V * G.edgeSet.ncard := by
  have h : (((rdaTraceStatesAux G α Set.univ).zip (rdaRemovedSetsAux G α Set.univ)).map
      fun p ↦ p.2.ncard * (G.induce p.1).edgeSet.ncard).sum ≤
      (Set.univ : Set V).ncard * G.edgeSet.ncard := by
    refine rda_ind (G := G) α (fun U ↦
        (((rdaTraceStatesAux G α U).zip (rdaRemovedSetsAux G α U)).map
          fun p ↦ p.2.ncard * (G.induce p.1).edgeSet.ncard).sum ≤ U.ncard * G.edgeSet.ncard)
      (fun U hU ↦ by
        rw [rdaTraceStatesAux_of_not_nonempty α hU, rdaRemovedSetsAux_of_not_nonempty α hU]; simp)
      (fun U hU ih ↦ ?_) Set.univ
    rw [rdaTraceStatesAux_of_nonempty α hU, rdaRemovedSetsAux_of_nonempty α hU,
      List.zip_cons_cons, List.map_cons, List.sum_cons]
    let U' := rdaNextVerts G U (rdaStepHull G U (mcsMinVert α U hU))
    have hhead : (U \ U').ncard * (G.induce U).edgeSet.ncard ≤
        (U \ U').ncard * G.edgeSet.ncard :=
      Nat.mul_le_mul_left _ (induce_edgeSet_ncard_le (G := G) U)
    have hsum : (U \ U').ncard + U'.ncard = U.ncard :=
      Set.ncard_sdiff_add_ncard_of_subset (rdaNextVerts_subset G U _) (Set.toFinite U)
    calc
      (U \ U').ncard * (G.induce U).edgeSet.ncard +
          (((rdaTraceStatesAux G α U').zip (rdaRemovedSetsAux G α U')).map
            fun p ↦ p.2.ncard * (G.induce p.1).edgeSet.ncard).sum
        ≤ (U \ U').ncard * G.edgeSet.ncard + U'.ncard * G.edgeSet.ncard :=
          Nat.add_le_add hhead ih
      _ = ((U \ U').ncard + U'.ncard) * G.edgeSet.ncard := (Nat.add_mul _ _ _).symm
      _ = U.ncard * G.edgeSet.ncard := by rw [hsum]
  rw [rdaTraceRemovedEdgeWork_def, rdaTraceStates_def, rdaRemovedSets_def]
  simpa [Set.ncard_univ] using h

/-- Total linear scan work `∑ (|U| + |E(G_U)|)` across all RDA iterations is at most
`|V| * (|V| + |E|)`. -/
theorem rdaTraceScanWork_le [Fintype V] (α : V → ℕ) :
    rdaTraceScanWork G α ≤ Fintype.card V * (Fintype.card V + G.edgeSet.ncard) := by
  rw [rdaTraceScanWork_def]
  have h1 : ((rdaTraceStates G α).map fun U ↦ U.ncard + (G.induce U).edgeSet.ncard).sum ≤
      (rdaTraceStates G α).length * (Fintype.card V + G.edgeSet.ncard) := by
    induction (rdaTraceStates G α) with
    | nil => simp
    | cons U Us ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
      have hU_v : U.ncard ≤ Fintype.card V := by
        simpa [Set.ncard_univ] using Set.ncard_le_ncard (Set.subset_univ U) (Set.toFinite _)
      have hU_e := induce_edgeSet_ncard_le (G := G) U; omega
  exact h1.trans (Nat.mul_le_mul_right _ (rdaTraceStates_length_le_card α))

/-- In a connected finite graph with at least two vertices, `|V| ≤ 2 * |E|`. -/
theorem card_le_two_mul_edgeSet_ncard_of_connected [Fintype V]
    (hconn : G.Connected) (hcard : 2 ≤ Fintype.card V) :
    Fintype.card V ≤ 2 * G.edgeSet.ncard := by
  classical
  rw [edgeSet_ncard_eq_edgeFinset_card, ← G.sum_degrees_eq_twice_card_edges]
  have hdeg : ∀ v : V, 1 ≤ G.degree v := by
    intro v
    have hex : ∃ w : V, w ≠ v := by
      by_contra h; push Not at h
      have hle : Fintype.card V ≤ 1 :=
        Fintype.card_le_one_iff_subsingleton.mpr ⟨fun a b ↦ (h a).trans (h b).symm⟩
      omega
    obtain ⟨w, hwv⟩ := hex; obtain ⟨p⟩ := hconn.preconnected v w
    cases p with
    | nil => exact (hwv rfl).elim
    | @cons _ u _ hadj _ => exact Finset.card_pos.mpr ⟨u, (G.mem_neighborFinset v u).mpr hadj⟩
  calc
    Fintype.card V = ∑ _v : V, 1 := by simp
    _ ≤ ∑ v : V, G.degree v := Finset.sum_le_sum fun v _ ↦ hdeg v

/-- On a connected graph with `2 ≤ |V|`, the total linear scan work of RDA is at most
`3 * (|V| * |E|)`. -/
theorem rdaTraceScanWork_le_connected [Fintype V] (α : V → ℕ)
    (hconn : G.Connected) (hcard : 2 ≤ Fintype.card V) :
    rdaTraceScanWork G α ≤ 3 * (Fintype.card V * G.edgeSet.ncard) := by
  have h1 := rdaTraceScanWork_le (G := G) α
  have h2 := card_le_two_mul_edgeSet_ncard_of_connected (G := G) hconn hcard
  have h3 : Fintype.card V + G.edgeSet.ncard ≤ 3 * G.edgeSet.ncard := by omega
  calc
    rdaTraceScanWork G α ≤ Fintype.card V * (Fintype.card V + G.edgeSet.ncard) := h1
    _ ≤ Fintype.card V * (3 * G.edgeSet.ncard) := Nat.mul_le_mul_left _ h3
    _ = 3 * (Fintype.card V * G.edgeSet.ncard) := by ring

/-- On any connected finite graph (including `K_1`), the normalized total linear scan work
`rdaTraceScanWork G α` is at most `3 * (max 1 |V| * max 1 |E|)`. -/
theorem rdaTraceScanWork_le_connected_max [Fintype V] (α : V → ℕ) (hconn : G.Connected) :
    rdaTraceScanWork G α ≤ 3 * (max 1 (Fintype.card V) * max 1 G.edgeSet.ncard) := by
  by_cases hcard : 2 ≤ Fintype.card V
  · have h := rdaTraceScanWork_le_connected α hconn hcard
    have hV : Fintype.card V ≤ max 1 (Fintype.card V) := le_max_right 1 _
    have hE : G.edgeSet.ncard ≤ max 1 G.edgeSet.ncard := le_max_right 1 _
    exact h.trans (Nat.mul_le_mul_left 3 (Nat.mul_le_mul hV hE))
  · have hle1 : Fintype.card V ≤ 1 := by omega
    have hscan := rdaTraceScanWork_le (G := G) α
    have hedge : G.edgeSet.ncard = 0 := by
      rw [Set.ncard_eq_zero (Set.toFinite G.edgeSet)]
      ext e
      simp only [Set.mem_empty_iff_false, iff_false]
      intro he
      induction e using Sym2.ind with
      | _ u v =>
        have huv : u ≠ v := G.ne_of_adj he
        have : 2 ≤ Fintype.card V := Fintype.one_lt_card_iff.mpr ⟨u, v, huv⟩
        omega
    rw [hedge, add_zero] at hscan
    have hV_le : Fintype.card V ≤ max 1 (Fintype.card V) := le_max_right 1 _
    have hE_ge : 1 ≤ max 1 G.edgeSet.ncard := le_max_left 1 _
    calc rdaTraceScanWork G α ≤ Fintype.card V * Fintype.card V := hscan
      _ ≤ Fintype.card V * 1 := Nat.mul_le_mul_left _ hle1
      _ = Fintype.card V := mul_one _
      _ = Fintype.card V * 1 := (mul_one _).symm
      _ ≤ max 1 (Fintype.card V) * max 1 G.edgeSet.ncard := Nat.mul_le_mul hV_le hE_ge
      _ ≤ 3 * (max 1 (Fintype.card V) * max 1 G.edgeSet.ncard) :=
        Nat.le_mul_of_pos_left _ (by decide)

/-- In the single-atom prime worst case (`IsPrimeSubgraph G Set.univ`), the first RDA step hull is
already all of `Set.univ`. -/
theorem rdaStepHull_univ_eq_univ_of_isPrimeSubgraph_univ [Fintype V] {α : V → ℕ}
    (hα : IsMCSOrdering G α) (hprime : IsPrimeSubgraph G Set.univ) :
    rdaStepHull G Set.univ (mcsMinVert α Set.univ hprime.nonempty) = Set.univ := by
  have hAtom : IsAtom G (rdaStepHull G Set.univ (mcsMinVert α Set.univ hprime.nonempty)) :=
    isAtom_rdaStepHull_of_convex_branch hα (U := Set.univ) (D := Set.univ) (acc := [])
      Set.Subset.rfl (isConvexSubgraph_univ G) (fun x hx ↦ mcsMinVert_le α _ hx)
      (Set.subset_univ _) (fun _ _ _ ↦ Set.subset_univ _) (by simp)
  exact (hAtom.eq_of_isPrimeSubgraph_of_subset hprime (Set.subset_univ _)).symm

private lemma rdaNextVerts_univ_univ : rdaNextVerts G Set.univ Set.univ = ∅ := by
  rw [rdaNextVerts_def]; ext x
  simp only [Set.mem_image, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
  intro w hw _
  rw [(G.induce Set.univ).setClosedNeighborSet_eq_union_externalNeighborSet] at hw
  rcases hw with hw | ⟨_, z, hz, _⟩ <;> [exact hw.2 trivial; exact hz.2 trivial]

/-- In the single-atom prime worst case, RDA executes in a single iteration on `Set.univ`. -/
theorem rdaTraceStates_eq_singleton_of_isPrimeSubgraph_univ [Fintype V] {α : V → ℕ}
    (hα : IsMCSOrdering G α) (hprime : IsPrimeSubgraph G Set.univ) :
    rdaTraceStates G α = [Set.univ] := by
  rw [rdaTraceStates_def, rdaTraceStatesAux_of_nonempty α hprime.nonempty,
    rdaStepHull_univ_eq_univ_of_isPrimeSubgraph_univ hα hprime, rdaNextVerts_univ_univ,
    rdaTraceStatesAux_of_not_nonempty α Set.not_nonempty_empty]

/-- In the single-atom prime worst case, all vertices are removed in the unique iteration. -/
theorem rdaRemovedSets_eq_singleton_of_isPrimeSubgraph_univ [Fintype V] {α : V → ℕ}
    (hα : IsMCSOrdering G α) (hprime : IsPrimeSubgraph G Set.univ) :
    rdaRemovedSets G α = [Set.univ] := by
  rw [rdaRemovedSets_def, rdaRemovedSetsAux_of_nonempty α hprime.nonempty,
    rdaStepHull_univ_eq_univ_of_isPrimeSubgraph_univ hα hprime, rdaNextVerts_univ_univ,
    rdaRemovedSetsAux_of_not_nonempty α Set.not_nonempty_empty, Set.sdiff_empty]

/-- In the single-atom prime worst case, the removed-vertex-weighted edge work attains the exact
upper bound `|V| * |E|`. -/
theorem rdaTraceRemovedEdgeWork_eq_of_isPrimeSubgraph_univ [Fintype V] {α : V → ℕ}
    (hα : IsMCSOrdering G α) (hprime : IsPrimeSubgraph G Set.univ) :
    rdaTraceRemovedEdgeWork G α = Fintype.card V * G.edgeSet.ncard := by
  rw [rdaTraceRemovedEdgeWork_def,
    rdaTraceStates_eq_singleton_of_isPrimeSubgraph_univ hα hprime,
    rdaRemovedSets_eq_singleton_of_isPrimeSubgraph_univ hα hprime]
  have hzip :
      ([Set.univ] : List (Set V)).zip ([Set.univ] : List (Set V)) =
        [((Set.univ : Set V), (Set.univ : Set V))] := rfl
  rw [hzip, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  dsimp only
  rw [induce_univ_edgeSet_ncard_eq, Set.ncard_univ, Nat.card_eq_fintype_card]

/-- In the single-atom prime worst case, RDA returns the singleton atom family `{Set.univ}`. -/
theorem rdaAtoms_eq_singleton_univ_of_isPrimeSubgraph_univ [Fintype V] {α : V → ℕ}
    (hα : IsMCSOrdering G α) (hprime : IsPrimeSubgraph G Set.univ) :
    rdaAtoms G α = {Set.univ} := by
  rw [rdaAtoms_eq_setOf_isAtom hα]; ext A
  simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
  refine ⟨fun hA ↦ (hA.eq_of_isPrimeSubgraph_of_subset hprime (Set.subset_univ _)).symm, ?_⟩
  rintro rfl
  exact isAtom_iff.mpr ⟨hprime, fun H' _ hsub ↦ Set.Subset.antisymm (Set.subset_univ _) hsub⟩

/-- **Proposition 3.4**: Trace complexity bounds for the Recursive Decomposition Algorithm (RDA),
establishing `O(|V| * |E|)` bounds on iterations, induced-edge work, removed-vertex-weighted edge
work, and (for connected graphs with `2 ≤ |V|`) full linear scan work. -/
theorem prop_rda_complexity [Fintype V] (α : V → ℕ) :
    (rdaTraceStates G α).length ≤ Fintype.card V ∧
      (rdaStepHulls G α).length ≤ Fintype.card V ∧
      rdaTraceEdgeWork G α ≤ Fintype.card V * G.edgeSet.ncard ∧
      rdaTraceRemovedEdgeWork G α ≤ Fintype.card V * G.edgeSet.ncard ∧
      (G.Connected → 2 ≤ Fintype.card V →
        rdaTraceScanWork G α ≤ 3 * (Fintype.card V * G.edgeSet.ncard)) :=
  ⟨rdaTraceStates_length_le_card α, rdaStepHulls_length_le_card α, rdaTraceEdgeWork_le α,
    rdaTraceRemovedEdgeWork_le α, fun hconn hcard ↦ rdaTraceScanWork_le_connected α hconn hcard⟩

/-- **Proposition 3.4 (unguarded normalized trace bounds)**: Same trace complexity bounds as
`prop_rda_complexity`, with the connected scan-work bound normalized by `max 1 |V| * max 1 |E|`
so it holds unconditionally for all connected graphs including `K_1` (no `2 ≤ |V|` guard). -/
theorem prop_rda_complexity_trace_unguarded [Fintype V] (α : V → ℕ) :
    (rdaTraceStates G α).length ≤ Fintype.card V ∧
      (rdaStepHulls G α).length ≤ Fintype.card V ∧
      rdaTraceEdgeWork G α ≤ Fintype.card V * G.edgeSet.ncard ∧
      rdaTraceRemovedEdgeWork G α ≤ Fintype.card V * G.edgeSet.ncard ∧
      (G.Connected →
        rdaTraceScanWork G α ≤ 3 * (max 1 (Fintype.card V) * max 1 G.edgeSet.ncard)) :=
  ⟨rdaTraceStates_length_le_card α, rdaStepHulls_length_le_card α, rdaTraceEdgeWork_le α,
    rdaTraceRemovedEdgeWork_le α, fun hconn ↦ rdaTraceScanWork_le_connected_max α hconn⟩

/-- **Proposition 3.4 (single-atom worst-case scenario)**: When `G` is prime
(`IsPrimeSubgraph G Set.univ`), RDA executes in one iteration, removes all of `Set.univ`,
achieves `rdaTraceRemovedEdgeWork G α = |V| * |E|`, and returns `{Set.univ}`. -/
theorem prop_rda_complexity_worst_case [Fintype V] {α : V → ℕ}
    (hα : IsMCSOrdering G α) (hprime : IsPrimeSubgraph G Set.univ) :
    rdaTraceStates G α = [Set.univ] ∧
      rdaRemovedSets G α = [Set.univ] ∧
      rdaTraceRemovedEdgeWork G α = Fintype.card V * G.edgeSet.ncard ∧
      rdaAtoms G α = {Set.univ} :=
  ⟨rdaTraceStates_eq_singleton_of_isPrimeSubgraph_univ hα hprime,
    rdaRemovedSets_eq_singleton_of_isPrimeSubgraph_univ hα hprime,
    rdaTraceRemovedEdgeWork_eq_of_isPrimeSubgraph_univ hα hprime,
    rdaAtoms_eq_singleton_univ_of_isPrimeSubgraph_univ hα hprime⟩

end RDAComplexity

end Papers.arxiv_2602_19189
