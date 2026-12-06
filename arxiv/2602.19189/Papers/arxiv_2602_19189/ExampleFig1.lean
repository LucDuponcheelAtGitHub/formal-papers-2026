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

public import Papers.arxiv_2602_19189.ExampleHelpers

import Mathlib.Tactic.FinCases

/-!
# Worked Example: Eight-Vertex Sequential RDA Iterations (Example 3.5 & Figure 2)

This module formalizes the graph, MCS ordering, vertex subsets, atom sets, and step-by-step
iteration transitions for the eight-vertex worked decomposition example from Section 3
of Pei Heng, Yi Sun, and Jianhua Guo, *An efficient recursive decomposition
algorithm for undirected graphs* (`arXiv:2602.19189v1`):

- The connected 8-vertex, 10-edge graph `fig1Graph` from Figure 2 (lines 345–436)
  and Example 3.5 (lines 441–485) with vertices
  `a = 0, t = 1, l = 2, s = 3, b = 4, r = 5, x = 6, d = 7` and MCS ordering
  `α = {x, d, b, s, r, l, t, a}` (`fig1Alpha = ![8, 7, 6, 4, 3, 5, 1, 2]`).
- Complete step-by-step verification of all five iterations of the Recursive Decomposition Algorithm
  (RDA) in Example 3.5(i)–(v), including minimum-label vertex selection, closed neighborhood in the
  active induced subgraph, monophonic convex hull computation (including the strict hull expansion
  `{b, r, s} ↦ {b, r, s, l}` in Iteration 3), and the closed neighborhood update producing
  `fig1Verts1` through `fig1Verts5` and `∅`.

The connected components of $V_i \setminus H_i$, clique minimal separators, individual atom
proofs, and end-to-end RDA/PRDA trace evaluation are established in
`Papers.arxiv_2602_19189.ExampleFig1Atoms`.

## Main declarations

- `Papers.arxiv_2602_19189.fig1Graph`, `Papers.arxiv_2602_19189.fig1Alpha`,
  `Papers.arxiv_2602_19189.connected_fig1Graph`, `Papers.arxiv_2602_19189.isMCSOrdering_fig1`
- `Papers.arxiv_2602_19189.fig1Verts1` .. `Papers.arxiv_2602_19189.fig1Verts5`,
  `Papers.arxiv_2602_19189.fig1Atom1` .. `Papers.arxiv_2602_19189.fig1Atom5`
- `Papers.arxiv_2602_19189.fig1_iter1_argmin` .. `Papers.arxiv_2602_19189.fig1_iter5_update`

## Source correspondence

- `main.tex`, Section 3 (lines 345–485):
  Figure 2 and Example 3.5.
-/

public section

namespace Papers.arxiv_2602_19189

open SimpleGraph

section EightVertexExample

/-- The eight-vertex undirected graph with vertex encoding
`a = 0, t = 1, l = 2, s = 3, b = 4, r = 5, x = 6, d = 7` and ten edges
`(a, t), (t, l), (t, r), (l, s), (l, r), (r, x), (d, r), (b, d), (r, b), (s, b)`. -/
@[expose, nolint defsWithUnderscore] def fig1Graph : SimpleGraph (Fin 8) :=
  SimpleGraph.fromRel fun u v ↦
    (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 2) ∨ (u = 1 ∧ v = 5) ∨
      (u = 2 ∧ v = 3) ∨ (u = 2 ∧ v = 5) ∨ (u = 5 ∧ v = 6) ∨
      (u = 7 ∧ v = 5) ∨ (u = 4 ∧ v = 7) ∨ (u = 5 ∧ v = 4) ∨
      (u = 3 ∧ v = 4)

@[nolint defsWithUnderscore]
instance : DecidableRel fig1Graph.Adj := fun u v ↦ by
  unfold fig1Graph SimpleGraph.fromRel; infer_instance

/-- The MCS node ordering `α = {x, d, b, s, r, l, t, a}` on `fig1Graph`, assigning
`α(x) = 1, α(d) = 2, α(b) = 3, α(s) = 4, α(r) = 5, α(l) = 6, α(t) = 7, α(a) = 8`. -/
@[expose, nolint defsWithUnderscore] def fig1Alpha : Fin 8 → ℕ := ![8, 7, 6, 4, 3, 5, 1, 2]

/-- The eight-vertex graph `fig1Graph` is connected. -/
theorem connected_fig1Graph : fig1Graph.Connected := by
  rw [connected_iff]
  refine ⟨fun u v ↦ ?_, ⟨5⟩⟩
  have h5 (w : Fin 8) : fig1Graph.Reachable 5 w := by
    fin_cases w
    · exact (Adj.reachable (v := 1) (by decide)).trans (Adj.reachable (by decide))
    · exact Adj.reachable (by decide)
    · exact Adj.reachable (by decide)
    · exact (Adj.reachable (v := 2) (by decide)).trans (Adj.reachable (by decide))
    · exact Adj.reachable (by decide)
    · exact .refl 5
    · exact Adj.reachable (by decide)
    · exact Adj.reachable (by decide)
  exact (h5 u).symm.trans (h5 v)

private lemma fig1_mcsWeightBefore_val (u v : Fin 8) :
    mcsWeightBefore fig1Graph fig1Alpha u v =
      (Finset.univ.filter fun w : Fin 8 ↦
        fig1Graph.Adj v w ∧ fig1Alpha u < fig1Alpha w).card := by
  rw [mcsWeightBefore_def, ← Set.ncard_coe_finset]; congr 1; ext w; simp [mem_mcsBefore_iff]

/-- The node ordering `fig1Alpha` is a valid MCS ordering of `fig1Graph`. -/
theorem isMCSOrdering_fig1 : IsMCSOrdering fig1Graph fig1Alpha := by
  refine isMCSOrdering_iff.mpr ⟨isNodeOrdering_iff.mpr ⟨?_, ?_⟩, ?_⟩
  · intro u v; fin_cases u <;> fin_cases v <;> decide
  · intro v; fin_cases v <;> decide
  · intro u v
    rw [fig1_mcsWeightBefore_val u v, fig1_mcsWeightBefore_val u u]
    fin_cases u <;> fin_cases v <;> decide

/-- Active vertex set $V_1 = V$ at the start of the first RDA iteration on `fig1Graph`. -/
@[expose, nolint defsWithUnderscore] def fig1Verts1 : Set (Fin 8) := Set.univ

lemma fig1Verts1_def : fig1Verts1 = (Set.univ : Set (Fin 8)) := by rfl

/-- Active vertex set $V_2 = V \setminus \{x\} = \{a, t, l, s, b, r, d\}$ at the start of the
second RDA iteration on `fig1Graph`. -/
@[expose, nolint defsWithUnderscore] def fig1Verts2 : Set (Fin 8) := {0, 1, 2, 3, 4, 5, 7}

lemma fig1Verts2_def : fig1Verts2 = ({0, 1, 2, 3, 4, 5, 7} : Set (Fin 8)) := by rfl

/-- Active vertex set $V_3 = V \setminus \{x, d\} = \{a, t, l, s, b, r\}$ at the start of the third
RDA iteration on `fig1Graph`. -/
@[expose, nolint defsWithUnderscore] def fig1Verts3 : Set (Fin 8) := {0, 1, 2, 3, 4, 5}

lemma fig1Verts3_def : fig1Verts3 = ({0, 1, 2, 3, 4, 5} : Set (Fin 8)) := by rfl

/-- Active vertex set $V_4 = V \setminus \{x, d, b, s\} = \{a, t, l, r\}$ at the start of the
fourth RDA iteration on `fig1Graph`. -/
@[expose, nolint defsWithUnderscore] def fig1Verts4 : Set (Fin 8) := {0, 1, 2, 5}

lemma fig1Verts4_def : fig1Verts4 = ({0, 1, 2, 5} : Set (Fin 8)) := by rfl

/-- Active vertex set $V_5 = \{a, t\}$ at the start of the fifth RDA iteration on `fig1Graph`. -/
@[expose, nolint defsWithUnderscore] def fig1Verts5 : Set (Fin 8) := {0, 1}

lemma fig1Verts5_def : fig1Verts5 = ({0, 1} : Set (Fin 8)) := by rfl

/-- First atom $\{x, r\} = \{5, 6\}$ extracted from `fig1Graph`. -/
@[expose, nolint defsWithUnderscore] def fig1Atom1 : Set (Fin 8) := {5, 6}

lemma fig1Atom1_def : fig1Atom1 = ({5, 6} : Set (Fin 8)) := by rfl

/-- Second atom $\{d, r, b\} = \{4, 5, 7\}$ extracted from `fig1Graph`. -/
@[expose, nolint defsWithUnderscore] def fig1Atom2 : Set (Fin 8) := {4, 5, 7}

lemma fig1Atom2_def : fig1Atom2 = ({4, 5, 7} : Set (Fin 8)) := by rfl

/-- Third atom $\{b, r, s, l\} = \{2, 3, 4, 5\}$ extracted from `fig1Graph`. -/
@[expose, nolint defsWithUnderscore] def fig1Atom3 : Set (Fin 8) := {2, 3, 4, 5}

lemma fig1Atom3_def : fig1Atom3 = ({2, 3, 4, 5} : Set (Fin 8)) := by rfl

/-- Fourth atom $\{r, t, l\} = \{1, 2, 5\}$ extracted from `fig1Graph`. -/
@[expose, nolint defsWithUnderscore] def fig1Atom4 : Set (Fin 8) := {1, 2, 5}

lemma fig1Atom4_def : fig1Atom4 = ({1, 2, 5} : Set (Fin 8)) := by rfl

/-- Fifth atom $\{a, t\} = \{0, 1\}$ extracted from `fig1Graph`. -/
@[expose, nolint defsWithUnderscore] def fig1Atom5 : Set (Fin 8) := {0, 1}

lemma fig1Atom5_def : fig1Atom5 = ({0, 1} : Set (Fin 8)) := by rfl

/-! #### Iteration 1 on `fig1Graph` -/

/-- In Iteration 1 on `fig1Graph`, vertex `x = 6` attains the minimum label of `fig1Alpha` on
`fig1Verts1`. -/
theorem fig1_iter1_argmin :
    (6 : Fin 8) ∈ fig1Verts1 ∧ ∀ w ∈ fig1Verts1, fig1Alpha 6 ≤ fig1Alpha w := by
  refine ⟨by simp [fig1Verts1_def], fun w _ ↦ ?_⟩
  fin_cases w <;> decide

/-- In Iteration 1 on `fig1Graph`, the closed neighborhood of `x = 6` equals `fig1Atom1 = {5, 6}`.
-/
theorem fig1_iter1_closedNeighborSet :
    fig1Graph.closedNeighborSet 6 = fig1Atom1 := by
  ext w; simp only [SimpleGraph.mem_closedNeighborSet, fig1Atom1_def]; fin_cases w <;> decide

private lemma isClique_fig1Atom1 : fig1Graph.IsClique fig1Atom1 := by
  intro u hu v hv; revert hu hv; simp only [fig1Atom1_def]; fin_cases u <;> fin_cases v <;> decide

/-- In Iteration 1 on `fig1Graph`, the monophonic convex hull of `fig1Graph.closedNeighborSet 6` is
`fig1Atom1 = {5, 6}`. -/
theorem fig1_iter1_convexHull :
    fig1Graph.monophonicHull (fig1Graph.closedNeighborSet 6) = fig1Atom1 := by
  rw [fig1_iter1_closedNeighborSet]
  exact monophonicHull_eq_self_of_isConvexSubgraph (IsClique.isConvexSubgraph isClique_fig1Atom1)

/-- In Iteration 1 on `fig1Graph`, updating the vertex set to `N_G[V \ H_1]` yields
`fig1Verts2 = {0, 1, 2, 3, 4, 5, 7}`. -/
theorem fig1_iter1_update :
    fig1Graph.setClosedNeighborSet fig1Atom1ᶜ = fig1Verts2 := by
  ext w
  simp only [SimpleGraph.mem_setClosedNeighborSet, Set.mem_compl_iff, fig1Atom1_def,
    fig1Verts2_def]
  fin_cases w <;> decide

/-! #### Iteration 2 on `fig1Graph` -/

/-- In Iteration 2 on `fig1Graph`, vertex `d = 7` attains the minimum label of `fig1Alpha` on
`fig1Verts2`. -/
theorem fig1_iter2_argmin :
    (7 : Fin 8) ∈ fig1Verts2 ∧ ∀ w ∈ fig1Verts2, fig1Alpha 7 ≤ fig1Alpha w := by
  refine ⟨by simp [fig1Verts2_def], fun w hw ↦ ?_⟩
  revert hw; simp only [fig1Verts2_def]; fin_cases w <;> decide

/-- In Iteration 2 on `fig1Graph`, the closed neighborhood of `d = 7` in
`fig1Graph.induce fig1Verts2` projects to `fig1Atom2 = {4, 5, 7}`. -/
theorem fig1_iter2_closedNeighborSet :
    Subtype.val '' (fig1Graph.induce fig1Verts2).closedNeighborSet
      ⟨7, by simp [fig1Verts2_def]⟩ = fig1Atom2 := by
  rw [image_closedNeighborSet_induce]
  ext w
  simp only [Set.mem_inter_iff, SimpleGraph.mem_closedNeighborSet, fig1Verts2_def, fig1Atom2_def]
  fin_cases w <;> decide

private lemma isClique_fig1Atom2 : fig1Graph.IsClique fig1Atom2 := by
  intro u hu v hv; revert hu hv; simp only [fig1Atom2_def]; fin_cases u <;> fin_cases v <;> decide

/-- In Iteration 2 on `fig1Graph`, the monophonic convex hull of the closed neighborhood of `d = 7`
in `fig1Graph.induce fig1Verts2` projects to `fig1Atom2 = {4, 5, 7}`. -/
theorem fig1_iter2_convexHull :
    Subtype.val '' (fig1Graph.induce fig1Verts2).monophonicHull
      ((fig1Graph.induce fig1Verts2).closedNeighborSet ⟨7, by simp [fig1Verts2_def]⟩) =
      fig1Atom2 := by
  let G₂ := fig1Graph.induce fig1Verts2
  let d₂ : fig1Verts2 := ⟨7, by simp [fig1Verts2_def]⟩
  have hcl : G₂.IsClique (G₂.closedNeighborSet d₂) := by
    intro a ha b hb hab
    have ha' : a.1 ∈ fig1Atom2 :=
      fig1_iter2_closedNeighborSet ▸ Set.mem_image_of_mem Subtype.val ha
    have hb' : b.1 ∈ fig1Atom2 :=
      fig1_iter2_closedNeighborSet ▸ Set.mem_image_of_mem Subtype.val hb
    exact isClique_fig1Atom2 ha' hb' (Subtype.coe_ne_coe.mpr hab)
  rw [monophonicHull_eq_self_of_isConvexSubgraph (IsClique.isConvexSubgraph hcl),
    fig1_iter2_closedNeighborSet]

/-- In Iteration 2 on `fig1Graph`, updating the active vertex set in `fig1Graph.induce fig1Verts2`
yields `fig1Verts3 = {0, 1, 2, 3, 4, 5}`. -/
theorem fig1_iter2_update :
    Subtype.val '' (fig1Graph.induce fig1Verts2).setClosedNeighborSet
      (Subtype.val ⁻¹' (fig1Verts2 \ fig1Atom2)) = fig1Verts3 := by
  rw [image_setClosedNeighborSet_induce_preimage]
  ext w
  simp only [Set.mem_inter_iff, SimpleGraph.mem_setClosedNeighborSet, Set.mem_sdiff,
    fig1Verts2_def, fig1Atom2_def, fig1Verts3_def]
  fin_cases w <;> decide

/-! #### Iteration 3 on `fig1Graph` -/

/-- In Iteration 3 on `fig1Graph`, vertex `b = 4` attains the minimum label of `fig1Alpha` on
`fig1Verts3`. -/
theorem fig1_iter3_argmin :
    (4 : Fin 8) ∈ fig1Verts3 ∧ ∀ w ∈ fig1Verts3, fig1Alpha 4 ≤ fig1Alpha w := by
  refine ⟨by simp [fig1Verts3_def], fun w hw ↦ ?_⟩
  revert hw; simp only [fig1Verts3_def]; fin_cases w <;> decide

/-- In Iteration 3 on `fig1Graph`, the closed neighborhood of `b = 4` in
`fig1Graph.induce fig1Verts3` projects to `{3, 4, 5}` (`{s, b, r}`). -/
theorem fig1_iter3_closedNeighborSet :
    Subtype.val '' (fig1Graph.induce fig1Verts3).closedNeighborSet
      ⟨4, by simp [fig1Verts3_def]⟩ = ({3, 4, 5} : Set (Fin 8)) := by
  rw [image_closedNeighborSet_induce]
  ext w
  simp only [Set.mem_inter_iff, SimpleGraph.mem_closedNeighborSet, fig1Verts3_def]
  fin_cases w <;> decide

/-- In Iteration 3 on `fig1Graph`, the monophonic convex hull of the closed neighborhood
`{3, 4, 5}` of `b = 4` in `fig1Graph.induce fig1Verts3` strictly expands `{3, 4, 5}` by absorbing
`l = 2` to form `fig1Atom3 = {2, 3, 4, 5}`. -/
theorem fig1_iter3_convexHull :
    Subtype.val '' (fig1Graph.induce fig1Verts3).monophonicHull
      ((fig1Graph.induce fig1Verts3).closedNeighborSet ⟨4, by simp [fig1Verts3_def]⟩) =
      fig1Atom3 := by
  let G₃ := fig1Graph.induce fig1Verts3
  let b₃ : fig1Verts3 := ⟨4, by simp [fig1Verts3_def]⟩
  let s₃ : fig1Verts3 := ⟨3, by simp [fig1Verts3_def]⟩
  let r₃ : fig1Verts3 := ⟨5, by simp [fig1Verts3_def]⟩
  let l₃ : fig1Verts3 := ⟨2, by simp [fig1Verts3_def]⟩
  let R₃ : Set fig1Verts3 := G₃.closedNeighborSet b₃
  let H₃ : Set fig1Verts3 := Subtype.val ⁻¹' fig1Atom3
  have hsR : s₃ ∈ R₃ :=
    (SimpleGraph.mem_closedNeighborSet G₃ b₃ s₃).mpr (Or.inr (by decide : fig1Graph.Adj 4 3))
  have hrR : r₃ ∈ R₃ :=
    (SimpleGraph.mem_closedNeighborSet G₃ b₃ r₃).mpr (Or.inr (by decide : fig1Graph.Adj 4 5))
  have hl_hull : l₃ ∈ G₃.monophonicHull R₃ :=
    mem_monophonicHull_of_adj_of_adj hsR hrR (by decide)
      (by decide : ¬ fig1Graph.Adj 3 5)
      (by decide : fig1Graph.Adj 3 2)
      (by decide : fig1Graph.Adj 2 5)
  have hH₃_eq : H₃ = insert l₃ R₃ := by
    ext ⟨w, hw⟩
    simp only [H₃, R₃, Set.mem_preimage, Set.mem_insert_iff, SimpleGraph.mem_closedNeighborSet,
      Subtype.ext_iff, l₃, b₃]
    change w ∈ fig1Atom3 ↔ w = 2 ∨ w = 4 ∨ fig1Graph.Adj 4 w
    revert hw
    simp only [fig1Verts3_def, fig1Atom3_def]
    fin_cases w <;> decide
  have hH₃_union : H₃ = Subtype.val ⁻¹' ({3, 4} : Set (Fin 8)) ∪
      Subtype.val ⁻¹' ({2, 5} : Set (Fin 8)) := by
    ext ⟨w, hw⟩
    change w ∈ fig1Atom3 ↔ w ∈ ({3, 4} : Set (Fin 8)) ∨ w ∈ ({2, 5} : Set (Fin 8))
    clear hw
    simp only [fig1Atom3_def]
    fin_cases w <;> decide
  have hH₃_conv : IsConvexSubgraph G₃ H₃ := by
    rw [hH₃_union]
    refine isConvexSubgraph_union_of_isClique_of_isAntiCompleteBetween ?_ ?_
    · intro ⟨u, hu⟩ huS ⟨v, hv⟩ hvS huv
      have hne : u ≠ v := fun h ↦ huv (Subtype.ext h)
      change u ∈ ({2, 5} : Set (Fin 8)) at huS
      change v ∈ ({2, 5} : Set (Fin 8)) at hvS
      change fig1Graph.Adj u v
      clear hu hv huv
      revert huS hvS hne; fin_cases u <;> fin_cases v <;> decide
    · intro ⟨u, hu⟩ huX ⟨v, hv⟩ hvC
      change u ∈ ({3, 4} : Set (Fin 8)) at huX
      change ¬ (v ∈ ({3, 4} : Set (Fin 8)) ∨ v ∈ ({2, 5} : Set (Fin 8))) at hvC
      change ¬ fig1Graph.Adj u v
      revert hu huX hv hvC
      simp only [fig1Verts3_def]
      fin_cases u <;> fin_cases v <;> decide
  have hHull_eq : G₃.monophonicHull R₃ = H₃ := by
    refine Set.Subset.antisymm (monophonicHull_min_of_isConvexSubgraph ?_ hH₃_conv) ?_
    · rw [hH₃_eq]; exact Set.subset_insert l₃ R₃
    · rw [hH₃_eq]; exact Set.insert_subset hl_hull (G₃.subset_monophonicHull R₃)
  rw [hHull_eq]
  ext w
  simp only [H₃, Set.mem_image, Set.mem_preimage, Subtype.exists, exists_and_left,
    fig1Atom3_def, fig1Verts3_def]
  fin_cases w <;> decide

/-- In Iteration 3 on `fig1Graph`, updating the active vertex set in `fig1Graph.induce fig1Verts3`
yields `fig1Verts4 = {0, 1, 2, 5}`. -/
theorem fig1_iter3_update :
    Subtype.val '' (fig1Graph.induce fig1Verts3).setClosedNeighborSet
      (Subtype.val ⁻¹' (fig1Verts3 \ fig1Atom3)) = fig1Verts4 := by
  rw [image_setClosedNeighborSet_induce_preimage]
  ext w
  simp only [Set.mem_inter_iff, SimpleGraph.mem_setClosedNeighborSet, Set.mem_sdiff,
    fig1Verts3_def, fig1Atom3_def, fig1Verts4_def]
  fin_cases w <;> decide

/-! #### Iteration 4 on `fig1Graph` -/

/-- In Iteration 4 on `fig1Graph`, vertex `r = 5` attains the minimum label of `fig1Alpha` on
`fig1Verts4`. -/
theorem fig1_iter4_argmin :
    (5 : Fin 8) ∈ fig1Verts4 ∧ ∀ w ∈ fig1Verts4, fig1Alpha 5 ≤ fig1Alpha w := by
  refine ⟨by simp [fig1Verts4_def], fun w hw ↦ ?_⟩
  revert hw; simp only [fig1Verts4_def]; fin_cases w <;> decide

/-- In Iteration 4 on `fig1Graph`, the closed neighborhood of `r = 5` in
`fig1Graph.induce fig1Verts4` projects to `fig1Atom4 = {1, 2, 5}`. -/
theorem fig1_iter4_closedNeighborSet :
    Subtype.val '' (fig1Graph.induce fig1Verts4).closedNeighborSet
      ⟨5, by simp [fig1Verts4_def]⟩ = fig1Atom4 := by
  rw [image_closedNeighborSet_induce]
  ext w
  simp only [Set.mem_inter_iff, SimpleGraph.mem_closedNeighborSet, fig1Verts4_def, fig1Atom4_def]
  fin_cases w <;> decide

private lemma isClique_fig1Atom4 : fig1Graph.IsClique fig1Atom4 := by
  intro u hu v hv; revert hu hv; simp only [fig1Atom4_def]; fin_cases u <;> fin_cases v <;> decide

/-- In Iteration 4 on `fig1Graph`, the monophonic convex hull of the closed neighborhood of `r = 5`
in `fig1Graph.induce fig1Verts4` projects to `fig1Atom4 = {1, 2, 5}`. -/
theorem fig1_iter4_convexHull :
    Subtype.val '' (fig1Graph.induce fig1Verts4).monophonicHull
      ((fig1Graph.induce fig1Verts4).closedNeighborSet ⟨5, by simp [fig1Verts4_def]⟩) =
      fig1Atom4 := by
  let G₄ := fig1Graph.induce fig1Verts4
  let r₄ : fig1Verts4 := ⟨5, by simp [fig1Verts4_def]⟩
  have hcl : G₄.IsClique (G₄.closedNeighborSet r₄) := by
    intro a ha b hb hab
    have ha' : a.1 ∈ fig1Atom4 :=
      fig1_iter4_closedNeighborSet ▸ Set.mem_image_of_mem Subtype.val ha
    have hb' : b.1 ∈ fig1Atom4 :=
      fig1_iter4_closedNeighborSet ▸ Set.mem_image_of_mem Subtype.val hb
    exact isClique_fig1Atom4 ha' hb' (Subtype.coe_ne_coe.mpr hab)
  rw [monophonicHull_eq_self_of_isConvexSubgraph (IsClique.isConvexSubgraph hcl),
    fig1_iter4_closedNeighborSet]

/-- In Iteration 4 on `fig1Graph`, updating the active vertex set in `fig1Graph.induce fig1Verts4`
yields `fig1Verts5 = {0, 1}`. -/
theorem fig1_iter4_update :
    Subtype.val '' (fig1Graph.induce fig1Verts4).setClosedNeighborSet
      (Subtype.val ⁻¹' (fig1Verts4 \ fig1Atom4)) = fig1Verts5 := by
  rw [image_setClosedNeighborSet_induce_preimage]
  ext w
  simp only [Set.mem_inter_iff, SimpleGraph.mem_setClosedNeighborSet, Set.mem_sdiff,
    fig1Verts4_def, fig1Atom4_def, fig1Verts5_def]
  fin_cases w <;> decide

/-! #### Iteration 5 on `fig1Graph` -/

/-- In Iteration 5 on `fig1Graph`, vertex `t = 1` attains the minimum label of `fig1Alpha` on
`fig1Verts5`. -/
theorem fig1_iter5_argmin :
    (1 : Fin 8) ∈ fig1Verts5 ∧ ∀ w ∈ fig1Verts5, fig1Alpha 1 ≤ fig1Alpha w := by
  refine ⟨by simp [fig1Verts5_def], fun w hw ↦ ?_⟩
  revert hw; simp only [fig1Verts5_def]; fin_cases w <;> decide

/-- In Iteration 5 on `fig1Graph`, the closed neighborhood of `t = 1` in
`fig1Graph.induce fig1Verts5` projects to `fig1Atom5 = {0, 1}`. -/
theorem fig1_iter5_closedNeighborSet :
    Subtype.val '' (fig1Graph.induce fig1Verts5).closedNeighborSet
      ⟨1, by simp [fig1Verts5_def]⟩ = fig1Atom5 := by
  rw [image_closedNeighborSet_induce]
  ext w
  simp only [Set.mem_inter_iff, SimpleGraph.mem_closedNeighborSet, fig1Verts5_def, fig1Atom5_def]
  fin_cases w <;> decide

private lemma isClique_fig1Atom5 : fig1Graph.IsClique fig1Atom5 := by
  intro u hu v hv; revert hu hv; simp only [fig1Atom5_def]; fin_cases u <;> fin_cases v <;> decide

/-- In Iteration 5 on `fig1Graph`, the monophonic convex hull of the closed neighborhood of `t = 1`
in `fig1Graph.induce fig1Verts5` projects to `fig1Atom5 = {0, 1}`. -/
theorem fig1_iter5_convexHull :
    Subtype.val '' (fig1Graph.induce fig1Verts5).monophonicHull
      ((fig1Graph.induce fig1Verts5).closedNeighborSet ⟨1, by simp [fig1Verts5_def]⟩) =
      fig1Atom5 := by
  let G₅ := fig1Graph.induce fig1Verts5
  let t₅ : fig1Verts5 := ⟨1, by simp [fig1Verts5_def]⟩
  have hcl : G₅.IsClique (G₅.closedNeighborSet t₅) := by
    intro a ha b hb hab
    have ha' : a.1 ∈ fig1Atom5 :=
      fig1_iter5_closedNeighborSet ▸ Set.mem_image_of_mem Subtype.val ha
    have hb' : b.1 ∈ fig1Atom5 :=
      fig1_iter5_closedNeighborSet ▸ Set.mem_image_of_mem Subtype.val hb
    exact isClique_fig1Atom5 ha' hb' (Subtype.coe_ne_coe.mpr hab)
  rw [monophonicHull_eq_self_of_isConvexSubgraph (IsClique.isConvexSubgraph hcl),
    fig1_iter5_closedNeighborSet]

/-- In Iteration 5 on `fig1Graph`, updating the active vertex set in `fig1Graph.induce fig1Verts5`
yields the empty set `∅`, terminating the RDA algorithm. -/
theorem fig1_iter5_update :
    Subtype.val '' (fig1Graph.induce fig1Verts5).setClosedNeighborSet
      (Subtype.val ⁻¹' (fig1Verts5 \ fig1Atom5)) = ∅ := by
  rw [image_setClosedNeighborSet_induce_preimage]
  ext w
  simp only [Set.mem_inter_iff, SimpleGraph.mem_setClosedNeighborSet, Set.mem_sdiff,
    fig1Verts5_def, fig1Atom5_def, Set.mem_empty_iff_false]
  fin_cases w <;> decide

end EightVertexExample

end Papers.arxiv_2602_19189
