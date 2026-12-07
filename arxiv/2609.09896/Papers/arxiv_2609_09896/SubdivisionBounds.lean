module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vidya S, Prasanna Poojary, Bilal Ahmad
   Rather, Vadiraja Bhatta G R, "Metric Bases of Barycentric and Matching Subdivisions of
   Zero-Divisor Graphs", arXiv:2609.09896 (v1), https://arxiv.org/abs/2609.09896v1. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_09896.SubdivisionSetup

import PaperLib.Combinatorics.VertexSpan.Metric
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Logic.Equiv.Fintype

/-!
# Metric Dimension Lower Bounds for $M$-Subdivisions of $\Gamma(\mathbb{Z}_{pq})$

Formalizes the general-$M$ partition lemmas, twin/invisible-set bounds, and unconditional metric
dimension lower bounds of Section 3 of *Metric Bases of Barycentric and Matching Subdivisions of
Zero-Divisor Graphs* (`arXiv:2609.09896v1`) under standard Lean axioms:

1. **Cluster-and-twin counting lower bound on `(K_{a, b})_M`**: for `1 ≤ a`, `1 ≤ b`, and
   `M ⊆ E(K_{a, b})` with `|M| < a`, every resolving set has size at least `a + b - |M| - 2`
   (`sub_ncard_sub_two_le_metricDim_subdivideEdges_completeBipartiteGraph`).
2. **Section 3 general-`M` lemmas and lower bounds on `Γ(ℤ/(pq)ℤ)`**: `lemma_null_count_p3`,
   `lemma_3_1`, `cor_sp_outside`, `ncard_zdgInvisibleSet_ge`, `lemma_3_2`, `lemma_3_3_of_subset`,
   `lemma_3_3`, `lemma_3_4_unique`, `thm_p3_lower`, `lemma_null_count_p2`, and `theorem_3_2`.

## Main declarations

* `Papers.arxiv_2609_09896.sub_ncard_sub_two_le_card_of_isMetricGenerator_subdivideEdges`,
  `sub_ncard_sub_two_le_metricDim_subdivideEdges_completeBipartiteGraph`,
  `le_metricDim_subdivideEdges_completeBipartiteGraph_of_ncard_eq_sub_two`,
  `sub_one_le_metricDim_subdivideEdges_completeBipartiteGraph_of_ncard_eq_sub_one`.
* `Papers.arxiv_2609_09896.lemma_null_count_p3`, `lemma_3_1`, `cor_sp_outside`,
  `ncard_zdgInvisibleSet_ge`, `lemma_3_2`, `lemma_3_3_of_subset`, `lemma_3_3`,
  `lemma_3_4_unique`, `thm_p3_lower`, `lemma_null_count_p2`, `theorem_3_2`.

## Source correspondence

* `zero_divisor_subdivision_metric_dimension_v3.tex`
  (`arXiv:2609.09896v1`, Section 3, L353–515):
  * `\label{lemma-null-count-p3}`: `lemma_null_count_p3`.
  * `\label{lemma3.1}`: `lemma_3_1`.
  * `\label{cor-sp-outside}`: `cor_sp_outside`.
  * `\label{lemma-3.2}`: `lemma_3_2`, `ncard_zdgInvisibleSet_ge`.
  * `\label{lemma-3.3}`: `lemma_3_3`, `lemma_3_3_of_subset`.
  * `\label{lemma-3.4}` (second assertion on unique sets): `lemma_3_4_unique`.
  * `\label{thm-p3-lower}`: `thm_p3_lower`.
  * `\label{lemma-null-count-p2}`: `lemma_null_count_p2`.
  * `\label{theorem-3.2}`: `theorem_3_2`.

## Formalization Notes

* In Section 3 (`\label{lemma-3.4}` and `\label{coro-3.2}`, L440–459), the first assertion of
  `lemma-3.4` (that each good set distinguishes at most one vertex of `S_1`) and `coro-3.2` do not
  hold unconditionally; `lemma_3_4_unique` formalizes the valid second assertion on unique sets,
  while `thm_p3_lower` and `theorem_3_2` are proved unconditionally via
  `sub_ncard_sub_two_le_metricDim_subdivideEdges_completeBipartiteGraph`.
-/

public section

namespace Papers.arxiv_2609_09896

open SimpleGraph

/-! ### 1. Cluster-and-Twin Counting Lower Bound on `(K_{a, b})_M` (`|M| < a`) -/

section CountingLowerBound

private lemma card_le_card_connectedComponent_add_edgeSet_ncard {V : Type*} [Fintype V]
    (H : SimpleGraph V) :
    Fintype.card V ≤ Nat.card H.ConnectedComponent + H.edgeSet.ncard := by
  classical
  have hfin : Finite H.ConnectedComponent := Finite.of_surjective _ Quot.mk_surjective
  let _ : Fintype H.ConnectedComponent := Fintype.ofFinite _
  calc Fintype.card V = Nat.card V := Nat.card_eq_fintype_card.symm
    _ = ∑ c : H.ConnectedComponent, c.supp.ncard := H.sum_connectedComponent_ncard_supp.symm
    _ ≤ ∑ c : H.ConnectedComponent, (c.toSimpleGraph.edgeSet.ncard + 1) :=
        Finset.sum_le_sum fun c _ ↦ by
          have hc := c.connected_toSimpleGraph.card_vert_le_card_edgeSet_add_one
          rwa [Nat.card_coe_set_eq, ← c.ncard_supp] at hc
    _ = H.edgeSet.ncard + Nat.card H.ConnectedComponent := by
        rw [Finset.sum_add_distrib, H.sum_connectedComponent_ncard_edgeSet,
          Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one, Nat.card_eq_fintype_card]
    _ = Nat.card H.ConnectedComponent + H.edgeSet.ncard := Nat.add_comm _ _

private lemma subdivideEdges_dist_eq_two_of_common_neighbor {V : Type*} {G : SimpleGraph V}
    {M : Set (Sym2 V)} {x y z : V ⊕ M} (hne : x ≠ y)
    (hnadj : ¬ (G.subdivideEdges M).Adj x y)
    (hxz : (G.subdivideEdges M).Adj x z) (hzy : (G.subdivideEdges M).Adj z y) :
    (G.subdivideEdges M).dist x y = 2 := by
  have hle : (G.subdivideEdges M).dist x y ≤ 2 := dist_le (Walk.cons hxz (Walk.cons hzy .nil))
  have hlt := (hxz.reachable.trans hzy.reachable).one_lt_dist_of_ne_of_not_adj hne hnadj
  omega

private lemma not_mem_edge_of_not_mem_supp {a b : ℕ} {M : Set (Sym2 (Fin a ⊕ Fin b))}
    {K : (fromEdgeSet M).ConnectedComponent} {i : Fin a} {j : Fin b}
    (hi : (.inl i : Fin a ⊕ Fin b) ∈ K.supp) (hj : (.inr j : Fin a ⊕ Fin b) ∉ K.supp) :
    s(.inl i, .inr j) ∉ M := fun hij ↦
  hj (K.mem_supp_of_adj_mem_supp hi ((fromEdgeSet_adj ..).mpr ⟨hij, Sum.inl_ne_inr⟩))

private lemma not_mem_edge_of_not_mem_supp' {a b : ℕ} {M : Set (Sym2 (Fin a ⊕ Fin b))}
    {K : (fromEdgeSet M).ConnectedComponent} {i : Fin a} {j : Fin b}
    (hj : (.inr j : Fin a ⊕ Fin b) ∈ K.supp) (hi : (.inl i : Fin a ⊕ Fin b) ∉ K.supp) :
    s(.inl i, .inr j) ∉ M := fun hij ↦
  hi (K.mem_supp_of_adj_mem_supp hj
    ((fromEdgeSet_adj ..).mpr ⟨by simpa only [Sym2.eq_swap] using hij, Sum.inr_ne_inl⟩))

private lemma exists_left_and_right_in_supp_of_nontrivial {a b : ℕ}
    {M : Set (Sym2 (Fin a ⊕ Fin b))} (hM : M ⊆ (completeBipartiteGraph (Fin a) (Fin b)).edgeSet)
    {K : (fromEdgeSet M).ConnectedComponent}
    (hK : ∃ v ∈ K.supp, ∃ w : Fin a ⊕ Fin b, (fromEdgeSet M).Adj v w) :
    (∃ i : Fin a, (.inl i : Fin a ⊕ Fin b) ∈ K.supp) ∧
      (∃ j : Fin b, (.inr j : Fin a ⊕ Fin b) ∈ K.supp) := by
  obtain ⟨v, hvK, w, hvw⟩ := hK; have hwK := K.mem_supp_of_adj_mem_supp hvK hvw
  obtain ⟨i, j, heq⟩ :=
    eq_inl_inr_of_mem_completeBipartite_edgeSet (hM ((fromEdgeSet_adj ..).mp hvw).1)
  rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨⟨i, hvK⟩, ⟨j, hwK⟩⟩
  · exact ⟨⟨i, hwK⟩, ⟨j, hvK⟩⟩

private noncomputable def clusterVerts {a b : ℕ} (M : Set (Sym2 (Fin a ⊕ Fin b)))
    (K : (fromEdgeSet M).ConnectedComponent) : Finset ((Fin a ⊕ Fin b) ⊕ M) := by
  classical
  exact ((Finset.univ.filter fun v ↦ v ∈ K.supp).image Sum.inl) ∪
    ((Finset.univ.filter fun e : M ↦ ∃ v ∈ e.1, v ∈ K.supp).image Sum.inr)

private lemma clusterVerts_disjoint_of_ne {a b : ℕ} {M : Set (Sym2 (Fin a ⊕ Fin b))}
    {K₁ K₂ : (fromEdgeSet M).ConnectedComponent} (hK : K₁ ≠ K₂) :
    Disjoint (clusterVerts M K₁) (clusterVerts M K₂) := by
  classical
  rw [Finset.disjoint_left]; intro x hx₁ hx₂
  simp only [clusterVerts, Finset.mem_union, Finset.mem_image, Finset.mem_filter,
    Finset.mem_univ, true_and] at hx₁ hx₂
  rcases hx₁ with ⟨v₁, hv₁, rfl⟩ | ⟨e₁, ⟨v₁, hv₁e, hv₁K⟩, rfl⟩ <;>
    rcases hx₂ with ⟨v₂, hv₂, hEq⟩ | ⟨e₂, ⟨v₂, hv₂e, hv₂K⟩, hEq⟩
  · cases Sum.inl.inj hEq; exact hK (ConnectedComponent.eq_of_common_vertex hv₁ hv₂)
  · exact Sum.inl_ne_inr hEq.symm
  · exact Sum.inr_ne_inl hEq.symm
  · cases Sum.inr.inj hEq; by_cases hv : v₁ = v₂
    · subst hv; exact hK (ConnectedComponent.eq_of_common_vertex hv₁K hv₂K)
    · have hadj : (fromEdgeSet M).Adj v₁ v₂ := by
        rw [fromEdgeSet_adj]; refine ⟨?_, hv⟩
        rcases e₁ with ⟨s₁, hs₁⟩; dsimp only at hv₁e hv₂e
        induction s₁ using Sym2.ind with | _ a₁ b₁ =>
          rcases Sym2.mem_iff.mp hv₁e with rfl | rfl <;>
            rcases Sym2.mem_iff.mp hv₂e with rfl | rfl <;>
            first | exact (hv rfl).elim | exact hs₁ | exact (by simpa only [Sym2.eq_swap] using hs₁)
      exact hK (ConnectedComponent.eq_of_common_vertex
        (K₁.mem_supp_of_adj_mem_supp hv₁K hadj) hv₂K)

private lemma not_mem_supp_of_inl {a b : ℕ} {M : Set (Sym2 (Fin a ⊕ Fin b))}
    {K : (fromEdgeSet M).ConnectedComponent} {v : Fin a ⊕ Fin b}
    (hv : (.inl v : (Fin a ⊕ Fin b) ⊕ M) ∉ clusterVerts M K) : v ∉ K.supp := by
  classical
  intro hvK; exact hv (Finset.mem_union_left _ (Finset.mem_image.mpr
    ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvK⟩, rfl⟩))

private lemma not_mem_supp_of_inr {a b : ℕ} {M : Set (Sym2 (Fin a ⊕ Fin b))}
    {K : (fromEdgeSet M).ConnectedComponent} {e : M}
    (he : (.inr e : (Fin a ⊕ Fin b) ⊕ M) ∉ clusterVerts M K) {v : Fin a ⊕ Fin b} (hv : v ∈ e.1) :
    v ∉ K.supp := by
  classical
  intro hvK; exact he (Finset.mem_union_right _ (Finset.mem_image.mpr
    ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, v, hv, hvK⟩, rfl⟩))

private lemma dist_inl_inl_eq_of_cond {a b : ℕ} {M : Set (Sym2 (Fin a ⊕ Fin b))}
    (hM : M ⊆ (completeBipartiteGraph (Fin a) (Fin b)).edgeSet) {i : Fin a}
    {w : (Fin a ⊕ Fin b) ⊕ M}
    (hw_ne : w ≠ .inl (.inl i))
    (hw_right : ∀ j' : Fin b, w = .inl (.inr j') → s(.inl i, .inr j') ∉ M)
    (hw_sub : ∀ e : M, w = .inr e → ∀ i' : Fin a, ∀ j' : Fin b,
      e.1 = s(.inl i', .inr j') → i' ≠ i ∧ s(.inl i, .inr j') ∉ M)
    (hw_left : ∀ i' : Fin a, w = .inl (.inl i') →
      ∃ j_star : Fin b, s(.inl i', .inr j_star) ∉ M ∧ s(.inl i, .inr j_star) ∉ M) :
    ((completeBipartiteGraph (Fin a) (Fin b)).subdivideEdges M).dist w (.inl (.inl i)) =
      match w with | .inl (.inl _) => 2 | .inl (.inr _) => 1 | .inr _ => 2 := by
  rcases w with (i' | j') | e
  · obtain ⟨j_star, hj1, hj2⟩ := hw_left i' rfl
    exact subdivideEdges_dist_eq_two_of_common_neighbor (z := .inl (.inr j_star)) hw_ne
      (by simp) (by rw [subdivideEdges_adj_inl_inl]; exact ⟨by simp, hj1⟩)
      (by rw [subdivideEdges_adj_inl_inl]; exact ⟨by simp, by simpa only [Sym2.eq_swap] using hj2⟩)
  · exact dist_eq_one_iff_adj.mpr (by
      rw [subdivideEdges_adj_inl_inl]
      exact ⟨by simp, by simpa only [Sym2.eq_swap] using hw_right j' rfl⟩)
  · obtain ⟨i', j', heq⟩ := eq_inl_inr_of_mem_completeBipartite_edgeSet (hM e.2)
    obtain ⟨hi', hno⟩ := hw_sub e rfl i' j' heq
    refine subdivideEdges_dist_eq_two_of_common_neighbor (z := .inl (.inr j')) Sum.inr_ne_inl ?_
      (by rw [subdivideEdges_adj_inr_inl]; exact ⟨hM e.2, by rw [heq]; simp⟩)
      (by rw [subdivideEdges_adj_inl_inl]; exact ⟨by simp, by simpa only [Sym2.eq_swap] using hno⟩)
    rw [subdivideEdges_adj_inr_inl]; rintro ⟨_, hmem⟩; rw [heq, Sym2.mem_iff] at hmem
    rcases hmem with h | h
    · exact hi' (Sum.inl.inj h).symm
    · exact Sum.inl_ne_inr h

private lemma dist_inl_inr_eq_of_cond {a b : ℕ} {M : Set (Sym2 (Fin a ⊕ Fin b))}
    (hM : M ⊆ (completeBipartiteGraph (Fin a) (Fin b)).edgeSet) {j : Fin b}
    {w : (Fin a ⊕ Fin b) ⊕ M}
    (hw_ne : w ≠ .inl (.inr j))
    (hw_left : ∀ i' : Fin a, w = .inl (.inl i') → s(.inl i', .inr j) ∉ M)
    (hw_sub : ∀ e : M, w = .inr e → ∀ i' : Fin a, ∀ j' : Fin b,
      e.1 = s(.inl i', .inr j') → j' ≠ j ∧ s(.inl i', .inr j) ∉ M)
    (hw_right : ∀ j' : Fin b, w = .inl (.inr j') →
      ∃ i_star : Fin a, s(.inl i_star, .inr j') ∉ M ∧ s(.inl i_star, .inr j) ∉ M) :
    ((completeBipartiteGraph (Fin a) (Fin b)).subdivideEdges M).dist w (.inl (.inr j)) =
      match w with | .inl (.inl _) => 1 | .inl (.inr _) => 2 | .inr _ => 2 := by
  rcases w with (i' | j') | e
  · exact dist_eq_one_iff_adj.mpr (by
      rw [subdivideEdges_adj_inl_inl]; exact ⟨by simp, hw_left i' rfl⟩)
  · obtain ⟨i_star, hi1, hi2⟩ := hw_right j' rfl
    exact subdivideEdges_dist_eq_two_of_common_neighbor (z := .inl (.inl i_star)) hw_ne
      (by simp)
      (by rw [subdivideEdges_adj_inl_inl]; exact ⟨by simp, by simpa only [Sym2.eq_swap] using hi1⟩)
      (by rw [subdivideEdges_adj_inl_inl]; exact ⟨by simp, hi2⟩)
  · obtain ⟨i', j', heq⟩ := eq_inl_inr_of_mem_completeBipartite_edgeSet (hM e.2)
    obtain ⟨hj', hno⟩ := hw_sub e rfl i' j' heq
    refine subdivideEdges_dist_eq_two_of_common_neighbor (z := .inl (.inl i')) Sum.inr_ne_inl ?_
      (by rw [subdivideEdges_adj_inr_inl]; exact ⟨hM e.2, by rw [heq]; simp⟩)
      (by rw [subdivideEdges_adj_inl_inl]; exact ⟨by simp, hno⟩)
    rw [subdivideEdges_adj_inr_inl]; rintro ⟨_, hmem⟩; rw [heq, Sym2.mem_iff] at hmem
    rcases hmem with h | h
    · exact Sum.inr_ne_inl h
    · exact hj' (Sum.inr.inj h).symm

private lemma dist_cluster_left {a b : ℕ} {M : Set (Sym2 (Fin a ⊕ Fin b))}
    (hM : M ⊆ (completeBipartiteGraph (Fin a) (Fin b)).edgeSet)
    {K : (fromEdgeSet M).ConnectedComponent} {i₀ : Fin a}
    (hi₀ : (.inl i₀ : Fin a ⊕ Fin b) ∈ K.supp) {w : (Fin a ⊕ Fin b) ⊕ M}
    (hw : w ∉ clusterVerts M K)
    (hleft : ∀ i' : Fin a, w = .inl (.inl i') →
      ∃ j_star : Fin b, s(.inl i', .inr j_star) ∉ M ∧ s(.inl i₀, .inr j_star) ∉ M) :
    ((completeBipartiteGraph (Fin a) (Fin b)).subdivideEdges M).dist w (.inl (.inl i₀)) =
      match w with | .inl (.inl _) => 2 | .inl (.inr _) => 1 | .inr _ => 2 :=
  dist_inl_inl_eq_of_cond hM (fun h ↦ not_mem_supp_of_inl (h ▸ hw) hi₀)
    (by rintro j' rfl; exact not_mem_edge_of_not_mem_supp hi₀ (not_mem_supp_of_inl hw))
    (by rintro e rfl i' j' heq; exact ⟨fun h ↦ not_mem_supp_of_inr hw (by rw [heq]; simp) (h ▸ hi₀),
      not_mem_edge_of_not_mem_supp hi₀ (not_mem_supp_of_inr hw (by rw [heq]; simp))⟩)
    hleft

/-- Every finite resolving set `W` of `(K_{a, b})_M` with `a, b ≥ 1`, `M ⊆ E(K_{a, b})`, and
`M.ncard < a` satisfies `a + b - M.ncard - 2 ≤ W.card`. -/
theorem sub_ncard_sub_two_le_card_of_isMetricGenerator_subdivideEdges {a b : ℕ}
    (ha : 1 ≤ a) (hb : 1 ≤ b) {M : Set (Sym2 (Fin a ⊕ Fin b))}
    (hM : M ⊆ (completeBipartiteGraph (Fin a) (Fin b)).edgeSet) (hMa : M.ncard < a)
    {W : Finset ((Fin a ⊕ Fin b) ⊕ M)}
    (hW : ((completeBipartiteGraph (Fin a) (Fin b)).subdivideEdges M).IsMetricGenerator
      (W : Set ((Fin a ⊕ Fin b) ⊕ M))) :
    a + b - M.ncard - 2 ≤ W.card := by
  classical
  by_cases hM0 : M.ncard = 0
  · have hMempty : M = ∅ := (Set.ncard_eq_zero (Set.toFinite M)).mp hM0
    subst hMempty; rw [hM0, Nat.sub_zero]
    by_cases hab : 3 ≤ a + b
    · let eEmpty :
          ((completeBipartiteGraph (Fin a) (Fin b)).subdivideEdges
            (∅ : Set (Sym2 (Fin a ⊕ Fin b)))) ≃g completeBipartiteGraph (Fin a) (Fin b) :=
        { toEquiv := Equiv.sumEmpty _ _
          map_rel_iff' := by
            rintro (u | e) (v | e')
            exacts [by simp, e'.2.elim, e.2.elim, e.2.elim] }
      have hdim := eEmpty.metricDim_eq; have hcard := metricDim_completeBipartiteGraph ha hb hab
      have hle := metricDim_le_of_isMetricGenerator hW; omega
    · omega
  · have hMpos : 1 ≤ M.ncard := Nat.pos_of_ne_zero hM0
    let H := fromEdgeSet M
    let freeVerts : Finset (Fin a ⊕ Fin b) := Finset.univ.filter fun v ↦ ¬ ∃ w, H.Adj v w
    have hfin : Finite H.ConnectedComponent := Finite.of_surjective _ Quot.mk_surjective
    let _ : Fintype H.ConnectedComponent := Fintype.ofFinite _
    let trivialComps := Finset.univ.filter fun K : H.ConnectedComponent ↦
      ∀ v ∈ K.supp, ¬ ∃ w, H.Adj v w
    let nontrivialComps := Finset.univ.filter fun K : H.ConnectedComponent ↦
      ∃ v ∈ K.supp, ∃ w, H.Adj v w
    have hcomp_card :
        Nat.card H.ConnectedComponent = trivialComps.card + nontrivialComps.card := by
      have hunion : trivialComps ∪ nontrivialComps = Finset.univ := by
        ext K; simp only [trivialComps, nontrivialComps, Finset.mem_union, Finset.mem_filter,
          Finset.mem_univ, true_and, iff_true]
        by_cases h : ∃ v ∈ K.supp, ∃ w, H.Adj v w
        · exact Or.inr h
        · exact Or.inl fun v hv ⟨w, hw⟩ ↦ h ⟨v, hv, w, hw⟩
      rw [Nat.card_eq_fintype_card, ← Finset.card_univ, ← hunion,
        Finset.card_union_of_disjoint
          (Finset.disjoint_filter.mpr fun _ _ h1 ⟨_, hv, hw⟩ ↦ h1 _ hv hw)]
    have htriv_le : trivialComps.card ≤ freeVerts.card :=
      Finset.card_le_card_of_injOn (fun K ↦ K.exists_rep.choose)
        (fun K hK ↦ Finset.mem_coe.mpr (Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, (Finset.mem_filter.mp hK).2 _ K.exists_rep.choose_spec⟩))
        (fun K₁ _ K₂ _ heq ↦ by
          dsimp only at heq
          exact ConnectedComponent.eq_of_common_vertex K₁.exists_rep.choose_spec
            (heq ▸ K₂.exists_rep.choose_spec))
    have hfree_eq : freeLeftVerts a b M ∪ freeRightVerts a b M = freeVerts.image Sum.inl := by
      ext x; simp only [Finset.mem_union, mem_freeLeftVerts, mem_freeRightVerts, Finset.mem_image,
        Finset.mem_filter, Finset.mem_univ, true_and, freeVerts]; constructor
      · rintro (⟨i, rfl, hi⟩ | ⟨j, rfl, hj⟩)
        · refine ⟨.inl i, fun ⟨w, hw⟩ ↦ ?_, rfl⟩
          obtain ⟨i', j', heq⟩ :=
            eq_inl_inr_of_mem_completeBipartite_edgeSet (hM ((fromEdgeSet_adj ..).mp hw).1)
          rcases Sym2.eq_iff.mp heq with ⟨h1, rfl⟩ | ⟨h1, _⟩
          · cases Sum.inl.inj h1
            exact not_mem_row_of_rowSubdivCount_eq_zero hi j' ((fromEdgeSet_adj ..).mp hw).1
          · exact Sum.inl_ne_inr h1
        · refine ⟨.inr j, fun ⟨w, hw⟩ ↦ ?_, rfl⟩
          obtain ⟨i', j', heq⟩ :=
            eq_inl_inr_of_mem_completeBipartite_edgeSet (hM ((fromEdgeSet_adj ..).mp hw).1)
          rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨h1, rfl⟩
          · exact Sum.inr_ne_inl h1
          · cases Sum.inr.inj h1
            exact hj i' (by simpa only [Sym2.eq_swap] using ((fromEdgeSet_adj ..).mp hw).1)
      · rintro ⟨i | j, hno, rfl⟩
        · refine Or.inl ⟨i, rfl, ?_⟩
          rw [rowSubdivCount_def]
          exact Finset.card_eq_zero.mpr (Finset.eq_empty_iff_forall_notMem.mpr
            fun j hj ↦ hno ⟨.inr j, (fromEdgeSet_adj ..).mpr
              ⟨mem_rowEdges.mp hj, Sum.inl_ne_inr⟩⟩)
        · exact Or.inr ⟨j, rfl, fun i hij ↦ hno ⟨.inl i, (fromEdgeSet_adj ..).mpr
            ⟨by simpa only [Sym2.eq_swap] using hij, Sum.inr_ne_inl⟩⟩⟩
    have hdisj_LR : Disjoint (freeLeftVerts a b M) (freeRightVerts a b M) :=
      (disjoint_leftVerts_rightVerts a b M).mono
        (freeLeftVerts_subset_leftVerts a b M) (freeRightVerts_subset_rightVerts a b M)
    have hfree_card :
        (freeLeftVerts a b M).card + (freeRightVerts a b M).card = freeVerts.card := by
      rw [← Finset.card_union_of_disjoint hdisj_LR, hfree_eq,
        Finset.card_image_of_injective _ Sum.inl_injective]
    have hgraph_ineq : a + b ≤ Nat.card H.ConnectedComponent + M.ncard := by
      have hle := card_le_card_connectedComponent_add_edgeSet_ncard H
      have hedge : H.edgeSet.ncard ≤ M.ncard := Set.ncard_le_ncard (fun e he ↦ by
        induction e using Sym2.ind with | _ u v => exact ((fromEdgeSet_adj ..).mp he).1)
        (Set.toFinite M)
      rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin] at hle; omega
    have hqFree_pos : 1 ≤ (freeLeftVerts a b M).card := by
      have hrow := add_goodRowCount_le_nullRowCount_add_ncard hM; rw [card_freeLeftVerts]; omega
    have hc_pos : 1 ≤ nontrivialComps.card := by
      obtain ⟨e, he⟩ := (Set.ncard_pos (Set.toFinite M)).mp hMpos
      obtain ⟨i, j, heq⟩ := eq_inl_inr_of_mem_completeBipartite_edgeSet (hM he)
      exact Finset.card_pos.mpr ⟨H.connectedComponentMk (.inl i), Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, .inl i, rfl, .inr j,
          (fromEdgeSet_adj ..).mpr ⟨heq ▸ he, Sum.inl_ne_inr⟩⟩⟩
    have hC_disj_free : ∀ K ∈ nontrivialComps,
        Disjoint (clusterVerts M K) (freeLeftVerts a b M ∪ freeRightVerts a b M) := by
      intro K hK; rw [hfree_eq, Finset.disjoint_left]; intro x hxC hxF
      obtain ⟨v, hvF, rfl⟩ := Finset.mem_image.mp hxF
      have hno : ¬ ∃ w, H.Adj v w := (Finset.mem_filter.mp hvF).2
      simp only [clusterVerts, Finset.mem_union, Finset.mem_image, Finset.mem_filter,
        Finset.mem_univ, true_and] at hxC
      rcases hxC with ⟨v', hvK, hEq⟩ | ⟨_, _, hEq⟩
      · cases Sum.inl.inj hEq; obtain ⟨u, huK, w, huw⟩ := (Finset.mem_filter.mp hK).2
        obtain ⟨p⟩ := ConnectedComponent.eq.mp (hvK.trans huK.symm)
        cases p with | nil => exact hno ⟨w, huw⟩ | cons hadj _ => exact hno ⟨_, hadj⟩
      · exact Sum.inr_ne_inl hEq
    have hL_ge : (freeLeftVerts a b M).card - 1 ≤ (W ∩ freeLeftVerts a b M).card :=
      card_sub_one_le_card_inter_of_isFalseTwin hW fun _ _ hx hy hxy ↦
        isFalseTwin_subdivideEdges_completeBipartiteGraph_of_mem_freeLeftVerts hx hy hxy
    have hR_ge : (freeRightVerts a b M).card - 1 ≤ (W ∩ freeRightVerts a b M).card :=
      card_sub_one_le_card_inter_of_isFalseTwin hW fun _ _ hx hy hxy ↦
        isFalseTwin_subdivideEdges_completeBipartiteGraph_of_mem_freeRightVerts hx hy hxy
    have hconnGM := connected_subdivideEdges_completeBipartiteGraph ha hb hM
    rw [hconnGM.isMetricGenerator_iff_dist] at hW
    have hmiss_at_most_one : ∀ K₁ ∈ nontrivialComps, ∀ K₂ ∈ nontrivialComps, K₁ ≠ K₂ →
        Disjoint W (clusterVerts M K₁) → Disjoint W (clusterVerts M K₂) → False :=
      fun K₁ hK₁ K₂ hK₂ hne hW1 hW2 ↦ by
        obtain ⟨⟨i₁, hi₁⟩, ⟨j₁, hj₁⟩⟩ :=
          exists_left_and_right_in_supp_of_nontrivial hM (Finset.mem_filter.mp hK₁).2
        obtain ⟨⟨i₂, hi₂⟩, ⟨j₂, hj₂⟩⟩ :=
          exists_left_and_right_in_supp_of_nontrivial hM (Finset.mem_filter.mp hK₂).2
        have hi12 : i₁ ≠ i₂ := fun h ↦ hne (ConnectedComponent.eq_of_common_vertex hi₁ (h ▸ hi₂))
        obtain ⟨w, hwW, hdiff⟩ := hW (show (.inl (.inl i₁) : (Fin a ⊕ Fin b) ⊕ M) ≠ .inl (.inl i₂)
          from fun h ↦ hi12 (Sum.inl.inj (Sum.inl.inj h)))
        have hw1 := Finset.disjoint_left.mp hW1 hwW; have hw2 := Finset.disjoint_left.mp hW2 hwW
        have hd1 := dist_cluster_left hM hi₁ hw1 fun i' hi' ↦
          ⟨j₂, not_mem_edge_of_not_mem_supp' hj₂ (not_mem_supp_of_inl (hi' ▸ hw2)),
            not_mem_edge_of_not_mem_supp' hj₂ fun h ↦
              hne (ConnectedComponent.eq_of_common_vertex hi₁ h)⟩
        have hd2 := dist_cluster_left hM hi₂ hw2 fun i' hi' ↦
          ⟨j₁, not_mem_edge_of_not_mem_supp' hj₁ (not_mem_supp_of_inl (hi' ▸ hw1)),
            not_mem_edge_of_not_mem_supp' hj₁ fun h ↦
              hne (ConnectedComponent.eq_of_common_vertex h hi₂)⟩
        exact hdiff (hd1.trans hd2.symm)
    let hitComps := nontrivialComps.filter fun K ↦ ¬ Disjoint W (clusterVerts M K)
    have hhit_card : nontrivialComps.card - 1 ≤ hitComps.card := by
      have hmiss_le : (nontrivialComps \ hitComps).card ≤ 1 := Finset.card_le_one.mpr
        fun K₁ h₁ K₂ h₂ ↦ by_contra fun hne ↦ by
          rw [Finset.mem_sdiff] at h₁ h₂
          have hd : ∀ K ∈ nontrivialComps \ hitComps, Disjoint W (clusterVerts M K) :=
            fun K hK ↦ by
              have h2 := (Finset.mem_sdiff.mp hK).2
              simp only [hitComps, Finset.mem_filter, (Finset.mem_sdiff.mp hK).1, true_and,
                not_not] at h2; exact h2
          exact hmiss_at_most_one K₁ h₁.1 K₂ h₂.1 hne
            (hd K₁ (Finset.mem_sdiff.mpr h₁)) (hd K₂ (Finset.mem_sdiff.mpr h₂))
      have hpart := Finset.card_inter_add_card_sdiff nontrivialComps hitComps
      have hinter : nontrivialComps ∩ hitComps = hitComps :=
        Finset.inter_eq_right.mpr (Finset.filter_subset _ _)
      rw [hinter] at hpart; omega
    have hW_hit_ge : hitComps.card ≤ (W ∩ hitComps.biUnion (clusterVerts M)).card := by
      have hsub : W ∩ hitComps.biUnion (clusterVerts M) =
          hitComps.biUnion fun K ↦ W ∩ clusterVerts M K := by
        ext x; simp [Finset.mem_biUnion]; tauto
      rw [hsub, Finset.card_biUnion]
      · exact (Finset.card_eq_sum_ones _).symm ▸ Finset.sum_le_sum fun K hK ↦ by
          obtain ⟨w, hwW, hwC⟩ := Finset.not_disjoint_iff.mp (Finset.mem_filter.mp hK).2
          exact Finset.card_pos.mpr ⟨w, Finset.mem_inter.mpr ⟨hwW, hwC⟩⟩
      · exact fun K₁ _ K₂ _ hK ↦
          (clusterVerts_disjoint_of_ne hK).mono Finset.inter_subset_right Finset.inter_subset_right
    have hW_sum_le : (W ∩ freeLeftVerts a b M).card + (W ∩ freeRightVerts a b M).card +
        (W ∩ hitComps.biUnion (clusterVerts M)).card ≤ W.card := by
      have hdisj_LR_W : Disjoint (W ∩ freeLeftVerts a b M) (W ∩ freeRightVerts a b M) :=
        hdisj_LR.mono Finset.inter_subset_right Finset.inter_subset_right
      have hdisj_free_C : Disjoint (W ∩ freeLeftVerts a b M ∪ W ∩ freeRightVerts a b M)
          (W ∩ hitComps.biUnion (clusterVerts M)) := Finset.disjoint_left.mpr fun x hxF hxC ↦ by
        obtain ⟨K, hK, hxCK⟩ := Finset.mem_biUnion.mp (Finset.mem_inter.mp hxC).2
        have hxFLR : x ∈ freeLeftVerts a b M ∪ freeRightVerts a b M :=
          (Finset.mem_union.mp hxF).elim (fun h ↦ Finset.mem_union_left _ (Finset.mem_inter.mp h).2)
            (fun h ↦ Finset.mem_union_right _ (Finset.mem_inter.mp h).2)
        exact Finset.disjoint_left.mp (hC_disj_free K (Finset.mem_filter.mp hK).1) hxCK hxFLR
      rw [← Finset.card_union_of_disjoint hdisj_LR_W, ← Finset.card_union_of_disjoint hdisj_free_C]
      exact Finset.card_le_card (Finset.union_subset
        (Finset.union_subset Finset.inter_subset_left Finset.inter_subset_left)
        Finset.inter_subset_left)
    by_cases hall : hitComps.card = nontrivialComps.card
    · rw [hall] at hW_hit_ge; omega
    · obtain ⟨K₀, hK₀, hWK₀⟩ : ∃ K₀ ∈ nontrivialComps, Disjoint W (clusterVerts M K₀) := by
        by_contra hnone; push Not at hnone
        exact hall (congrArg Finset.card (by
          ext K; simp only [hitComps, Finset.mem_filter, and_iff_left_iff_imp]; exact hnone K))
      by_cases hp0 : (freeRightVerts a b M).card = 0
      · omega
      · obtain ⟨q_star, hq_star⟩ := Finset.card_pos.mp hqFree_pos
        obtain ⟨p_star, hp_star⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hp0)
        obtain ⟨i_star, rfl, hi_star⟩ := mem_freeLeftVerts.mp hq_star
        obtain ⟨j_star, rfl, hj_star⟩ := mem_freeRightVerts.mp hp_star
        obtain ⟨⟨i₀, hi₀⟩, ⟨j₀, hj₀⟩⟩ :=
          exists_left_and_right_in_supp_of_nontrivial hM (Finset.mem_filter.mp hK₀).2
        have hnone_i_star := not_mem_row_of_rowSubdivCount_eq_zero hi_star
        have hfreeL_sub : freeLeftVerts a b M ⊆ W := fun q hq ↦ by
          by_contra hqW; obtain ⟨i, rfl, hi⟩ := mem_freeLeftVerts.mp hq
          have hqi_ne : (.inl (.inl i) : (Fin a ⊕ Fin b) ⊕ M) ≠ .inl (.inl i₀) := fun h ↦
            Finset.disjoint_left.mp (hC_disj_free K₀ hK₀)
              (Finset.mem_union_left _ (Finset.mem_image.mpr
                ⟨.inl i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi₀⟩, rfl⟩))
              (Finset.mem_union_left _ (h ▸ hq))
          obtain ⟨w, hwW, hdiff⟩ := hW hqi_ne
          have hnone_i := not_mem_row_of_rowSubdivCount_eq_zero hi
          exact hdiff ((dist_inl_inl_eq_of_cond hM (fun h ↦ hqW (h ▸ hwW)) (fun j' _ ↦ hnone_i j')
            (fun e _ i' j' heq ↦ ⟨fun h ↦ hnone_i j' (h ▸ heq ▸ e.2), hnone_i j'⟩)
            (fun i' _ ↦ ⟨j_star, hj_star i', hj_star i⟩)).trans (dist_cluster_left hM hi₀
              (Finset.disjoint_left.mp hWK₀ hwW)
              fun i' _ ↦ ⟨j_star, hj_star i', hj_star i₀⟩).symm)
        have hfreeR_sub : freeRightVerts a b M ⊆ W := fun p hp ↦ by
          by_contra hpW; obtain ⟨j, rfl, hj⟩ := mem_freeRightVerts.mp hp
          have hpj_ne : (.inl (.inr j) : (Fin a ⊕ Fin b) ⊕ M) ≠ .inl (.inr j₀) := fun h ↦
            Finset.disjoint_left.mp (hC_disj_free K₀ hK₀)
              (Finset.mem_union_left _ (Finset.mem_image.mpr
                ⟨.inr j₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj₀⟩, rfl⟩))
              (Finset.mem_union_right _ (h ▸ hp))
          obtain ⟨w, hwW, hdiff⟩ := hW hpj_ne; have hw0 := Finset.disjoint_left.mp hWK₀ hwW
          exact hdiff ((dist_inl_inr_eq_of_cond hM (fun h ↦ hpW (h ▸ hwW)) (fun i' _ ↦ hj i')
            (fun e _ i' j' heq ↦ ⟨fun h ↦ hj i' (h ▸ heq ▸ e.2), hj i'⟩)
            (fun j' _ ↦ ⟨i_star, hnone_i_star j', hnone_i_star j⟩)).trans
            (dist_inl_inr_eq_of_cond hM (fun h ↦ not_mem_supp_of_inl (h ▸ hw0) hj₀)
              (by rintro i' rfl; exact not_mem_edge_of_not_mem_supp' hj₀ (not_mem_supp_of_inl hw0))
              (by rintro e rfl i' j' heq
                  exact ⟨fun h ↦ not_mem_supp_of_inr hw0 (by rw [heq]; simp) (h ▸ hj₀),
                    not_mem_edge_of_not_mem_supp' hj₀
                      (not_mem_supp_of_inr hw0 (by rw [heq]; simp))⟩)
              (fun j' _ ↦ ⟨i_star, hnone_i_star j', hnone_i_star j₀⟩)).symm)
        have hL_eq := congrArg Finset.card (Finset.inter_eq_right.mpr hfreeL_sub)
        have hR_eq := congrArg Finset.card (Finset.inter_eq_right.mpr hfreeR_sub)
        omega

/-- Unconditional counting lower bound: for `1 ≤ a`, `1 ≤ b`, and `M ⊆ E(K_{a, b})` with
`M.ncard < a`, `a + b - M.ncard - 2` bounds `metricDim` from below. -/
theorem sub_ncard_sub_two_le_metricDim_subdivideEdges_completeBipartiteGraph {a b : ℕ}
    (ha : 1 ≤ a) (hb : 1 ≤ b) {M : Set (Sym2 (Fin a ⊕ Fin b))}
    (hM : M ⊆ (completeBipartiteGraph (Fin a) (Fin b)).edgeSet) (hMa : M.ncard < a) :
    a + b - M.ncard - 2 ≤
      ((completeBipartiteGraph (Fin a) (Fin b)).subdivideEdges M).metricDim := by
  classical
  obtain ⟨W, hcard, hW⟩ :=
    ((completeBipartiteGraph (Fin a) (Fin b)).subdivideEdges M).exists_finset_card_eq_metricDim
  exact hcard ▸ sub_ncard_sub_two_le_card_of_isMetricGenerator_subdivideEdges ha hb hM hMa hW

/-- Specialization of the counting lower bound at `M.ncard = a - 2` (`2 ≤ a`): `b ≤ metricDim`. -/
theorem le_metricDim_subdivideEdges_completeBipartiteGraph_of_ncard_eq_sub_two {a b : ℕ}
    (ha : 2 ≤ a) (hb : 1 ≤ b) {M : Set (Sym2 (Fin a ⊕ Fin b))}
    (hM : M ⊆ (completeBipartiteGraph (Fin a) (Fin b)).edgeSet) (hcard : M.ncard = a - 2) :
    b ≤ ((completeBipartiteGraph (Fin a) (Fin b)).subdivideEdges M).metricDim := by
  have h := sub_ncard_sub_two_le_metricDim_subdivideEdges_completeBipartiteGraph
    (by omega : 1 ≤ a) hb hM (by omega); omega

/-- Specialization of the counting lower bound at `M.ncard = a - 1` (`1 ≤ a`):
`b - 1 ≤ metricDim`. -/
theorem sub_one_le_metricDim_subdivideEdges_completeBipartiteGraph_of_ncard_eq_sub_one {a b : ℕ}
    (ha : 1 ≤ a) (hb : 1 ≤ b) {M : Set (Sym2 (Fin a ⊕ Fin b))}
    (hM : M ⊆ (completeBipartiteGraph (Fin a) (Fin b)).edgeSet) (hcard : M.ncard = a - 1) :
    b - 1 ≤ ((completeBipartiteGraph (Fin a) (Fin b)).subdivideEdges M).metricDim := by
  have h := sub_ncard_sub_two_le_metricDim_subdivideEdges_completeBipartiteGraph
    ha hb hM (by omega); omega

end CountingLowerBound

/-! ### 2. Section 3 General-`M` Lemmas and Lower Bounds on `Γ(ℤ/(pq)ℤ)` -/

section ZdgSubdivisionBounds

/-- Null-vs-good partition inequality when `p - 3` edges are subdivided (`p` odd prime):
`g + 2 ≤ e₁`. -/
theorem lemma_null_count_p3 {p q : ℕ} (hp : p.Prime) (hp_odd : Odd p) (hq : q.Prime)
    (hpq : p < q) {M : Set (Sym2 (Ring.nonZeroZeroDivisors (ZMod (p * q))))}
    (hM : M ⊆ (SimpleGraph.zeroDivisorGraph (ZMod (p * q))).edgeSet)
    (hcard : M.ncard = p - 3) :
    goodCount hp hq hpq M + 2 ≤ nullCount hp hq hpq M := by
  have hp3 : 3 ≤ p := by rcases hp_odd with ⟨k, rfl⟩; have := hp.two_le; omega
  rw [goodCount_eq_goodRowCount, nullCount_eq_nullRowCount]
  exact goodRowCount_add_two_le_nullRowCount_of_ncard_eq (by omega)
    (sym2Map_zdgBipartiteIso_subset_edgeSet hp hq hpq hM)
    (by rw [ncard_sym2Map_zdgBipartiteIso, hcard]; omega)

/-- Twin-class lower bound on null-partition vertices in `S_q`:
`(e₁ : ℤ) - 1 ≤ |W_m ∩ S_q|`. -/
theorem lemma_3_1 {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p < q)
    {M : Set (Sym2 (Ring.nonZeroZeroDivisors (ZMod (p * q))))}
    {W_m : Set (Ring.nonZeroZeroDivisors (ZMod (p * q)) ⊕ M)}
    (hW : ((SimpleGraph.zeroDivisorGraph (ZMod (p * q))).subdivideEdges M).IsMetricGenerator
      W_m) :
    (nullCount hp hq hpq M : ℤ) - 1 ≤ ((W_m ∩ mSq p q M).ncard : ℤ) := by
  classical
  let _ : NeZero (p * q) := ⟨mul_ne_zero hp.ne_zero hq.ne_zero⟩
  have hW_fin : W_m.Finite := Set.toFinite W_m
  let φ := zdgSubdivIso hp hq hpq M
  let W : Finset _ := hW_fin.toFinset
  let W' : Finset _ := W.image φ
  have hW_coe : (W : Set _) = W_m := hW_fin.coe_toFinset
  have hW'_coe : (W' : Set _) = φ '' W_m := by rw [Finset.coe_image, hW_coe]
  have hW' : ((completeBipartiteGraph (Fin (p - 1)) (Fin (q - 1))).subdivideEdges
      (Sym2.map (zdgBipartiteIso hp hq hpq) '' M)).IsMetricGenerator (W' : Set _) :=
    hW'_coe ▸ φ.isMetricGenerator_iff.mpr hW
  have hbound := nullRowCount_sub_one_le_card_inter_leftVerts hW'
  rw [← nullCount_eq_nullRowCount hp hq hpq M] at hbound
  have hcard_eq : (W' ∩ leftVerts (p - 1) (q - 1)
      (Sym2.map (zdgBipartiteIso hp hq hpq) '' M)).card = (W_m ∩ mSq p q M).ncard := by
    rw [← Set.ncard_coe_finset, Finset.coe_inter, hW'_coe, ← image_mSq hp hq hpq M,
      ← Set.image_inter φ.injective, Set.ncard_image_of_injective _ φ.injective]
  rw [hcard_eq] at hbound
  omega

/-- Any resolving set `W_m` of size `q - 2` leaves at least `e₁` vertices of `S_p` outside
`W_m`. -/
theorem cor_sp_outside {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p < q)
    {M : Set (Sym2 (Ring.nonZeroZeroDivisors (ZMod (p * q))))}
    {W_m : Set (Ring.nonZeroZeroDivisors (ZMod (p * q)) ⊕ M)}
    (hW : ((SimpleGraph.zeroDivisorGraph (ZMod (p * q))).subdivideEdges M).IsMetricGenerator
      W_m)
    (hcard : W_m.ncard = q - 2) :
    nullCount hp hq hpq M ≤ (mSp p q M \ W_m).ncard := by
  let _ : NeZero (p * q) := ⟨mul_ne_zero hp.ne_zero hq.ne_zero⟩
  have hW_fin : W_m.Finite := Set.toFinite W_m
  have h31 := lemma_3_1 hp hq hpq hW
  have hdisj : Disjoint (W_m ∩ mSq p q M) (W_m ∩ mSp p q M) :=
    (disjoint_mSq_mSp hpq M).mono Set.inter_subset_right Set.inter_subset_right
  have hunion : (W_m ∩ mSq p q M).ncard + (W_m ∩ mSp p q M).ncard ≤ W_m.ncard := by
    rw [← Set.ncard_union_eq hdisj (hW_fin.subset Set.inter_subset_left)
      (hW_fin.subset Set.inter_subset_left)]
    exact Set.ncard_le_ncard (Set.union_subset Set.inter_subset_left Set.inter_subset_left) hW_fin
  have hsp : (mSp p q M ∩ W_m).ncard + (mSp p q M \ W_m).ncard = q - 1 := by
    rw [Set.ncard_inter_add_ncard_sdiff_eq_ncard (mSp p q M) W_m (finite_mSp hp hq hpq M),
      ncard_mSp hp hq hpq M]
  rw [Set.inter_comm (mSp p q M) W_m] at hsp
  have hp2 := hp.two_le
  omega

/-- Exact integer lower bound on `|(zdgInvisibleSet hp hq hpq M W_m)|` when `|W_m| = q - 2` and
`|W_m ∩ S_q| = (e₁ - 1) + a` in `ℤ` (valid for all `e₁ ≥ 0`, including `e₁ = 0`). -/
theorem ncard_zdgInvisibleSet_ge {p q : ℕ} {a : ℤ} (hp : p.Prime) (hq : q.Prime) (hpq : p < q)
    {M : Set (Sym2 (Ring.nonZeroZeroDivisors (ZMod (p * q))))}
    {W_m : Set (Ring.nonZeroZeroDivisors (ZMod (p * q)) ⊕ M)}
    (hcard : W_m.ncard = q - 2)
    (hSq : ((W_m ∩ mSq p q M).ncard : ℤ) = (nullCount hp hq hpq M : ℤ) - 1 + a) :
    (nullCount hp hq hpq M : ℤ) + a ≤ ((zdgInvisibleSet hp hq hpq M W_m).ncard : ℤ) := by
  classical
  let φ := zdgSubdivIso hp hq hpq M
  let M' := Sym2.map (zdgBipartiteIso hp hq hpq) '' M
  let W' : Finset _ := (Set.toFinite (φ '' W_m)).toFinset
  have hW'_coe : (W' : Set _) = φ '' W_m := Set.Finite.coe_toFinset _
  have hW'_card : W'.card = W_m.ncard := by
    rw [← Set.ncard_coe_finset, hW'_coe, Set.ncard_image_of_injective _ φ.injective]
  have hinter_card : (W' ∩ leftVerts (p - 1) (q - 1) M').card = (W_m ∩ mSq p q M).ncard := by
    rw [← Set.ncard_coe_finset, Finset.coe_inter, hW'_coe, ← image_mSq hp hq hpq M,
      ← Set.image_inter φ.injective, Set.ncard_image_of_injective _ φ.injective]
  have hineq := add_card_inter_leftVerts_le_card_invisibleRightVerts_add_card
    (a := p - 1) (b := q - 1) M' W'
  have hinv_card := ncard_zdgInvisibleSet hp hq hpq M W_m
  change (zdgInvisibleSet hp hq hpq M W_m).ncard =
    (invisibleRightVerts (p - 1) (q - 1) M' W').card at hinv_card
  rw [hinter_card, ← hinv_card, hW'_card, hcard] at hineq
  have hp2 := hp.two_le
  omega

/-- Nonnegativity `0 ≤ a` and existence of a large invisible set `S₁ ⊆ S_p` of cardinality at
least `e₁ + a`, disjoint from `W_m` and from the neighborhoods of subdivision landmarks in
`W_m`. -/
theorem lemma_3_2 {p q : ℕ} {a : ℤ} (hp : p.Prime) (hq : q.Prime) (hpq : p < q)
    {M : Set (Sym2 (Ring.nonZeroZeroDivisors (ZMod (p * q))))}
    {W_m : Set (Ring.nonZeroZeroDivisors (ZMod (p * q)) ⊕ M)}
    (hW : ((SimpleGraph.zeroDivisorGraph (ZMod (p * q))).subdivideEdges M).IsMetricGenerator
      W_m)
    (hcard : W_m.ncard = q - 2)
    (hSq : ((W_m ∩ mSq p q M).ncard : ℤ) = (nullCount hp hq hpq M : ℤ) - 1 + a) :
    0 ≤ a ∧
    ∃ S₁ : Set (Ring.nonZeroZeroDivisors (ZMod (p * q)) ⊕ M),
      S₁ ⊆ mSp p q M ∧
      (nullCount hp hq hpq M : ℤ) + a ≤ (S₁.ncard : ℤ) ∧
      Disjoint S₁ W_m ∧
      ∀ x ∈ S₁, ∀ e : M, Sum.inr e ∈ W_m →
        ¬ ((SimpleGraph.zeroDivisorGraph (ZMod (p * q))).subdivideEdges M).Adj (.inr e) x := by
  have h31 := lemma_3_1 hp hq hpq hW
  refine ⟨by omega, zdgInvisibleSet hp hq hpq M W_m,
    zdgInvisibleSet_subset_mSp hp hq hpq M W_m,
    ncard_zdgInvisibleSet_ge hp hq hpq hcard hSq,
    disjoint_zdgInvisibleSet hp hq hpq M W_m,
    fun _ hx ↦ not_adj_of_mem_zdgInvisibleSet hp hq hpq hx⟩

/-- Generalization of the unsubdivided-invisible bound: for any `S₁ ⊆ S_p` disjoint from a
resolving set `W_m`, at most one vertex of `S₁` is incident with no subdivided edge. -/
theorem lemma_3_3_of_subset {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p < q)
    {M : Set (Sym2 (Ring.nonZeroZeroDivisors (ZMod (p * q))))}
    {W_m S₁ : Set (Ring.nonZeroZeroDivisors (ZMod (p * q)) ⊕ M)}
    (hW : ((SimpleGraph.zeroDivisorGraph (ZMod (p * q))).subdivideEdges M).IsMetricGenerator
      W_m)
    (hS₁ : S₁ ⊆ mSp p q M) (hdisj : Disjoint S₁ W_m) :
    {x ∈ S₁ | ∀ e : M,
      ¬ ((SimpleGraph.zeroDivisorGraph (ZMod (p * q))).subdivideEdges M).Adj (.inr e) x}.ncard ≤
      1 := by
  let A := {x ∈ S₁ | ∀ e : M,
    ¬ ((SimpleGraph.zeroDivisorGraph (ZMod (p * q))).subdivideEdges M).Adj (.inr e) x}
  have hA_fin : A.Finite := (finite_mSp hp hq hpq M).subset (fun _ hx ↦ hS₁ hx.1)
  refine (Set.ncard_le_one_iff hA_fin).mpr fun {x y} hx hy ↦ by_contra fun hxy ↦ ?_
  let φ := zdgSubdivIso hp hq hpq M
  let M' := Sym2.map (zdgBipartiteIso hp hq hpq) '' M
  have hfree : ∀ z ∈ A, φ z ∈ freeRightVerts (p - 1) (q - 1) M' := fun z hz ↦ by
    have hzSp : z ∈ mSp p q M := hS₁ hz.1
    rw [mSp_eq_range_mPVert hp hq hpq M] at hzSp
    obtain ⟨j, rfl⟩ := hzSp
    refine mem_freeRightVerts.mpr ⟨j, zdgSubdivIso_mPVert hp hq hpq M j, fun i him ↦ ?_⟩
    have hmem : s(qVert hp hq hpq i, pVert hp hq hpq j) ∈ M :=
      (mem_sym2Map_zdgBipartiteIso_inl_inr hp hq hpq M i j).mp him
    refine hz.2 ⟨s(qVert hp hq hpq i, pVert hp hq hpq j), hmem⟩ ?_
    rw [mPVert_def, subdivideEdges_adj_inr_inl]
    exact ⟨qVert_adj_pVert hp hq hpq i j, Sym2.mem_mk_right _ _⟩
  have hft' :
      ((completeBipartiteGraph (Fin (p - 1)) (Fin (q - 1))).subdivideEdges M').IsFalseTwin
        (φ x) (φ y) :=
    isFalseTwin_subdivideEdges_completeBipartiteGraph_of_mem_freeRightVerts
      (hfree x hx) (hfree y hy) (φ.injective.ne hxy)
  have hft :
      ((SimpleGraph.zeroDivisorGraph (ZMod (p * q))).subdivideEdges M).IsFalseTwin x y :=
    (φ.isFalseTwin_iff x y).mp hft'
  obtain ⟨w, hwW, hwx | hwy⟩ := hW.inter_pair_nonempty_of_isTwin (Or.inl hft)
  · exact Set.disjoint_left.mp hdisj (hwx ▸ hx.1) hwW
  · exact Set.disjoint_left.mp hdisj (hwy ▸ hy.1) hwW

/-- At most one vertex of `zdgInvisibleSet` is incident with no subdivided edge. -/
theorem lemma_3_3 {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p < q)
    {M : Set (Sym2 (Ring.nonZeroZeroDivisors (ZMod (p * q))))}
    {W_m : Set (Ring.nonZeroZeroDivisors (ZMod (p * q)) ⊕ M)}
    (hW : ((SimpleGraph.zeroDivisorGraph (ZMod (p * q))).subdivideEdges M).IsMetricGenerator
      W_m) :
    {x ∈ zdgInvisibleSet hp hq hpq M W_m |
      ∀ e : M,
        ¬ ((SimpleGraph.zeroDivisorGraph (ZMod (p * q))).subdivideEdges M).Adj
            (.inr e) x}.ncard ≤ 1 :=
  lemma_3_3_of_subset hp hq hpq hW (zdgInvisibleSet_subset_mSp hp hq hpq M W_m)
    (disjoint_zdgInvisibleSet hp hq hpq M W_m)

/-- A unique partition `M_j` with `q_j ∉ W_m` cannot distinguish any two vertices of
`zdgInvisibleSet`: every landmark in `(M_j ∪ {q_j}) ∩ W_m` lies at distance `2` from every
vertex of `zdgInvisibleSet`. -/
theorem lemma_3_4_unique {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p < q)
    {M : Set (Sym2 (Ring.nonZeroZeroDivisors (ZMod (p * q))))}
    {W_m : Set (Ring.nonZeroZeroDivisors (ZMod (p * q)) ⊕ M)}
    {j : Fin (p - 1)} (hj : IsUniquePartition hp hq hpq M j)
    (hqj : mQVert hp hq hpq M j ∉ W_m) :
    ∀ w ∈ (subdivPartM hp hq hpq M j ∪ {mQVert hp hq hpq M j}) ∩ W_m,
      ∀ s₁ ∈ zdgInvisibleSet hp hq hpq M W_m, ∀ s₂ ∈ zdgInvisibleSet hp hq hpq M W_m,
        ((SimpleGraph.zeroDivisorGraph (ZMod (p * q))).subdivideEdges M).dist w s₁ =
          ((SimpleGraph.zeroDivisorGraph (ZMod (p * q))).subdivideEdges M).dist w s₂ := by
  intro w hw s₁ hs₁ s₂ hs₂
  have hdist_two : ∀ s ∈ zdgInvisibleSet hp hq hpq M W_m,
      ((SimpleGraph.zeroDivisorGraph (ZMod (p * q))).subdivideEdges M).dist w s = 2 := fun s hs ↦ by
    rcases hw with ⟨hwM | hwq, hwW⟩
    · obtain ⟨t, hmem, rfl⟩ := (mem_subdivPartM hp hq hpq).mp hwM
      have hsSp : s ∈ mSp p q M := ((mem_zdgInvisibleSet hp hq hpq).mp hs).1
      rw [mSp_eq_range_mPVert hp hq hpq M] at hsSp
      obtain ⟨k, rfl⟩ := hsSp
      have hwW' : (Sum.inr ⟨s(qVert hp hq hpq j, pVert hp hq hpq t), hmem⟩ :
          Ring.nonZeroZeroDivisors (ZMod (p * q)) ⊕ M) ∈ W_m := by
        rwa [← mSubdivVert_def hp hq hpq j t hmem]
      have hnadj : ¬ ((SimpleGraph.zeroDivisorGraph (ZMod (p * q))).subdivideEdges M).Adj
          (mSubdivVert hp hq hpq j t hmem) (mPVert hp hq hpq M k) := by
        rw [mSubdivVert_def]
        exact not_adj_of_mem_zdgInvisibleSet hp hq hpq hs
          ⟨s(qVert hp hq hpq j, pVert hp hq hpq t), hmem⟩ hwW'
      have hkt : k ≠ t := by
        intro hkt; subst hkt; apply hnadj
        rw [mSubdivVert_def, mPVert_def, subdivideEdges_adj_inr_inl]
        exact ⟨qVert_adj_pVert hp hq hpq j k, Sym2.mem_mk_right _ _⟩
      have hnotmem : s(qVert hp hq hpq j, pVert hp hq hpq k) ∉ M := fun hk ↦ by
        have h1 := mSubdivVert_mem_subdivPartM hp hq hpq j k hk
        have h2 := mSubdivVert_mem_subdivPartM hp hq hpq j t hmem
        have hcard1 : (subdivPartM hp hq hpq M j).ncard ≤ 1 := by
          rw [← subdivPartCount_def]; exact ((isUniquePartition_def hp hq hpq M j).mp hj).le
        have heq := (Set.ncard_le_one_iff (finite_subdivPartM hp hq hpq M j)).mp hcard1 h1 h2
        exact hkt ((mSubdivVert_inj hp hq hpq).mp heq).2
      have h1 : ((SimpleGraph.zeroDivisorGraph (ZMod (p * q))).subdivideEdges M).Adj
          (mSubdivVert hp hq hpq j t hmem) (mQVert hp hq hpq M j) := by
        rw [mSubdivVert_def, mQVert_def, subdivideEdges_adj_inr_inl]
        exact ⟨qVert_adj_pVert hp hq hpq j t, Sym2.mem_mk_left _ _⟩
      have h2 : ((SimpleGraph.zeroDivisorGraph (ZMod (p * q))).subdivideEdges M).Adj
          (mQVert hp hq hpq M j) (mPVert hp hq hpq M k) := by
        rw [mQVert_def, mPVert_def, subdivideEdges_adj_inl_inl]
        exact ⟨qVert_adj_pVert hp hq hpq j k, hnotmem⟩
      exact subdivideEdges_dist_eq_two_of_common_neighbor
        (mPVert_ne_mSubdivVert hp hq hpq k j t hmem).symm hnadj h1 h2
    · rw [Set.mem_singleton_iff] at hwq
      exact False.elim (hqj (hwq ▸ hwW))
  exact (hdist_two s₁ hs₁).trans (hdist_two s₂ hs₂).symm

/-- Lower bound `q - 1 ≤ dim(G)` whenever `p - 3` edges of `Γ(ℤ/(pq)ℤ)` are subdivided (`p` odd
prime, `p < q`). -/
theorem thm_p3_lower {p q : ℕ} (hp : p.Prime) (hp_odd : Odd p) (hq : q.Prime) (hpq : p < q)
    {M : Set (Sym2 (Ring.nonZeroZeroDivisors (ZMod (p * q))))}
    (hM : M ⊆ (SimpleGraph.zeroDivisorGraph (ZMod (p * q))).edgeSet)
    (hcard : M.ncard = p - 3) :
    q - 1 ≤ ((SimpleGraph.zeroDivisorGraph (ZMod (p * q))).subdivideEdges M).metricDim := by
  have hp3 : 3 ≤ p := by rcases hp_odd with ⟨k, rfl⟩; have := hp.two_le; omega
  have hq2 := hq.two_le
  rw [(zdgSubdivIso hp hq hpq M).metricDim_eq]
  exact le_metricDim_subdivideEdges_completeBipartiteGraph_of_ncard_eq_sub_two
    (by omega) (by omega) (sym2Map_zdgBipartiteIso_subset_edgeSet hp hq hpq hM)
    (by rw [ncard_sym2Map_zdgBipartiteIso, hcard]; omega)

/-- Null-vs-good partition inequality when `p - 2` edges are subdivided: `g + 1 ≤ e₁`. -/
theorem lemma_null_count_p2 {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p < q)
    {M : Set (Sym2 (Ring.nonZeroZeroDivisors (ZMod (p * q))))}
    (hM : M ⊆ (SimpleGraph.zeroDivisorGraph (ZMod (p * q))).edgeSet)
    (hcard : M.ncard = p - 2) :
    goodCount hp hq hpq M + 1 ≤ nullCount hp hq hpq M := by
  have hp2 := hp.two_le
  rw [goodCount_eq_goodRowCount, nullCount_eq_nullRowCount]
  exact goodRowCount_add_one_le_nullRowCount_of_ncard_eq (by omega)
    (sym2Map_zdgBipartiteIso_subset_edgeSet hp hq hpq hM)
    (by rw [ncard_sym2Map_zdgBipartiteIso, hcard]; omega)

/-- Lower bound `q - 2 ≤ dim(G)` whenever `p - 2` edges of `Γ(ℤ/(pq)ℤ)` are subdivided
(`p < q`). -/
theorem theorem_3_2 {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p < q)
    {M : Set (Sym2 (Ring.nonZeroZeroDivisors (ZMod (p * q))))}
    (hM : M ⊆ (SimpleGraph.zeroDivisorGraph (ZMod (p * q))).edgeSet)
    (hcard : M.ncard = p - 2) :
    q - 2 ≤ ((SimpleGraph.zeroDivisorGraph (ZMod (p * q))).subdivideEdges M).metricDim := by
  have hp2 := hp.two_le; have hq2 := hq.two_le
  rw [(zdgSubdivIso hp hq hpq M).metricDim_eq]
  have h := sub_one_le_metricDim_subdivideEdges_completeBipartiteGraph_of_ncard_eq_sub_one
    (a := p - 1) (b := q - 1) (by omega) (by omega)
    (sym2Map_zdgBipartiteIso_subset_edgeSet hp hq hpq hM)
    (by rw [ncard_sym2Map_zdgBipartiteIso, hcard]; omega)
  omega

end ZdgSubdivisionBounds

end Papers.arxiv_2609_09896
