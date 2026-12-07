module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiangdong Ai, Yizhe Ji, Xiaopan Lian, Kun
   Yang, "Effect of edge-stretching on Steklov eigenvalues and sharp Steklov eigenvalue bounds
   on leaf--boundary trees", arXiv:2603.26251v1, https://arxiv.org/abs/2603.26251. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Caterpillar.Basic
public import PaperLib.Combinatorics.SpectralGraph.Steklov

import Papers.arxiv_2603_26251.DirichletToNeumann
import PaperLib.Combinatorics.SimpleGraph.TreeSplitting
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-!
# Upper Bound on Higher Steklov Eigenvalues for Leaf--Boundary Trees

This module formalizes Section 2.5 (`final2.tex:661-714`) and the general higher-eigenvalue bound
(Theorem 1.8, Eq. (9), `final2.tex:345-351, 661-714`) of `arXiv:2603.26251v1`: for every finite
tree `T` on at least `3` vertices with leaf boundary `δΩ = T.leafFinset` of cardinality `ℓ`,
maximum degree at most `D`, and index `1 ≤ k ≤ ℓ`,
`T.steklovEigenvalue T.leafFinset k ≤ min 1 (16 * D * k / ℓ)`.

## Main declarations

- `Papers.arxiv_2603_26251.exists_heavy_tree_partition`: greedy decomposition of a finite tree
  with `M * D * t ≤ T.leafFinset.card` into `M` pairwise disjoint induced subtrees covering `V`,
  each containing at least `t` leaves of `T`.
- `Papers.arxiv_2603_26251.partitionQuotientGraph`, `partitionQuotientGraph_def`,
  `partitionQuotientGraph_adj`, `isTree_partitionQuotientGraph`: quotient graph on `Fin M` obtained
  by contracting a partition of `V` into induced subtrees, and proof that it is a tree.
- `Papers.arxiv_2603_26251.exists_indepSet_degree_le_two_of_isTree`: every finite tree on `4 * k`
  vertices (`1 ≤ k`) contains an independent set of size `k` whose vertices have degree at most `2`.
- `Papers.arxiv_2603_26251.steklovEigenvalue_le_min_one_sixteen_mul_of_isTree`,
  `Papers.arxiv_2603_26251.steklovEigenvalue_le_min_one_sixteen_maxDegree_mul_of_isTree`,
  `Papers.arxiv_2603_26251.steklovEigenvalue_le_min_one_sixteen_mul_of_isTree_of_isIndepSet`,
  `Papers.arxiv_2603_26251.steklovEigenvalue_le_sixteen_mul_of_isTree`:
  general higher Steklov eigenvalue upper bound `λ_k(T, δΩ) ≤ min(1, 16 * D * k / ℓ)` and the
  unconditional `16 * D * k / ℓ` bound for all finite trees.

## Source correspondence

- Theorem 1.8, Eq. (9), and Section 2.5 (`final2.tex:345-351, 362, 661-714`):
  `exists_heavy_tree_partition`, `partitionQuotientGraph`, `isTree_partitionQuotientGraph`,
  `exists_indepSet_degree_le_two_of_isTree`, `steklovEigenvalue_le_min_one_sixteen_mul_of_isTree`,
  `steklovEigenvalue_le_min_one_sixteen_maxDegree_mul_of_isTree`,
  `steklovEigenvalue_le_min_one_sixteen_mul_of_isTree_of_isIndepSet`,
  `steklovEigenvalue_le_sixteen_mul_of_isTree`.

## Formalization Notes

- As in Corollary 2.3 (`DirichletToNeumann.lean`), the `min 1` bound in Theorem 1.8 requires
  `3 ≤ Fintype.card V` (equivalently, no two leaves are adjacent, the standing assumption at
  `final2.tex:362`, formalized in
  `steklovEigenvalue_le_min_one_sixteen_mul_of_isTree_of_isIndepSet`); on `K_2`
  (`Fintype.card V = 2`, `D = 1`, `ℓ = 2`, `k = 2`), `λ_2(K_2, δΩ) = 2 > min(1, 16) = 1`.
  The bound `λ_k(T, δΩ) ≤ 16 * D * k / ℓ` holds unconditionally for all finite trees including `K_2`
  (`steklovEigenvalue_le_sixteen_mul_of_isTree`).
-/

public section

namespace Papers.arxiv_2603_26251

open Finset SimpleGraph

/-! ### 1. Greedy Heavy-Subtree Partition -/

section HeavyPartition

private noncomputable def induceInduceIso {V : Type*} (G : SimpleGraph V) (A : Set V) (B : Set A) :
    (G.induce A).induce B ≃g G.induce (Subtype.val '' B) where
  toEquiv := Equiv.Set.image Subtype.val B Subtype.val_injective
  map_rel_iff' := Iff.rfl

private noncomputable def induceUnivIso {V : Type*} (G : SimpleGraph V) :
    G.induce (Set.univ : Set V) ≃g G where
  toEquiv := Equiv.Set.univ V
  map_rel_iff' := Iff.rfl

private lemma sector_eq_bridgeReachSet_of_isChild_local {W : Type*} {H : SimpleGraph W}
    (hH : H.IsTree) {r p u : W} (hp : hH.IsChild r p u) :
    hH.sector r u = H.bridgeReachSet u p := by
  have hbr : H.IsBridge s(p, u) := hH.isBridge_of_adj hp.adj
  have hbr' : H.IsBridge s(u, p) := hH.isBridge_of_adj hp.adj.symm
  have hlen : H.dist r u = H.dist r p + 1 := hp.vertexLength_eq
  have hr : r ∈ H.bridgeReachSet p u := by
    by_contra hr_not
    have hr_swap := (hH.connected.preconnected.mem_bridgeReachSet_swap_iff_notMem hbr r).mpr hr_not
    have hd := hbr'.dist_eq_add_one_add_of_adj hp.adj.symm hr_swap (H.self_mem_bridgeReachSet p u)
    rw [H.dist_self] at hd; omega
  ext v
  rw [IsTree.mem_sector_iff, hH.isAncestor_iff_dist_add_dist_eq]
  refine ⟨fun hdist ↦ ?_, fun hv ↦ by have := hbr.dist_eq_add_one_add_of_adj hp.adj hr hv; omega⟩
  by_contra hv_not
  have hv_swap := (hH.connected.preconnected.mem_bridgeReachSet_swap_iff_notMem hbr' v).mpr hv_not
  have hduv := hbr'.dist_eq_add_one_add_of_adj hp.adj.symm (H.self_mem_bridgeReachSet u p) hv_swap
  rw [H.dist_self, zero_add] at hduv
  have htri : H.dist r v ≤ H.dist r p + H.dist p v := hH.connected.dist_triangle
  omega

private lemma sector_compl_eq_bridgeReachSet_of_isChild_local {W : Type*} {H : SimpleGraph W}
    (hH : H.IsTree) {r p u : W} (hp : hH.IsChild r p u) :
    (hH.sector r u)ᶜ = H.bridgeReachSet p u := by
  rw [sector_eq_bridgeReachSet_of_isChild_local hH hp]
  ext v
  exact (hH.connected.preconnected.mem_bridgeReachSet_swap_iff_notMem
    (hH.isBridge_of_adj hp.adj.symm) v).symm

private lemma card_filter_sector_eq {W : Type*} [Fintype W] {H : SimpleGraph W}
    (hH : H.IsTree) (r u : W) (P : W → Prop) [DecidablePred P]
    [∀ z : W, DecidablePred fun x : W ↦ x ∈ hH.sector r z ∧ P x]
    [DecidablePred (hH.IsChild r u)] :
    #(Finset.univ.filter fun x : W ↦ x ∈ hH.sector r u ∧ P x) =
      (if P u then 1 else 0) +
        ∑ z ∈ Finset.univ.filter (hH.IsChild r u),
          #(Finset.univ.filter fun x : W ↦ x ∈ hH.sector r z ∧ P x) := by
  classical
  let ch : Finset W := Finset.univ.filter (hH.IsChild r u)
  let f : W → Finset W := fun z ↦ Finset.univ.filter fun x : W ↦ x ∈ hH.sector r z ∧ P x
  let head : Finset W := if P u then {u} else ∅
  have hdisj : Set.PairwiseDisjoint (ch : Set W) f := fun z₁ hz₁ z₂ hz₂ hne ↦ by
    rw [Function.onFun, Finset.disjoint_left]
    intro x hx₁ hx₂
    exact Set.disjoint_left.mp
      (hH.disjoint_sector_of_isChild_ne (Finset.mem_filter.mp hz₁).2
        (Finset.mem_filter.mp hz₂).2 hne)
      (Finset.mem_filter.mp hx₁).2.1 (Finset.mem_filter.mp hx₂).2.1
  have hdisj_head : Disjoint head (ch.biUnion f) := by
    refine Finset.disjoint_left.mpr fun x hx hbi ↦ ?_
    by_cases hPu : P u
    · simp only [head, hPu, ↓reduceIte, Finset.mem_singleton] at hx
      rcases Finset.mem_biUnion.mp (hx ▸ hbi) with ⟨z, hz, hfu⟩
      exact hH.notMem_sector_of_isChild (Finset.mem_filter.mp hz).2 (Finset.mem_filter.mp hfu).2.1
    · simp [head, hPu] at hx
  have heq : (Finset.univ.filter fun x : W ↦ x ∈ hH.sector r u ∧ P x) = head ∪ ch.biUnion f := by
    have hsec := hH.sector_eq_insert_biUnion_children r u
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, Finset.mem_biUnion,
      ch, f]
    constructor
    · rintro ⟨hxsec, hPx⟩
      rw [hsec, Set.mem_insert_iff] at hxsec
      rcases hxsec with hxu | hxch
      · left; rw [hxu] at hPx ⊢; simp [head, hPx]
      · simp only [Set.mem_iUnion, IsTree.mem_children_iff] at hxch
        rcases hxch with ⟨z, hz, hxz⟩
        exact Or.inr ⟨z, hz, hxz, hPx⟩
    · rintro (hxh | ⟨z, hz, hxz, hPx⟩)
      · by_cases hPu : P u
        · simp only [head, hPu, ↓reduceIte, Finset.mem_singleton] at hxh
          rw [hxh]; exact ⟨hH.self_mem_sector r u, hPu⟩
        · simp [head, hPu] at hxh
      · exact ⟨hH.isAncestor_trans hz.isAncestor hxz, hPx⟩
  have hhead_card : #head = if P u then 1 else 0 := by by_cases hPu : P u <;> simp [head, hPu]
  rw [heq, Finset.card_union_of_disjoint hdisj_head, hhead_card, Finset.card_biUnion hdisj]

private lemma card_sector_map_inter_eq {V : Type*} [DecidableEq V]
    {T : SimpleGraph V} {U B : Finset V} (hU : (T.induce (U : Set V)).IsTree) (r₀ u : U)
    [DecidablePred fun x : U ↦ x ∈ hU.sector r₀ u]
    [DecidablePred fun x : U ↦ x ∈ hU.sector r₀ u ∧ x.1 ∈ B] :
    #(((Finset.univ.filter fun x : U ↦ x ∈ hU.sector r₀ u).map
      ⟨Subtype.val, Subtype.val_injective⟩) ∩ B) =
      #(Finset.univ.filter fun x : U ↦ x ∈ hU.sector r₀ u ∧ x.1 ∈ B) := by
  have hmap : (Finset.univ.filter fun x : U ↦ x ∈ hU.sector r₀ u ∧ x.1 ∈ B).map
      ⟨Subtype.val, Subtype.val_injective⟩ =
      ((Finset.univ.filter fun x : U ↦ x ∈ hU.sector r₀ u).map
        ⟨Subtype.val, Subtype.val_injective⟩) ∩ B := by
    ext v; simp only [Finset.mem_map, Function.Embedding.coeFn_mk, Finset.mem_filter,
      Finset.mem_univ, true_and, Finset.mem_inter]
    exact ⟨by rintro ⟨x, ⟨h1, h2⟩, rfl⟩; exact ⟨⟨x, h1, rfl⟩, h2⟩,
      by rintro ⟨⟨x, h1, rfl⟩, h2⟩; exact ⟨x, ⟨h1, h2⟩, rfl⟩⟩
  rw [← hmap, Finset.card_map]

private lemma exists_max_dist_heavy_ne_root {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} [DecidableRel T.Adj] {D t : ℕ} (hD : 2 ≤ D) (hdeg : T.maxDegree ≤ D)
    {U : Finset V} (hU : (T.induce (U : Set V)).IsTree) (r₀ : U)
    [∀ z : U, DecidablePred fun x : U ↦ x ∈ hU.sector r₀ z ∧ x.1 ∈ T.leafFinset]
    (hU_leaves : D * t + 2 ≤ #(U ∩ T.leafFinset)) :
    ∃ u₀ : U, u₀ ≠ r₀ ∧
      t ≤ #(Finset.univ.filter fun x : U ↦ x ∈ hU.sector r₀ u₀ ∧ x.1 ∈ T.leafFinset) ∧
      ∀ z : U, hU.IsChild r₀ u₀ z →
        #(Finset.univ.filter fun x : U ↦ x ∈ hU.sector r₀ z ∧ x.1 ∈ T.leafFinset) ≤ t - 1 := by
  classical
  let H : SimpleGraph U := T.induce (U : Set V)
  let P : U → Prop := fun x ↦ x.1 ∈ T.leafFinset
  let leafSub : U → Finset U := fun u ↦ Finset.univ.filter fun x : U ↦ x ∈ hU.sector r₀ u ∧ P x
  have hroot_map : (Finset.univ.filter fun x : U ↦ x ∈ hU.sector r₀ r₀).map
      ⟨Subtype.val, Subtype.val_injective⟩ = U := by ext v; simp
  have hroot_card : #(leafSub r₀) = #(U ∩ T.leafFinset) := by
    have h := (card_sector_map_inter_eq hU r₀ r₀ (B := T.leafFinset)).symm
    rwa [hroot_map] at h
  let S_heavy : Finset U := Finset.univ.filter fun u : U ↦ t ≤ #(leafSub u)
  have hr₀_heavy : r₀ ∈ S_heavy := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
    have : t ≤ D * t := by simpa using Nat.mul_le_mul_right t (by omega : 1 ≤ D)
    omega⟩
  obtain ⟨u₀, hu₀_mem, hu₀_max⟩ :=
    Finset.exists_max_image S_heavy (fun u : U ↦ H.dist r₀ u) ⟨r₀, hr₀_heavy⟩
  have hu₀_ne : u₀ ≠ r₀ := by
    intro hu₀_eq
    have hu₀_dist0 : H.dist r₀ u₀ = 0 := by rw [hu₀_eq, H.dist_self]
    let ch₀ : Finset U := Finset.univ.filter (hU.IsChild r₀ r₀)
    have hdecomp : #(U ∩ T.leafFinset) = (if P r₀ then 1 else 0) + ∑ z ∈ ch₀, #(leafSub z) := by
      have hd := card_filter_sector_eq hU r₀ r₀ P
      change #(leafSub r₀) = (if P r₀ then 1 else 0) + ∑ z ∈ ch₀, #(leafSub z) at hd
      rwa [← hroot_card]
    have hch₀_card : #ch₀ ≤ D := by
      have hsub : ch₀.map ⟨Subtype.val, Subtype.val_injective⟩ ⊆ T.neighborFinset r₀.1 := by
        intro v hv; rcases Finset.mem_map.mp hv with ⟨z, hz, rfl⟩
        exact (T.mem_neighborFinset r₀.1 z.1).mpr (Finset.mem_filter.mp hz).2.adj
      exact (Finset.card_map _).symm.le.trans
        ((Finset.card_le_card hsub).trans ((T.degree_le_maxDegree r₀.1).trans hdeg))
    have hch₀_lt : ∀ z ∈ ch₀, #(leafSub z) ≤ t := fun z hz ↦ by
      have hdist1 : H.dist r₀ z = 1 := by
        have hv : H.dist r₀ z = H.dist r₀ r₀ + 1 := (Finset.mem_filter.mp hz).2.vertexLength_eq
        simpa [H.dist_self] using hv
      have hz_not : z ∉ S_heavy := fun hzS ↦ by have := hu₀_max z hzS; omega
      rw [Finset.mem_filter] at hz_not; push Not at hz_not
      have := hz_not (Finset.mem_univ z); omega
    have hsum_le : ∑ z ∈ ch₀, #(leafSub z) ≤ D * t :=
      (Finset.sum_le_sum hch₀_lt).trans
        (by rw [Finset.sum_const, smul_eq_mul]; exact Nat.mul_le_mul_right t hch₀_card)
    have hPr₀ : (if P r₀ then 1 else 0) ≤ 1 := by split_ifs <;> omega
    omega
  refine ⟨u₀, hu₀_ne, (Finset.mem_filter.mp hu₀_mem).2, fun z hzc ↦ ?_⟩
  have hdist : H.dist r₀ z = H.dist r₀ u₀ + 1 := hzc.vertexLength_eq
  have hz_not : z ∉ S_heavy := fun hzS ↦ by have := hu₀_max z hzS; omega
  rw [Finset.mem_filter] at hz_not; push Not at hz_not
  have hlt : #(leafSub z) < t := hz_not (Finset.mem_univ z)
  change #(leafSub z) ≤ t - 1; omega

private lemma exists_heavy_subtree_step {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} [DecidableRel T.Adj] {D t : ℕ} (hD : 2 ≤ D) (hdeg : T.maxDegree ≤ D)
    (ht : 1 ≤ t) {U : Finset V} (hU : (T.induce (U : Set V)).IsTree)
    (hU_leaves : D * t + 2 ≤ #(U ∩ T.leafFinset)) :
    ∃ C ⊆ U, (T.induce (C : Set V)).IsTree ∧
      (T.induce ((U \ C : Finset V) : Set V)).IsTree ∧
      t ≤ #(C ∩ T.leafFinset) ∧ #(C ∩ T.leafFinset) < D * t := by
  classical
  let H : SimpleGraph U := T.induce (U : Set V)
  obtain ⟨r, hr⟩ : U.Nonempty :=
    (Finset.card_pos.mp (by omega : 0 < #(U ∩ T.leafFinset))).mono Finset.inter_subset_left
  let r₀ : U := ⟨r, hr⟩
  obtain ⟨u₀, hu₀_ne, hu₀_ge, hu₀_ch⟩ := exists_max_dist_heavy_ne_root hD hdeg hU r₀ hU_leaves
  let P : U → Prop := fun x ↦ x.1 ∈ T.leafFinset
  let leafSub : U → Finset U := fun u ↦ Finset.univ.filter fun x : U ↦ x ∈ hU.sector r₀ u ∧ P x
  let C : Finset V :=
    (Finset.univ.filter fun x : U ↦ x ∈ hU.sector r₀ u₀).map ⟨Subtype.val, Subtype.val_injective⟩
  have hC_sub : C ⊆ U := fun v hv ↦ by rcases Finset.mem_map.mp hv with ⟨x, -, rfl⟩; exact x.2
  have hcard_C : #(C ∩ T.leafFinset) = #(leafSub u₀) :=
    card_sector_map_inter_eq hU r₀ u₀ (B := T.leafFinset)
  let p : U := hU.treeParent r₀ u₀
  have hp : hU.IsChild r₀ p u₀ := hU.isChild_treeParent hu₀_ne
  have hC_coe : (C : Set V) = Subtype.val '' H.bridgeReachSet u₀ p := by
    rw [← sector_eq_bridgeReachSet_of_isChild_local hU hp]; ext v; simp [C]
  have hUC_coe : ((U \ C : Finset V) : Set V) = Subtype.val '' H.bridgeReachSet p u₀ := by
    rw [← sector_compl_eq_bridgeReachSet_of_isChild_local hU hp]; ext v
    simp only [Finset.coe_sdiff, Set.mem_sdiff, Finset.mem_coe, Set.mem_image, Set.mem_compl_iff]
    refine ⟨fun ⟨hvU, hvC⟩ ↦ ⟨⟨v, hvU⟩, fun hsec ↦ hvC ?_, rfl⟩, fun ⟨x, hxnot, hxv⟩ ↦ ?_⟩
    · simp only [C, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
        Function.Embedding.coeFn_mk]; exact ⟨⟨v, hvU⟩, hsec, rfl⟩
    · subst hxv; refine ⟨x.2, fun hxC ↦ ?_⟩
      simp only [C, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
        Function.Embedding.coeFn_mk] at hxC
      rcases hxC with ⟨y, hysec, hyx⟩; exact hxnot (Subtype.ext hyx ▸ hysec)
  have hC_tree : (T.induce (C : Set V)).IsTree := hC_coe ▸
    (induceInduceIso T (U : Set V) (H.bridgeReachSet u₀ p)).isTree_iff.mp
      (hU.isTree_induce_bridgeReachSet u₀ p)
  have hUC_tree : (T.induce ((U \ C : Finset V) : Set V)).IsTree := hUC_coe ▸
    (induceInduceIso T (U : Set V) (H.bridgeReachSet p u₀)).isTree_iff.mp
      (hU.isTree_induce_bridgeReachSet p u₀)
  have hC_lt : #(leafSub u₀) < D * t := by
    let ch : Finset U := Finset.univ.filter (hU.IsChild r₀ u₀)
    have hdecomp : #(leafSub u₀) = (if P u₀ then 1 else 0) + ∑ z ∈ ch, #(leafSub z) :=
      card_filter_sector_eq hU r₀ u₀ P
    have hzp_ne : ∀ z ∈ ch, z ≠ p := fun z hz hzp ↦ by
      have hd1 := (Finset.mem_filter.mp hz).2.vertexLength_eq
      have hd2 := hp.vertexLength_eq; subst hzp; omega
    by_cases hPu₀ : P u₀
    · have hl : T.IsLeaf u₀.1 := T.mem_leafFinset.mp hPu₀
      have hch_empty : ch = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun z hz ↦
        hzp_ne z hz (Subtype.ext (hl.eq_of_adj (Finset.mem_filter.mp hz).2.adj hp.adj.symm))
      have h1 : #(leafSub u₀) = 1 := by simp [hdecomp, hPu₀, hch_empty]
      have h2le : 2 ≤ D * t := by simpa using Nat.mul_le_mul hD ht
      omega
    · have hp_mem : p.1 ∈ T.neighborFinset u₀.1 := (T.mem_neighborFinset u₀.1 p.1).mpr hp.adj.symm
      have hsub : ch.map ⟨Subtype.val, Subtype.val_injective⟩ ⊆
          (T.neighborFinset u₀.1).erase p.1 := fun v hv ↦ by
        rcases Finset.mem_map.mp hv with ⟨z, hz, rfl⟩
        exact Finset.mem_erase.mpr ⟨fun h ↦ hzp_ne z hz (Subtype.ext h),
          (T.mem_neighborFinset u₀.1 z.1).mpr (Finset.mem_filter.mp hz).2.adj⟩
      have hch_card : #ch ≤ D - 1 := (Finset.card_map _).symm.le.trans <|
        (Finset.card_le_card hsub).trans <| (Finset.card_erase_of_mem hp_mem).le.trans <|
          Nat.sub_le_sub_right ((T.degree_le_maxDegree u₀.1).trans hdeg) 1
      have hsum_le : ∑ z ∈ ch, #(leafSub z) ≤ (D - 1) * (t - 1) :=
        (Finset.sum_le_sum fun z hz ↦ hu₀_ch z (Finset.mem_filter.mp hz).2).trans
          (by rw [Finset.sum_const, smul_eq_mul]; exact Nat.mul_le_mul_right (t - 1) hch_card)
      have hlt_Dt : (D - 1) * (t - 1) < D * t :=
        (Nat.mul_le_mul_left (D - 1) (Nat.sub_le t 1)).trans_lt
          (Nat.mul_lt_mul_of_pos_right (by omega) (by omega))
      have h0 : #(leafSub u₀) = ∑ z ∈ ch, #(leafSub z) := by simp [hdecomp, hPu₀]
      exact h0.trans_lt (hsum_le.trans_lt hlt_Dt)
  exact ⟨C, hC_sub, hC_tree, hUC_tree, hcard_C.symm ▸ hu₀_ge, hcard_C.symm ▸ hC_lt⟩

private lemma exists_heavy_subtree_partition_on {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} [DecidableRel T.Adj] {D t : ℕ} (hD : 2 ≤ D) (hdeg : T.maxDegree ≤ D)
    (ht : 1 ≤ t) :
    ∀ {M : ℕ}, 1 ≤ M → ∀ {U : Finset V}, (T.induce (U : Set V)).IsTree →
      M * (D * t) ≤ #(U ∩ T.leafFinset) →
      ∃ C : Fin M → Finset V,
        Pairwise (fun i j ↦ Disjoint (C i) (C j)) ∧ Finset.univ.biUnion C = U ∧
        (∀ i : Fin M, (T.induce (C i : Set V)).IsTree) ∧
        (∀ i : Fin M, t ≤ #(C i ∩ T.leafFinset))
  | 0, hM, _, _, _ => absurd hM (by omega)
  | 1, _, U, hU, hleaves =>
    ⟨fun _ ↦ U, fun i j hij ↦ absurd (Subsingleton.elim i j) hij, by ext x; simp, fun _ ↦ hU,
      fun _ ↦ (show t ≤ 1 * (D * t) by
        rw [one_mul]; simpa using Nat.mul_le_mul_right t (by omega : 1 ≤ D)).trans hleaves⟩
  | n + 2, _, U, hU, hleaves => by
    have h2Dt : 2 * (D * t) ≤ (n + 2) * (D * t) := Nat.mul_le_mul_right (D * t) (by omega)
    have hDt2 : 2 ≤ D * t := by simpa using Nat.mul_le_mul hD ht
    obtain ⟨C₀, hC₀_sub, hC₀_tree, hUC₀_tree, hC₀_ge, hC₀_lt⟩ :=
      exists_heavy_subtree_step hD hdeg ht hU (by omega)
    have hrem_leaves : (n + 1) * (D * t) ≤ #((U \ C₀) ∩ T.leafFinset) := by
      have hmul : (n + 2) * (D * t) = (n + 1) * (D * t) + D * t := by ring
      have hsub_inter : (U ∩ T.leafFinset) ∩ C₀ = C₀ ∩ T.leafFinset := by
        ext x; simp only [Finset.mem_inter]; exact ⟨fun ⟨⟨_, hL⟩, hC⟩ ↦ ⟨hC, hL⟩,
          fun ⟨hC, hL⟩ ↦ ⟨⟨hC₀_sub hC, hL⟩, hC⟩⟩
      have hcard_part := Finset.card_inter_add_card_sdiff (U ∩ T.leafFinset) C₀
      have hsdiff_eq : (U ∩ T.leafFinset) \ C₀ = (U \ C₀) ∩ T.leafFinset := by
        ext x; simp [and_right_comm]
      rw [hsub_inter, hsdiff_eq] at hcard_part; omega
    obtain ⟨C', hC'_disj, hC'_union, hC'_tree, hC'_ge⟩ :=
      exists_heavy_subtree_partition_on hD hdeg ht (by omega : 1 ≤ n + 1) hUC₀_tree hrem_leaves
    let C : Fin (n + 2) → Finset V := Fin.cons C₀ C'
    have hC₀_disj : ∀ i : Fin (n + 1), Disjoint C₀ (C' i) := fun i ↦
      Finset.disjoint_left.mpr fun x hx₀ hxi ↦
        (Finset.mem_sdiff.mp (hC'_union ▸ Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hxi⟩)).2 hx₀
    refine ⟨C, ?_, ?_, fun i ↦ Fin.cases hC₀_tree hC'_tree i, fun i ↦ Fin.cases hC₀_ge hC'_ge i⟩
    · intro i j hij
      rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i', rfl⟩ <;>
        rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j', rfl⟩
      · exact absurd rfl hij
      · simpa [C] using hC₀_disj j'
      · simpa [C] using (hC₀_disj i').symm
      · simpa [C] using hC'_disj fun h ↦ hij (congrArg Fin.succ h)
    · ext x; rw [Finset.mem_biUnion]
      refine ⟨?_, fun hxU ↦ ?_⟩
      · rintro ⟨i, -, hxi⟩
        rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i', rfl⟩
        · exact hC₀_sub (by simpa [C] using hxi)
        · exact (Finset.mem_sdiff.mp
            (hC'_union ▸ Finset.mem_biUnion.mpr ⟨i', Finset.mem_univ i', by simpa [C] using hxi⟩)).1
      · by_cases hx₀ : x ∈ C₀
        · exact ⟨0, Finset.mem_univ 0, by simpa [C] using hx₀⟩
        · rcases Finset.mem_biUnion.mp (hC'_union.symm ▸ Finset.mem_sdiff.mpr ⟨hxU, hx₀⟩) with
            ⟨i', -, hxi'⟩
          exact ⟨i'.succ, Finset.mem_univ _, by simpa [C] using hxi'⟩

/-- For any finite tree `T` with maximum degree at most `D` (`2 ≤ D`), parameters `1 ≤ t` and
`1 ≤ M`, and at least `M * D * t` leaves, `V` partitions into `M` pairwise disjoint vertex subsets
`C i` (`i : Fin M`) each inducing a subtree of `T` and containing at least `t` leaves of `T`. -/
theorem exists_heavy_tree_partition {V : Type*} [Fintype V] [DecidableEq V] {T : SimpleGraph V}
    [DecidableRel T.Adj] (hT : T.IsTree) {D t M : ℕ} (hD : 2 ≤ D) (hdeg : T.maxDegree ≤ D)
    (ht : 1 ≤ t) (hM : 1 ≤ M) (hleaves : M * D * t ≤ T.leafFinset.card) :
    ∃ C : Fin M → Finset V,
      Pairwise (fun i j ↦ Disjoint (C i) (C j)) ∧ Finset.univ.biUnion C = Finset.univ ∧
      (∀ i : Fin M, (T.induce (C i : Set V)).IsTree) ∧
      (∀ i : Fin M, t ≤ #(C i ∩ T.leafFinset)) := by
  have huniv_tree : (T.induce ((Finset.univ : Finset V) : Set V)).IsTree := by
    rw [Finset.coe_univ]; exact (induceUnivIso T).isTree_iff.mpr hT
  have huniv_leaves : M * (D * t) ≤ #(Finset.univ ∩ T.leafFinset) := by
    rw [Finset.univ_inter]; simpa [Nat.mul_assoc] using hleaves
  exact exists_heavy_subtree_partition_on hD hdeg ht hM huniv_tree huniv_leaves

end HeavyPartition

/-! ### 2. Quotient Tree of an Induced-Subtree Partition -/

section QuotientTree

/-- Quotient simple graph obtained by contracting a family `C : ι → Finset V` of vertex subsets of
`G`: distinct indices `i ≠ j` are adjacent iff an edge of `G` joins `C i` and `C j`. -/
@[expose, nolint defsWithUnderscore]
def partitionQuotientGraph {V ι : Type*} (G : SimpleGraph V) (C : ι → Finset V) :
    SimpleGraph ι where
  Adj i j := i ≠ j ∧ ∃ u ∈ C i, ∃ v ∈ C j, G.Adj u v
  symm := ⟨fun _ _ ⟨hne, u, hu, v, hv, hadj⟩ ↦ ⟨hne.symm, v, hv, u, hu, hadj.symm⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Definitional unfolding of adjacency in `partitionQuotientGraph`. -/
theorem partitionQuotientGraph_def {V ι : Type*} (G : SimpleGraph V) (C : ι → Finset V) (i j : ι) :
    (partitionQuotientGraph G C).Adj i j = (i ≠ j ∧ ∃ u ∈ C i, ∃ v ∈ C j, G.Adj u v) := rfl

@[simp, grind =]
theorem partitionQuotientGraph_adj {V ι : Type*} {G : SimpleGraph V} {C : ι → Finset V} {i j : ι} :
    (partitionQuotientGraph G C).Adj i j ↔ i ≠ j ∧ ∃ u ∈ C i, ∃ v ∈ C j, G.Adj u v := Iff.rfl

private noncomputable def partIndex {V : Type*} {M : ℕ} {C : Fin M → Finset V}
    (hcover : ∀ x : V, ∃ i : Fin M, x ∈ C i) (x : V) : Fin M :=
  Classical.choose (hcover x)

private lemma mem_part_partIndex {V : Type*} {M : ℕ} {C : Fin M → Finset V}
    (hcover : ∀ x : V, ∃ i : Fin M, x ∈ C i) (x : V) :
    x ∈ C (partIndex hcover x) :=
  Classical.choose_spec (hcover x)

private lemma partIndex_eq_iff {V : Type*} {M : ℕ} {C : Fin M → Finset V}
    (hdisj : Pairwise (fun i j ↦ Disjoint (C i) (C j)))
    (hcover : ∀ x : V, ∃ i : Fin M, x ∈ C i) {x : V} {i : Fin M} :
    partIndex hcover x = i ↔ x ∈ C i :=
  ⟨by rintro rfl; exact mem_part_partIndex hcover x, fun hxi ↦ by
    by_contra hne
    exact Finset.disjoint_left.mp (hdisj hne) (mem_part_partIndex hcover x) hxi⟩

private lemma reachable_partitionQuotientGraph_walk {V : Type*} {G : SimpleGraph V} {M : ℕ}
    {C : Fin M → Finset V} (hcover : ∀ x : V, ∃ i : Fin M, x ∈ C i) :
    ∀ {x y : V}, G.Walk x y →
      (partitionQuotientGraph G C).Reachable (partIndex hcover x) (partIndex hcover y)
  | _, _, .nil => .rfl
  | x, _, .cons (v := z) hxz p => by
    have ih := reachable_partitionQuotientGraph_walk hcover p
    by_cases heq : partIndex hcover x = partIndex hcover z
    · exact heq ▸ ih
    · exact (show (partitionQuotientGraph G C).Adj (partIndex hcover x) (partIndex hcover z) from
        ⟨heq, x, mem_part_partIndex hcover x, z, mem_part_partIndex hcover z, hxz⟩).reachable.trans
        ih

private lemma connected_partitionQuotientGraph {V : Type*} {G : SimpleGraph V}
    (hG : G.Connected) {M : ℕ} {C : Fin M → Finset V}
    (hdisj : Pairwise (fun i j ↦ Disjoint (C i) (C j)))
    (hcover : ∀ x : V, ∃ i : Fin M, x ∈ C i)
    (hne : ∀ i : Fin M, (C i).Nonempty) :
    (partitionQuotientGraph G C).Connected := by
  obtain ⟨x₀⟩ := hG.nonempty
  refine { preconnected := fun i j ↦ ?_, nonempty := ⟨partIndex hcover x₀⟩ }
  obtain ⟨u, hu⟩ := hne i
  obtain ⟨v, hv⟩ := hne j
  obtain ⟨p⟩ := hG.preconnected u v
  have hreach := reachable_partitionQuotientGraph_walk hcover p
  rwa [(partIndex_eq_iff hdisj hcover).mpr hu, (partIndex_eq_iff hdisj hcover).mpr hv] at hreach

private lemma card_internal_edges_eq {V : Type*} [Fintype V] {T : SimpleGraph V}
    [DecidableRel T.Adj] {M : ℕ} {C : Fin M → Finset V}
    (hdisj : Pairwise (fun i j ↦ Disjoint (C i) (C j))) (hcover : ∀ x : V, ∃ i : Fin M, x ∈ C i)
    (htree : ∀ i : Fin M, (T.induce (C i : Set V)).IsTree) (i : Fin M) :
    #(T.edgeFinset.filter (fun e ↦ Sym2.map (partIndex hcover) e = s(i, i))) + 1 = #(C i) := by
  classical
  let H := T.induce (C i : Set V)
  let emb : Sym2 (C i) ↪ Sym2 V := ⟨Sym2.map Subtype.val, Sym2.map.injective Subtype.val_injective⟩
  have hmap : H.edgeFinset.map emb =
      T.edgeFinset.filter (fun e ↦ Sym2.map (partIndex hcover) e = s(i, i)) := by
    ext e; induction e using Sym2.ind with | _ u v =>
      simp only [Finset.mem_map, mem_edgeFinset, mem_edgeSet, Finset.mem_filter, emb,
        Function.Embedding.coeFn_mk]
      refine ⟨?_, fun ⟨hadj, hdiag⟩ ↦ ?_⟩
      · rintro ⟨e', he', heq⟩; induction e' using Sym2.ind with | _ a b =>
          have hadj : T.Adj a.1 b.1 := he'
          have ha := (partIndex_eq_iff hdisj hcover).mpr a.2
          have hb := (partIndex_eq_iff hdisj hcover).mpr b.2
          rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact ⟨hadj, by simp [ha, hb]⟩
          · exact ⟨hadj.symm, by simp [ha, hb]⟩
      · have hqi : partIndex hcover u = i ∧ partIndex hcover v = i := by
          rcases Sym2.eq_iff.mp hdiag with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact ⟨h1, h2⟩
        exact ⟨s(⟨u, (partIndex_eq_iff hdisj hcover).mp hqi.1⟩,
          ⟨v, (partIndex_eq_iff hdisj hcover).mp hqi.2⟩), hadj, rfl⟩
  rw [← hmap, Finset.card_map]
  exact (htree i).card_edgeFinset.trans (Fintype.card_coe (C i))

private lemma quotient_isTree_and_unique_cross_edge {V : Type*} [Fintype V] {T : SimpleGraph V}
    [DecidableRel T.Adj] (hT : T.IsTree) {M : ℕ} {C : Fin M → Finset V}
    (hdisj : Pairwise (fun i j ↦ Disjoint (C i) (C j))) (hcover : ∀ x : V, ∃ i : Fin M, x ∈ C i)
    (htree : ∀ i : Fin M, (T.induce (C i : Set V)).IsTree) :
    let Q := partitionQuotientGraph T C
    ∀ [DecidableRel Q.Adj], Q.IsTree ∧ ∀ e' ∈ Q.edgeFinset,
      #(T.edgeFinset.filter (fun e ↦ Sym2.map (partIndex hcover) e = e')) = 1 := by
  classical
  intro Q _
  have hne : ∀ i : Fin M, (C i).Nonempty := fun i ↦
    let ⟨⟨x, hx⟩⟩ := (htree i).connected.nonempty; ⟨x, hx⟩
  have hQconn : Q.Connected := connected_partitionQuotientGraph hT.connected hdisj hcover hne
  let q := partIndex hcover
  let diagEmb : Fin M ↪ Sym2 (Fin M) :=
    ⟨fun i ↦ s(i, i), fun i j h ↦ by rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩ <;> exact h1⟩
  let diagFinset : Finset (Sym2 (Fin M)) := Finset.univ.map diagEmb
  let target : Finset (Sym2 (Fin M)) := diagFinset ∪ Q.edgeFinset
  have hdisj_target : Disjoint diagFinset Q.edgeFinset :=
    Finset.disjoint_left.mpr fun e hdiag hQedge ↦ by
      rcases Finset.mem_map.mp hdiag with ⟨i, -, rfl⟩
      exact Q.not_isDiag_of_mem_edgeSet (Q.mem_edgeFinset.mp hQedge) rfl
  have hmaps : (T.edgeFinset : Set (Sym2 V)).MapsTo (Sym2.map q) (target : Set (Sym2 (Fin M))) := by
    intro e he; have he' : e ∈ T.edgeFinset := he; rw [Finset.mem_coe]
    induction e using Sym2.ind with | _ u v =>
      rw [T.mem_edgeFinset, T.mem_edgeSet] at he'; rw [Finset.mem_union]
      by_cases hquv : q u = q v
      · left; change s(q u, q v) ∈ diagFinset; rw [hquv]
        exact Finset.mem_map.mpr ⟨q v, Finset.mem_univ _, rfl⟩
      · exact Or.inr (Q.mem_edgeFinset.mpr
          ⟨hquv, u, mem_part_partIndex hcover u, v, mem_part_partIndex hcover v, he'⟩)
  have hfiber := Finset.card_eq_sum_card_fiberwise hmaps
  rw [Finset.sum_union hdisj_target, Finset.sum_map] at hfiber
  have hsum_V : ∑ i : Fin M, #(C i) = Fintype.card V := by
    have hunion : Finset.univ.biUnion C = Finset.univ := by ext x; simp [hcover x]
    have hpw : Set.PairwiseDisjoint ((Finset.univ : Finset (Fin M)) : Set (Fin M)) C :=
      fun i _ j _ hij ↦ hdisj hij
    rw [← Finset.card_univ, ← hunion, Finset.card_biUnion hpw]
  have hsum_in : (∑ i : Fin M, #(T.edgeFinset.filter (fun e ↦ Sym2.map q e = diagEmb i))) + M =
      Fintype.card V := by
    have hd_eq : ∀ i : Fin M,
        #(T.edgeFinset.filter (fun e ↦ Sym2.map q e = diagEmb i)) + 1 = #(C i) :=
      card_internal_edges_eq hdisj hcover htree
    calc (∑ i : Fin M, #(T.edgeFinset.filter (fun e ↦ Sym2.map q e = diagEmb i))) + M
        = ∑ i : Fin M, (#(T.edgeFinset.filter (fun e ↦ Sym2.map q e = diagEmb i)) + 1) := by
          simp [Finset.sum_add_distrib]
      _ = ∑ i : Fin M, #(C i) := Finset.sum_congr rfl fun i _ ↦ hd_eq i
      _ = Fintype.card V := hsum_V
  have hTcard : #T.edgeFinset + 1 = Fintype.card V := hT.card_edgeFinset
  have hcross_pos : ∀ e' ∈ Q.edgeFinset,
      1 ≤ #(T.edgeFinset.filter (fun e ↦ Sym2.map q e = e')) := fun e' he' ↦ by
    induction e' using Sym2.ind with | _ i j =>
      rw [Q.mem_edgeFinset, Q.mem_edgeSet, partitionQuotientGraph_adj] at he'
      rcases he' with ⟨_, u, hu, v, hv, huv⟩
      refine Finset.card_pos.mpr ⟨s(u, v), Finset.mem_filter.mpr ⟨T.mem_edgeFinset.mpr huv, ?_⟩⟩
      change s(partIndex hcover u, partIndex hcover v) = s(i, j)
      rw [(partIndex_eq_iff hdisj hcover).mpr hu, (partIndex_eq_iff hdisj hcover).mpr hv]
  have hQedges_le := (Finset.card_eq_sum_ones Q.edgeFinset).trans_le (Finset.sum_le_sum hcross_pos)
  have hedge_card : Nat.card Q.edgeSet = #Q.edgeFinset := by
    rw [Nat.card_eq_fintype_card, ← Set.toFinset_card Q.edgeSet]; congr 1
  have hM_le_Qedges : M ≤ #Q.edgeFinset + 1 := by
    have hc := hQconn.card_vert_le_card_edgeSet_add_one; rwa [Nat.card_fin, hedge_card] at hc
  have hQcard_eq : #Q.edgeFinset + 1 = M := by omega
  have hQtree : Q.IsTree := by
    rw [isTree_iff_connected_and_card, hedge_card, Nat.card_fin]; exact ⟨hQconn, hQcard_eq⟩
  have hsum_eq : ∑ _ ∈ Q.edgeFinset, 1 =
      ∑ e' ∈ Q.edgeFinset, #(T.edgeFinset.filter (fun e ↦ Sym2.map q e = e')) := by simp; omega
  exact ⟨hQtree, fun e' he' ↦ ((Finset.sum_eq_sum_iff_of_le hcross_pos).mp hsum_eq e' he').symm⟩

/-- Contracting a pairwise disjoint covering family `C : Fin M → Finset V` of induced subtrees of a
finite tree `T` produces a quotient tree. -/
theorem isTree_partitionQuotientGraph {V : Type*} [Finite V] {T : SimpleGraph V} (hT : T.IsTree)
    {M : ℕ} {C : Fin M → Finset V} (hdisj : Pairwise (fun i j ↦ Disjoint (C i) (C j)))
    (hcover : ∀ x : V, ∃ i : Fin M, x ∈ C i)
    (htree : ∀ i : Fin M, (T.induce (C i : Set V)).IsTree) :
    (partitionQuotientGraph T C).IsTree := by
  classical
  cases nonempty_fintype V
  exact (quotient_isTree_and_unique_cross_edge hT hdisj hcover htree).1

private lemma edgeDirichletEnergy_comp_partIndex {V : Type*} [Fintype V] {T : SimpleGraph V}
    [DecidableRel T.Adj] (hT : T.IsTree) {M : ℕ} {C : Fin M → Finset V}
    (hdisj : Pairwise (fun i j ↦ Disjoint (C i) (C j))) (hcover : ∀ x : V, ∃ i : Fin M, x ∈ C i)
    (htree : ∀ i : Fin M, (T.induce (C i : Set V)).IsTree)
    [DecidableRel (partitionQuotientGraph T C).Adj] (g : Fin M → ℝ) :
    T.edgeDirichletEnergy (fun x ↦ g (partIndex hcover x)) =
      (partitionQuotientGraph T C).edgeDirichletEnergy g := by
  classical
  let Q := partitionQuotientGraph T C
  let q := partIndex hcover
  obtain ⟨_, hall_one⟩ := quotient_isTree_and_unique_cross_edge hT hdisj hcover htree
  let sqDiffV : Sym2 V → ℝ := Sym2.lift ⟨fun u v ↦ (g (q u) - g (q v)) ^ 2, fun _ _ ↦ by ring⟩
  let sqDiffQ : Sym2 (Fin M) → ℝ := Sym2.lift ⟨fun i j ↦ (g i - g j) ^ 2, fun _ _ ↦ by ring⟩
  have hlift : ∀ e : Sym2 V, sqDiffV e = sqDiffQ (Sym2.map q e) := Sym2.ind fun _ _ ↦ rfl
  let crossEdges : Finset (Sym2 V) := T.edgeFinset.filter (fun e ↦ Sym2.map q e ∈ Q.edgeFinset)
  have hsub_zero : ∑ e ∈ T.edgeFinset, sqDiffV e = ∑ e ∈ crossEdges, sqDiffV e := by
    refine (Finset.sum_subset (Finset.filter_subset _ _) fun e he hnot ↦ ?_).symm
    rw [Finset.mem_filter] at hnot; push Not at hnot; have hnotQ := hnot he
    induction e using Sym2.ind with | _ u v =>
      rw [T.mem_edgeFinset, T.mem_edgeSet] at he
      by_cases hquv : q u = q v
      · simp [sqDiffV, hquv]
      · exact (hnotQ (Q.mem_edgeFinset.mpr
          ⟨hquv, u, mem_part_partIndex hcover u, v, mem_part_partIndex hcover v, he⟩)).elim
  have hmaps : (crossEdges : Set (Sym2 V)).MapsTo (Sym2.map q) Q.edgeFinset :=
    fun _ he ↦ (Finset.mem_filter.mp he).2
  rw [T.edgeDirichletEnergy_eq_sum_edgeFinset, Q.edgeDirichletEnergy_eq_sum_edgeFinset]
  change ∑ e ∈ T.edgeFinset, sqDiffV e = ∑ e' ∈ Q.edgeFinset, sqDiffQ e'
  rw [hsub_zero, ← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun e' he' ↦ ?_
  have hfib_eq : crossEdges.filter (fun e ↦ Sym2.map q e = e') =
      T.edgeFinset.filter (fun e ↦ Sym2.map q e = e') := by
    ext e; simp only [Finset.mem_filter, crossEdges]
    exact ⟨fun ⟨⟨heT, _⟩, heq⟩ ↦ ⟨heT, heq⟩, fun ⟨heT, heq⟩ ↦ ⟨⟨heT, heq ▸ he'⟩, heq⟩⟩
  rw [hfib_eq, Finset.sum_congr rfl (g := fun _ ↦ sqDiffQ e') fun e he ↦ by
    rw [hlift, (Finset.mem_filter.mp he).2]]
  rw [Finset.sum_const, hall_one e' he', one_smul]

end QuotientTree

/-! ### 3. Low-Degree Independent Set in a Quotient Tree -/

section QuotientIndepSet

private lemma one_le_degree_of_isTree_of_nontrivial {W : Type*} [Fintype W] [Nontrivial W]
    {Q : SimpleGraph W} [DecidableRel Q.Adj] (hQ : Q.IsTree) (v : W) : 1 ≤ Q.degree v := by
  obtain ⟨u, huv⟩ := exists_ne v
  obtain ⟨p⟩ := hQ.connected.preconnected v u
  cases p with
  | nil => exact absurd rfl huv.symm
  | @cons _ w _ hvw _ => exact (Q.degree_pos_iff_exists_adj v).mpr ⟨w, hvw⟩

/-- Every finite tree `Q` on `4 * k` vertices (`1 ≤ k`) contains an independent set `I` of
cardinality `k` whose vertices all have degree at most `2` in `Q`. -/
theorem exists_indepSet_degree_le_two_of_isTree {W : Type*} [Fintype W] {Q : SimpleGraph W}
    [DecidableRel Q.Adj] (hQ : Q.IsTree) {k : ℕ} (hk : 1 ≤ k) (hcard : Fintype.card W = 4 * k) :
    ∃ I : Finset W, I.card = k ∧ Q.IsIndepSet (I : Set W) ∧ ∀ i ∈ I, Q.degree i ≤ 2 := by
  classical
  have : Nontrivial W := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  let S : Finset W := Finset.univ.filter fun i : W ↦ Q.degree i ≤ 2
  let Sc : Finset W := Finset.univ.filter fun i : W ↦ ¬ Q.degree i ≤ 2
  have hdisj_S : Disjoint S Sc := Finset.disjoint_filter_filter_not _ _ _
  have hunion_S : S ∪ Sc = Finset.univ := Finset.filter_union_filter_not_eq _ _
  have hcard_part : #S + #Sc = 4 * k := by
    rw [← Finset.card_union_of_disjoint hdisj_S, hunion_S, Finset.card_univ, hcard]
  have hsum_deg : ∑ i : W, Q.degree i = 8 * k - 2 := by
    have := Q.sum_degrees_eq_twice_card_edges; have := hQ.card_edgeFinset; omega
  have hsum_S : #S ≤ ∑ i ∈ S, Q.degree i := (Finset.card_eq_sum_ones S).trans_le
    (Finset.sum_le_sum fun i _ ↦ one_le_degree_of_isTree_of_nontrivial hQ i)
  have hsum_Sc : 3 * #Sc ≤ ∑ i ∈ Sc, Q.degree i :=
    (by simp [Nat.mul_comm] : 3 * #Sc = ∑ _ ∈ Sc, 3).trans_le
      (Finset.sum_le_sum fun i hi ↦ by have := (Finset.mem_filter.mp hi).2; omega)
  have hsum_split : (∑ i ∈ S, Q.degree i) + (∑ i ∈ Sc, Q.degree i) = 8 * k - 2 := by
    rw [← Finset.sum_union hdisj_S, hunion_S]; exact hsum_deg
  let HS : SimpleGraph S := Q.induce (S : Set W)
  let col : HS.Coloring (Fin 2) :=
    (hQ.isAcyclic.comap (Embedding.induce (G := Q) (S : Set W)).toHom
      (Embedding.induce (G := Q) (S : Set W)).injective).coloringTwo
  let C₀ : Finset S := Finset.univ.filter fun x : S ↦ col x = 0
  let C₁ : Finset S := Finset.univ.filter fun x : S ↦ ¬ col x = 0
  have hcolor_sum : #C₀ + #C₁ = #S := by
    simpa [C₀, C₁] using Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset S))
      (fun x : S ↦ col x = 0)
  obtain ⟨C_big, hk_big, c, hcol_eq⟩ :
      ∃ C_big : Finset S, k ≤ #C_big ∧ ∃ c : Fin 2, ∀ x ∈ C_big, col x = c := by
    by_cases hc₀ : k ≤ #C₀
    · exact ⟨C₀, hc₀, 0, fun x hx ↦ (Finset.mem_filter.mp hx).2⟩
    · refine ⟨C₁, by omega, 1, fun x hx ↦ ?_⟩
      have hval_ne : (col x).1 ≠ 0 := fun h ↦ (Finset.mem_filter.mp hx).2 (Fin.ext h)
      have hlt : (col x).1 < 2 := (col x).2
      ext; change (col x).1 = 1; omega
  obtain ⟨I', hI'_sub, hI'_card⟩ := Finset.exists_subset_card_eq hk_big
  refine ⟨I'.map ⟨Subtype.val, Subtype.val_injective⟩, (Finset.card_map _).trans hI'_card, ?_, ?_⟩
  · intro u hu v hv _ hadj
    rcases Finset.mem_map.mp (Finset.mem_coe.mp hu) with ⟨x, hxI', rfl⟩
    rcases Finset.mem_map.mp (Finset.mem_coe.mp hv) with ⟨y, hyI', rfl⟩
    exact col.valid hadj ((hcol_eq x (hI'_sub hxI')).trans (hcol_eq y (hI'_sub hyI')).symm)
  · intro i hi; rcases Finset.mem_map.mp hi with ⟨x, -, rfl⟩; exact (Finset.mem_filter.mp x.2).2

end QuotientIndepSet

/-! ### 4. Piecewise-Constant Test Subspace and Higher Steklov Eigenvalue Bound -/

section SteklovBound

private lemma edgeDirichletEnergy_eq_sum_sq_mul_degree_of_isIndepSet {W : Type*} [Fintype W]
    {Q : SimpleGraph W} [DecidableRel Q.Adj] {I : Finset W}
    (hIndep : Q.IsIndepSet (I : Set W)) {g : W → ℝ} (hsupp : ∀ i, i ∉ I → g i = 0) :
    Q.edgeDirichletEnergy g = ∑ i ∈ I, (g i) ^ 2 * (Q.degree i : ℝ) := by
  classical
  have hprod_zero : ∀ i j : W, Q.Adj i j → g i * g j = 0 := fun i j hadj ↦ by
    by_cases hi : i ∈ I
    · by_cases hj : j ∈ I
      · exact absurd hadj (hIndep hi hj (Q.ne_of_adj hadj))
      · rw [hsupp j hj, mul_zero]
    · rw [hsupp i hi, zero_mul]
  have hterm : ∀ i j : W, (if Q.Adj i j then (g i - g j) ^ 2 else 0) =
      (if Q.Adj i j then (g i) ^ 2 else 0) + (if Q.Adj i j then (g j) ^ 2 else 0) := fun i j ↦ by
    by_cases hadj : Q.Adj i j
    · simp only [hadj, ↓reduceIte]; nlinarith [hprod_zero i j hadj]
    · simp [hadj]
  have hsum₁ : ∀ i : W, (∑ j : W, if Q.Adj i j then (g i) ^ 2 else 0) =
      (g i) ^ 2 * (Q.degree i : ℝ) := fun i ↦ by
    rw [← Finset.sum_filter]
    have hflt : (Finset.univ.filter fun j : W ↦ Q.Adj i j) = Q.neighborFinset i := by
      ext j; simp [Q.mem_neighborFinset]
    rw [hflt, Finset.sum_const, Q.card_neighborFinset_eq_degree, nsmul_eq_mul, mul_comm]
  have hsum₂ : (∑ i : W, ∑ j : W, if Q.Adj i j then (g j) ^ 2 else 0) =
      ∑ j : W, (g j) ^ 2 * (Q.degree j : ℝ) := by
    rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun j _ ↦
      (Finset.sum_congr rfl fun i _ ↦ by simp [Q.adj_comm]).trans (hsum₁ j)
  rw [Q.edgeDirichletEnergy_def]; simp_rw [hterm, Finset.sum_add_distrib, hsum₁, hsum₂]
  have hall : ∑ i : W, (g i) ^ 2 * (Q.degree i : ℝ) = ∑ i ∈ I, (g i) ^ 2 * (Q.degree i : ℝ) :=
    (Finset.sum_subset (Finset.subset_univ I) fun i _ hi ↦ by rw [hsupp i hi]; ring).symm
  rw [hall]; ring

private lemma two_div_mem_steklovUpperBounds_of_partition {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} [DecidableRel T.Adj] (hT : T.IsTree) {B : Finset V} {M t k : ℕ}
    (ht : 1 ≤ t) {C : Fin M → Finset V} (hdisj : Pairwise (fun i j ↦ Disjoint (C i) (C j)))
    (hcover : ∀ x : V, ∃ i : Fin M, x ∈ C i)
    (htree : ∀ i : Fin M, (T.induce (C i : Set V)).IsTree) (hheavy : ∀ i : Fin M, t ≤ #(C i ∩ B))
    [DecidableRel (partitionQuotientGraph T C).Adj] {I : Finset (Fin M)} (hI_card : #I = k)
    (hI_indep : (partitionQuotientGraph T C).IsIndepSet (I : Set (Fin M)))
    (hI_deg : ∀ i ∈ I, (partitionQuotientGraph T C).degree i ≤ 2) :
    (2 / (t : ℝ)) ∈ T.steklovUpperBounds B k := by
  let Q := partitionQuotientGraph T C
  let eI : Fin k ≃ I := (I.equivFin.trans (finCongr hI_card)).symm
  let coeffMap : (Fin k → ℝ) →ₗ[ℝ] (Fin M → ℝ) :=
    { toFun a i := if hi : i ∈ I then a (eI.symm ⟨i, hi⟩) else 0
      map_add' a b := by ext i; by_cases hi : i ∈ I <;> simp [hi]
      map_smul' c a := by ext i; by_cases hi : i ∈ I <;> simp [hi] }
  let L_map : (Fin k → ℝ) →ₗ[ℝ] (V → ℝ) :=
    { toFun a x := coeffMap a (partIndex hcover x)
      map_add' a b := by ext x; exact congrFun (coeffMap.map_add a b) (partIndex hcover x)
      map_smul' c a := by ext x; exact congrFun (coeffMap.map_smul c a) (partIndex hcover x) }
  have hcoeff_eI : ∀ (a : Fin k → ℝ) (r : Fin k), coeffMap a (eI r).1 = a r := fun a r ↦ by
    have hmem : (eI r).1 ∈ I := (eI r).2
    change (if hi : (eI r).1 ∈ I then a (eI.symm ⟨(eI r).1, hi⟩) else 0) = a r; simp [hmem]
  have hcoeff_notMem : ∀ (a : Fin k → ℝ) (i : Fin M), i ∉ I → coeffMap a i = 0 := fun a i hi ↦ by
    change (if h : i ∈ I then a (eI.symm ⟨i, h⟩) else 0) = 0; simp [hi]
  have hinj_B : ∀ a : Fin k → ℝ, (∀ x ∈ B, L_map a x = 0) → a = 0 := fun a haB ↦ by
    ext r
    obtain ⟨x, hx⟩ := Finset.card_pos.mp (lt_of_lt_of_le (by omega : 0 < t) (hheavy (eI r).1))
    rcases Finset.mem_inter.mp hx with ⟨hxC, hxB⟩
    have hval : L_map a x = a r := by
      change coeffMap a (partIndex hcover x) = a r
      rw [(partIndex_eq_iff hdisj hcover).mpr hxC, hcoeff_eI]
    simpa [hval] using haB x hxB
  have hinj_L : Function.Injective L_map := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    exact fun a ha ↦ hinj_B a fun x _ ↦ congrFun ha x
  have hW_dim : Module.finrank ℝ (LinearMap.range L_map) = k := by
    rw [LinearMap.finrank_range_of_inj hinj_L, Module.finrank_fin_fun]
  rw [T.mem_steklovUpperBounds_iff]
  refine ⟨LinearMap.range L_map, hW_dim, fun f ⟨a, ha⟩ h0 ↦ ha ▸ by
    rw [hinj_B a (ha ▸ h0), map_zero], ?_⟩
  rintro f ⟨a, rfl⟩
  let Bpart : Fin k → Finset V := fun r ↦ C (eI r).1 ∩ B
  have hBpart_disj : Set.PairwiseDisjoint ((Finset.univ : Finset (Fin k)) : Set (Fin k)) Bpart :=
    fun r₁ _ r₂ _ hne ↦ (hdisj fun h ↦ hne (eI.injective (Subtype.ext h))).mono
      Finset.inter_subset_left Finset.inter_subset_left
  have hBpart_sub : Finset.univ.biUnion Bpart ⊆ B := fun x hx ↦ by
    rcases Finset.mem_biUnion.mp hx with ⟨r, -, hxr⟩; exact (Finset.mem_inter.mp hxr).2
  have hnorm_ge : (t : ℝ) * ∑ r : Fin k, (a r) ^ 2 ≤ boundaryNormSq B (L_map a) := by
    rw [boundaryNormSq_def]
    have hsub_le := (Finset.sum_biUnion hBpart_disj (f := fun x ↦ (L_map a x) ^ 2)).symm.le.trans
      (Finset.sum_le_sum_of_subset_of_nonneg hBpart_sub fun _ _ _ ↦ sq_nonneg _)
    have hpiece : ∀ r : Fin k, ∑ x ∈ Bpart r, (L_map a x) ^ 2 = (#(Bpart r) : ℝ) * (a r) ^ 2 :=
      fun r ↦ by
        have hconst : ∀ x ∈ Bpart r, (L_map a x) ^ 2 = (a r) ^ 2 := fun x hx ↦ by
          change (coeffMap a (partIndex hcover x)) ^ 2 = (a r) ^ 2
          rw [(partIndex_eq_iff hdisj hcover).mpr (Finset.mem_inter.mp hx).1, hcoeff_eI]
        rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
    have hpiece_ge : (t : ℝ) * ∑ r : Fin k, (a r) ^ 2 ≤
        ∑ r : Fin k, (#(Bpart r) : ℝ) * (a r) ^ 2 := by
      rw [Finset.mul_sum]; exact Finset.sum_le_sum fun r _ ↦
        mul_le_mul_of_nonneg_right (by exact_mod_cast hheavy (eI r).1) (sq_nonneg (a r))
    exact hpiece_ge.trans (by simpa only [hpiece] using hsub_le)
  have henergy_le : T.edgeDirichletEnergy (L_map a) ≤ 2 * ∑ r : Fin k, (a r) ^ 2 := by
    have hcomp : T.edgeDirichletEnergy (L_map a) = Q.edgeDirichletEnergy (coeffMap a) :=
      edgeDirichletEnergy_comp_partIndex hT hdisj hcover htree (coeffMap a)
    rw [hcomp, edgeDirichletEnergy_eq_sum_sq_mul_degree_of_isIndepSet hI_indep (hcoeff_notMem a),
      ← Finset.sum_coe_sort I, Fintype.sum_equiv eI.symm _ (fun r ↦ (a r) ^ 2 *
        (Q.degree (eI r).1 : ℝ)) fun x ↦ by
          have hx_eq : eI (eI.symm x) = x := eI.apply_symm_apply x
          have hc : coeffMap a x.1 = a (eI.symm x) := by simpa [hx_eq] using hcoeff_eI a (eI.symm x)
          rw [hc, hx_eq], Finset.mul_sum]
    refine Finset.sum_le_sum fun r _ ↦ ?_
    have hd : (Q.degree (eI r).1 : ℝ) ≤ 2 := by exact_mod_cast hI_deg (eI r).1 (eI r).2
    nlinarith [sq_nonneg (a r)]
  have ht_pos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast (by omega : 0 < t)
  calc T.edgeDirichletEnergy (L_map a) ≤ 2 * ∑ r : Fin k, (a r) ^ 2 := henergy_le
    _ = (2 / (t : ℝ)) * ((t : ℝ) * ∑ r : Fin k, (a r) ^ 2) := by field_simp [ht_pos.ne']
    _ ≤ (2 / (t : ℝ)) * boundaryNormSq B (L_map a) :=
      mul_le_mul_of_nonneg_left hnorm_ge (by positivity)

/-- For any finite tree `T` with `3 ≤ Fintype.card V`, maximum degree at most `D`, and
`1 ≤ k ≤ T.leafFinset.card`, the `k`-th Steklov eigenvalue on the leaf boundary `T.leafFinset`
satisfies `T.steklovEigenvalue T.leafFinset k ≤ min 1 (16 * D * k / T.leafFinset.card)`. -/
theorem steklovEigenvalue_le_min_one_sixteen_mul_of_isTree
    {V : Type*} [Fintype V] {T : SimpleGraph V} [DecidableRel T.Adj]
    (hT : T.IsTree) (hcard : 3 ≤ Fintype.card V) {D : ℕ} (hdeg : T.maxDegree ≤ D)
    {k : ℕ} (hk1 : 1 ≤ k) (hk2 : k ≤ T.leafFinset.card) :
    T.steklovEigenvalue T.leafFinset k ≤
      min 1 (16 * (D : ℝ) * (k : ℝ) / (T.leafFinset.card : ℝ)) := by
  classical
  have hle1 : T.steklovEigenvalue T.leafFinset k ≤ 1 :=
    steklovEigenvalue_le_one_of_isTree hT hcard hk1 hk2
  refine le_min hle1 ?_
  obtain ⟨v₀, hv₀⟩ := hT.connected.exists_isNonLeaf (by simpa using hcard)
  have hD : 2 ≤ D :=
    ((T.isNonLeaf_iff_two_le_degree.mp hv₀).trans (T.degree_le_maxDegree v₀)).trans hdeg
  set ℓ := T.leafFinset.card
  have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := by exact_mod_cast (lt_of_lt_of_le (by omega : 0 < k) hk2)
  by_cases hsmall : ℓ < 4 * D * k
  · refine hle1.trans ((le_div_iff₀ hℓ_pos).mpr ?_)
    rw [one_mul]; exact_mod_cast (show ℓ ≤ 16 * D * k by nlinarith)
  · push Not at hsmall
    let B_step : ℕ := 4 * D * k
    have hB_pos : 0 < B_step := by positivity
    let t : ℕ := ℓ / B_step
    have ht : 1 ≤ t :=
      (Nat.le_div_iff_mul_le hB_pos).mpr (by simpa [B_step, Nat.mul_comm] using hsmall)
    let M : ℕ := 4 * k
    have hMDt : M * D * t ≤ ℓ := by
      have hdiv : B_step * t ≤ ℓ := Nat.mul_div_le ℓ B_step
      have heq : M * D * t = B_step * t := by dsimp only [M, B_step]; ring
      omega
    obtain ⟨C, hdisj, hunion, htree, hheavy⟩ :=
      exists_heavy_tree_partition hT hD hdeg ht (by omega : 1 ≤ M) hMDt
    have hcover : ∀ x : V, ∃ i : Fin M, x ∈ C i := fun x ↦ by
      rcases Finset.mem_biUnion.mp (hunion.symm ▸ Finset.mem_univ x) with ⟨i, -, hxi⟩
      exact ⟨i, hxi⟩
    obtain ⟨I, hI_card, hI_indep, hI_deg⟩ :=
      exists_indepSet_degree_le_two_of_isTree (isTree_partitionQuotientGraph hT hdisj hcover htree)
        hk1 (by simp [M])
    have hle_2t : T.steklovEigenvalue T.leafFinset k ≤ 2 / (t : ℝ) :=
      csInf_le (T.bddBelow_steklovUpperBounds T.leafFinset hk1)
        (two_div_mem_steklovUpperBounds_of_partition hT ht hdisj hcover htree hheavy
          hI_card hI_indep hI_deg)
    have ht_pos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast (lt_of_lt_of_le (by omega : 0 < 1) ht)
    refine hle_2t.trans ((div_le_div_iff₀ ht_pos hℓ_pos).mpr ?_)
    have hmod : B_step * t + ℓ % B_step = ℓ := Nat.div_add_mod ℓ B_step
    have hlt_rem : ℓ % B_step < B_step := Nat.mod_lt ℓ hB_pos
    have hℓ_lt : ℓ < B_step * (t + 1) := by
      calc ℓ = B_step * t + ℓ % B_step := hmod.symm
        _ < B_step * t + B_step := by omega
        _ = B_step * (t + 1) := by ring
    have hℓ_le : ℓ ≤ 8 * D * k * t :=
      (hℓ_lt.le.trans (Nat.mul_le_mul_left B_step (by omega : t + 1 ≤ 2 * t))).trans_eq
        (by dsimp only [B_step]; ring)
    exact_mod_cast (Nat.mul_le_mul_left 2 hℓ_le).trans_eq (by ring : 2 * (8 * D * k * t) =
      16 * D * k * t)

/-- For any finite tree `T` with `3 ≤ Fintype.card V` and `1 ≤ k ≤ T.leafFinset.card`, the `k`-th
Steklov eigenvalue on `T.leafFinset` satisfies
`T.steklovEigenvalue T.leafFinset k ≤ min 1 (16 * T.maxDegree * k / T.leafFinset.card)`. -/
theorem steklovEigenvalue_le_min_one_sixteen_maxDegree_mul_of_isTree
    {V : Type*} [Fintype V] {T : SimpleGraph V} [DecidableRel T.Adj]
    (hT : T.IsTree) (hcard : 3 ≤ Fintype.card V)
    {k : ℕ} (hk1 : 1 ≤ k) (hk2 : k ≤ T.leafFinset.card) :
    T.steklovEigenvalue T.leafFinset k ≤
      min 1 (16 * (T.maxDegree : ℝ) * (k : ℝ) / (T.leafFinset.card : ℝ)) :=
  steklovEigenvalue_le_min_one_sixteen_mul_of_isTree hT hcard le_rfl hk1 hk2

private lemma three_le_card_of_isIndepSet_leafFinset {V : Type*} [Fintype V]
    {T : SimpleGraph V}
    (hindep : T.IsIndepSet (T.leafFinset : Set V)) (hne : T.leafFinset.Nonempty) :
    3 ≤ Fintype.card V := by
  classical
  obtain ⟨a, ha⟩ := hne
  have ha_deg : T.degree a = 1 := (T.isLeaf_iff_degree_eq_one).mp ((T.mem_leafFinset).mp ha)
  obtain ⟨b, hb_mem⟩ :=
    Finset.card_pos.mp (by rw [T.card_neighborFinset_eq_degree, ha_deg]; omega)
  have hab : T.Adj a b := (T.mem_neighborFinset a b).mp hb_mem
  have hb_not_leaf : b ∉ T.leafFinset := fun hb ↦ hindep ha hb hab.ne hab
  have hb_pos : 0 < T.degree b := by
    rw [← T.card_neighborFinset_eq_degree]
    exact Finset.card_pos.mpr ⟨a, (T.mem_neighborFinset b a).mpr hab.symm⟩
  have hb_deg2 : 2 ≤ T.degree b := by
    by_contra hlt
    have hb1 : T.degree b = 1 := by omega
    exact hb_not_leaf ((T.mem_leafFinset).mpr ((T.isLeaf_iff_degree_eq_one).mpr hb1))
  have hb_not_nbr : b ∉ T.neighborFinset b := T.notMem_neighborFinset_self b
  have hcard_sub : (insert b (T.neighborFinset b)).card ≤ Fintype.card V :=
    Finset.card_le_univ _
  rw [Finset.card_insert_of_notMem hb_not_nbr, T.card_neighborFinset_eq_degree] at hcard_sub
  omega

/-- **Theorem 1.8 under the standing non-adjacency assumption** (`final2.tex:345-351, 362`):
for any finite tree `T` whose leaves form an independent set, with maximum degree at most `D`
and `1 ≤ k ≤ T.leafFinset.card`,
`T.steklovEigenvalue T.leafFinset k ≤ min 1 (16 * D * k / T.leafFinset.card)`. -/
theorem steklovEigenvalue_le_min_one_sixteen_mul_of_isTree_of_isIndepSet
    {V : Type*} [Fintype V] {T : SimpleGraph V} [DecidableRel T.Adj]
    (hT : T.IsTree) (hindep : T.IsIndepSet (T.leafFinset : Set V)) {D : ℕ}
    (hdeg : T.maxDegree ≤ D) {k : ℕ} (hk1 : 1 ≤ k) (hk2 : k ≤ T.leafFinset.card) :
    T.steklovEigenvalue T.leafFinset k ≤
      min 1 (16 * (D : ℝ) * (k : ℝ) / (T.leafFinset.card : ℝ)) :=
  steklovEigenvalue_le_min_one_sixteen_mul_of_isTree hT
    (three_le_card_of_isIndepSet_leafFinset hindep
      (Finset.card_pos.mp (by omega))) hdeg hk1 hk2

/-- Unconditional `16 * D * k / ℓ` upper bound in Theorem 1.8 (`final2.tex:345-351`), holding
for every finite tree `T` (including `K_2`) with `T.maxDegree ≤ D` and
`1 ≤ k ≤ T.leafFinset.card`. -/
theorem steklovEigenvalue_le_sixteen_mul_of_isTree
    {V : Type*} [Fintype V] {T : SimpleGraph V} [DecidableRel T.Adj]
    (hT : T.IsTree) {D : ℕ} (hdeg : T.maxDegree ≤ D)
    {k : ℕ} (hk1 : 1 ≤ k) (hk2 : k ≤ T.leafFinset.card) :
    T.steklovEigenvalue T.leafFinset k ≤
      16 * (D : ℝ) * (k : ℝ) / (T.leafFinset.card : ℝ) := by
  classical
  by_cases hcard : 3 ≤ Fintype.card V
  · exact (steklovEigenvalue_le_min_one_sixteen_mul_of_isTree hT hcard hdeg hk1 hk2).trans
      (min_le_right _ _)
  · obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < T.leafFinset.card)
    have ha_deg : T.degree a = 1 := (T.isLeaf_iff_degree_eq_one).mp ((T.mem_leafFinset).mp ha)
    obtain ⟨b, hb_mem⟩ :=
      Finset.card_pos.mp (by rw [T.card_neighborFinset_eq_degree, ha_deg]; omega)
    have hab : T.Adj a b := (T.mem_neighborFinset a b).mp hb_mem
    have hcard_ge2 : 2 ≤ Fintype.card V :=
      Fintype.one_lt_card_iff.mpr ⟨a, b, hab.ne⟩
    have hcard2 : Fintype.card V = 2 := by omega
    have hD1 : 1 ≤ D := (ha_deg ▸ T.degree_le_maxDegree a).trans hdeg
    have huniv : (Finset.univ : Finset V) = {a, b} := by
      refine (Finset.eq_of_subset_of_card_le (Finset.subset_univ _) ?_).symm
      rw [Finset.card_pair hab.ne, Finset.card_univ, hcard2]
    have hdeg_le1 : ∀ x : V, T.degree x ≤ 1 := fun x ↦ by
      have := T.degree_lt_card_verts x
      omega
    have hb_deg : T.degree b = 1 := by
      have hpos : 0 < T.degree b := by
        rw [← T.card_neighborFinset_eq_degree]
        exact Finset.card_pos.mpr ⟨a, (T.mem_neighborFinset b a).mpr hab.symm⟩
      have := hdeg_le1 b; omega
    have hleaf_univ : T.leafFinset = Finset.univ := by
      ext x; rw [T.mem_leafFinset, T.isLeaf_iff_degree_eq_one]
      refine ⟨fun _ ↦ Finset.mem_univ x, fun _ ↦ ?_⟩
      have hx : x ∈ ({a, b} : Finset V) := huniv ▸ Finset.mem_univ x
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact ha_deg
      · rw [Finset.mem_singleton.mp hx]; exact hb_deg
    have hℓ : T.leafFinset.card = 2 := by rw [hleaf_univ, Finset.card_univ, hcard2]
    have hk_le2 : k ≤ 2 := by omega
    have hmono2 : T.steklovEigenvalue T.leafFinset k ≤ T.steklovEigenvalue T.leafFinset 2 :=
      T.steklovEigenvalue_mono hk1 hk_le2 (by omega)
    have hbound2 : T.steklovEigenvalue T.leafFinset 2 ≤ 2 := by
      refine csInf_le (T.bddBelow_steklovUpperBounds T.leafFinset (by omega : 1 ≤ 2)) ?_
      refine ⟨⊤, ?_, ?_, fun f _ ↦ ?_⟩
      · rw [finrank_top, Module.finrank_fintype_fun_eq_card, hcard2]
      · intro f _ hf; exact funext fun x ↦ hf x (hleaf_univ ▸ Finset.mem_univ x)
      · rw [hleaf_univ, boundaryNormSq_def, T.edgeDirichletEnergy_def]
        have h1 : ∑ x : V, ∑ y : V, (if T.Adj x y then (f x - f y) ^ 2 else 0) ≤
            ∑ x : V, ∑ y : V, (if T.Adj x y then 2 * f x ^ 2 + 2 * f y ^ 2 else 0) := by
          refine Finset.sum_le_sum fun x _ ↦ Finset.sum_le_sum fun y _ ↦ ?_
          split_ifs
          · nlinarith [sq_nonneg (f x + f y)]
          · exact le_rfl
        have h2 : ∑ x : V, ∑ y : V, (if T.Adj x y then 2 * f x ^ 2 + 2 * f y ^ 2 else 0) =
            4 * ∑ x : V, (T.degree x : ℝ) * f x ^ 2 := by
          have hsplit : ∀ x y : V,
              (if T.Adj x y then 2 * f x ^ 2 + 2 * f y ^ 2 else 0) =
                (if T.Adj x y then 2 * f x ^ 2 else 0) +
                  (if T.Adj x y then 2 * f y ^ 2 else 0) := fun x y ↦ by split_ifs <;> ring
          simp_rw [hsplit, Finset.sum_add_distrib]
          have hdeg_f : ∀ x : V, (Finset.univ.filter (T.Adj x)).card = T.degree x := fun x ↦ by
            rw [← T.card_neighborFinset_eq_degree]; congr 1; ext y; simp [T.mem_neighborFinset]
          have ha_sum : (∑ x : V, ∑ y : V, if T.Adj x y then 2 * f x ^ 2 else 0) =
              2 * ∑ x : V, (T.degree x : ℝ) * f x ^ 2 := by
            simp_rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, hdeg_f]
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ ↦ by ring
          have hb_sum : (∑ x : V, ∑ y : V, if T.Adj x y then 2 * f y ^ 2 else 0) =
              2 * ∑ y : V, (T.degree y : ℝ) * f y ^ 2 := by
            rw [Finset.sum_comm]
            have hsymm : ∀ x y : V, T.Adj y x ↔ T.Adj x y := fun x y ↦ T.adj_comm y x
            simp_rw [hsymm, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, hdeg_f]
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun y _ ↦ by ring
          linarith
        have h3 : 4 * ∑ x : V, (T.degree x : ℝ) * f x ^ 2 ≤ 4 * ∑ x : V, f x ^ 2 := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ ↦ ?_) (by norm_num)
          have hdx : (T.degree x : ℝ) ≤ 1 := by exact_mod_cast hdeg_le1 x
          nlinarith [sq_nonneg (f x)]
        linarith
    refine (hmono2.trans hbound2).trans ?_
    rw [hℓ]
    norm_num
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 2)]
    have hD_real : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD1
    have hk_real : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
    nlinarith

end SteklovBound

end Papers.arxiv_2603_26251
