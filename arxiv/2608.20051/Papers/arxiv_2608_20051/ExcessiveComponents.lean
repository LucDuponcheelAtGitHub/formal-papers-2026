module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Béla Jónás, "A Canonical m-Atomic
   Decomposition of Bipartite Graphs via a Grid Model", arXiv:2608.20051,
   https://arxiv.org/abs/2608.20051. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_20051.ExcessiveAtomic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Lattice.Fold

/-!
# Connected Component Brick Partitions and Component Characteristic Arithmetic

This module formalizes connected-component brick partitions of isolated-free bricks, structural
inheritance of orientation and atomicity on disconnected excessive bricks, strip-hole bounds, exact
characteristic minimum and imbalance additivity, and connectivity of near-balanced excessive bricks
in Lean with standard axioms.

## Main declarations

- `Papers.arxiv_2608_20051.IsComponentBrickPartition`,
  `Papers.arxiv_2608_20051.exists_isComponentBrickPartition`: canonical connected-component
  brick partition of any isolated-free brick and uniqueness of its component blocks.
- `Papers.arxiv_2608_20051.IsComponentBrickPartition.unbalanced_and_atomic_of_disconnected`:
  every disconnected excessive brick is unbalanced and its components are atomic, isolated-free,
  and inherit its strict orientation.
- `Papers.arxiv_2608_20051.IsComponentBrickPartition.characteristic_and_imb_of_disconnected`,
  `Papers.arxiv_2608_20051.IsComponentBrickPartition.inf'_characteristic_and_sum_imb`: exact
  formula $m = \min_i \min(m_i, \mathrm{imb}(W_i))$ and imbalance additivity
  $\sum_i \mathrm{imb}(W_i) = \mathrm{imb}(T_0)$.
- `Papers.arxiv_2608_20051.IsExcessive.connected_of_imb_eq_one`: every near-balanced
  ($\mathrm{imb}(T_0) = 1$) isolated-free excessive brick is connected and atomic.

## Source correspondence

Corresponds to `GridModelFinal_rev.tex`:
- Section 5.5 (Lemma 5.44, Proposition 5.45, Corollary 5.46, Equations (5.1)--(5.2),
  lines 1119--1219): component brick partitions, characteristic minimum, imbalance additivity,
  and near-balanced connectivity.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2608_20051

section ExcessiveComponents

variable {V : Type*}

/-- `IsComponentBrickPartition G T₀ W` states that `W` is an ordered list of connected sub-bricks
of `T₀` whose vertex sets pairwise disjointly cover `T₀.verts`, with no edges of `G` between the
column and row sets of distinct blocks (realizing the connected components of `T₀`). -/
def IsComponentBrickPartition (G : SimpleGraph V) (T₀ : Brick V) (W : List (Brick V)) : Prop :=
  (∀ B ∈ W, IsSubBrick B T₀ ∧ (B.induceGraph (brickGraph G B)).Connected) ∧
    (∀ v ∈ T₀.verts, ∃ B ∈ W, v ∈ B.verts) ∧
    W.Pairwise fun B₁ B₂ ↦
      Disjoint B₁.verts B₂.verts ∧
      (∀ x ∈ B₁.col, ∀ y ∈ B₂.row, ¬ G.Adj x y) ∧
      (∀ x ∈ B₂.col, ∀ y ∈ B₁.row, ¬ G.Adj x y)

theorem isComponentBrickPartition_def (G : SimpleGraph V) (T₀ : Brick V) (W : List (Brick V)) :
    IsComponentBrickPartition G T₀ W ↔
      (∀ B ∈ W, IsSubBrick B T₀ ∧ (B.induceGraph (brickGraph G B)).Connected) ∧
      (∀ v ∈ T₀.verts, ∃ B ∈ W, v ∈ B.verts) ∧
      W.Pairwise fun B₁ B₂ ↦
        Disjoint B₁.verts B₂.verts ∧
        (∀ x ∈ B₁.col, ∀ y ∈ B₂.row, ¬ G.Adj x y) ∧
        (∀ x ∈ B₂.col, ∀ y ∈ B₁.row, ¬ G.Adj x y) := Iff.rfl

theorem IsComponentBrickPartition.subBrick {G : SimpleGraph V} {T₀ : Brick V}
    {W : List (Brick V)} (h : IsComponentBrickPartition G T₀ W) {B : Brick V}
    (hB : B ∈ W) : IsSubBrick B T₀ := (h.1 B hB).1

theorem IsComponentBrickPartition.ne_nil {G : SimpleGraph V} {T₀ : Brick V} {W : List (Brick V)}
    (h : IsComponentBrickPartition G T₀ W) : W ≠ [] := by
  rintro rfl
  obtain ⟨x₀, hx₀⟩ := T₀.col_nonempty
  obtain ⟨_, hB, _⟩ := h.2.1 x₀ (T₀.col_subset_verts hx₀)
  exact List.not_mem_nil hB

theorem IsComponentBrickPartition.nodup {G : SimpleGraph V} {T₀ : Brick V} {W : List (Brick V)}
    (h : IsComponentBrickPartition G T₀ W) : W.Nodup :=
  h.2.2.imp fun {B₁ B₂} hd hEq ↦ by
    obtain ⟨x, hx⟩ := B₁.col_nonempty
    exact Finset.disjoint_left.mp hd.1 (B₁.col_subset_verts hx) (hEq ▸ B₁.col_subset_verts hx)

/-- Symmetric separation between any two distinct blocks of a component brick partition. -/
theorem IsComponentBrickPartition.disjoint_and_no_cross_adj {G : SimpleGraph V} {T₀ : Brick V}
    {W : List (Brick V)} (h : IsComponentBrickPartition G T₀ W) {B₁ B₂ : Brick V}
    (h₁ : B₁ ∈ W) (h₂ : B₂ ∈ W) (hne : B₁ ≠ B₂) :
    Disjoint B₁.verts B₂.verts ∧
      (∀ x ∈ B₁.col, ∀ y ∈ B₂.row, ¬ G.Adj x y) ∧
      (∀ x ∈ B₂.col, ∀ y ∈ B₁.row, ¬ G.Adj x y) := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem h₁
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem h₂
  rcases lt_trichotomy i j with hlt | rfl | hgt
  · exact List.pairwise_iff_getElem.mp h.2.2 i j hi hj hlt
  · exact (hne rfl).elim
  · obtain ⟨hd, h12, h21⟩ := List.pairwise_iff_getElem.mp h.2.2 j i hj hi hgt
    exact ⟨hd.symm, h21, h12⟩

/-- Any brick admitting a component brick partition satisfies `NoIsolated G T₀`. -/
theorem IsComponentBrickPartition.noIsolated {G : SimpleGraph V} {T₀ : Brick V}
    {W : List (Brick V)} (h : IsComponentBrickPartition G T₀ W) : NoIsolated G T₀ := by
  refine ⟨fun x hxC ↦ ?_, fun y hyR ↦ ?_⟩
  · obtain ⟨B, hB, hxV⟩ := h.2.1 x (T₀.col_subset_verts hxC)
    have hxB : x ∈ B.col := (Brick.mem_verts.mp hxV).elim id fun hxR ↦
      (T₀.notMem_row_of_mem_col hxC ((h.1 B hB).1.1 hxR)).elim
    obtain ⟨y, hyB, hadj⟩ := (NoIsolated.of_connected (h.1 B hB).2).1 x hxB
    exact ⟨y, (h.1 B hB).1.1 hyB, hadj⟩
  · obtain ⟨B, hB, hyV⟩ := h.2.1 y (T₀.row_subset_verts hyR)
    have hyB : y ∈ B.row := (Brick.mem_verts.mp hyV).elim
      (fun hyC ↦ (T₀.notMem_col_of_mem_row hyR ((h.1 B hB).1.2 hyC)).elim) id
    obtain ⟨x, hxB, hadj⟩ := (NoIsolated.of_connected (h.1 B hB).2).2 y hyB
    exact ⟨x, (h.1 B hB).1.2 hxB, hadj⟩

/-- In a component brick partition, all neighbors in `T₀.row` of `x ∈ B.col` lie in `B.row`. -/
theorem IsComponentBrickPartition.mem_row_of_adj {G : SimpleGraph V} {T₀ : Brick V}
    {W : List (Brick V)} (h : IsComponentBrickPartition G T₀ W) {B : Brick V} (hB : B ∈ W)
    {x y : V} (hx : x ∈ B.col) (hy : y ∈ T₀.row) (hadj : G.Adj x y) : y ∈ B.row := by
  obtain ⟨B', hB', hyV⟩ := h.2.1 y (T₀.row_subset_verts hy)
  have hyB' : y ∈ B'.row := (Brick.mem_verts.mp hyV).elim
    (fun hyC ↦ (T₀.notMem_col_of_mem_row hy ((h.1 B' hB').1.2 hyC)).elim) id
  by_cases hEq : B = B'
  · exact hEq ▸ hyB'
  · exact ((h.disjoint_and_no_cross_adj hB hB' hEq).2.1 x hx y hyB' hadj).elim

/-- In a component brick partition, all neighbors in `T₀.col` of `y ∈ B.row` lie in `B.col`. -/
theorem IsComponentBrickPartition.mem_col_of_adj {G : SimpleGraph V} {T₀ : Brick V}
    {W : List (Brick V)} (h : IsComponentBrickPartition G T₀ W) {B : Brick V} (hB : B ∈ W)
    {x y : V} (hx : x ∈ T₀.col) (hy : y ∈ B.row) (hadj : G.Adj x y) : x ∈ B.col := by
  obtain ⟨B', hB', hxV⟩ := h.2.1 x (T₀.col_subset_verts hx)
  have hxB' : x ∈ B'.col := (Brick.mem_verts.mp hxV).elim id
    (fun hxR ↦ (T₀.notMem_row_of_mem_col hx ((h.1 B' hB').1.1 hxR)).elim)
  by_cases hEq : B = B'
  · exact hEq ▸ hxB'
  · exact ((h.disjoint_and_no_cross_adj hB hB' hEq).2.2 x hxB' y hy hadj).elim

/-- Transpose invariance of `IsComponentBrickPartition`. -/
theorem isComponentBrickPartition_transpose {G : SimpleGraph V} {T₀ : Brick V}
    {W : List (Brick V)} (h : IsComponentBrickPartition G T₀ W) :
    IsComponentBrickPartition G T₀.transpose (W.map Brick.transpose) := by
  refine ⟨?_, ?_, List.Pairwise.map Brick.transpose ?_ h.2.2⟩
  · intro B hB
    obtain ⟨B₀, hB₀, rfl⟩ := List.mem_map.mp hB
    exact ⟨isSubBrick_transpose_iff.mpr (h.1 B₀ hB₀).1,
      (connected_induceGraph_brickGraph_transpose_iff G B₀).mpr (h.1 B₀ hB₀).2⟩
  · intro v hv
    obtain ⟨B₀, hB₀, hvB₀⟩ := h.2.1 v (T₀.verts_transpose ▸ hv)
    exact ⟨B₀.transpose, List.mem_map_of_mem hB₀, B₀.verts_transpose.symm ▸ hvB₀⟩
  · intro B₁ B₂ hd
    exact ⟨by simpa using hd.1, fun y hy x hx hadj ↦ hd.2.2 x hx y hy hadj.symm,
      fun y hy x hx hadj ↦ hd.2.1 x hx y hy hadj.symm⟩

/-- Every isolated-free brick `T₀` admits a canonical connected-component brick partition `W`. -/
theorem exists_isComponentBrickPartition {G : SimpleGraph V} {T₀ : Brick V}
    (hno : NoIsolated G T₀) : ∃ W : List (Brick V), IsComponentBrickPartition G T₀ W := by
  classical
  let H := T₀.induceGraph (brickGraph G T₀)
  let compSet (K : H.ConnectedComponent) : Finset V :=
    (T₀.verts.attach.filter fun u ↦ H.connectedComponentMk u = K).map
      ⟨Subtype.val, Subtype.val_injective⟩
  have hmem_comp : ∀ (K : H.ConnectedComponent) (v : V) (hv : v ∈ T₀.verts),
      v ∈ compSet K ↔ H.connectedComponentMk ⟨v, hv⟩ = K := by
    intro K v hv
    simp only [compSet, Finset.mem_map, Finset.mem_filter, Finset.mem_attach, true_and,
      Function.Embedding.coeFn_mk]
    exact ⟨fun ⟨u, hK, hu⟩ ↦ by subst hu; exact hK, fun hK ↦ ⟨⟨v, hv⟩, hK, rfl⟩⟩
  have hsub_comp : ∀ K, compSet K ⊆ T₀.verts := fun K v hv ↦ by
    obtain ⟨u, _, rfl⟩ := Finset.mem_map.mp hv; exact u.2
  have hboth : ∀ K : H.ConnectedComponent,
      (compSet K ∩ T₀.row).Nonempty ∧ (compSet K ∩ T₀.col).Nonempty := fun K ↦ by
    obtain ⟨u, rfl⟩ := K.exists_rep
    rcases Brick.mem_verts.mp u.2 with huC | huR
    · obtain ⟨y, hyR, hadj⟩ := hno.1 u.1 huC
      have hyV := T₀.row_subset_verts hyR
      have hEq : H.connectedComponentMk ⟨y, hyV⟩ = H.connectedComponentMk u :=
        SimpleGraph.ConnectedComponent.sound (SimpleGraph.Adj.reachable
          (brickGraph_adj.mpr ⟨hadj.symm, Or.inr ⟨hyR, huC⟩⟩))
      exact ⟨⟨y, Finset.mem_inter.mpr ⟨(hmem_comp _ y hyV).mpr hEq, hyR⟩⟩,
        ⟨u.1, Finset.mem_inter.mpr ⟨(hmem_comp _ u.1 u.2).mpr rfl, huC⟩⟩⟩
    · obtain ⟨x, hxC, hadj⟩ := hno.2 u.1 huR
      have hxV := T₀.col_subset_verts hxC
      have hEq : H.connectedComponentMk ⟨x, hxV⟩ = H.connectedComponentMk u :=
        SimpleGraph.ConnectedComponent.sound (SimpleGraph.Adj.reachable
          (brickGraph_adj.mpr ⟨hadj, Or.inl ⟨hxC, huR⟩⟩))
      exact ⟨⟨u.1, Finset.mem_inter.mpr ⟨(hmem_comp _ u.1 u.2).mpr rfl, huR⟩⟩,
        ⟨x, Finset.mem_inter.mpr ⟨(hmem_comp _ x hxV).mpr hEq, hxC⟩⟩⟩
  let mkBrick (K : H.ConnectedComponent) : Brick V :=
    T₀.inducedBy (compSet K) (hboth K).1 (hboth K).2
  have hverts_mk : ∀ K, (mkBrick K).verts = compSet K := fun K ↦
    T₀.inducedBy_verts_of_subset (hsub_comp K) (hboth K).1 (hboth K).2
  have hconn_mk : ∀ K, ((mkBrick K).induceGraph (brickGraph G (mkBrick K))).Connected := fun K ↦ by
    obtain ⟨y₀, hy₀⟩ := (mkBrick K).row_nonempty
    let u₀ : (mkBrick K).verts := ⟨y₀, (mkBrick K).row_subset_verts hy₀⟩
    refine @SimpleGraph.Connected.mk _ _ (fun a b ↦ ?_) ⟨u₀⟩
    have haCS : a.1 ∈ compSet K := by rw [← hverts_mk K]; exact a.2
    have hbCS : b.1 ∈ compSet K := by rw [← hverts_mk K]; exact b.2
    have haV := hsub_comp K haCS; have hbV := hsub_comp K hbCS
    have hreachH : H.Reachable ⟨a.1, haV⟩ ⟨b.1, hbV⟩ :=
      SimpleGraph.ConnectedComponent.exact
        (((hmem_comp K a.1 haV).mp haCS).trans ((hmem_comp K b.1 hbV).mp hbCS).symm)
    have hlift : ∀ {u v : T₀.verts}, H.Reachable u v →
        (hu : u.1 ∈ (mkBrick K).verts) → (hv : v.1 ∈ (mkBrick K).verts) →
        ((mkBrick K).induceGraph (brickGraph G (mkBrick K))).Reachable ⟨u.1, hu⟩ ⟨v.1, hv⟩ := by
      intro u v hr hu hv
      obtain ⟨p⟩ := hr
      induction p with
      | nil => exact .refl _
      | @cons x w _ hadj _ ih =>
        have hxCS : x.1 ∈ compSet K := by rw [← hverts_mk K]; exact hu
        have hxK : H.connectedComponentMk x = K := (hmem_comp K x.1 x.2).mp hxCS
        have hwK : H.connectedComponentMk w = K :=
          (SimpleGraph.ConnectedComponent.sound (SimpleGraph.Adj.reachable hadj.symm)).trans hxK
        have hwCS : w.1 ∈ compSet K := (hmem_comp K w.1 w.2).mpr hwK
        have hwM : w.1 ∈ (mkBrick K).verts := by rw [hverts_mk K]; exact hwCS
        have hadjM : ((mkBrick K).induceGraph (brickGraph G (mkBrick K))).Adj
            ⟨x.1, hu⟩ ⟨w.1, hwM⟩ := by
          obtain ⟨hadjG, hparts⟩ := brickGraph_adj.mp (Brick.induceGraph_adj.mp hadj)
          refine Brick.induceGraph_adj.mpr (brickGraph_adj.mpr ⟨hadjG, ?_⟩)
          rcases hparts with ⟨hxC, hwR⟩ | ⟨hxR, hwC⟩
          · exact Or.inl ⟨Finset.mem_inter.mpr ⟨hxCS, hxC⟩, Finset.mem_inter.mpr ⟨hwCS, hwR⟩⟩
          · exact Or.inr ⟨Finset.mem_inter.mpr ⟨hxCS, hxR⟩, Finset.mem_inter.mpr ⟨hwCS, hwC⟩⟩
        exact (SimpleGraph.Adj.reachable hadjM).trans (ih hwM hv)
    exact hlift hreachH a.2 b.2
  let KL : List H.ConnectedComponent := (Finset.univ : Finset H.ConnectedComponent).toList
  refine ⟨KL.map mkBrick, ⟨?_, ?_, ?_⟩⟩
  · intro B hB
    obtain ⟨K, _, rfl⟩ := List.mem_map.mp hB
    exact ⟨T₀.isSubBrick_inducedBy _ _ _, hconn_mk K⟩
  · intro v hv
    let K := H.connectedComponentMk ⟨v, hv⟩
    exact ⟨mkBrick K, List.mem_map_of_mem (Finset.mem_toList.mpr (Finset.mem_univ K)),
      by rw [hverts_mk K]; exact (hmem_comp K v hv).mpr rfl⟩
  · refine List.Pairwise.map mkBrick (fun K₁ K₂ hne ↦ ⟨?_, ?_, ?_⟩) (Finset.nodup_toList _)
    · rw [hverts_mk, hverts_mk]
      exact Finset.disjoint_left.mpr fun v hv₁ hv₂ ↦ hne
        (((hmem_comp K₁ v (hsub_comp K₁ hv₁)).mp hv₁).symm.trans
          ((hmem_comp K₂ v (hsub_comp K₂ hv₂)).mp hv₂))
    · intro x hx y hy hadj
      obtain ⟨hxK₁, hxC⟩ := Finset.mem_inter.mp hx; obtain ⟨hyK₂, hyR⟩ := Finset.mem_inter.mp hy
      have hEq : H.connectedComponentMk ⟨x, T₀.col_subset_verts hxC⟩ =
          H.connectedComponentMk ⟨y, T₀.row_subset_verts hyR⟩ :=
        SimpleGraph.ConnectedComponent.sound (SimpleGraph.Adj.reachable
          (brickGraph_adj.mpr ⟨hadj, Or.inl ⟨hxC, hyR⟩⟩))
      exact hne (((hmem_comp K₁ x _).mp hxK₁).symm.trans
        (hEq.trans ((hmem_comp K₂ y _).mp hyK₂)))
    · intro x hx y hy hadj
      obtain ⟨hxK₂, hxC⟩ := Finset.mem_inter.mp hx; obtain ⟨hyK₁, hyR⟩ := Finset.mem_inter.mp hy
      have hEq : H.connectedComponentMk ⟨x, T₀.col_subset_verts hxC⟩ =
          H.connectedComponentMk ⟨y, T₀.row_subset_verts hyR⟩ :=
        SimpleGraph.ConnectedComponent.sound (SimpleGraph.Adj.reachable
          (brickGraph_adj.mpr ⟨hadj, Or.inl ⟨hxC, hyR⟩⟩))
      exact hne (((hmem_comp K₁ y _).mp hyK₁).symm.trans
        (hEq.symm.trans ((hmem_comp K₂ x _).mp hxK₂)))

/-- When `2 ≤ W.length`, every block `B ∈ W` of a component brick partition is a proper sub-brick
of `T₀`, and both `vertAux T₀ B hB` and `horizAux T₀ B hB` are holes in `T₀`. -/
theorem IsComponentBrickPartition.isProperBrick_and_aux_isHole {G : SimpleGraph V} {T₀ : Brick V}
    {W : List (Brick V)} (h : IsComponentBrickPartition G T₀ W) (hlen : 2 ≤ W.length)
    {B : Brick V} (hB : B ∈ W) :
    ∃ hprop : IsProperBrick B T₀,
      IsHole G T₀ (vertAux T₀ B hprop) ∧ IsHole G T₀ (horizAux T₀ B hprop) := by
  classical
  have hex_other : ∃ B' ∈ W, B' ≠ B := by
    have hnd := h.nodup
    rcases W with _ | ⟨B₁, _ | ⟨B₂, rest⟩⟩
    · simp at hlen
    · simp at hlen
    · by_cases hEq : B₁ = B
      · exact ⟨B₂, List.mem_cons_of_mem _ List.mem_cons_self,
          fun h2 ↦ (List.pairwise_cons.mp hnd).1 B₂ List.mem_cons_self (hEq.trans h2.symm)⟩
      · exact ⟨B₁, List.mem_cons_self, hEq⟩
  obtain ⟨B', hB', hne⟩ := hex_other
  have hd := h.disjoint_and_no_cross_adj hB hB' hne.symm
  obtain ⟨y', hy'⟩ := B'.row_nonempty; obtain ⟨x', hx'⟩ := B'.col_nonempty
  have hprop : IsProperBrick B T₀ :=
    ⟨(Finset.ssubset_iff_of_subset (h.1 B hB).1.1).mpr
        ⟨y', (h.1 B' hB').1.1 hy', fun hyB ↦
          Finset.disjoint_left.mp hd.1 (B.row_subset_verts hyB) (B'.row_subset_verts hy')⟩,
      (Finset.ssubset_iff_of_subset (h.1 B hB).1.2).mpr
        ⟨x', (h.1 B' hB').1.2 hx', fun hxB ↦
          Finset.disjoint_left.mp hd.1 (B.col_subset_verts hxB) (B'.col_subset_verts hx')⟩⟩
  refine ⟨hprop, ⟨isProperBrick_vertAux T₀ B hprop, fun x hx y hy hadj ↦ ?_⟩,
    ⟨isProperBrick_horizAux T₀ B hprop, fun x hx y hy hadj ↦ ?_⟩⟩
  · obtain ⟨hy₀, hyB⟩ := Finset.mem_sdiff.mp (vertAux_row T₀ B hprop ▸ hy)
    exact hyB (h.mem_row_of_adj hB (vertAux_col T₀ B hprop ▸ hx) hy₀ hadj)
  · obtain ⟨hx₀, hxB⟩ := Finset.mem_sdiff.mp (horizAux_col T₀ B hprop ▸ hx)
    exact hxB (h.mem_col_of_adj hB hx₀ (horizAux_row T₀ B hprop ▸ hy) hadj)

/-- In a component brick partition `W`, `T₀` is connected iff `W.length = 1`. -/
theorem IsComponentBrickPartition.connected_iff_length_eq_one {G : SimpleGraph V} {T₀ : Brick V}
    {W : List (Brick V)} (h : IsComponentBrickPartition G T₀ W) :
    (T₀.induceGraph (brickGraph G T₀)).Connected ↔ W.length = 1 := by
  refine ⟨fun hconn ↦ ?_, fun hlen ↦ ?_⟩
  · have hnn := h.ne_nil
    by_contra hne1
    have hge2 : 2 ≤ W.length := by have := List.length_pos_iff.mpr hnn; omega
    obtain ⟨B, hB⟩ := List.exists_mem_of_ne_nil W hnn
    obtain ⟨hprop, hv, hh⟩ := h.isProperBrick_and_aux_isHole hge2 hB
    exact (isGridConnected_iff_connected h.noIsolated).mpr hconn ⟨B, hprop, hv, hh⟩
  · obtain ⟨B, rfl⟩ := List.length_eq_one_iff.mp hlen
    have hBm : B ∈ [B] := List.mem_singleton.mpr rfl
    have hEq : B = T₀ := by
      apply IsSubBrick.antisymm (h.1 B hBm).1
      refine ⟨fun y hy ↦ ?_, fun x hx ↦ ?_⟩
      · obtain ⟨B', hB', hyV⟩ := h.2.1 y (T₀.row_subset_verts hy)
        rw [List.mem_singleton.mp hB'] at hyV
        exact (Brick.mem_verts.mp hyV).elim
          (fun hyC ↦ (T₀.notMem_col_of_mem_row hy ((h.1 B hBm).1.2 hyC)).elim) id
      · obtain ⟨B', hB', hxV⟩ := h.2.1 x (T₀.col_subset_verts hx)
        rw [List.mem_singleton.mp hB'] at hxV
        exact (Brick.mem_verts.mp hxV).elim id fun hxR ↦
          (T₀.notMem_row_of_mem_col hx ((h.1 B hBm).1.1 hxR)).elim
    exact hEq ▸ (h.1 B hBm).2

private lemma lift_hole_from_component {G : SimpleGraph V} {T₀ B V_B : Brick V}
    (hprop : IsProperBrick B T₀) (hvHole : IsHole G T₀ (vertAux T₀ B hprop))
    (hV_B : IsHole G B V_B) :
    ∃ Z : Brick V, IsHole G T₀ Z ∧ IsSubBrick Z (vstrip T₀ B hprop.2.subset) ∧
      Z.vcount = (T₀.row.card - B.row.card) + V_B.vcount := by
  classical
  obtain ⟨y₁, hy₁B, hy₁V⟩ := Finset.exists_of_ssubset hV_B.1.1
  let Zrow : Finset V := (T₀.row \ B.row) ∪ V_B.row
  have hZrow_sub : Zrow ⊆ T₀.row :=
    Finset.union_subset Finset.sdiff_subset (hV_B.1.1.subset.trans hprop.1.subset)
  have hZrow_ss : Zrow ⊂ T₀.row := (Finset.ssubset_iff_of_subset hZrow_sub).mpr
    ⟨y₁, hprop.1.subset hy₁B, fun hyZ ↦ (Finset.mem_union.mp hyZ).elim
      (fun hs ↦ (Finset.mem_sdiff.mp hs).2 hy₁B) hy₁V⟩
  have hZcol_ss : V_B.col ⊂ T₀.col := lt_of_lt_of_le hV_B.1.2 hprop.2.subset
  let Z : Brick V := Brick.mk Zrow V_B.col
    (V_B.row_nonempty.mono Finset.subset_union_right) V_B.col_nonempty
    (T₀.disjoint.mono hZcol_ss.subset hZrow_sub)
  have hdisj : Disjoint (T₀.row \ B.row) V_B.row :=
    Finset.disjoint_left.mpr fun y hyS hyV ↦ (Finset.mem_sdiff.mp hyS).2 (hV_B.1.1.subset hyV)
  refine ⟨Z, ⟨⟨hZrow_ss, hZcol_ss⟩, fun x hx y hy hadj ↦ ?_⟩,
    ⟨hZrow_sub, hV_B.1.2.subset⟩, ?_⟩
  · rcases Finset.mem_union.mp hy with hyS | hyV
    · exact hvHole.2 x (vertAux_col T₀ B hprop ▸ hV_B.1.2.subset hx) y
        (vertAux_row T₀ B hprop ▸ hyS) hadj
    · exact hV_B.2 x hx y hyV hadj
  · change Zrow.card + V_B.col.card = (T₀.row.card - B.row.card) + V_B.vcount
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_sdiff_of_subset hprop.1.subset,
      Brick.vcount_def]; omega

private lemma vertical_and_atomic_of_isVertical_disconnected {G : SimpleGraph V} {T₀ : Brick V}
    {W : List (Brick V)} (hpart : IsComponentBrickPartition G T₀ W) (hexc : IsExcessive G T₀)
    (hlen : 2 ≤ W.length) (hvert : T₀.IsVertical) {B : Brick V} (hB : B ∈ W) :
    B.IsVertical ∧ IsAtomic G B := by
  classical
  obtain ⟨hprop, hvHole, _⟩ := hpart.isProperBrick_and_aux_isHole hlen hB
  have hv_lt := (isExcessive_iff_forall_isHole_vcount_lt_long G T₀).mp hexc _ hvHole
  have hr_sub := Finset.card_le_card hprop.1.subset
  rw [vertAux_vcount, T₀.long_of_le hvert.le] at hv_lt
  have hBvert : B.IsVertical := by rw [Brick.isVertical_iff]; omega
  refine ⟨hBvert, (hpart.1 B hB).2, ?_⟩
  rw [isExcessive_iff_forall_isHole_vcount_lt_long, B.long_of_le hBvert.le]
  intro V_B hV_B
  obtain ⟨Z, hZhole, -, hZvc⟩ := lift_hole_from_component hprop hvHole hV_B
  have hZlt := (isExcessive_iff_forall_isHole_vcount_lt_long G T₀).mp hexc Z hZhole
  rw [hZvc, T₀.long_of_le hvert.le] at hZlt; omega

/-- Structure of disconnected excessive bricks: if `T₀` is excessive and disconnected with
component brick partition `W`, then (1) `T₀` is unbalanced (`¬ T₀.IsBalanced`), (2) every
component `B ∈ W` is atomic, unbalanced, and isolated-free, and (3) every component inherits the
strict orientation (`IsVertical` or `IsHorizontal`) of `T₀`. -/
theorem IsComponentBrickPartition.unbalanced_and_atomic_of_disconnected {G : SimpleGraph V}
    {T₀ : Brick V} {W : List (Brick V)} (hpart : IsComponentBrickPartition G T₀ W)
    (hexc : IsExcessive G T₀) (hdisc : ¬ (T₀.induceGraph (brickGraph G T₀)).Connected) :
    2 ≤ W.length ∧
      ¬ T₀.IsBalanced ∧
      (∀ B ∈ W, IsAtomic G B ∧ ¬ B.IsBalanced ∧ NoIsolated G B) ∧
      (T₀.IsVertical → ∀ B ∈ W, B.IsVertical) ∧
      (T₀.IsHorizontal → ∀ B ∈ W, B.IsHorizontal) := by
  have hlen : 2 ≤ W.length := by
    have hne1 : W.length ≠ 1 := mt hpart.connected_iff_length_eq_one.mpr hdisc
    have hpos := List.length_pos_iff.mpr hpart.ne_nil; omega
  have hnbal : ¬ T₀.IsBalanced := fun hbal ↦
    hdisc (hexc.isAtomic_of_isBalanced hbal hpart.noIsolated).1
  have hv_case : T₀.IsVertical → ∀ B ∈ W, B.IsVertical ∧ IsAtomic G B :=
    fun hv B hB ↦ vertical_and_atomic_of_isVertical_disconnected hpart hexc hlen hv hB
  have hh_case : T₀.IsHorizontal → ∀ B ∈ W, B.IsHorizontal ∧ IsAtomic G B := fun hh B hB ↦ by
    obtain ⟨hvt, hat⟩ := vertical_and_atomic_of_isVertical_disconnected
      (isComponentBrickPartition_transpose hpart) ((isExcessive_transpose_iff G T₀).mpr hexc)
      (by simpa using hlen) hh (List.mem_map_of_mem hB)
    exact ⟨hvt, (isAtomic_transpose_iff G B).mp hat⟩
  refine ⟨hlen, hnbal, fun B hB ↦ ?_, fun hv B hB ↦ (hv_case hv B hB).1,
    fun hh B hB ↦ (hh_case hh B hB).1⟩
  rcases T₀.orientation_trichotomy with hv | hb | hh
  · obtain ⟨hBv, hBa⟩ := hv_case hv B hB
    refine ⟨hBa, fun hb ↦ ?_, hBa.noIsolated⟩
    rw [Brick.isBalanced_iff] at hb; rw [Brick.isVertical_iff] at hBv; omega
  · exact (hnbal hb).elim
  · obtain ⟨hBh, hBa⟩ := hh_case hh B hB
    refine ⟨hBa, fun hb ↦ ?_, hBa.noIsolated⟩
    rw [Brick.isBalanced_iff] at hb; rw [Brick.isHorizontal_iff] at hBh; omega

private lemma disjoint_foldr_union {α β : Type*} [DecidableEq β] (f : α → Finset β) {a : α} :
    ∀ {L : List α}, (∀ c ∈ L, Disjoint (f a) (f c)) →
      Disjoint (f a) (L.foldr (fun b acc ↦ f b ∪ acc) ∅)
  | [], _ => by simp
  | b :: L, hd => Finset.disjoint_union_right.mpr
      ⟨hd b List.mem_cons_self, disjoint_foldr_union f fun c hc ↦ hd c (List.mem_cons_of_mem b hc)⟩

private lemma card_foldr_union_eq_sum {α β : Type*} [DecidableEq β] (f : α → Finset β) :
    ∀ {L : List α}, L.Pairwise (fun a b ↦ Disjoint (f a) (f b)) →
      (L.foldr (fun a acc ↦ f a ∪ acc) ∅).card = (L.map fun a ↦ (f a).card).sum
  | [], _ => rfl
  | _ :: _, hp => by
    obtain ⟨hd, hpL⟩ := List.pairwise_cons.mp hp
    simp only [List.foldr_cons, List.map_cons, List.sum_cons,
      Finset.card_union_of_disjoint (disjoint_foldr_union f hd), card_foldr_union_eq_sum f hpL]

private lemma mem_foldr_union_iff {α β : Type*} [DecidableEq β] (f : α → Finset β)
    (L : List α) (x : β) :
    x ∈ L.foldr (fun a acc ↦ f a ∪ acc) ∅ ↔ ∃ a ∈ L, x ∈ f a := by
  induction L with
  | nil => simp
  | cons _ _ ih => simp [ih]

/-- Column and row cardinalities sum across any component brick partition `W` of `T₀`. -/
theorem IsComponentBrickPartition.sum_col_and_row_card {G : SimpleGraph V} {T₀ : Brick V}
    {W : List (Brick V)} (h : IsComponentBrickPartition G T₀ W) :
    (W.map fun B ↦ B.col.card).sum = T₀.col.card ∧
      (W.map fun B ↦ B.row.card).sum = T₀.row.card := by
  classical
  have hpC : W.Pairwise fun B₁ B₂ ↦ Disjoint B₁.col B₂.col :=
    h.2.2.imp fun hd ↦ hd.1.mono (Brick.col_subset_verts _) (Brick.col_subset_verts _)
  have hpR : W.Pairwise fun B₁ B₂ ↦ Disjoint B₁.row B₂.row :=
    h.2.2.imp fun hd ↦ hd.1.mono (Brick.row_subset_verts _) (Brick.row_subset_verts _)
  have hcol_eq : W.foldr (fun B acc ↦ B.col ∪ acc) ∅ = T₀.col := by
    ext x; rw [mem_foldr_union_iff]
    refine ⟨fun ⟨B, hB, hx⟩ ↦ (h.1 B hB).1.2 hx, fun hx ↦ ?_⟩
    obtain ⟨B, hB, hxV⟩ := h.2.1 x (T₀.col_subset_verts hx)
    exact ⟨B, hB, (Brick.mem_verts.mp hxV).elim id fun hxR ↦
      (T₀.notMem_row_of_mem_col hx ((h.1 B hB).1.1 hxR)).elim⟩
  have hrow_eq : W.foldr (fun B acc ↦ B.row ∪ acc) ∅ = T₀.row := by
    ext y; rw [mem_foldr_union_iff]
    refine ⟨fun ⟨B, hB, hy⟩ ↦ (h.1 B hB).1.1 hy, fun hy ↦ ?_⟩
    obtain ⟨B, hB, hyV⟩ := h.2.1 y (T₀.row_subset_verts hy)
    exact ⟨B, hB, (Brick.mem_verts.mp hyV).elim
      (fun hyC ↦ (T₀.notMem_col_of_mem_row hy ((h.1 B hB).1.2 hyC)).elim) id⟩
  exact ⟨by rw [← card_foldr_union_eq_sum Brick.col hpC, hcol_eq],
    by rw [← card_foldr_union_eq_sum Brick.row hpR, hrow_eq]⟩

private lemma sum_sub_of_forall_le :
    ∀ {L : List (Brick V)}, (∀ B ∈ L, B.col.card ≤ B.row.card) →
      (L.map fun B ↦ B.row.card - B.col.card).sum + (L.map fun B ↦ B.col.card).sum =
        (L.map fun B ↦ B.row.card).sum
  | [], _ => rfl
  | B :: L, hle => by
    have hB := hle B List.mem_cons_self
    have ih := sum_sub_of_forall_le fun B' hB' ↦ hle B' (List.mem_cons_of_mem B hB')
    simp only [List.map_cons, List.sum_cons]; omega

/-- Imbalance additivity across a component brick partition of any excessive brick `T₀`:
`(W.map Brick.imb).sum = T₀.imb` (both when `T₀` is connected and when `T₀` is disconnected). -/
theorem IsComponentBrickPartition.sum_imb_eq_imb_of_isExcessive {G : SimpleGraph V} {T₀ : Brick V}
    {W : List (Brick V)} (hpart : IsComponentBrickPartition G T₀ W) (hexc : IsExcessive G T₀) :
    (W.map Brick.imb).sum = T₀.imb := by
  by_cases hconn : (T₀.induceGraph (brickGraph G T₀)).Connected
  · obtain ⟨B, rfl⟩ := List.length_eq_one_iff.mp (hpart.connected_iff_length_eq_one.mp hconn)
    obtain ⟨hc, hr⟩ := hpart.sum_col_and_row_card
    simp only [List.map_singleton, List.sum_singleton] at hc hr ⊢
    rw [Brick.imb_def, Brick.imb_def, hc, hr]
  · obtain ⟨_, hnbal, _, hv_all, hh_all⟩ :=
      hpart.unbalanced_and_atomic_of_disconnected hexc hconn
    obtain ⟨hc, hr⟩ := hpart.sum_col_and_row_card
    rcases T₀.orientation_trichotomy with hv | hb | hh
    · have himb_map : W.map Brick.imb = W.map fun B ↦ B.row.card - B.col.card :=
        List.map_congr_left fun B hB ↦ B.imb_of_le (hv_all hv B hB).le
      have hsum := sum_sub_of_forall_le fun B hB ↦ (hv_all hv B hB).le
      rw [himb_map, T₀.imb_of_le hv.le]; omega
    · exact (hnbal hb).elim
    · have ht := isComponentBrickPartition_transpose hpart
      have himb_map : (W.map Brick.transpose).map Brick.imb =
          (W.map Brick.transpose).map fun B ↦ B.row.card - B.col.card :=
        List.map_congr_left fun B hB ↦ by
          obtain ⟨B₀, hB₀, rfl⟩ := List.mem_map.mp hB
          exact B₀.transpose.imb_of_le (hh_all hh B₀ hB₀).le
      obtain ⟨hcT, hrT⟩ := ht.sum_col_and_row_card
      have hsum := sum_sub_of_forall_le (L := W.map Brick.transpose) fun B hB ↦ by
        obtain ⟨B₀, hB₀, rfl⟩ := List.mem_map.mp hB; exact (hh_all hh B₀ hB₀).le
      have heq_map : (W.map Brick.transpose).map Brick.imb = W.map Brick.imb := by
        rw [List.map_map]; exact List.map_congr_left fun B _ ↦ B.imb_transpose
      rw [← heq_map, himb_map, ← T₀.imb_transpose, T₀.transpose.imb_of_le hh.le]; omega

private lemma foldr_min_le_of_mem :
    ∀ {L : List ℕ} {init x : ℕ}, x ∈ L → L.foldr min init ≤ x
  | [], _, _, hx => (List.not_mem_nil hx).elim
  | a :: _, _, _, hx => by
    simp only [List.foldr_cons]
    rcases List.mem_cons.mp hx with rfl | hxL
    · exact min_le_left _ _
    · exact (min_le_right _ _).trans (foldr_min_le_of_mem hxL)

private lemma exists_mem_eq_foldr_min :
    ∀ {L : List ℕ} {init : ℕ}, L ≠ [] → (∀ x ∈ L, x ≤ init) → ∃ x ∈ L, L.foldr min init = x
  | [], _, hne, _ => (hne rfl).elim
  | [a], init, _, hle =>
    ⟨a, List.mem_singleton.mpr rfl, min_eq_left (hle a (List.mem_singleton.mpr rfl))⟩
  | a :: b :: L, init, _, hle => by
    obtain ⟨x, hx, heq⟩ := exists_mem_eq_foldr_min (L := b :: L) (init := init) (by simp)
      fun y hy ↦ hle y (List.mem_cons_of_mem a hy)
    simp only [List.foldr_cons] at heq ⊢; rw [heq]
    rcases le_total a x with hax | hxa
    · exact ⟨a, List.mem_cons_self, min_eq_left hax⟩
    · exact ⟨x, List.mem_cons_of_mem a hx, min_eq_right hxa⟩

private lemma sum_map_add_ite_le {α : Type*} [DecidableEq α] (f g : α → ℕ) (a₀ : α) (k : ℕ) :
    ∀ {L : List α}, (∀ a ∈ L, f a + (if a = a₀ then k else 0) ≤ g a) →
      (L.map f).sum + (if a₀ ∈ L then k else 0) ≤ (L.map g).sum
  | [], _ => by simp
  | a :: L, hl => by
    have h1 := hl a List.mem_cons_self
    have ih := sum_map_add_ite_le f g a₀ k fun b hb ↦ hl b (List.mem_cons_of_mem a hb)
    simp only [List.map_cons, List.sum_cons, List.mem_cons]
    by_cases hEq : a₀ = a
    · subst hEq; simp only [true_or, ↓reduceIte] at h1 ⊢; omega
    · have hEq' : a ≠ a₀ := Ne.symm hEq; simp only [hEq, hEq', false_or, ↓reduceIte] at h1 ⊢; omega

/-- Strip-hole characterization and exact characteristic/imbalance formulas for a disconnected
vertical excessive brick `T₀` with component brick partition `W`. -/
theorem IsComponentBrickPartition.characteristic_and_imb_of_isVertical {G : SimpleGraph V}
    {T₀ : Brick V} {W : List (Brick V)} (hpart : IsComponentBrickPartition G T₀ W)
    (hexc : IsExcessive G T₀) (hdisc : ¬ (T₀.induceGraph (brickGraph G T₀)).Connected)
    (hvert : T₀.IsVertical) :
    (∀ B (hB : B ∈ W),
      let s := min (characteristic G B).toNat B.imb
      (∃ V_B : Brick V, IsHole G T₀ V_B ∧
          IsSubBrick V_B (vstrip T₀ B (hpart.subBrick hB).2) ∧
          V_B.vcount = T₀.row.card - s) ∧
        ∀ V₀ : Brick V, IsHole G T₀ V₀ →
          IsSubBrick V₀ (vstrip T₀ B (hpart.subBrick hB).2) → V₀.vcount ≤ T₀.row.card - s) ∧
    characteristic G T₀ =
      Int.ofNat ((W.map fun B ↦ min (characteristic G B).toNat B.imb).foldr min T₀.long) ∧
    (W.map Brick.imb).sum = T₀.imb := by
  classical
  obtain ⟨hlen, _, hatom_all, hv_all, _⟩ :=
    hpart.unbalanced_and_atomic_of_disconnected hexc hdisc
  have hstrip : ∀ B (hB : B ∈ W),
      let s := min (characteristic G B).toNat B.imb
      (∃ V_B : Brick V, IsHole G T₀ V_B ∧
          IsSubBrick V_B (vstrip T₀ B (hpart.subBrick hB).2) ∧
          V_B.vcount = T₀.row.card - s) ∧
        ∀ V₀ : Brick V, IsHole G T₀ V₀ →
          IsSubBrick V₀ (vstrip T₀ B (hpart.subBrick hB).2) → V₀.vcount ≤ T₀.row.card - s := by
    intro B hB; dsimp only
    have hBv := hv_all hvert B hB
    obtain ⟨hatomB, _, hnoB⟩ := hatom_all B hB
    obtain ⟨hpropB, hvHoleB, _⟩ := hpart.isProperBrick_and_aux_isHole hlen hB
    let mB := (characteristic G B).toNat
    have hmB_eq : IsMExcessive G B mB :=
      ⟨by have := isExcessive_iff.mp hatomB.2; omega,
       by have := isExcessive_iff.mp hatomB.2; omega⟩
    have hexpB := hmB_eq.isMExpanding_min_of_le hBv.le hnoB
    refine ⟨?_, fun V₀ hV₀ hsubS ↦ ?_⟩
    · rcases le_or_gt B.imb mB with himb_le | hm_lt
      · refine ⟨vertAux T₀ B hpropB, hvHoleB, ⟨Finset.sdiff_subset, Finset.Subset.rfl⟩, ?_⟩
        rw [min_eq_right himb_le, vertAux_vcount, B.imb_of_le hBv.le]
        have := Finset.card_le_card hpropB.1.subset; have := hBv.le; omega
      · rw [min_eq_left hm_lt.le]
        have hcharB := hmB_eq.2; rw [characteristic_of_le hBv.le] at hcharB
        have himbB := B.imb_of_le hBv.le
        have hex_hole : ∃ Z, IsHole G B Z := by
          by_contra hnoH; have := (alphaP_eq_zero_iff G B).mpr hnoH; omega
        obtain ⟨V₁, hmh₁⟩ := exists_isMaxHole hex_hole
        obtain ⟨Z, hZhole, hZsub, hZvc⟩ := lift_hole_from_component hpropB hvHoleB hmh₁.1
        refine ⟨Z, hZhole, hZsub, ?_⟩
        have hv₁ := hmh₁.vcount_eq_alphaP
        have hr_le := Finset.card_le_card hpropB.1.subset
        omega
    · have hexpX := hexpB V₀.col hsubS.2 V₀.col_nonempty
      have hNle : (neighborsInRow G B V₀.col).card ≤ (neighborsInRow G T₀ V₀.col).card :=
        Finset.card_le_card fun y hy ↦ by
          obtain ⟨hyB, x, hx, hadj⟩ := mem_neighborsInRow.mp hy
          exact mem_neighborsInRow.mpr ⟨(hpart.1 B hB).1.1 hyB, x, hx, hadj⟩
      have hdisj : Disjoint (neighborsInRow G T₀ V₀.col) V₀.row := Finset.disjoint_left.mpr
        fun y hyN hyR ↦ let ⟨_, x, hx, hadj⟩ := mem_neighborsInRow.mp hyN; hV₀.2 x hx y hyR hadj
      have hNtot : (neighborsInRow G T₀ V₀.col).card + V₀.row.card ≤ T₀.row.card := by
        rw [← Finset.card_union_of_disjoint hdisj]
        exact Finset.card_le_card
          (Finset.union_subset (neighborsInRow_subset G T₀ V₀.col) hV₀.1.1.subset)
      rw [Brick.vcount_def]; omega
  let sList : List ℕ := W.map fun B ↦ min (characteristic G B).toNat B.imb
  have hs_le_long : ∀ s ∈ sList, s ≤ T₀.long := fun s hs ↦ by
    obtain ⟨B, hB, rfl⟩ := List.mem_map.mp hs
    have hBv := hv_all hvert B hB
    have hr_le := Finset.card_le_card (hpart.1 B hB).1.1
    rw [T₀.long_of_le hvert.le, B.imb_of_le hBv.le]
    exact (min_le_right _ _).trans (by omega)
  obtain ⟨sMin, hsMin_mem, hsMin_eq⟩ := exists_mem_eq_foldr_min (L := sList) (init := T₀.long)
    (by simp [sList, hpart.ne_nil]) hs_le_long
  obtain ⟨Bmin, hBmin, hsBmin⟩ := List.mem_map.mp hsMin_mem
  obtain ⟨V_min, hV_min, -, hV_min_vc⟩ := (hstrip Bmin hBmin).1
  have halpha_ge : T₀.row.card - sMin ≤ alphaP G T₀ :=
    (hsBmin ▸ hV_min_vc) ▸ hV_min.vcount_le_alphaP
  have halpha_le : alphaP G T₀ ≤ T₀.row.card - sMin := alphaP_le_iff.mpr fun V₀ hV₀ ↦ by
    obtain ⟨x₀, hx₀⟩ := V₀.col_nonempty
    obtain ⟨B₀, hB₀, hx₀V⟩ := hpart.2.1 x₀ (T₀.col_subset_verts (hV₀.1.2.subset hx₀))
    have hx₀B₀ : x₀ ∈ B₀.col := (Brick.mem_verts.mp hx₀V).elim id fun hxR ↦
      (T₀.notMem_row_of_mem_col (hV₀.1.2.subset hx₀) ((hpart.1 B₀ hB₀).1.1 hxR)).elim
    have hXB₀_ne : (V₀.col ∩ B₀.col).Nonempty := ⟨x₀, Finset.mem_inter.mpr ⟨hx₀, hx₀B₀⟩⟩
    have hs₀_ge : sMin ≤ min (characteristic G B₀).toNat B₀.imb :=
      hsMin_eq ▸ foldr_min_le_of_mem (List.mem_map_of_mem hB₀)
    have hpX : W.Pairwise fun B₁ B₂ ↦ Disjoint (V₀.col ∩ B₁.col) (V₀.col ∩ B₂.col) :=
      hpart.2.2.imp fun hd ↦ (hd.1.mono (Brick.col_subset_verts _) (Brick.col_subset_verts _)).mono
        Finset.inter_subset_right Finset.inter_subset_right
    have hpN : W.Pairwise fun B₁ B₂ ↦
        Disjoint (neighborsInRow G T₀ V₀.col ∩ B₁.row) (neighborsInRow G T₀ V₀.col ∩ B₂.row) :=
      hpart.2.2.imp fun hd ↦ (hd.1.mono (Brick.row_subset_verts _) (Brick.row_subset_verts _)).mono
        Finset.inter_subset_right Finset.inter_subset_right
    have hX_fold : W.foldr (fun B acc ↦ (V₀.col ∩ B.col) ∪ acc) ∅ = V₀.col := by
      ext x; rw [mem_foldr_union_iff]
      refine ⟨fun ⟨_, _, hx⟩ ↦ (Finset.mem_inter.mp hx).1, fun hx ↦ ?_⟩
      obtain ⟨B, hB, hxV⟩ := hpart.2.1 x (T₀.col_subset_verts (hV₀.1.2.subset hx))
      exact ⟨B, hB, Finset.mem_inter.mpr ⟨hx, (Brick.mem_verts.mp hxV).elim id fun hxR ↦
        (T₀.notMem_row_of_mem_col (hV₀.1.2.subset hx) ((hpart.1 B hB).1.1 hxR)).elim⟩⟩
    have hN_fold : W.foldr (fun B acc ↦ (neighborsInRow G T₀ V₀.col ∩ B.row) ∪ acc) ∅ =
        neighborsInRow G T₀ V₀.col := by
      ext y; rw [mem_foldr_union_iff]
      refine ⟨fun ⟨_, _, hy⟩ ↦ (Finset.mem_inter.mp hy).1, fun hy ↦ ?_⟩
      obtain ⟨B, hB, hyV⟩ := hpart.2.1 y
        (T₀.row_subset_verts (neighborsInRow_subset G T₀ V₀.col hy))
      exact ⟨B, hB, Finset.mem_inter.mpr ⟨hy, (Brick.mem_verts.mp hyV).elim
        (fun hyC ↦ (T₀.notMem_col_of_mem_row (neighborsInRow_subset G T₀ V₀.col hy)
          ((hpart.1 B hB).1.2 hyC)).elim) id⟩⟩
    have hglob := sum_map_add_ite_le (fun B ↦ (V₀.col ∩ B.col).card)
      (fun B ↦ (neighborsInRow G T₀ V₀.col ∩ B.row).card) B₀
      (min (characteristic G B₀).toNat B₀.imb) (L := W) fun B hB ↦ by
        have hBv := hv_all hvert B hB
        obtain ⟨hatomB, _, hnoB⟩ := hatom_all B hB
        have hmB_eq : IsMExcessive G B (characteristic G B).toNat :=
          ⟨by have := isExcessive_iff.mp hatomB.2; omega,
           by have := isExcessive_iff.mp hatomB.2; omega⟩
        have hexpB := hmB_eq.isMExpanding_min_of_le hBv.le hnoB
        have hNsub : neighborsInRow G B (V₀.col ∩ B.col) ⊆
            neighborsInRow G T₀ V₀.col ∩ B.row := fun y hy ↦ by
          obtain ⟨hyB, x, hxI, hadj⟩ := mem_neighborsInRow.mp hy
          exact Finset.mem_inter.mpr
            ⟨mem_neighborsInRow.mpr
              ⟨(hpart.1 B hB).1.1 hyB, x, (Finset.mem_inter.mp hxI).1, hadj⟩, hyB⟩
        by_cases hEq : B = B₀
        · subst hEq; simp only [↓reduceIte]
          exact (hexpB _ Finset.inter_subset_right hXB₀_ne).trans (Finset.card_le_card hNsub)
        · simp only [hEq, ↓reduceIte, add_zero]
          exact (hexpB.satisfiesColHall _ Finset.inter_subset_right).trans
            (Finset.card_le_card hNsub)
    rw [← card_foldr_union_eq_sum _ hpX, hX_fold, ← card_foldr_union_eq_sum _ hpN, hN_fold,
      ite_eq_left_iff.mpr fun h ↦ (h hB₀).elim] at hglob
    have hdisj : Disjoint (neighborsInRow G T₀ V₀.col) V₀.row := Finset.disjoint_left.mpr
      fun y hyN hyR ↦ let ⟨_, x, hx, hadj⟩ := mem_neighborsInRow.mp hyN; hV₀.2 x hx y hyR hadj
    have hNtot : (neighborsInRow G T₀ V₀.col).card + V₀.row.card ≤ T₀.row.card := by
      rw [← Finset.card_union_of_disjoint hdisj]
      exact Finset.card_le_card
        (Finset.union_subset (neighborsInRow_subset G T₀ V₀.col) hV₀.1.1.subset)
    rw [Brick.vcount_def]; omega
  have halpha_eq : alphaP G T₀ = T₀.row.card - sMin := Nat.le_antisymm halpha_le halpha_ge
  have hsMin_le_row : sMin ≤ T₀.row.card :=
    T₀.long_of_le hvert.le ▸ hs_le_long sMin hsMin_mem
  refine ⟨hstrip, ?_, hpart.sum_imb_eq_imb_of_isExcessive hexc⟩
  rw [characteristic_of_le hvert.le, halpha_eq]
  dsimp only [sList] at hsMin_eq
  rw [hsMin_eq, Nat.cast_sub hsMin_le_row, Int.ofNat_eq_natCast]
  omega

/-- Orientation-independent characteristic and imbalance formulas across any disconnected
excessive brick `T₀` with component brick partition `W`. -/
theorem IsComponentBrickPartition.characteristic_and_imb_of_disconnected {G : SimpleGraph V}
    {T₀ : Brick V} {W : List (Brick V)} (hpart : IsComponentBrickPartition G T₀ W)
    (hexc : IsExcessive G T₀) (hdisc : ¬ (T₀.induceGraph (brickGraph G T₀)).Connected) :
    characteristic G T₀ =
        Int.ofNat ((W.map fun B ↦ min (characteristic G B).toNat B.imb).foldr min T₀.long) ∧
      (W.map Brick.imb).sum = T₀.imb := by
  obtain ⟨_, hnbal, _, _, _⟩ := hpart.unbalanced_and_atomic_of_disconnected hexc hdisc
  rcases T₀.orientation_trichotomy with hv | hb | hh
  · exact (hpart.characteristic_and_imb_of_isVertical hexc hdisc hv).2
  · exact (hnbal hb).elim
  · have ht := isComponentBrickPartition_transpose hpart
    have hdiscT : ¬ (T₀.transpose.induceGraph (brickGraph G T₀.transpose)).Connected :=
      mt (connected_induceGraph_brickGraph_transpose_iff G T₀).mp hdisc
    obtain ⟨_, hcharT, _⟩ := ht.characteristic_and_imb_of_isVertical
      ((isExcessive_transpose_iff G T₀).mpr hexc) hdiscT hh
    have hmap_eq :
        ((W.map Brick.transpose).map fun B ↦ min (characteristic G B).toNat B.imb) =
          W.map fun B ↦ min (characteristic G B).toNat B.imb := by
      rw [List.map_map]; exact List.map_congr_left fun B _ ↦ by simp
    rw [characteristic_transpose, T₀.long_transpose, hmap_eq] at hcharT
    exact ⟨hcharT, hpart.sum_imb_eq_imb_of_isExcessive hexc⟩

private lemma foldr_min_ofFn_eq_inf' {p : ℕ} [NeZero p] (f : Fin p → ℕ) {init : ℕ}
    (hle : ∀ i : Fin p, f i ≤ init) :
    (List.ofFn f).foldr min init = Finset.univ.inf' Finset.univ_nonempty f := by
  have hmem_ofFn : ∀ i : Fin p, f i ∈ List.ofFn f := fun i ↦ List.mem_ofFn.mpr ⟨i, rfl⟩
  obtain ⟨x, hx, heq⟩ := exists_mem_eq_foldr_min (L := List.ofFn f) (init := init)
    (List.ne_nil_of_length_pos (by simp [NeZero.pos p]))
    fun y hy ↦ let ⟨i, hi⟩ := List.mem_ofFn.mp hy; hi ▸ hle i
  obtain ⟨i₀, rfl⟩ := List.mem_ofFn.mp hx
  rw [heq]
  exact le_antisymm
    (Finset.le_inf' Finset.univ_nonempty _ fun i _ ↦ heq ▸ foldr_min_le_of_mem (hmem_ofFn i))
    (Finset.inf'_le f (Finset.mem_univ i₀))

private lemma list_sum_ofFn {p : ℕ} (f : Fin p → ℕ) :
    (List.ofFn f).sum = ∑ i : Fin p, f i := by
  induction p with
  | zero => simp
  | succ n ih => simp [List.ofFn_succ, Fin.sum_univ_succ, ih]

/-- Clean `Finset.inf'` and `∑` formulation of component characteristic and imbalance for an
indexed component family `B : Fin p → Brick V` of an excessive brick `T₀`. -/
theorem IsComponentBrickPartition.inf'_characteristic_and_sum_imb {G : SimpleGraph V}
    {T₀ : Brick V} {p : ℕ} {B : Fin p → Brick V}
    (hpart : IsComponentBrickPartition G T₀ (List.ofFn B)) (hexc : IsExcessive G T₀) :
    (∑ i : Fin p, (B i).imb = T₀.imb) ∧
      ∀ (_ : NeZero p), 2 ≤ p →
        (characteristic G T₀).toNat =
          Finset.univ.inf' Finset.univ_nonempty
            fun i ↦ min (characteristic G (B i)).toNat (B i).imb := by
  have himb := hpart.sum_imb_eq_imb_of_isExcessive hexc
  rw [List.map_ofFn, list_sum_ofFn] at himb
  refine ⟨himb, fun _ hp2 ↦ ?_⟩
  have hdisc : ¬ (T₀.induceGraph (brickGraph G T₀)).Connected := by
    rw [hpart.connected_iff_length_eq_one, List.length_ofFn]; omega
  obtain ⟨hchar, _⟩ := hpart.characteristic_and_imb_of_disconnected hexc hdisc
  have hle_long : ∀ i : Fin p, min (characteristic G (B i)).toNat (B i).imb ≤ T₀.long := fun i ↦ by
    have hsub := (hpart.1 (B i) (List.mem_ofFn.mpr ⟨i, rfl⟩)).1
    have hr := Finset.card_le_card hsub.1; have hc := Finset.card_le_card hsub.2
    refine (min_le_right _ _).trans ?_; rw [Brick.imb_def, Brick.long_def]; omega
  rw [List.map_ofFn] at hchar
  change characteristic G T₀ = Int.ofNat
    ((List.ofFn fun i ↦ min (characteristic G (B i)).toNat (B i).imb).foldr min T₀.long) at hchar
  rw [foldr_min_ofFn_eq_inf' _ hle_long] at hchar
  rw [hchar]; rfl

private lemma length_le_sum_map {α : Type*} (f : α → ℕ) :
    ∀ {L : List α}, (∀ a ∈ L, 1 ≤ f a) → L.length ≤ (L.map f).sum
  | [], _ => Nat.zero_le _
  | a :: L, hl => by
    have h1 := hl a List.mem_cons_self
    have ih := length_le_sum_map f fun b hb ↦ hl b (List.mem_cons_of_mem a hb)
    simp only [List.length_cons, List.map_cons, List.sum_cons]; omega

/-- Every near-balanced (`T₀.imb = 1`) isolated-free excessive brick is connected and atomic. -/
theorem IsExcessive.connected_of_imb_eq_one {G : SimpleGraph V} {T₀ : Brick V}
    (hno : NoIsolated G T₀) (hexc : IsExcessive G T₀) (himb : T₀.imb = 1) :
    (T₀.induceGraph (brickGraph G T₀)).Connected ∧ IsAtomic G T₀ := by
  obtain ⟨W, hpart⟩ := exists_isComponentBrickPartition hno
  have hconn : (T₀.induceGraph (brickGraph G T₀)).Connected := by
    by_contra hdisc
    obtain ⟨hlen, _, hatom_all, _, _⟩ := hpart.unbalanced_and_atomic_of_disconnected hexc hdisc
    have hpos_imb : ∀ B ∈ W, 1 ≤ B.imb := fun B hB ↦ by
      have hne0 : B.imb ≠ 0 := mt B.imb_eq_zero_iff.mp (hatom_all B hB).2.1; omega
    have hsum := hpart.sum_imb_eq_imb_of_isExcessive hexc
    have hle := length_le_sum_map Brick.imb hpos_imb; omega
  exact ⟨hconn, hconn, hexc⟩

/-- Every block `B` in a component brick partition satisfies `NoIsolated G B`. -/
theorem IsComponentBrickPartition.forall_noIsolated {G : SimpleGraph V} {T₀ : Brick V}
    {W : List (Brick V)} (hpart : IsComponentBrickPartition G T₀ W) :
    ∀ B ∈ W, NoIsolated G B :=
  fun B hB ↦ NoIsolated.of_connected (hpart.1 B hB).2

/-- Canonicity of connected components: any two component brick partitions `W₁` and `W₂` of
`(G, T₀)` contain the exact same blocks (hence are permutations of each other). -/
theorem IsComponentBrickPartition.perm_of_isComponentBrickPartition {G : SimpleGraph V}
    {T₀ : Brick V} {W₁ W₂ : List (Brick V)}
    (h₁ : IsComponentBrickPartition G T₀ W₁) (h₂ : IsComponentBrickPartition G T₀ W₂) :
    W₁.Perm W₂ := by
  have hmem : ∀ {A B : Brick V} {WA WB : List (Brick V)},
      IsComponentBrickPartition G T₀ WA → IsComponentBrickPartition G T₀ WB →
      A ∈ WA → B ∈ WB → ∀ v ∈ A.verts, v ∈ B.verts → A = B := by
    intro A B WA WB hA hB hAin hBin v hvA hvB
    have hsub : ∀ {P Q : Brick V} {WP WQ : List (Brick V)},
        IsComponentBrickPartition G T₀ WP → IsComponentBrickPartition G T₀ WQ →
        P ∈ WP → Q ∈ WQ → ∀ w₀ ∈ P.verts, w₀ ∈ Q.verts → P.verts ⊆ Q.verts := by
      intro P Q WP WQ hP hQ hPin hQin w₀ hw₀P hw₀Q w hwP
      have hreach_sub : ∀ {u v' : P.verts},
          (P.induceGraph (brickGraph G P)).Reachable u v' → u.1 ∈ Q.verts → v'.1 ∈ Q.verts := by
        intro u v' hr huQ
        obtain ⟨p⟩ := hr
        induction p with
        | nil => exact huQ
        | @cons x y _ hadj _ ih =>
          have hstep : x.1 ∈ Q.verts → y.1 ∈ Q.verts := fun hxQ ↦ by
            obtain ⟨hadjG, hparts⟩ := brickGraph_adj.mp (Brick.induceGraph_adj.mp hadj)
            rcases hparts with ⟨hxC, hyR⟩ | ⟨hxR, hyC⟩
            · have hxQ_c : x.1 ∈ Q.col := (Brick.mem_verts.mp hxQ).elim id fun hxR ↦
                (T₀.notMem_row_of_mem_col ((hP.1 P hPin).1.2 hxC) ((hQ.1 Q hQin).1.1 hxR)).elim
              exact Q.row_subset_verts
                (hQ.mem_row_of_adj hQin hxQ_c ((hP.1 P hPin).1.1 hyR) hadjG)
            · have hxQ_r : x.1 ∈ Q.row := (Brick.mem_verts.mp hxQ).elim
                (fun hxC ↦ (T₀.notMem_col_of_mem_row ((hP.1 P hPin).1.1 hxR)
                  ((hQ.1 Q hQin).1.2 hxC)).elim) id
              exact Q.col_subset_verts
                (hQ.mem_col_of_adj hQin ((hP.1 P hPin).1.2 hyC) hxQ_r hadjG.symm)
          exact ih (hstep huQ)
      exact hreach_sub ((hP.1 P hPin).2 ⟨w₀, hw₀P⟩ ⟨w, hwP⟩) hw₀Q
    have hAB := hsub hA hB hAin hBin v hvA hvB
    have hBA := hsub hB hA hBin hAin v hvB hvA
    ext u
    · refine ⟨fun hu ↦ ?_, fun hu ↦ ?_⟩
      · exact (Brick.mem_verts.mp (hAB (A.row_subset_verts hu))).elim
          (fun huC ↦ (T₀.notMem_col_of_mem_row ((hA.1 A hAin).1.1 hu)
            ((hB.1 B hBin).1.2 huC)).elim) id
      · exact (Brick.mem_verts.mp (hBA (B.row_subset_verts hu))).elim
          (fun huC ↦ (T₀.notMem_col_of_mem_row ((hB.1 B hBin).1.1 hu)
            ((hA.1 A hAin).1.2 huC)).elim) id
    · refine ⟨fun hu ↦ ?_, fun hu ↦ ?_⟩
      · exact (Brick.mem_verts.mp (hAB (A.col_subset_verts hu))).elim id
          fun huR ↦ (T₀.notMem_row_of_mem_col ((hA.1 A hAin).1.2 hu)
            ((hB.1 B hBin).1.1 huR)).elim
      · exact (Brick.mem_verts.mp (hBA (B.col_subset_verts hu))).elim id
          fun huR ↦ (T₀.notMem_row_of_mem_col ((hB.1 B hBin).1.2 hu)
            ((hA.1 A hAin).1.1 huR)).elim
  exact (List.perm_ext_iff_of_nodup h₁.nodup h₂.nodup).mpr fun A ↦
    ⟨fun hA ↦ let ⟨x, hx⟩ := A.col_nonempty
      let ⟨B, hB, hxB⟩ := h₂.2.1 x (T₀.col_subset_verts ((h₁.1 A hA).1.2 hx))
      hmem h₁ h₂ hA hB x (A.col_subset_verts hx) hxB ▸ hB,
     fun hA ↦ let ⟨x, hx⟩ := A.col_nonempty
      let ⟨B, hB, hxB⟩ := h₁.2.1 x (T₀.col_subset_verts ((h₂.1 A hA).1.2 hx))
      hmem h₂ h₁ hA hB x (A.col_subset_verts hx) hxB ▸ hB⟩

end ExcessiveComponents

end Papers.arxiv_2608_20051
