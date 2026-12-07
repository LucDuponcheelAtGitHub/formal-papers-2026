module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhidan Li, Kuan Yang, "Rapid Mixing for
   Sampling Colorings of Random Graphs up to Tree Uniqueness Threshold", arXiv:2610.25391,
   https://arxiv.org/abs/2610.25391v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_25391.EntropicFactorization
public import Papers.arxiv_2610_25391.RandomGraphDefs

import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-!
# High-Degree Buffers, Extension, Marginal Lower Bounds, and Conditional Connectivity

Formalizes the high-degree buffer sets `bufHighSet`, `bufS`, `bufU`, `bufSeeds`, induced
connected components `IsInducedComponent`, coloring extension and `q^{-(D + 1)}` marginal
boundedness (`prop:marginal-lower-bound`, Parts 2--3), connected conditional supports for `ν` and
all coordinate marginals of its conditional distributions (`cor:buffered-conditional-connectivity`),
and spectral independence preservation (`prop:buffered-distribution-spectral-independence`) from
`arXiv:2610.25391v2` (`section/rapid-mixing.tex`, lines 226--494).

All declarations reside in `namespace Papers.arxiv_2610_25391`.

## Main declarations

- `Papers.arxiv_2610_25391.bufHighSet`, `Papers.arxiv_2610_25391.bufS`,
  `Papers.arxiv_2610_25391.bufU`, `Papers.arxiv_2610_25391.bufSeeds`,
  `Papers.arxiv_2610_25391.IsInducedComponent`.
- `Papers.arxiv_2610_25391.properListColorings_bufU_nonempty`,
  `Papers.arxiv_2610_25391.exists_properListColoring_extend_bufU`,
  `Papers.arxiv_2610_25391.isProbDist_uniformListColoringDist_of_bufS_treeOrUnicyclic`,
  `Papers.arxiv_2610_25391.buffered_marginal_boundedness`.
- `Papers.arxiv_2610_25391.HasConnectedCondSupports.marginal`,
  `Papers.arxiv_2610_25391.buffered_conditional_connectivity`,
  `Papers.arxiv_2610_25391.buffered_distribution_spectral_independence`.

## Source correspondence

`section/rapid-mixing.tex`, lines 226--494 (`arXiv:2610.25391v2`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2610_25391

open SimpleGraph ProbabilityTheory
open scoped BigOperators Finset

/-! ### 1. High-Degree Buffers and Induced Components -/

section BufferDefs

/-- High-degree vertex set `V^{HD} = {v | D < deg_G(v)}` (`arXiv:2610.25391v2`, §5.3). -/
noncomputable def bufHighSet {n : ℕ} (G : SimpleGraph (Fin n)) (D : ℕ) : Finset (Fin n) :=
  highDegVerts G D

lemma bufHighSet_def {n : ℕ} (G : SimpleGraph (Fin n)) (D : ℕ) :
    bufHighSet G D = highDegVerts G D := rfl

@[simp]
theorem mem_bufHighSet {n : ℕ} {G : SimpleGraph (Fin n)} {D : ℕ} {v : Fin n} :
    v ∈ bufHighSet G D ↔ D < (G.neighborSet v).ncard := mem_highDegVerts

theorem mem_bufHighSet_degree {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {D : ℕ} {v : Fin n} :
    v ∈ bufHighSet G D ↔ D < G.degree v := mem_highDegVerts_degree

/-- Buffered high-degree neighborhood `S = N_G[V^{HD}]` (`arXiv:2610.25391v2`, §5.3). -/
noncomputable def bufS {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (D : ℕ) :
    Finset (Fin n) :=
  closedNeighborFinset G (highDegVerts G D)

lemma bufS_def {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (D : ℕ) :
    bufS G D = closedNeighborFinset G (highDegVerts G D) := rfl

@[simp]
theorem mem_bufS {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] {D : ℕ} {v : Fin n} :
    v ∈ bufS G D ↔ v ∈ highDegVerts G D ∨ ∃ w ∈ highDegVerts G D, G.Adj w v := by
  rw [bufS_def, mem_closedNeighborFinset]

/-- Complement of the high-degree buffer `U = V \ S` (`arXiv:2610.25391v2`, §5.3). -/
noncomputable def bufU {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (D : ℕ) :
    Finset (Fin n) :=
  (bufS G D)ᶜ

lemma bufU_def {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (D : ℕ) :
    bufU G D = (bufS G D)ᶜ := rfl

@[simp]
theorem mem_bufU {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] {D : ℕ} {v : Fin n} :
    v ∈ bufU G D ↔ v ∉ bufS G D := by
  rw [bufU_def, Finset.mem_compl]

theorem disjoint_bufS_bufU {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (D : ℕ) :
    Disjoint (bufS G D) (bufU G D) := by
  rw [bufU_def]; exact disjoint_compl_right

theorem bufS_union_bufU {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (D : ℕ) :
    bufS G D ∪ bufU G D = Finset.univ := by
  rw [bufU_def]; exact Finset.union_compl (bufS G D)

theorem bufHighSet_subset_bufS {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (D : ℕ) :
    bufHighSet G D ⊆ bufS G D :=
  fun _ hv ↦ mem_bufS.mpr (Or.inl hv)

theorem degree_le_of_mem_bufU {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] {D : ℕ}
    {v : Fin n} (hv : v ∈ bufU G D) : G.degree v ≤ D := by
  by_contra hlt
  exact (mem_bufU.mp hv) (mem_bufS.mpr (Or.inl (mem_highDegVerts_degree.mpr (by omega))))

theorem neighbor_degree_le_of_mem_bufU {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {D : ℕ} {v u : Fin n} (hv : v ∈ bufU G D) (huv : G.Adj v u) : G.degree u ≤ D := by
  by_contra hlt
  exact (mem_bufU.mp hv)
    (mem_bufS.mpr (Or.inr ⟨u, mem_highDegVerts_degree.mpr (by omega), huv.symm⟩))

/-- Buffered seed set `A = V^{HD} ∪ {v | Z v = true}` (`arXiv:2610.25391v2`,
`lem:buffered-percolation`). -/
noncomputable def bufSeeds {n : ℕ} (G : SimpleGraph (Fin n)) (D : ℕ) (Z : Fin n → Bool) :
    Finset (Fin n) :=
  highDegVerts G D ∪ Finset.univ.filter (fun v ↦ Z v = true)

lemma bufSeeds_def {n : ℕ} (G : SimpleGraph (Fin n)) (D : ℕ) (Z : Fin n → Bool) :
    bufSeeds G D Z = highDegVerts G D ∪ Finset.univ.filter (fun v ↦ Z v = true) := rfl

@[simp]
theorem mem_bufSeeds {n : ℕ} {G : SimpleGraph (Fin n)} {D : ℕ} {Z : Fin n → Bool} {v : Fin n} :
    v ∈ bufSeeds G D Z ↔ v ∈ highDegVerts G D ∨ Z v = true := by
  simp [bufSeeds_def]

theorem highDegVerts_subset_bufSeeds {n : ℕ} (G : SimpleGraph (Fin n)) (D : ℕ)
    (Z : Fin n → Bool) :
    highDegVerts G D ⊆ bufSeeds G D Z :=
  Finset.subset_union_left

theorem bufS_subset_closedNeighborFinset_bufSeeds {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (D : ℕ) (Z : Fin n → Bool) :
    bufS G D ⊆ closedNeighborFinset G (bufSeeds G D Z) := by
  intro v hv
  rcases mem_bufS.mp hv with hvHD | ⟨w, hwHD, hadj⟩
  · exact mem_closedNeighborFinset.mpr (Or.inl (highDegVerts_subset_bufSeeds G D Z hvHD))
  · exact mem_closedNeighborFinset.mpr (Or.inr ⟨w, highDegVerts_subset_bufSeeds G D Z hwHD, hadj⟩)

/-- `R` is a connected component of the induced subgraph `G[W]`. -/
def IsInducedComponent {V : Type*} (G : SimpleGraph V) (W R : Finset V) : Prop :=
  R ⊆ W ∧ R.Nonempty ∧ (G.induce (R : Set V)).Connected ∧
    ∀ u ∈ R, ∀ v ∈ W, G.Adj u v → v ∈ R

lemma isInducedComponent_def {V : Type*} (G : SimpleGraph V) (W R : Finset V) :
    IsInducedComponent G W R =
      (R ⊆ W ∧ R.Nonempty ∧ (G.induce (R : Set V)).Connected ∧
        ∀ u ∈ R, ∀ v ∈ W, G.Adj u v → v ∈ R) := rfl

theorem isInducedComponent_iff {V : Type*} (G : SimpleGraph V) (W R : Finset V) :
    IsInducedComponent G W R ↔
      R ⊆ W ∧ R.Nonempty ∧ (G.induce (R : Set V)).Connected ∧
        ∀ u ∈ R, ∀ v ∈ W, G.Adj u v → v ∈ R := Iff.rfl

private theorem walk_mem_of_isInducedComponent {V : Type*} {G : SimpleGraph V} {W R C : Finset V}
    (hR : IsInducedComponent G W R) (hCW : C ⊆ W) {x y : C}
    (p : (G.induce (C : Set V)).Walk x y) (hx : x.1 ∈ R) : y.1 ∈ R := by
  induction p with
  | nil => exact hx
  | @cons u v _ huv _ ih => exact ih (hR.2.2.2 u.1 hx v.1 (hCW v.2) huv)

/-- Any connected induced subgraph `G[C]` with `C ⊆ W` and nonempty intersection with `R` is
contained in the induced component `R` of `G[W]`. -/
theorem IsInducedComponent.subset_of_connected {V : Type*} {G : SimpleGraph V} {W R C : Finset V}
    (hR : IsInducedComponent G W R) (hCW : C ⊆ W) (hCconn : (G.induce (C : Set V)).Connected)
    (hinter : ∃ x, x ∈ C ∧ x ∈ R) : C ⊆ R := by
  obtain ⟨x, hxC, hxR⟩ := hinter
  intro y hyC
  obtain ⟨p⟩ := hCconn ⟨x, hxC⟩ ⟨y, hyC⟩
  exact walk_mem_of_isInducedComponent hR hCW p hxR

/-- Every vertex `x ∈ W` lies in a connected component `R` of `G[W]`. -/
theorem exists_isInducedComponent_mem {V : Type*} (G : SimpleGraph V) (W : Finset V)
    {x : V} (hx : x ∈ W) :
    ∃ R : Finset V, IsInducedComponent G W R ∧ x ∈ R := by
  classical
  let R : Finset V := W.filter fun y ↦ ∃ hy : y ∈ W,
    (G.induce (W : Set V)).Reachable ⟨x, hx⟩ ⟨y, hy⟩
  have hxR : x ∈ R := Finset.mem_filter.mpr ⟨hx, hx, Reachable.refl _⟩
  have hRW : R ⊆ W := Finset.filter_subset _ _
  have hconn : (G.induce (R : Set V)).Connected := by
    refine Connected.mk (nonempty := ⟨⟨x, hxR⟩⟩) fun a b ↦ ?_
    have lift : ∀ u : R, (G.induce (R : Set V)).Reachable ⟨x, hxR⟩ u := fun u ↦ by
      obtain ⟨_, ⟨p⟩⟩ := (Finset.mem_filter.mp u.2).2
      refine ⟨(p.map (Embedding.induce (W : Set V)).toHom).induce (R : Set V) fun z hz ↦ ?_⟩
      obtain ⟨w, hw, rfl⟩ := List.mem_map.mp (Walk.support_map _ p ▸ hz)
      exact Finset.mem_filter.mpr ⟨w.2, w.2, ⟨p.takeUntil w hw⟩⟩
    exact (lift a).symm.trans (lift b)
  refine ⟨R, ⟨hRW, ⟨x, hxR⟩, hconn, fun u hu v hv hadj ↦ ?_⟩, hxR⟩
  obtain ⟨_, hreach⟩ := (Finset.mem_filter.mp hu).2
  exact Finset.mem_filter.mpr ⟨hv, hv, hreach.trans (Adj.reachable (by exact hadj))⟩

/-- Every nonempty connected induced subgraph `G[C]` with `C ⊆ W` is contained in a connected
component `R` of `G[W]`. -/
theorem exists_isInducedComponent_superset_of_connected {V : Type*} (G : SimpleGraph V)
    (W C : Finset V) (hCW : C ⊆ W) (hCne : C.Nonempty)
    (hCconn : (G.induce (C : Set V)).Connected) :
    ∃ R : Finset V, IsInducedComponent G W R ∧ C ⊆ R := by
  obtain ⟨x, hxC⟩ := hCne
  obtain ⟨R, hR, hxR⟩ := exists_isInducedComponent_mem G W (hCW hxC)
  exact ⟨R, hR, hR.subset_of_connected hCW hCconn ⟨x, hxC, hxR⟩⟩

/-- Equivalence between `IsInducedComponent G W R` and supports of
`(G.induce (W : Set V)).ConnectedComponent`. -/
theorem isInducedComponent_iff_exists_connectedComponent {V : Type*} (G : SimpleGraph V)
    (W R : Finset V) :
    IsInducedComponent G W R ↔
      ∃ c : (G.induce (W : Set V)).ConnectedComponent,
        R = @Finset.filter V (fun y ↦ ∃ hy : y ∈ W,
          (G.induce (W : Set V)).connectedComponentMk ⟨y, hy⟩ = c) (Classical.decPred _) W := by
  classical
  constructor
  · intro hR
    obtain ⟨x, hxR⟩ := hR.2.1
    let homRW : G.induce (R : Set V) →g G.induce (W : Set V) :=
      { toFun := fun z ↦ ⟨z.1, hR.1 z.2⟩, map_rel' := id }
    refine ⟨(G.induce (W : Set V)).connectedComponentMk ⟨x, hR.1 hxR⟩, ?_⟩
    ext y; simp only [Finset.mem_filter]
    refine ⟨fun hyR ↦ ⟨hR.1 hyR, hR.1 hyR,
        ConnectedComponent.eq.mpr ((hR.2.2.1 ⟨y, hyR⟩ ⟨x, hxR⟩).map homRW)⟩, ?_⟩
    rintro ⟨_, _, hmk⟩
    obtain ⟨p⟩ := (ConnectedComponent.eq.mp hmk).symm
    exact walk_mem_of_isInducedComponent hR Finset.Subset.rfl p hxR
  · rintro ⟨c, rfl⟩
    obtain ⟨⟨x, hxW⟩, hxc⟩ := Quot.exists_rep c
    change (G.induce (W : Set V)).connectedComponentMk ⟨x, hxW⟩ = c at hxc
    obtain ⟨R', hR', hxR'⟩ := exists_isInducedComponent_mem G W hxW
    let homRW : G.induce (R' : Set V) →g G.induce (W : Set V) :=
      { toFun := fun z ↦ ⟨z.1, hR'.1 z.2⟩, map_rel' := id }
    suffices heq : (@Finset.filter V (fun y ↦ ∃ hy : y ∈ W,
        (G.induce (W : Set V)).connectedComponentMk ⟨y, hy⟩ = c)
        (Classical.decPred _) W) = R' from heq ▸ hR'
    ext y; simp only [Finset.mem_filter]
    refine ⟨?_, fun hyR' ↦ ⟨hR'.1 hyR', hR'.1 hyR',
        (ConnectedComponent.eq.mpr ((hR'.2.2.1 ⟨y, hyR'⟩ ⟨x, hxR'⟩).map homRW)).trans hxc⟩⟩
    rintro ⟨_, _, hyc⟩
    obtain ⟨p⟩ := ConnectedComponent.eq.mp (hxc.trans hyc.symm)
    exact walk_mem_of_isInducedComponent hR' Finset.Subset.rfl p hxR'

end BufferDefs

/-! ### 2. Extension Property and Marginal Boundedness (`prop:marginal-lower-bound`, Parts 2--3) -/

section ExtensionAndMarginalBoundedness

/-- If `D + 1 ≤ q`, then `G[U]` admits a proper `q`-coloring. -/
theorem properListColorings_bufU_nonempty {n D q : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (hqD : D + 1 ≤ q) :
    (properListColorings (G.induce (bufU G D : Set (Fin n)))
      (fun _ ↦ (Finset.univ : Finset (Fin q)))).Nonempty := by
  refine exists_properListColoring_of_degree_add_one _ _ fun v ↦ ?_
  rw [Finset.card_univ, Fintype.card_fin,
    degree_induce_eq_card_neighborFinset_inter G (bufU G D) v]
  have hdeg : (G.neighborFinset v.1 ∩ bufU G D).card ≤ D :=
    (Finset.card_le_card Finset.inter_subset_left).trans (degree_le_of_mem_bufU v.2)
  omega

private lemma induce_isTreeOrUnicyclic_of_forall_comp {V : Type*}
    (G : SimpleGraph V) [DecidableRel G.Adj] {W : Finset V}
    (hcomp : ∀ R : Finset V, IsInducedComponent G W R →
      ∀ [DecidableRel (G.induce (R : Set V)).Adj], IsTreeOrUnicyclic (G.induce (R : Set V)))
    {C : Finset W} (hCconn : ((G.induce (W : Set V)).induce (C : Set W)).Connected) :
    IsTreeOrUnicyclic ((G.induce (W : Set V)).induce (C : Set W)) := by
  classical
  let CW : Finset V := C.map ⟨Subtype.val, Subtype.val_injective⟩
  have hCWW : CW ⊆ W := fun _ hx ↦ by
    obtain ⟨y, _, rfl⟩ := Finset.mem_map.mp hx; exact y.2
  let gIso : (G.induce (W : Set V)).induce (C : Set W) ≃g G.induce (CW : Set V) :=
    { toFun := fun x ↦ ⟨x.1.1, Finset.mem_map.mpr ⟨x.1, x.2, rfl⟩⟩
      invFun := fun y ↦ ⟨⟨y.1, hCWW y.2⟩, by
        obtain ⟨z, hz, hzy⟩ := Finset.mem_map.mp y.2
        exact (Subtype.ext hzy : z = ⟨y.1, hCWW y.2⟩) ▸ hz⟩
      left_inv := fun _ ↦ Subtype.ext (Subtype.ext rfl)
      right_inv := fun _ ↦ Subtype.ext rfl
      map_rel_iff' := Iff.rfl }
  have hCWconn : (G.induce (CW : Set V)).Connected := (gIso.connected_iff).mp hCconn
  obtain ⟨x⟩ := hCconn.nonempty
  obtain ⟨R, hR, hCWR⟩ := exists_isInducedComponent_superset_of_connected G W CW hCWW
    ⟨x.1.1, Finset.mem_map.mpr ⟨x.1, x.2, rfl⟩⟩ hCWconn
  let CR : Finset R := Finset.univ.filter fun z : R ↦ z.1 ∈ CW
  let gIsoR : G.induce (CW : Set V) ≃g (G.induce (R : Set V)).induce (CR : Set R) :=
    { toFun := fun z ↦ ⟨⟨z.1, hCWR z.2⟩, by simp [CR]⟩
      invFun := fun y ↦ ⟨y.1.1, (Finset.mem_filter.mp y.2).2⟩
      left_inv := fun _ ↦ Subtype.ext rfl
      right_inv := fun _ ↦ Subtype.ext (Subtype.ext rfl)
      map_rel_iff' := Iff.rfl }
  have hCR_tu := (hcomp R hR).induce_of_connected ((gIsoR.connected_iff).mp hCWconn)
  let phi : (G.induce (W : Set V)).induce (C : Set W) ≃g
      (G.induce (R : Set V)).induce (CR : Set R) :=
    { toEquiv := gIso.toEquiv.trans gIsoR.toEquiv, map_rel_iff' := Iff.rfl }
  rw [isTreeOrUnicyclic_iff] at hCR_tu ⊢
  exact ⟨hCconn, by rw [phi.card_edgeFinset_eq, Fintype.card_congr phi.toEquiv]; exact hCR_tu.2⟩

/-- **Tree-or-unicyclic extension property** (`arXiv:2610.25391v2`, `prop:marginal-lower-bound`,
Part 2): if `3 ≤ q`, `D + 1 ≤ q`, and every connected component of `G[bufS G D]` is
tree-or-unicyclic, then every proper `q`-coloring of `G[bufU G D]` extends to a proper
`q`-coloring of `G`. -/
theorem exists_properListColoring_extend_bufU {n D q : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (hq3 : 3 ≤ q) (hqD : D + 1 ≤ q)
    (hcomp : ∀ R : Finset (Fin n), IsInducedComponent G (bufS G D) R →
      ∀ [DecidableRel (G.induce (R : Set (Fin n))).Adj],
        IsTreeOrUnicyclic (G.induce (R : Set (Fin n))))
    {τ : ↥(bufU G D) → Fin q}
    (hτ : τ ∈ properListColorings (G.induce (bufU G D : Set (Fin n))) (fun _ ↦ Finset.univ)) :
    ∃ σ ∈ properListColorings G (fun _ ↦ Finset.univ),
      ∀ u : bufU G D, σ u.1 = τ u := by
  classical
  let GS := G.induce ((bufS G D : Finset (Fin n)) : Set (Fin n))
  have hdeg2 : ∀ C : Finset (bufS G D), C.Nonempty →
      ∃ (v : bufS G D) (hv : v ∈ C), (GS.induce (C : Set (bufS G D))).degree ⟨v, hv⟩ ≤ 2 :=
    fun C hCne ↦ exists_vertex_degree_le_two_of_forall_connected_induce (S := C)
      (fun C' hC' ↦ induce_isTreeOrUnicyclic_of_forall_comp G hcomp hC') hCne
  obtain ⟨e, he⟩ := exists_degeneracy_ordering_of_forall_exists_degree_le GS 2 hdeg2
  let Lτ : ↥(bufS G D) → Finset (Fin q) := fun x ↦
    Finset.univ \ ((G.neighborFinset x.1 ∩ bufU G D).attach.image fun y ↦
      τ ⟨y.1, (Finset.mem_inter.mp y.2).2⟩)
  have hLτ_deg : ∀ i : Fin (Fintype.card (bufS G D)),
      (Lτ (e i)).card ≥
        (GS.neighborFinset (e i) ∩ (Finset.univ.filter (fun j ↦ i ≤ j)).image e).card + 1 := by
    intro i
    have hback_le_2 : (GS.neighborFinset (e i) ∩
        (Finset.univ.filter (fun j ↦ i ≤ j)).image e).card ≤ 2 := he i
    have hback_le_deg : (GS.neighborFinset (e i) ∩
        (Finset.univ.filter (fun j ↦ i ≤ j)).image e).card ≤ GS.degree (e i) :=
      Finset.card_le_card Finset.inter_subset_left
    have hforb_le : ((G.neighborFinset (e i).1 ∩ bufU G D).attach.image fun y ↦
        τ ⟨y.1, (Finset.mem_inter.mp y.2).2⟩).card ≤ (G.neighborFinset (e i).1 ∩ bufU G D).card :=
      Finset.card_image_le.trans (by rw [Finset.card_attach])
    have hcard_L : q ≤ (Lτ (e i)).card + (G.neighborFinset (e i).1 ∩ bufU G D).card := by
      have hs := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ
        ((G.neighborFinset (e i).1 ∩ bufU G D).attach.image fun y ↦
          τ ⟨y.1, (Finset.mem_inter.mp y.2).2⟩))
      rw [Finset.card_univ, Fintype.card_fin] at hs
      change (Lτ (e i)).card + _ = q at hs; omega
    by_cases hxHD : (e i).1 ∈ highDegVerts G D
    · have hinter_empty : G.neighborFinset (e i).1 ∩ bufU G D = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro w hw; rw [Finset.mem_inter, mem_neighborFinset, mem_bufU] at hw
        exact hw.2 (mem_bufS.mpr (Or.inr ⟨(e i).1, hxHD, hw.1⟩))
      rw [hinter_empty, Finset.card_empty, add_zero] at hcard_L; omega
    · have hxdeg : G.degree (e i).1 ≤ D := by
        by_contra hlt; exact hxHD (mem_highDegVerts_degree.mpr (by omega))
      have hdeg_split : (G.neighborFinset (e i).1 ∩ bufU G D).card + GS.degree (e i) =
          G.degree (e i).1 := by
        rw [degree_induce_eq_card_neighborFinset_inter G (bufS G D) (e i),
          ← Finset.card_union_of_disjoint (Finset.disjoint_left.mpr fun w h1 h2 ↦
            (mem_bufU.mp (Finset.mem_inter.mp h1).2) (Finset.mem_inter.mp h2).2)]
        congr 1; ext w; simp only [Finset.mem_union, Finset.mem_inter]
        refine ⟨fun h ↦ h.elim (·.1) (·.1), fun h ↦ ?_⟩
        by_cases hwS : w ∈ bufS G D
        · exact Or.inr ⟨h, hwS⟩
        · exact Or.inl ⟨h, mem_bufU.mpr hwS⟩
      omega
  obtain ⟨φ, hφ⟩ := exists_properListColoring_of_degeneracy GS Lτ e hLτ_deg
  rw [mem_properListColorings, isProperListColoring_iff] at hφ hτ
  refine ⟨fun v ↦ if hv : v ∈ bufS G D then φ ⟨v, hv⟩ else τ ⟨v, mem_bufU.mpr hv⟩, ?_, fun u ↦ ?_⟩
  · refine mem_properListColorings.mpr ⟨fun _ ↦ Finset.mem_univ _, fun a b hab ↦ ?_⟩
    by_cases ha : a ∈ bufS G D <;> by_cases hb : b ∈ bufS G D
    · simp only [ha, hb, ↓reduceDIte]; exact hφ.2 ⟨a, ha⟩ ⟨b, hb⟩ hab
    · simp only [ha, hb, ↓reduceDIte]
      intro heq; apply (Finset.mem_sdiff.mp (hφ.1 ⟨a, ha⟩)).2
      exact Finset.mem_image.mpr ⟨⟨b, Finset.mem_inter.mpr
        ⟨(G.mem_neighborFinset a b).mpr hab, mem_bufU.mpr hb⟩⟩, Finset.mem_attach _ _, heq.symm⟩
    · simp only [ha, hb, ↓reduceDIte]
      intro heq; apply (Finset.mem_sdiff.mp (hφ.1 ⟨b, hb⟩)).2
      exact Finset.mem_image.mpr ⟨⟨a, Finset.mem_inter.mpr
        ⟨(G.mem_neighborFinset b a).mpr hab.symm, mem_bufU.mpr ha⟩⟩, Finset.mem_attach _ _, heq⟩
    · simp only [ha, hb, ↓reduceDIte]
      exact hτ.2 ⟨a, mem_bufU.mpr ha⟩ ⟨b, mem_bufU.mpr hb⟩ hab
  · have huS : u.1 ∉ bufS G D := mem_bufU.mp u.2
    simp only [huS, ↓reduceDIte]

/-- Under `3 ≤ q`, `D + 1 ≤ q`, and the tree-or-unicyclic component condition on `G[bufS G D]`,
`G` is `q`-colorable so `uniformListColoringDist G (fun _ ↦ Finset.univ)` is a probability
distribution. -/
theorem isProbDist_uniformListColoringDist_of_bufS_treeOrUnicyclic {n D q : ℕ}
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (hq3 : 3 ≤ q) (hqD : D + 1 ≤ q)
    (hcomp : ∀ R : Finset (Fin n), IsInducedComponent G (bufS G D) R →
      ∀ [DecidableRel (G.induce (R : Set (Fin n))).Adj],
        IsTreeOrUnicyclic (G.induce (R : Set (Fin n)))) :
    IsProbDist (uniformListColoringDist G (fun _ ↦ (Finset.univ : Finset (Fin q)))) := by
  obtain ⟨τ, hτ⟩ := properListColorings_bufU_nonempty G hqD
  obtain ⟨σ, hσ, _⟩ := exists_properListColoring_extend_bufU G hq3 hqD hcomp hτ
  exact ⟨uniformListColoringDist_nonneg G _, sum_uniformListColoringDist ⟨σ, hσ⟩⟩

private noncomputable def recolorAvoidColor {n q : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (c : Fin q) (cur : Fin n → Fin q) (u : Fin n) : Fin n → Fin q :=
  if cur u = c then
    if h : (Finset.univ \ insert c ((G.neighborFinset u).image cur)).Nonempty then
      Function.update cur u h.choose
    else cur
  else cur

private lemma sum_marginalSpinDist_filter_eq {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ}
    (μ : (V → Fin q) → ℝ) (U : Finset V) (P : (U → Fin q) → Prop) [DecidablePred P] :
    ∑ σ' ∈ Finset.univ.filter P, marginalSpinDist μ U σ' =
      ∑ σ ∈ Finset.univ.filter (fun σ : V → Fin q ↦ P (fun u : U ↦ σ u.1)), μ σ := by
  classical
  have hν_eq : ∀ σ' : U → Fin q, marginalSpinDist μ U σ' =
      ∑ σ ∈ Finset.univ.filter (fun σ : V → Fin q ↦ ∀ u : U, σ u.1 = σ' u), μ σ := fun _ ↦ rfl
  simp_rw [hν_eq]
  have hfib := Finset.sum_fiberwise_of_maps_to
    (s := Finset.univ.filter fun σ : V → Fin q ↦ P (fun u : U ↦ σ u.1))
    (t := Finset.univ.filter P) (g := fun σ (u : U) ↦ σ u.1)
    (fun σ hσ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hσ).2⟩) μ
  refine Eq.trans (Finset.sum_congr rfl fun σ' hσ' ↦ Finset.sum_congr ?_ fun _ _ ↦ rfl) hfib
  ext σ; simp only [Finset.mem_filter, Finset.mem_univ, true_and, funext_iff]
  exact ⟨fun h ↦ ⟨funext h ▸ (Finset.mem_filter.mp hσ').2, h⟩, (·.2)⟩

private lemma recolor_foldl_step {n D q : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (U : Finset (Fin n)) (hUndeg : ∀ v ∈ U, ∀ u, G.Adj v u → G.degree u ≤ D)
    (hqD : D + 2 ≤ q) (Λ : Finset U) (τ : ↥Λ → Fin q) (v : U) (c : Fin q)
    (hno_pin : ∀ u ∈ G.neighborFinset v.1, ∀ (huU : u ∈ U) (huΛ : ⟨u, huU⟩ ∈ Λ),
      τ ⟨⟨u, huU⟩, huΛ⟩ ≠ c) :
    let Ωτ := (properListColorings G (fun _ ↦ (Finset.univ : Finset (Fin q)))).filter
      fun σ ↦ ∀ w : Λ, σ w.1.1 = τ w
    ∀ (L : List (Fin n)) (cur : Fin n → Fin q),
      (∀ u ∈ L, u ∈ G.neighborFinset v.1) → cur ∈ Ωτ →
      let res := L.foldl (recolorAvoidColor G c) cur
      res ∈ Ωτ ∧ (∀ u ∈ L, res u ≠ c) ∧ (∀ w ∉ L, res w = cur w) := by
  classical
  intro Ωτ
  have hstep : ∀ (u : Fin n) (cur : Fin n → Fin q),
      u ∈ G.neighborFinset v.1 → cur ∈ Ωτ →
      recolorAvoidColor G c cur u ∈ Ωτ ∧ recolorAvoidColor G c cur u u ≠ c ∧
        (∀ w, w ≠ u → recolorAvoidColor G c cur u w = cur w) := by
    intro u cur hu hcur
    have hcur_mem := Finset.mem_filter.mp hcur
    have hcur_prop := mem_properListColorings.mp hcur_mem.1
    rw [recolorAvoidColor]
    by_cases hc : cur u = c
    · have hu_deg : G.degree u ≤ D := hUndeg v.1 v.2 u ((G.mem_neighborFinset v.1 u).mp hu)
      have hforb : (insert c ((G.neighborFinset u).image cur)).card ≤ D + 1 :=
        (Finset.card_insert_le _ _).trans (Nat.add_le_add_right
          (Finset.card_image_le.trans (by rw [G.card_neighborFinset_eq_degree]; exact hu_deg)) 1)
      have hne : (Finset.univ \ insert c ((G.neighborFinset u).image cur)).Nonempty := by
        rw [← Finset.card_pos]
        have h1 := Finset.card_sdiff_add_card_eq_card
          (Finset.subset_univ (insert c ((G.neighborFinset u).image cur)))
        rw [Finset.card_univ, Fintype.card_fin] at h1; omega
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hc h]
      simp only [hne, ↓reduceDIte]
      set c' := hne.choose
      have hc'_mem := Finset.mem_sdiff.mp hne.choose_spec
      have hc'_ne_c : c' ≠ c := fun h ↦ hc'_mem.2 (Finset.mem_insert.mpr (Or.inl h))
      have hc'_avoid : ∀ w, G.Adj u w → c' ≠ cur w := fun w hadj heq ↦
        hc'_mem.2 (Finset.mem_insert.mpr (Or.inr (Finset.mem_image.mpr
          ⟨w, (G.mem_neighborFinset u w).mpr hadj, heq.symm⟩)))
      have hu_not_pin : ∀ huU : u ∈ U, ⟨u, huU⟩ ∉ Λ := fun huU huΛ ↦
        hno_pin u hu huU huΛ ((hcur_mem.2 ⟨⟨u, huU⟩, huΛ⟩).symm.trans hc)
      refine ⟨Finset.mem_filter.mpr ⟨mem_properListColorings.mpr ⟨fun _ ↦ Finset.mem_univ _,
        fun a b hab ↦ ?_⟩, fun w ↦ ?_⟩, ?_, fun w hw ↦ Function.update_of_ne hw _ _⟩
      · by_cases ha : a = u
        · subst ha; rw [Function.update_self, Function.update_of_ne hab.ne']; exact hc'_avoid b hab
        · by_cases hb : b = u
          · subst hb; rw [Function.update_of_ne ha, Function.update_self]
            exact (hc'_avoid a hab.symm).symm
          · rw [Function.update_of_ne ha, Function.update_of_ne hb]; exact hcur_prop.2 a b hab
      · have hne_u : w.1.1 ≠ u := fun h ↦
          hu_not_pin (h ▸ w.1.2) ((Subtype.ext h : w.1 = ⟨u, h ▸ w.1.2⟩) ▸ w.2)
        rw [Function.update_of_ne hne_u]; exact hcur_mem.2 w
      · rw [Function.update_self]; exact hc'_ne_c
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hc]; exact ⟨hcur, hc, fun _ _ ↦ rfl⟩
  intro L; induction L with
  | nil => intro cur _ hcur; exact ⟨hcur, fun _ h ↦ absurd h List.not_mem_nil, fun _ _ ↦ rfl⟩
  | cons a t ih =>
    intro cur hL hcur
    obtain ⟨h1, h2, h3⟩ := hstep a cur (hL a List.mem_cons_self) hcur
    obtain ⟨ih1, ih2, ih3⟩ := ih (recolorAvoidColor G c cur a)
      (fun u hu ↦ hL u (List.mem_cons_of_mem a hu)) h1
    refine ⟨ih1, fun u hu ↦ ?_, fun w hw ↦ ?_⟩
    · rcases List.mem_cons.mp hu with rfl | hut
      · by_cases hu_t : u ∈ t
        · exact ih2 u hu_t
        · dsimp only [List.foldl]; rw [ih3 u hu_t]; exact h2
      · exact ih2 u hut
    · have hwa : w ≠ a := fun h ↦ hw (h ▸ List.mem_cons_self)
      have hwt : w ∉ t := fun h ↦ hw (List.mem_cons_of_mem a h)
      dsimp only [List.foldl]; rw [ih3 w hwt, h3 w hwa]

private lemma buffered_marginal_boundedness_aux {n D q : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (U : Finset (Fin n))
    (hUdeg : ∀ v ∈ U, G.degree v ≤ D)
    (hUndeg : ∀ v ∈ U, ∀ u, G.Adj v u → G.degree u ≤ D) (hqD : D + 2 ≤ q) :
    IsMarginallyBounded
      (marginalSpinDist (uniformListColoringDist G (fun _ ↦ (Finset.univ : Finset (Fin q)))) U)
      (1 / (q : ℝ) ^ (D + 1)) := by
  classical
  let μ := uniformListColoringDist G (fun _ ↦ (Finset.univ : Finset (Fin q)))
  let ν := marginalSpinDist μ U
  intro Λ τ hτ v hvΛ c
  by_cases hm0 : singleSiteMarginal (condSpinDist ν Λ τ) v c = 0
  · exact Or.inl hm0
  right
  have hpos_m : 0 < singleSiteMarginal (condSpinDist ν Λ τ) v c :=
    lt_of_le_of_ne (Finset.sum_nonneg fun σ' _ ↦ by
      rw [condSpinDist_def]; dsimp only; split_ifs
      · exact div_nonneg (pinMass_nonneg (uniformListColoringDist_nonneg G _) _ _) hτ.le
      · exact le_rfl) (Ne.symm hm0)
  let Ω := properListColorings G (fun _ ↦ (Finset.univ : Finset (Fin q)))
  let Ωτ := Ω.filter fun σ ↦ ∀ w : Λ, σ w.1.1 = τ w
  let Ωτc := Ωτ.filter fun σ ↦ σ v.1 = c
  have hcard_Ω : 0 < Ω.card := by
    by_contra h0
    have hΩ0 : Ω = ∅ := Finset.card_eq_zero.mp (by omega)
    have hμ0 : ∀ σ, μ σ = 0 := fun σ ↦ uniformListColoringDist_of_notMem (by
      change σ ∉ Ω; rw [hΩ0]; exact Finset.notMem_empty σ)
    have hτ0 : pinMass ν Λ τ = 0 := Finset.sum_eq_zero fun _ _ ↦
      Finset.sum_eq_zero fun σ _ ↦ hμ0 σ
    linarith
  have hμ_ite : ∀ σ : Fin n → Fin q, μ σ = if σ ∈ Ω then (Ω.card : ℝ)⁻¹ else 0 := fun σ ↦ by
    by_cases h : σ ∈ Ω
    · rw [ite_eq_left_iff.mpr fun h' ↦ absurd h h']; exact uniformListColoringDist_of_mem h
    · rw [ite_eq_right_iff.mpr fun h' ↦ absurd h' h]; exact uniformListColoringDist_of_notMem h
  have hpin_eq : pinMass ν Λ τ = (Ωτ.card : ℝ) / (Ω.card : ℝ) := by
    rw [pinMass_def, sum_marginalSpinDist_filter_eq μ U (fun σ' ↦ ∀ w : Λ, σ' w.1 = τ w)]
    have hsplit : ∑ σ ∈ Finset.univ.filter (fun σ : Fin n → Fin q ↦ ∀ w : Λ, σ w.1.1 = τ w),
        μ σ = ∑ σ ∈ Ωτ, (Ω.card : ℝ)⁻¹ := by
      rw [Finset.sum_congr rfl (fun σ _ ↦ hμ_ite σ), ← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext σ; simp only [Ωτ, Finset.mem_filter, Finset.mem_univ, true_and]; exact and_comm
    rw [hsplit, Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]
  have hm_eq : singleSiteMarginal (condSpinDist ν Λ τ) v c = (Ωτc.card : ℝ) / (Ωτ.card : ℝ) := by
    rw [singleSiteMarginal_def]
    have hsum : ∑ x ∈ Finset.univ.filter (fun σ' : U → Fin q ↦ σ' v = c),
        condSpinDist ν Λ τ x =
        (∑ σ' ∈ Finset.univ.filter (fun σ' : U → Fin q ↦ σ' v = c ∧ ∀ w : Λ, σ' w.1 = τ w),
          ν σ') / pinMass ν Λ τ := by
      rw [Finset.sum_congr rfl (fun σ' _ ↦
          show condSpinDist ν Λ τ σ' =
              (if ∀ w : Λ, σ' w.1 = τ w then ν σ' else 0) / pinMass ν Λ τ by
            rw [condSpinDist_def]; dsimp only
            by_cases h : ∀ w : Λ, σ' w.1 = τ w
            · rw [ite_eq_left_iff.mpr fun h' ↦ absurd h h',
                ite_eq_left_iff.mpr fun h' ↦ absurd h h']
            · rw [ite_eq_right_iff.mpr fun h' ↦ absurd h' h,
                ite_eq_right_iff.mpr fun h' ↦ absurd h' h, zero_div]),
        ← Finset.sum_div, Finset.sum_filter, Finset.sum_filter]
      congr 1; refine Finset.sum_congr rfl fun σ' _ ↦ ?_
      by_cases h1 : σ' v = c <;> by_cases h2 : ∀ w : Λ, σ' w.1 = τ w <;>
        simp only [h1, h2, ↓reduceIte, true_and, and_false, false_and]
    have hnum : ∑ σ' ∈ Finset.univ.filter
        (fun σ' : U → Fin q ↦ σ' v = c ∧ ∀ w : Λ, σ' w.1 = τ w), ν σ' =
        (Ωτc.card : ℝ) / (Ω.card : ℝ) := by
      rw [sum_marginalSpinDist_filter_eq μ U (fun σ' ↦ σ' v = c ∧ ∀ w : Λ, σ' w.1 = τ w)]
      have hsplit : ∑ σ ∈ Finset.univ.filter
          (fun σ : Fin n → Fin q ↦ σ v.1 = c ∧ ∀ w : Λ, σ w.1.1 = τ w), μ σ =
          ∑ σ ∈ Ωτc, (Ω.card : ℝ)⁻¹ := by
        rw [Finset.sum_congr rfl (fun σ _ ↦ hμ_ite σ), ← Finset.sum_filter]
        refine Finset.sum_congr ?_ fun _ _ ↦ rfl
        ext σ; simp only [Ωτc, Ωτ, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ ↦ ⟨⟨h3, h2⟩, h1⟩, fun ⟨⟨h1, h2⟩, h3⟩ ↦ ⟨⟨h3, h2⟩, h1⟩⟩
      rw [hsplit, Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]
    rw [hsum, hnum, hpin_eq, div_div_div_cancel_right₀ (Nat.cast_ne_zero.mpr hcard_Ω.ne')]
  have hΩτc_pos : 0 < Ωτc.card := by
    by_contra h0
    have hzero : Ωτc.card = 0 := by omega
    rw [hm_eq, hzero, Nat.cast_zero, zero_div] at hpos_m; exact lt_irrefl 0 hpos_m
  obtain ⟨σ₀, hσ₀⟩ := Finset.card_pos.mp hΩτc_pos
  have hσ₀_prop := mem_properListColorings.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hσ₀).1).1
  have hσ₀_pin := (Finset.mem_filter.mp (Finset.mem_filter.mp hσ₀).1).2
  have hσ₀_v : σ₀ v.1 = c := (Finset.mem_filter.mp hσ₀).2
  have hno_pin : ∀ u ∈ G.neighborFinset v.1, ∀ (huU : u ∈ U) (huΛ : ⟨u, huU⟩ ∈ Λ),
      τ ⟨⟨u, huU⟩, huΛ⟩ ≠ c := fun u hu huU huΛ heq ↦
    hσ₀_prop.2 v.1 u ((G.mem_neighborFinset v.1 u).mp hu)
      (hσ₀_v.trans (heq.symm.trans (hσ₀_pin ⟨⟨u, huU⟩, huΛ⟩).symm))
  have hfold := recolor_foldl_step G U hUndeg hqD Λ τ v c hno_pin
  let F : (Fin n → Fin q) → (Fin n → Fin q) := fun σ ↦
    Function.update ((G.neighborFinset v.1).toList.foldl (recolorAvoidColor G c) σ) v.1 c
  have hF_prop : ∀ σ ∈ Ωτ, F σ ∈ Ωτc ∧
      ∀ w ∉ insert v.1 (G.neighborFinset v.1), F σ w = σ w := fun σ hσ ↦ by
    obtain ⟨hres1, hres2, hres3⟩ := hfold (G.neighborFinset v.1).toList σ
      (fun u hu ↦ Finset.mem_toList.mp hu) hσ
    have hres1_mem := Finset.mem_filter.mp hres1
    have hres1_prop := mem_properListColorings.mp hres1_mem.1
    dsimp only [F]
    refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨mem_properListColorings.mpr
      ⟨fun _ ↦ Finset.mem_univ _, fun a b hab ↦ ?_⟩, fun w ↦ ?_⟩, Function.update_self _ _ _⟩,
      fun w hw ↦ ?_⟩
    · by_cases ha : a = v.1
      · subst ha; rw [Function.update_self, Function.update_of_ne hab.ne']
        exact (hres2 b (Finset.mem_toList.mpr ((G.mem_neighborFinset v.1 b).mpr hab))).symm
      · by_cases hb : b = v.1
        · subst hb; rw [Function.update_of_ne ha, Function.update_self]
          exact hres2 a (Finset.mem_toList.mpr ((G.mem_neighborFinset v.1 a).mpr hab.symm))
        · rw [Function.update_of_ne ha, Function.update_of_ne hb]; exact hres1_prop.2 a b hab
    · have hne : w.1.1 ≠ v.1 := fun h ↦ hvΛ ((Subtype.ext h : w.1 = v) ▸ w.2)
      rw [Function.update_of_ne hne]; exact hres1_mem.2 w
    · simp only [Finset.mem_insert, not_or] at hw
      rw [Function.update_of_ne hw.1, hres3 w (fun h ↦ hw.2 (Finset.mem_toList.mp h))]
  let Nv := insert v.1 (G.neighborFinset v.1)
  have hNv_card : Nv.card ≤ D + 1 := (Finset.card_insert_le _ _).trans (Nat.add_le_add_right
    (by rw [G.card_neighborFinset_eq_degree]; exact hUdeg v.1 v.2) 1)
  have hfiber_le : ∀ π ∈ Ωτc, (Ωτ.filter fun σ ↦ F σ = π).card ≤ q ^ (D + 1) := fun π _ ↦ by
    have hinj : (Ωτ.filter fun σ ↦ F σ = π).card ≤ Fintype.card (Nv → Fin q) := by
      refine Finset.card_le_card_of_injOn (fun σ (w : Nv) ↦ σ w.1) (fun _ _ ↦ Finset.mem_univ _)
        fun σ₁ h₁ σ₂ h₂ heq ↦ ?_
      have h1m := Finset.mem_coe.mp h₁; have h2m := Finset.mem_coe.mp h₂
      ext w
      by_cases hw : w ∈ Nv
      · exact congr_arg Fin.val (congr_fun heq ⟨w, hw⟩)
      · have heq1 := (hF_prop σ₁ (Finset.mem_filter.mp h1m).1).2 w hw
        have heq2 := (hF_prop σ₂ (Finset.mem_filter.mp h2m).1).2 w hw
        exact congr_arg Fin.val (heq1.symm.trans (congr_fun
          ((Finset.mem_filter.mp h1m).2.trans (Finset.mem_filter.mp h2m).2.symm) w |>.trans heq2))
    refine hinj.trans ?_
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_coe]
    exact Nat.pow_le_pow_right (by omega : 0 < q) hNv_card
  have hcount_le : Ωτ.card ≤ Ωτc.card * q ^ (D + 1) := by
    rw [Finset.card_eq_sum_card_fiberwise (f := F) (s := Ωτ) (t := Ωτc)
      fun σ hσ ↦ (hF_prop σ hσ).1]
    exact (Finset.sum_le_sum fun π hπ ↦ hfiber_le π hπ).trans_eq (by simp)
  have hΩτ_pos : (0 : ℝ) < Ωτ.card := Nat.cast_pos.mpr
    (lt_of_lt_of_le hΩτc_pos (Finset.card_le_card (Finset.filter_subset _ _)))
  have hcount_real : (Ωτ.card : ℝ) ≤ (Ωτc.card : ℝ) * (q : ℝ) ^ (D + 1) := by
    exact_mod_cast hcount_le
  have hq_pos : (0 : ℝ) < (q : ℝ) ^ (D + 1) := pow_pos (by exact_mod_cast (by omega : 0 < q)) _
  rw [hm_eq, div_le_div_iff₀ hq_pos hΩτ_pos, one_mul]
  exact hcount_real

/-- **Marginal boundedness of the buffered distribution** (`arXiv:2610.25391v2`,
`prop:marginal-lower-bound`, Part 3): if `D + 2 ≤ q`, then the `U`-marginal `ν` of the uniform
proper `q`-coloring distribution of `G` is `q^{-(D + 1)}`-marginally bounded. -/
theorem buffered_marginal_boundedness {n D q : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hqD : D + 2 ≤ q) :
    IsMarginallyBounded
      (marginalSpinDist (uniformListColoringDist G (fun _ ↦ (Finset.univ : Finset (Fin q))))
        (bufU G D))
      (1 / (q : ℝ) ^ (D + 1)) :=
  buffered_marginal_boundedness_aux G (bufU G D)
    (fun _ hv ↦ degree_le_of_mem_bufU hv)
    (fun _ hv _ hadj ↦ neighbor_degree_le_of_mem_bufU hv hadj) hqD

end ExtensionAndMarginalBoundedness

/-! ### 3. Conditional Connectivity and Spectral Independence
(`cor:buffered-conditional-connectivity`, `prop:buffered-distribution-spectral-independence`) -/

section ConnectivityAndSpectral

private lemma recoloringAdj_restrict {V : Type*} [Fintype V] {q : ℕ}
    (S : Finset V) {a b : V → Fin q} (hadj : RecoloringAdj a b) :
    (fun s : S ↦ a s.1) = (fun s : S ↦ b s.1) ∨
      RecoloringAdj (fun s : S ↦ a s.1) (fun s : S ↦ b s.1) := by
  obtain ⟨v, hv, huniq⟩ := recoloringAdj_iff_existsUnique.mp hadj
  by_cases hvS : v ∈ S
  · right; exact recoloringAdj_iff_existsUnique.mpr
      ⟨⟨v, hvS⟩, hv, fun w hw ↦ Subtype.ext (huniq w.1 hw)⟩
  · left; ext s; by_contra hne
    exact hvS (huniq s.1 (fun h ↦ hne (congrArg Fin.val h)) ▸ s.2)

/-- Connected conditional supports are preserved under taking any coordinate marginal. -/
theorem HasConnectedCondSupports.marginal {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ}
    {μ : (V → Fin q) → ℝ} (hμ : ∀ x, 0 ≤ μ x) (hconn : HasConnectedCondSupports μ)
    (S : Finset V) : HasConnectedCondSupports (marginalSpinDist μ S) := by
  classical
  let ν := marginalSpinDist μ S
  intro Λ τ hτ x y hx hy
  have hagree : ∀ {z : S → Fin q}, 0 < condSpinDist ν Λ τ z → ∀ w : Λ, z w.1 = τ w := by
    intro z hz; by_contra hnot; rw [condSpinDist_def] at hz; dsimp only at hz
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnot] at hz; exact lt_irrefl 0 hz
  have hν_pos : ∀ {z : S → Fin q}, 0 < condSpinDist ν Λ τ z → 0 < ν z := fun {z} hz ↦ by
    rw [condSpinDist_def] at hz; dsimp only at hz
    rw [ite_eq_left_iff.mpr fun h ↦ absurd (hagree hz) h] at hz
    exact (div_pos_iff.mp hz).elim (·.1) fun ⟨_, h2⟩ ↦ absurd hτ h2.not_gt
  have hpre : ∀ {z : S → Fin q}, 0 < ν z →
      ∃ z' : V → Fin q, 0 < μ z' ∧ (fun s : S ↦ z' s.1) = z := fun {z} hz ↦ by
    by_contra hno
    have h0 : ν z = 0 := Finset.sum_eq_zero fun z' hz' ↦ le_antisymm (not_lt.mp fun hp ↦
      hno ⟨z', hp, funext (Finset.mem_filter.mp hz').2⟩) (hμ z')
    linarith
  obtain ⟨x', hx'_pos, hx'_eq⟩ := hpre (hν_pos hx)
  obtain ⟨y', hy'_pos, hy'_eq⟩ := hpre (hν_pos hy)
  let Λ' : Finset V := Λ.map ⟨Subtype.val, Subtype.val_injective⟩
  have hmemS (w : Λ') : w.1 ∈ S := by
    obtain ⟨u, _, hu⟩ := Finset.mem_map.mp w.2; exact hu ▸ u.2
  have hmemΛ (w : Λ') : ⟨w.1, hmemS w⟩ ∈ Λ := by
    obtain ⟨u, hu, heq⟩ := Finset.mem_map.mp w.2
    exact (Subtype.ext heq : u = ⟨w.1, hmemS w⟩) ▸ hu
  let τ' : Λ' → Fin q := fun w ↦ τ ⟨⟨w.1, hmemS w⟩, hmemΛ w⟩
  have hx'_pin : ∀ w : Λ', x' w.1 = τ' w := fun w ↦
    (congr_fun hx'_eq ⟨w.1, hmemS w⟩).trans (hagree hx ⟨⟨w.1, hmemS w⟩, hmemΛ w⟩)
  have hy'_pin : ∀ w : Λ', y' w.1 = τ' w := fun w ↦
    (congr_fun hy'_eq ⟨w.1, hmemS w⟩).trans (hagree hy ⟨⟨w.1, hmemS w⟩, hmemΛ w⟩)
  have hτ' : 0 < pinMass μ Λ' τ' := lt_of_lt_of_le hx'_pos
    (Finset.single_le_sum (fun z _ ↦ hμ z) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx'_pin⟩))
  have hmk_c : ∀ {z : V → Fin q}, 0 < μ z → (∀ w : Λ', z w.1 = τ' w) →
      0 < condSpinDist μ Λ' τ' z := fun {z} hz hpin ↦ by
    rw [condSpinDist_def]; dsimp only
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hpin h]; exact div_pos hz hτ'
  have hproj_pos : ∀ {z : V → Fin q}, 0 < condSpinDist μ Λ' τ' z →
      0 < condSpinDist ν Λ τ (fun s : S ↦ z s.1) := fun {z} hz ↦ by
    have hz_pin : ∀ w : Λ', z w.1 = τ' w := by
      by_contra hnot; rw [condSpinDist_def] at hz; dsimp only at hz
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnot] at hz; exact lt_irrefl 0 hz
    have hz_pos : 0 < μ z := by
      rw [condSpinDist_def] at hz; dsimp only at hz
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hz_pin h] at hz
      exact (div_pos_iff.mp hz).elim (·.1) fun ⟨_, h2⟩ ↦ absurd hτ' h2.not_gt
    have hz_agree : ∀ w : Λ, z w.1.1 = τ w := fun w ↦
      hz_pin ⟨w.1.1, Finset.mem_map.mpr ⟨w.1, w.2, rfl⟩⟩
    have hνz_pos : 0 < ν (fun s : S ↦ z s.1) := lt_of_lt_of_le hz_pos
      (Finset.single_le_sum (fun u _ ↦ hμ u)
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun _ ↦ rfl⟩))
    rw [condSpinDist_def]; dsimp only
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hz_agree h]; exact div_pos hνz_pos hτ
  have hpath := hconn Λ' τ' hτ' x' y' (hmk_c hx'_pos hx'_pin) (hmk_c hy'_pos hy'_pin)
  suffices hlift : ∀ {b : V → Fin q},
      Relation.ReflTransGen (fun a c ↦ 0 < condSpinDist μ Λ' τ' a ∧
        0 < condSpinDist μ Λ' τ' c ∧ RecoloringAdj a c) x' b →
      Relation.ReflTransGen (fun a c ↦ 0 < condSpinDist ν Λ τ a ∧
        0 < condSpinDist ν Λ τ c ∧ RecoloringAdj a c)
        (fun s : S ↦ x' s.1) (fun s : S ↦ b s.1) by
    simpa [hx'_eq, hy'_eq] using hlift hpath
  intro b hb
  induction hb with
  | refl => exact Relation.ReflTransGen.refl
  | @tail c d _ hcd ih =>
    rcases recoloringAdj_restrict S hcd.2.2 with heq | hadj
    · exact heq ▸ ih
    · exact ih.tail ⟨hproj_pos hcd.1, hproj_pos hcd.2.1, hadj⟩

private lemma lift_recoloringChain {U : Type*} [Fintype U] [DecidableEq U]
    {q : ℕ} (Λ : Finset U) (P : (U → Fin q) → ℝ)
    (lift : ({u : U // u ∉ Λ} → Fin q) → (U → Fin q))
    (HF : SimpleGraph {u : U // u ∉ Λ}) [DecidableRel HF.Adj]
    (Lτ : {u : U // u ∉ Λ} → Finset (Fin q))
    (hlift_pos : ∀ {z' : {u : U // u ∉ Λ} → Fin q}, z' ∈ properListColorings HF Lτ →
      0 < P (lift z'))
    (hlift_adj : ∀ {a' b' : {u : U // u ∉ Λ} → Fin q}, RecoloringAdj a' b' →
      RecoloringAdj (lift a') (lift b')) :
    ∀ (l : List ({u : U // u ∉ Λ} → Fin q)) (a' b' : {u : U // u ∉ Λ} → Fin q),
      l.head? = some a' → l.getLast? = some b' →
      (∀ c ∈ l, c ∈ properListColorings HF Lτ) → l.IsChain RecoloringAdj →
      Relation.ReflTransGen (fun a b ↦ 0 < P a ∧ 0 < P b ∧ RecoloringAdj a b)
        (lift a') (lift b') := by
  intro l
  induction l with
  | nil => intro _ _ hh; simp at hh
  | cons hd tl ih =>
    intro a' b' hh hl hmem hch
    rw [List.head?_cons, Option.some.injEq] at hh; subst hh
    cases tl with
    | nil =>
      rw [List.getLast?_singleton, Option.some.injEq] at hl; subst hl
      exact Relation.ReflTransGen.refl
    | cons hd2 tl2 =>
      rw [List.isChain_cons_cons] at hch
      have hlast : (hd2 :: tl2).getLast? = some b' := by
        rw [List.getLast?_cons_cons] at hl; exact hl
      exact Relation.ReflTransGen.head
        ⟨hlift_pos (hmem hd List.mem_cons_self),
          hlift_pos (hmem hd2 (List.mem_cons_of_mem hd List.mem_cons_self)),
          hlift_adj hch.1⟩
        (ih hd2 b' rfl hlast (fun c hc ↦ hmem c (List.mem_cons_of_mem hd hc)) hch.2)

private lemma buffered_conditional_connectivity_aux {n D q : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (U : Finset (Fin n)) (hUdeg : ∀ v ∈ U, G.degree v ≤ D) (hqD : D + 2 ≤ q)
    (hext : ∀ τ ∈ properListColorings (G.induce (U : Set (Fin n))) (fun _ ↦ Finset.univ),
      ∃ σ ∈ properListColorings G (fun _ ↦ (Finset.univ : Finset (Fin q))),
        ∀ u : U, σ u.1 = τ u) :
    let ν := marginalSpinDist
      (uniformListColoringDist G (fun _ ↦ (Finset.univ : Finset (Fin q)))) U
    HasConnectedCondSupports ν ∧
      ∀ (Λ₀ : Finset U) (τ₀ : ↥Λ₀ → Fin q), 0 < pinMass ν Λ₀ τ₀ →
        ∀ W : Finset U, HasConnectedCondSupports (marginalSpinDist (condSpinDist ν Λ₀ τ₀) W) := by
  classical
  let HU := G.induce (U : Set (Fin n))
  let μ := uniformListColoringDist G (fun _ ↦ (Finset.univ : Finset (Fin q)))
  let ν := marginalSpinDist μ U
  have hν_nonneg : ∀ x : U → Fin q, 0 ≤ ν x :=
    fun x ↦ pinMass_nonneg (uniformListColoringDist_nonneg G _) U x
  have hν_pos_iff : ∀ z : U → Fin q,
      0 < ν z ↔ z ∈ properListColorings HU (fun _ ↦ Finset.univ) := fun z ↦ by
    refine ⟨fun hz ↦ ?_, fun hz ↦ ?_⟩
    · obtain ⟨σ, hσ_pos, hσ_eq⟩ : ∃ σ : Fin n → Fin q, 0 < μ σ ∧ ∀ u : U, σ u.1 = z u := by
        by_contra hno
        have h0 : ν z = 0 := Finset.sum_eq_zero fun σ hσ ↦ le_antisymm
          (not_lt.mp fun hp ↦ hno ⟨σ, hp, (Finset.mem_filter.mp hσ).2⟩)
          (uniformListColoringDist_nonneg G _ σ)
        linarith
      have hσ_mem := mem_properListColorings.mp (uniformListColoringDist_pos_iff.mp hσ_pos)
      exact mem_properListColorings.mpr
        ⟨fun _ ↦ Finset.mem_univ _, fun a b hab ↦ hσ_eq a ▸ hσ_eq b ▸ hσ_mem.2 a.1 b.1 hab⟩
    · obtain ⟨σ, hσ, hσ_eq⟩ := hext z hz
      exact lt_of_lt_of_le (uniformListColoringDist_pos_iff.mpr hσ)
        (Finset.single_le_sum (fun ρ _ ↦ uniformListColoringDist_nonneg G _ ρ)
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hσ_eq⟩))
  have hconn_ν : HasConnectedCondSupports ν := by
    intro Λ τ hτ x y hx hy
    have hcond_iff : ∀ z : U → Fin q, 0 < condSpinDist ν Λ τ z ↔
        (∀ w : Λ, z w.1 = τ w) ∧ z ∈ properListColorings HU (fun _ ↦ Finset.univ) := fun z ↦ by
      rw [condSpinDist_def]; dsimp only
      refine ⟨fun hz ↦ ?_, fun ⟨hagree, hz⟩ ↦ ?_⟩
      · have hagree : ∀ w : Λ, z w.1 = τ w := by
          by_contra hnot; rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnot] at hz
          exact lt_irrefl 0 hz
        rw [ite_eq_left_iff.mpr fun h ↦ absurd hagree h] at hz
        exact ⟨hagree, (hν_pos_iff z).mp
          ((div_pos_iff.mp hz).elim (·.1) fun ⟨_, h2⟩ ↦ absurd hτ h2.not_gt)⟩
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd hagree h]; exact div_pos ((hν_pos_iff z).mpr hz) hτ
    obtain ⟨hx_pin, hx_mem⟩ := (hcond_iff x).mp hx
    obtain ⟨hy_pin, hy_mem⟩ := (hcond_iff y).mp hy
    let HF := HU.induce {u : U | u ∉ Λ}
    let Lτ : {u : U // u ∉ Λ} → Finset (Fin q) := fun u ↦
      effectiveList HU (fun _ ↦ Finset.univ) Λ τ u.1
    let e : Fin (Fintype.card {u : U // u ∉ Λ}) ≃ {u : U // u ∉ Λ} :=
      (Fintype.equivFin _).symm
    have hLτ_slack : ∀ i : Fin (Fintype.card {u : U // u ∉ Λ}),
        (Lτ (e i)).card ≥
          (HF.neighborFinset (e i) ∩
            (Finset.univ.filter (fun j ↦ i ≤ j)).image e).card + 2 := fun i ↦ by
      have hback : (HF.neighborFinset (e i) ∩
          (Finset.univ.filter (fun j ↦ i ≤ j)).image e).card ≤ HF.degree (e i) :=
        Finset.card_le_card Finset.inter_subset_left
      have heff := effectiveList_card_add_ge (G := HU)
        (L := fun _ ↦ (Finset.univ : Finset (Fin q))) Λ τ (e i).1
      rw [Finset.card_univ, Fintype.card_fin] at heff
      have hdeg_split : HF.degree (e i) + (HU.neighborFinset (e i).1 ∩ Λ).card =
          HU.degree (e i).1 := by
        rw [← HF.card_neighborFinset_eq_degree, ← HU.card_neighborFinset_eq_degree]
        have hcard : ((HF.neighborFinset (e i)).map ⟨Subtype.val, Subtype.val_injective⟩).card +
            (HU.neighborFinset (e i).1 ∩ Λ).card = (HU.neighborFinset (e i).1).card := by
          rw [← Finset.card_union_of_disjoint (Finset.disjoint_left.mpr fun w h1 h2 ↦ by
            obtain ⟨z, _, hz⟩ := Finset.mem_map.mp h1
            have hzw : z.1 = w := hz
            exact z.2 (hzw ▸ (Finset.mem_inter.mp h2).2))]
          congr 1; ext w
          simp only [Finset.mem_union, Finset.mem_map, mem_neighborFinset, Finset.mem_inter,
            Function.Embedding.coeFn_mk]
          refine ⟨by rintro (⟨z, hz, rfl⟩ | ⟨h1, _⟩) <;> [exact hz; exact h1], fun hw ↦ ?_⟩
          by_cases hwΛ : w ∈ Λ
          · exact Or.inr ⟨hw, hwΛ⟩
          · exact Or.inl ⟨⟨w, hwΛ⟩, hw, rfl⟩
        rwa [Finset.card_map] at hcard
      have hHU_deg : HU.degree (e i).1 ≤ D := by
        rw [degree_induce_eq_card_neighborFinset_inter G U (e i).1]
        exact (Finset.card_le_card Finset.inter_subset_left).trans (hUdeg (e i).1.1 (e i).1.2)
      change q ≤ (Lτ (e i)).card + (HU.neighborFinset (e i).1 ∩ Λ).card at heff
      omega
    obtain ⟨_, hconn_F⟩ := exists_and_isRecoloringConnected_of_degeneracy HF Lτ e hLτ_slack
    let res : (U → Fin q) → ({u : U // u ∉ Λ} → Fin q) := fun z u ↦ z u.1
    have hres_mem : ∀ {z : U → Fin q}, (∀ w : Λ, z w.1 = τ w) →
        z ∈ properListColorings HU (fun _ ↦ Finset.univ) →
        res z ∈ properListColorings HF Lτ := fun {z} hz_pin hz_mem ↦ by
      rw [mem_properListColorings, isProperListColoring_iff] at hz_mem ⊢
      refine ⟨fun u ↦ mem_effectiveList_iff.mpr ⟨Finset.mem_univ _, fun w hadj ↦ ?_⟩,
        fun a b hab ↦ hz_mem.2 a.1 b.1 hab⟩
      rw [← hz_pin w]; exact (hz_mem.2 u.1 w.1 hadj).symm
    obtain ⟨l, hhead, hlast, hl_mem, hl_chain⟩ :=
      hconn_F _ (hres_mem hx_pin hx_mem) _ (hres_mem hy_pin hy_mem)
    let lift : ({u : U // u ∉ Λ} → Fin q) → (U → Fin q) := fun z' u ↦
      if hu : u ∈ Λ then τ ⟨u, hu⟩ else z' ⟨u, hu⟩
    have hlift_res : ∀ {z : U → Fin q}, (∀ w : Λ, z w.1 = τ w) → lift (res z) = z := fun {z} hz ↦
      funext fun u ↦ by
        by_cases hu : u ∈ Λ
        · dsimp only [lift]; rw [dite_eq_left_of_eq_true (eq_true hu), hz ⟨u, hu⟩]
        · dsimp only [lift, res]; rw [dite_eq_right_iff.mpr fun h ↦ absurd h hu]
    have hlift_pos : ∀ {z' : {u : U // u ∉ Λ} → Fin q}, z' ∈ properListColorings HF Lτ →
        0 < condSpinDist ν Λ τ (lift z') := fun {z'} hz' ↦ by
      rw [hcond_iff]
      have hx_m := (mem_properListColorings.mp hx_mem).2
      have hz'_m := (mem_properListColorings.mp hz').1
      have hz'_adj := (mem_properListColorings.mp hz').2
      refine ⟨fun w ↦ by dsimp only [lift]; rw [dite_eq_left_of_eq_true (eq_true w.2)],
        mem_properListColorings.mpr ⟨fun _ ↦ Finset.mem_univ _, fun a b hab ↦ ?_⟩⟩
      by_cases ha : a ∈ Λ <;> by_cases hb : b ∈ Λ
      · simp only [lift, ha, hb, ↓reduceDIte, ← hx_pin ⟨a, ha⟩, ← hx_pin ⟨b, hb⟩]
        exact hx_m a b hab
      · simp only [lift, ha, hb, ↓reduceDIte]
        exact (mem_effectiveList_iff.mp (hz'_m ⟨b, hb⟩)).2 ⟨a, ha⟩ hab.symm
      · simp only [lift, ha, hb, ↓reduceDIte]
        exact ((mem_effectiveList_iff.mp (hz'_m ⟨a, ha⟩)).2 ⟨b, hb⟩ hab).symm
      · simp only [lift, ha, hb, ↓reduceDIte]; exact hz'_adj ⟨a, ha⟩ ⟨b, hb⟩ hab
    have hlift_adj : ∀ {a' b' : {u : U // u ∉ Λ} → Fin q}, RecoloringAdj a' b' →
        RecoloringAdj (lift a') (lift b') := fun {a' b'} hadj ↦ by
      obtain ⟨u₀, hu₀, huniq⟩ := recoloringAdj_iff_existsUnique.mp hadj
      refine recoloringAdj_iff_existsUnique.mpr ⟨u₀.1, by
        simp only [lift, u₀.2, ↓reduceDIte]; exact hu₀, fun w hw ↦ ?_⟩
      by_cases hwΛ : w ∈ Λ
      · simp only [lift, hwΛ, ↓reduceDIte] at hw; exact absurd rfl hw
      · simp only [lift, hwΛ, ↓reduceDIte] at hw
        exact congr_arg Subtype.val (huniq ⟨w, hwΛ⟩ hw)
    have hchain := lift_recoloringChain Λ (condSpinDist ν Λ τ) lift HF Lτ
      hlift_pos hlift_adj l (res x) (res y) hhead hlast hl_mem hl_chain
    rwa [hlift_res hx_pin, hlift_res hy_pin] at hchain
  exact ⟨hconn_ν, fun Λ₀ τ₀ hτ₀ W ↦
    (hasConnectedCondSupports_condSpinDist hν_nonneg hconn_ν hτ₀).marginal
      (fun x ↦ by
        rw [condSpinDist_def]; dsimp only
        split_ifs <;> [exact div_nonneg (hν_nonneg x) hτ₀.le; exact le_rfl]) W⟩

/-- **Connectivity of buffered marginals** (`arXiv:2610.25391v2`,
`cor:buffered-conditional-connectivity`): assuming the coloring extension property from `G[U]` to
`G` and `D + 2 ≤ q`, `ν = marginalSpinDist (uniformListColoringDist G (fun _ ↦ univ)) (bufU G D)`
has connected conditional supports, and every coordinate marginal of a feasible conditional
distribution of `ν` also has connected conditional supports. -/
theorem buffered_conditional_connectivity {n D q : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (hqD : D + 2 ≤ q)
    (hext : ∀ τ ∈ properListColorings (G.induce (bufU G D : Set (Fin n))) (fun _ ↦ Finset.univ),
      ∃ σ ∈ properListColorings G (fun _ ↦ (Finset.univ : Finset (Fin q))),
        ∀ u : bufU G D, σ u.1 = τ u) :
    let ν := marginalSpinDist
      (uniformListColoringDist G (fun _ ↦ (Finset.univ : Finset (Fin q)))) (bufU G D)
    HasConnectedCondSupports ν ∧
      ∀ (Λ₀ : Finset ↥(bufU G D)) (τ₀ : ↥Λ₀ → Fin q),
        0 < pinMass ν Λ₀ τ₀ →
        ∀ W : Finset ↥(bufU G D),
          HasConnectedCondSupports (marginalSpinDist (condSpinDist ν Λ₀ τ₀) W) :=
  buffered_conditional_connectivity_aux G (bufU G D) (fun _ hv ↦ degree_le_of_mem_bufU hv) hqD hext

/-- **Spectral independence of buffered marginals** (`arXiv:2610.25391v2`,
`prop:buffered-distribution-spectral-independence`): if `μ` is `γ`-spectrally independent, then
every coordinate marginal `marginalSpinDist μ U` is also `γ`-spectrally independent. -/
theorem buffered_distribution_spectral_independence {V : Type*} [Fintype V] [DecidableEq V]
    {q : ℕ} {μ : (V → Fin q) → ℝ} {γ : ℝ} (U : Finset V)
    (hsi : IsSpectrallyIndependent μ γ) :
    IsSpectrallyIndependent (marginalSpinDist μ U) γ :=
  hsi.marginal U

end ConnectivityAndSpectral

end Papers.arxiv_2610_25391
