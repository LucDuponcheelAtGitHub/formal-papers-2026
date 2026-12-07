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

public import Papers.arxiv_2609_09896.Basic

import PaperLib.Combinatorics.VertexSpan.Metric

/-!
# Counting, Independence, and Row-Obstruction Lemmas in `BS(Γ(ℤ/(pq)ℤ))`

Formalizes the preparatory lemmas of Section 2 (`sec-2`) of *Metric Bases of Barycentric and
Matching Subdivisions of Zero-Divisor Graphs* (`arXiv:2609.09896v1`) on canonical
`SimpleGraph.zeroDivisorGraph (ZMod (p * q))` and `SimpleGraph.barycentricSubdivision` carriers
under standard Lean axioms:

1. Closed-neighborhood pigeonhole lemma `lemma1` (`N[p_i] ∩ W_b = ∅` for some `p_i ∈ S_p`) and
   unique-landmark collision lemma `lemma_mid_set`.
2. Structural independence and `S_q`-avoidance lemma `lemma_IND` together with its contrapositive
   collision corollary `lemma_ind_and_K`.
3. Subdivision row-obstruction lemma `lemmaD` (two rows of intersection size at most `1`) and
   `S_p`-avoidance row-obstruction lemma `lemma_sp_empty_row`.

## Main declarations

* `Papers.arxiv_2609_09896.lemma1`.
* `Papers.arxiv_2609_09896.lemma_mid_set`.
* `Papers.arxiv_2609_09896.lemma_IND`.
* `Papers.arxiv_2609_09896.lemma_ind_and_K`.
* `Papers.arxiv_2609_09896.lemmaD`.
* `Papers.arxiv_2609_09896.lemma_sp_empty_row`.

## Source correspondence

* `zero_divisor_subdivision_metric_dimension_v3.tex`
  (`arXiv:2609.09896v1`, Section 2, L191–270):
  * `\label{lemma1}`: `lemma1`.
  * `\label{lemma-mid-set}`: `lemma_mid_set`.
  * `\label{lemma-IND}`: `lemma_IND`.
  * `\label{lemma-ind-and-K}`: `lemma_ind_and_K`.
  * `\label{lemmaD}`: `lemmaD`.
  * `\label{lemma-sp-empty-row}`: `lemma_sp_empty_row`.

## Formalization Notes

None for Section 2.
-/

public section

namespace Papers.arxiv_2609_09896

open SimpleGraph

/-! ### 1. Bipartite Barycentric Counting and Collision Helpers -/

section BipartiteCountingHelpers

private lemma d_uq (a b : ℕ) (i' : Fin a) (j' : Fin b) (i : Fin a) :
    (completeBipartiteGraph (Fin a) (Fin b)).barycentricSubdivision.dist
        (.inr (bsBipartiteEdge a b i' j')) (.inl (.inl i)) =
      if i = i' then 1 else 3 :=
  barycentricSubdivision_completeBipartiteGraph_dist_inr_edge_inl_inl a b i' j' i

private lemma d_up (a b : ℕ) (i' : Fin a) (j' : Fin b) (j : Fin b) :
    (completeBipartiteGraph (Fin a) (Fin b)).barycentricSubdivision.dist
        (.inr (bsBipartiteEdge a b i' j')) (.inl (.inr j)) =
      if j = j' then 1 else 3 :=
  barycentricSubdivision_completeBipartiteGraph_dist_inr_edge_inl_inr a b i' j' j

private lemma d_pu (a b : ℕ) (j : Fin b) (i' : Fin a) (j' : Fin b) :
    (completeBipartiteGraph (Fin a) (Fin b)).barycentricSubdivision.dist
        (.inl (.inr j)) (.inr (bsBipartiteEdge a b i' j')) =
      if j = j' then 1 else 3 :=
  barycentricSubdivision_completeBipartiteGraph_dist_inl_inr_inr_edge a b j i' j'

private lemma d_uu (a b : ℕ) (i₁ i₂ : Fin a) (j₁ j₂ : Fin b) :
    (completeBipartiteGraph (Fin a) (Fin b)).barycentricSubdivision.dist
        (.inr (bsBipartiteEdge a b i₁ j₁)) (.inr (bsBipartiteEdge a b i₂ j₂)) =
      if i₁ = i₂ ∧ j₁ = j₂ then 0 else if i₁ = i₂ ∨ j₁ = j₂ then 2 else 4 :=
  barycentricSubdivision_completeBipartiteGraph_dist_inr_edge_inr_edge a b i₁ i₂ j₁ j₂

private lemma mem_Np {a b : ℕ} {j : Fin b}
    {x : (Fin a ⊕ Fin b) ⊕ (completeBipartiteGraph (Fin a) (Fin b)).edgeSet} :
    x ∈ (completeBipartiteGraph (Fin a) (Fin b)).barycentricSubdivision.closedNeighborSet
        (.inl (.inr j)) ↔
      x = .inl (.inr j) ∨ ∃ i : Fin a, x = .inr (bsBipartiteEdge a b i j) :=
  mem_closedNeighborSet_barycentricSubdivision_completeBipartiteGraph_inl_inr_iff

private lemma pair_Np (a b : ℕ) :
    (Set.univ : Set (Fin b)).PairwiseDisjoint fun j ↦
      (completeBipartiteGraph (Fin a) (Fin b)).barycentricSubdivision.closedNeighborSet
        (.inl (.inr j)) :=
  pairwiseDisjoint_closedNeighborSet_barycentricSubdivision_completeBipartiteGraph a b

private lemma sum_ncard_inter_eq_ncard_iUnion {V ι : Type*} [Finite V] [Fintype ι]
    {A : ι → Set V} (hdisj : (Set.univ : Set ι).PairwiseDisjoint A) (W : Set V) :
    ∑ i : ι, (A i ∩ W).ncard = ((⋃ i : ι, A i) ∩ W).ncard := by
  classical
  let f : ι → Finset V := fun i ↦ (Set.toFinite (A i ∩ W)).toFinset
  have hfdisj : ((Finset.univ : Finset ι) : Set ι).PairwiseDisjoint f := fun i₁ _ i₂ _ hne ↦ by
    rw [Function.onFun, Finset.disjoint_left]
    intro x hx₁ hx₂
    rw [Set.Finite.mem_toFinset] at hx₁ hx₂
    exact Set.disjoint_left.mp (hdisj (Set.mem_univ i₁) (Set.mem_univ i₂) hne) hx₁.1 hx₂.1
  have hbi : ((Finset.univ.biUnion f : Finset V) : Set V) = (⋃ i : ι, A i) ∩ W := by
    ext x; simp [f]
  rw [← hbi, Set.ncard_coe_finset, Finset.card_biUnion hfdisj]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [← Set.ncard_coe_finset, Set.Finite.coe_toFinset]

private lemma sum_ncard_inter_le {V ι : Type*} [Finite V] [Fintype ι] {A : ι → Set V}
    (hdisj : (Set.univ : Set ι).PairwiseDisjoint A) (W : Set V) :
    ∑ i : ι, (A i ∩ W).ncard ≤ W.ncard :=
  (sum_ncard_inter_eq_ncard_iUnion hdisj W).trans_le
    (Set.ncard_le_ncard Set.inter_subset_right (Set.toFinite W))

private lemma exists_disjoint_ne_of_two_le {V ι : Type*} [Finite V] [Fintype ι]
    {A : ι → Set V} {W : Set V} (hle : ∑ i : ι, (A i ∩ W).ncard ≤ Fintype.card ι - 1)
    {i₀ k : ι} (hik : k ≠ i₀) (h2 : 2 ≤ (A k ∩ W).ncard) :
    ∃ i₁ : ι, i₁ ≠ i₀ ∧ i₁ ≠ k ∧ Disjoint (A i₁) W := by
  classical
  have hcard2 : 2 ≤ Fintype.card ι := Fintype.one_lt_card_iff.mpr ⟨k, i₀, hik⟩
  by_contra hnot
  push Not at hnot
  let S : Finset ι := (Finset.univ.erase i₀).erase k
  have hS_card : S.card = Fintype.card ι - 2 := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hik, Finset.mem_univ k⟩),
      Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_univ]
    omega
  have hge : ∀ i ∈ S, 1 ≤ (A i ∩ W).ncard := fun i hi ↦ by
    simp only [S, Finset.mem_erase, Finset.mem_univ, and_true] at hi
    exact (Set.ncard_pos (Set.toFinite _)).mpr
      (Set.not_disjoint_iff_nonempty_inter.mp (hnot i hi.2 hi.1))
  have hS_sum : Fintype.card ι - 2 ≤ ∑ i ∈ S, (A i ∩ W).ncard := by
    simpa [hS_card] using Finset.sum_le_sum hge
  have hsum_le := Finset.sum_le_sum_of_subset (f := fun i ↦ (A i ∩ W).ncard)
    (Finset.subset_univ (insert k S))
  rw [Finset.sum_insert (by simp [S])] at hsum_le
  omega

private lemma sp_collision_of_two_disjoint {a b : ℕ}
    {W : Set ((Fin a ⊕ Fin b) ⊕ (completeBipartiteGraph (Fin a) (Fin b)).edgeSet)}
    {j₁ j₂ : Fin b}
    (h₁ : Disjoint
      ((completeBipartiteGraph (Fin a) (Fin b)).barycentricSubdivision.closedNeighborSet
        (.inl (.inr j₁))) W)
    (h₂ : Disjoint
      ((completeBipartiteGraph (Fin a) (Fin b)).barycentricSubdivision.closedNeighborSet
        (.inl (.inr j₂))) W) :
    (.inl (.inr j₁) ∉ W) ∧ (.inl (.inr j₂) ∉ W) ∧
      ∀ w ∈ W,
        (completeBipartiteGraph (Fin a) (Fin b)).barycentricSubdivision.dist w (.inl (.inr j₁)) =
          (completeBipartiteGraph (Fin a) (Fin b)).barycentricSubdivision.dist w
            (.inl (.inr j₂)) := by
  have hp₁ := Set.disjoint_left.mp h₁
    ((completeBipartiteGraph (Fin a) (Fin b)).barycentricSubdivision.self_mem_closedNeighborSet
      (.inl (.inr j₁)))
  have hp₂ := Set.disjoint_left.mp h₂
    ((completeBipartiteGraph (Fin a) (Fin b)).barycentricSubdivision.self_mem_closedNeighborSet
      (.inl (.inr j₂)))
  refine ⟨hp₁, hp₂, fun w hw ↦ ?_⟩
  have hd : ∀ j, Disjoint
      ((completeBipartiteGraph (Fin a) (Fin b)).barycentricSubdivision.closedNeighborSet
        (.inl (.inr j))) W →
      (completeBipartiteGraph (Fin a) (Fin b)).barycentricSubdivision.dist (.inl (.inr j)) w ≠
        1 := fun j hj h ↦
    Set.disjoint_right.mp hj hw
      (((completeBipartiteGraph (Fin a) (Fin b)).barycentricSubdivision.mem_closedNeighborSet
        _ _).mpr (Or.inr (dist_eq_one_iff_adj.mp h)))
  rw [dist_comm (u := w) (v := .inl (.inr j₁)), dist_comm (u := w) (v := .inl (.inr j₂))]
  exact barycentricSubdivision_completeBipartiteGraph_dist_eq_of_ne_one j₁ j₂
    (fun h ↦ hp₁ (h ▸ hw)) (fun h ↦ hp₂ (h ▸ hw)) (hd j₁ h₁) (hd j₂ h₂)

private lemma exists_disjoint_closedNeighborSet_of_ncard_lt {a b : ℕ}
    {W : Set ((Fin a ⊕ Fin b) ⊕ (completeBipartiteGraph (Fin a) (Fin b)).edgeSet)}
    (hlt : W.ncard < b) :
    ∃ j₀ : Fin b, Disjoint
      ((completeBipartiteGraph (Fin a) (Fin b)).barycentricSubdivision.closedNeighborSet
        (.inl (.inr j₀))) W := by
  by_contra hnot
  push Not at hnot
  have hsum : b ≤ ∑ j : Fin b,
      ((completeBipartiteGraph (Fin a) (Fin b)).barycentricSubdivision.closedNeighborSet
        (.inl (.inr j)) ∩ W).ncard := by
    simpa [Fintype.card_fin] using Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) ↦
      Nat.succ_le_of_lt ((Set.ncard_pos (Set.toFinite _)).mpr
        (Set.not_disjoint_iff_nonempty_inter.mp (hnot j)))
  have hle := sum_ncard_inter_le (pair_Np a b) W
  omega

private lemma exists_disjoint_closedNeighborSet_of_ncard_eq_sub_one {a b : ℕ} (hb : 2 ≤ b)
    {W : Set ((Fin a ⊕ Fin b) ⊕ (completeBipartiteGraph (Fin a) (Fin b)).edgeSet)}
    (hcard : W.ncard = b - 1) :
    ∃ j₀ : Fin b, Disjoint
      ((completeBipartiteGraph (Fin a) (Fin b)).barycentricSubdivision.closedNeighborSet
        (.inl (.inr j₀))) W :=
  exists_disjoint_closedNeighborSet_of_ncard_lt (by omega)

private lemma exists_ne_dist_eq_of_disjoint_of_ncard_ne_one {a b : ℕ}
    {W : Set ((Fin a ⊕ Fin b) ⊕ (completeBipartiteGraph (Fin a) (Fin b)).edgeSet)}
    (hcard : W.ncard = b - 1) {j₀ k : Fin b} (hk : k ≠ j₀)
    (hj₀ : Disjoint
      ((completeBipartiteGraph (Fin a) (Fin b)).barycentricSubdivision.closedNeighborSet
        (.inl (.inr j₀))) W)
    (hk1 :
      ((completeBipartiteGraph (Fin a) (Fin b)).barycentricSubdivision.closedNeighborSet
        (.inl (.inr k)) ∩ W).ncard ≠ 1) :
    ∃ j₁ j₂ : Fin b, j₁ ≠ j₂ ∧ (.inl (.inr j₁) ∉ W) ∧ (.inl (.inr j₂) ∉ W) ∧
      ∀ w ∈ W,
        (completeBipartiteGraph (Fin a) (Fin b)).barycentricSubdivision.dist w (.inl (.inr j₁)) =
          (completeBipartiteGraph (Fin a) (Fin b)).barycentricSubdivision.dist w
            (.inl (.inr j₂)) := by
  rcases lt_or_gt_of_ne hk1 with hlt | hgt
  · exact ⟨j₀, k, hk.symm, sp_collision_of_two_disjoint hj₀ (Set.disjoint_iff_inter_eq_empty.mpr
      ((Set.ncard_eq_zero (Set.toFinite _)).mp (Nat.lt_one_iff.mp hlt)))⟩
  · have hsum' : ∑ j : Fin b,
        ((completeBipartiteGraph (Fin a) (Fin b)).barycentricSubdivision.closedNeighborSet
          (.inl (.inr j)) ∩ W).ncard ≤ Fintype.card (Fin b) - 1 := by
      simpa [Fintype.card_fin, hcard] using sum_ncard_inter_le (pair_Np a b) W
    obtain ⟨j₁, hj₁0, _, hdj₁⟩ := exists_disjoint_ne_of_two_le hsum' hk hgt
    exact ⟨j₀, j₁, hj₁0.symm, sp_collision_of_two_disjoint hj₀ hdj₁⟩

private lemma disjoint_left_and_isIndepSet_of_unique_landmark {a b : ℕ}
    {W : Set ((Fin a ⊕ Fin b) ⊕ (completeBipartiteGraph (Fin a) (Fin b)).edgeSet)}
    (hcard : W.ncard = b - 1) {j₀ : Fin b}
    (hj₀ : Disjoint
      ((completeBipartiteGraph (Fin a) (Fin b)).barycentricSubdivision.closedNeighborSet
        (.inl (.inr j₀))) W)
    (huniq : ∀ k : Fin b, k ≠ j₀ →
      ((completeBipartiteGraph (Fin a) (Fin b)).barycentricSubdivision.closedNeighborSet
        (.inl (.inr k)) ∩ W).ncard = 1) :
    W ⊆ (⋃ j : Fin b,
      (completeBipartiteGraph (Fin a) (Fin b)).barycentricSubdivision.closedNeighborSet
        (.inl (.inr j))) ∧
      Disjoint W (barycentricLeft a b) ∧
      (completeBipartiteGraph (Fin a) (Fin b)).barycentricSubdivision.IsIndepSet W := by
  have hsum : ∑ j : Fin b,
      ((completeBipartiteGraph (Fin a) (Fin b)).barycentricSubdivision.closedNeighborSet
        (.inl (.inr j)) ∩ W).ncard = W.ncard := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j₀),
      (Set.ncard_eq_zero (Set.toFinite _)).mpr (Set.disjoint_iff_inter_eq_empty.mp hj₀), zero_add,
      Finset.sum_congr rfl fun k hk ↦ huniq k (Finset.ne_of_mem_erase hk), Finset.sum_const,
      smul_eq_mul, mul_one, Finset.card_erase_of_mem (Finset.mem_univ j₀), Finset.card_univ,
      Fintype.card_fin, hcard]
  have hsub : W ⊆ ⋃ j : Fin b,
      (completeBipartiteGraph (Fin a) (Fin b)).barycentricSubdivision.closedNeighborSet
        (.inl (.inr j)) := by
    rw [sum_ncard_inter_eq_ncard_iUnion (pair_Np a b)] at hsum
    exact (Set.eq_of_subset_of_ncard_le Set.inter_subset_right hsum.ge (Set.toFinite W)) ▸
      Set.inter_subset_left
  have hdisjL : Disjoint W (barycentricLeft a b) := by
    rw [Set.disjoint_left]
    intro x hxW hxL
    obtain ⟨j, hjx⟩ := Set.mem_iUnion.mp (hsub hxW)
    obtain ⟨i, rfl⟩ := mem_barycentricLeft_iff.mp hxL
    rcases closedNeighborSet_inl_inr_subset_right_union_subdivVerts a b j hjx with hR | hU
    exacts [inl_inl_notMem_barycentricRight a b i hR, inl_notMem_barycentricSubdivVerts a b _ hU]
  refine ⟨hsub, hdisjL, ?_⟩
  rw [isIndepSet_iff]
  intro x hxW y hyW hxy hadj
  obtain ⟨j, hjx⟩ := Set.mem_iUnion.mp (hsub hxW)
  have hjy : y ∈
      (completeBipartiteGraph (Fin a) (Fin b)).barycentricSubdivision.closedNeighborSet
        (.inl (.inr j)) := by
    rcases mem_Np.mp hjx with rfl | ⟨i, rfl⟩
    · exact ((completeBipartiteGraph (Fin a)
        (Fin b)).barycentricSubdivision.mem_closedNeighborSet _ _).mpr (Or.inr hadj)
    · induction y using bsBipartiteVertex_ind with
      | hq i' =>
        exact False.elim (Set.disjoint_left.mp hdisjL hyW (inl_inl_mem_barycentricLeft a b i'))
      | hp j' =>
        have hjj : j' = j := by
          simpa [barycentricSubdivision_completeBipartiteGraph_adj_inl_inr_inr] using hadj.symm
        subst hjj
        exact (completeBipartiteGraph (Fin a)
          (Fin b)).barycentricSubdivision.self_mem_closedNeighborSet _
      | hu i' j' => simp at hadj
  have h2 : 2 ≤
      ((completeBipartiteGraph (Fin a) (Fin b)).barycentricSubdivision.closedNeighborSet
        (.inl (.inr j)) ∩ W).ncard := by
    have hsub2 : ({x, y} : Set _) ⊆
        (completeBipartiteGraph (Fin a) (Fin b)).barycentricSubdivision.closedNeighborSet
          (.inl (.inr j)) ∩ W :=
      fun z hz ↦ by
        rcases Set.mem_insert_iff.mp hz with rfl | hzy
        exacts [⟨hjx, hxW⟩, (Set.mem_singleton_iff.mp hzy) ▸ ⟨hjy, hyW⟩]
    simpa [Set.ncard_pair hxy] using Set.ncard_le_ncard hsub2 (Set.toFinite _)
  by_cases hj : j = j₀
  · subst hj
    have := (Set.ncard_eq_zero (Set.toFinite _)).mpr (Set.disjoint_iff_inter_eq_empty.mp hj₀)
    omega
  · have := huniq j hj
    omega

private lemma exists_unique_landmark_or_sp_collision {a b : ℕ} (hb : 2 ≤ b)
    {W : Set ((Fin a ⊕ Fin b) ⊕ (completeBipartiteGraph (Fin a) (Fin b)).edgeSet)}
    (hcard : W.ncard = b - 1) :
    (∃ j₀ : Fin b, Disjoint
        ((completeBipartiteGraph (Fin a) (Fin b)).barycentricSubdivision.closedNeighborSet
          (.inl (.inr j₀))) W ∧
        (∀ k : Fin b, k ≠ j₀ →
          ((completeBipartiteGraph (Fin a) (Fin b)).barycentricSubdivision.closedNeighborSet
            (.inl (.inr k)) ∩ W).ncard = 1) ∧
        W ⊆ (⋃ j : Fin b,
          (completeBipartiteGraph (Fin a) (Fin b)).barycentricSubdivision.closedNeighborSet
            (.inl (.inr j))) ∧
        Disjoint W (barycentricLeft a b) ∧
        (completeBipartiteGraph (Fin a) (Fin b)).barycentricSubdivision.IsIndepSet W) ∨
    (∃ j₁ j₂ : Fin b, j₁ ≠ j₂ ∧ (.inl (.inr j₁) ∉ W) ∧ (.inl (.inr j₂) ∉ W) ∧
      ∀ w ∈ W,
        (completeBipartiteGraph (Fin a) (Fin b)).barycentricSubdivision.dist w (.inl (.inr j₁)) =
          (completeBipartiteGraph (Fin a) (Fin b)).barycentricSubdivision.dist w
            (.inl (.inr j₂))) := by
  obtain ⟨j₀, hj₀⟩ := exists_disjoint_closedNeighborSet_of_ncard_eq_sub_one hb hcard
  by_cases huniq : ∀ k : Fin b, k ≠ j₀ →
      ((completeBipartiteGraph (Fin a) (Fin b)).barycentricSubdivision.closedNeighborSet
        (.inl (.inr k)) ∩ W).ncard = 1
  · obtain ⟨hsub, hdisjL, hind⟩ := disjoint_left_and_isIndepSet_of_unique_landmark hcard hj₀ huniq
    exact Or.inl ⟨j₀, hj₀, huniq, hsub, hdisjL, hind⟩
  · push Not at huniq
    obtain ⟨k, hk, hk1⟩ := huniq
    exact Or.inr (exists_ne_dist_eq_of_disjoint_of_ncard_ne_one hcard hk hj₀ hk1)

private lemma exists_ne_dist_eq_of_not_isIndepSet_or_not_disjoint {a b : ℕ} (hb : 2 ≤ b)
    {W : Set ((Fin a ⊕ Fin b) ⊕ (completeBipartiteGraph (Fin a) (Fin b)).edgeSet)}
    (hcard : W.ncard = b - 1)
    (hbad :
      ¬ (completeBipartiteGraph (Fin a) (Fin b)).barycentricSubdivision.IsIndepSet W ∨
        ¬ Disjoint W (barycentricLeft a b)) :
    ∃ j₁ j₂ : Fin b, j₁ ≠ j₂ ∧ (.inl (.inr j₁) ∉ W) ∧ (.inl (.inr j₂) ∉ W) ∧
      ∀ w ∈ W,
        (completeBipartiteGraph (Fin a) (Fin b)).barycentricSubdivision.dist w (.inl (.inr j₁)) =
          (completeBipartiteGraph (Fin a) (Fin b)).barycentricSubdivision.dist w
            (.inl (.inr j₂)) := by
  rcases exists_unique_landmark_or_sp_collision hb hcard with ⟨_, _, _, _, hdisjL, hind⟩ | hcol
  · rcases hbad with h1 | h2
    exacts [absurd hind h1, absurd hdisjL h2]
  · exact hcol

private lemma mem_right_or_subdiv_of_disjoint_left {a b : ℕ}
    {W : Set ((Fin a ⊕ Fin b) ⊕ (completeBipartiteGraph (Fin a) (Fin b)).edgeSet)}
    (hdisjL : Disjoint W (barycentricLeft a b))
    {w : (Fin a ⊕ Fin b) ⊕ (completeBipartiteGraph (Fin a) (Fin b)).edgeSet} (hw : w ∈ W) :
    (∃ s : Fin b, w = .inl (.inr s)) ∨
      ∃ (t : Fin a) (s : Fin b), w = .inr (bsBipartiteEdge a b t s) := by
  induction w using bsBipartiteVertex_ind with
  | hq i => exact False.elim (Set.disjoint_left.mp hdisjL hw (inl_inl_mem_barycentricLeft a b i))
  | hp s => exact Or.inl ⟨s, rfl⟩
  | hu t s => exact Or.inr ⟨t, s, rfl⟩

private lemma row_le_one_witness {a b : ℕ}
    {W : Set ((Fin a ⊕ Fin b) ⊕ (completeBipartiteGraph (Fin a) (Fin b)).edgeSet)}
    {j₀ : Fin b}
    (hj₀ : Disjoint
      ((completeBipartiteGraph (Fin a) (Fin b)).barycentricSubdivision.closedNeighborSet
        (.inl (.inr j₀))) W)
    (huniq : ∀ k : Fin b, k ≠ j₀ →
      ((completeBipartiteGraph (Fin a) (Fin b)).barycentricSubdivision.closedNeighborSet
        (.inl (.inr k)) ∩ W).ncard = 1)
    {m : Fin a} (hm : (barycentricRow a b m ∩ W).ncard ≤ 1) :
    ∃ k : Fin b, .inl (.inr k) ∉ W ∧
      (∀ s : Fin b,
        (.inr (bsBipartiteEdge a b m s) :
          (Fin a ⊕ Fin b) ⊕ (completeBipartiteGraph (Fin a) (Fin b)).edgeSet) ∈ W → s = k) ∧
      (∀ t : Fin a,
        (.inr (bsBipartiteEdge a b t k) :
          (Fin a ⊕ Fin b) ⊕ (completeBipartiteGraph (Fin a) (Fin b)).edgeSet) ∈ W → t = m) := by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hm with hm0 | hm1
  · have hm_emp : barycentricRow a b m ∩ W = ∅ := (Set.ncard_eq_zero (Set.toFinite _)).mp hm0
    refine ⟨j₀, Set.disjoint_left.mp hj₀
      ((completeBipartiteGraph (Fin a) (Fin b)).barycentricSubdivision.self_mem_closedNeighborSet
        _),
      fun s hw ↦ False.elim ?_, fun t hw ↦ False.elim ?_⟩
    · simpa [hm_emp] using (show (.inr (bsBipartiteEdge a b m s) :
          (Fin a ⊕ Fin b) ⊕ (completeBipartiteGraph (Fin a) (Fin b)).edgeSet) ∈
        barycentricRow a b m ∩ W from ⟨(inr_bsBipartiteEdge_mem_barycentricRow_iff a b m m s).mpr
        rfl, hw⟩)
    · exact Set.disjoint_left.mp hj₀ (mem_Np.mpr (Or.inr ⟨t, rfl⟩)) hw
  · obtain ⟨u, hu⟩ := Set.ncard_eq_one.mp hm1
    have hu_mem : u ∈ barycentricRow a b m ∩ W := hu ▸ Set.mem_singleton u
    obtain ⟨k, rfl⟩ := mem_barycentricRow_iff.mp hu_mem.1
    have hkj₀ : k ≠ j₀ := fun h ↦ by
      subst h
      exact Set.disjoint_left.mp hj₀ (mem_Np.mpr (Or.inr ⟨m, rfl⟩)) hu_mem.2
    have hNk :
        ({.inr (bsBipartiteEdge a b m k)} :
          Set ((Fin a ⊕ Fin b) ⊕ (completeBipartiteGraph (Fin a) (Fin b)).edgeSet)) =
        (completeBipartiteGraph (Fin a) (Fin b)).barycentricSubdivision.closedNeighborSet
          (.inl (.inr k)) ∩ W :=
      Set.eq_of_subset_of_ncard_le
        (Set.singleton_subset_iff.mpr ⟨mem_Np.mpr (Or.inr ⟨m, rfl⟩), hu_mem.2⟩)
        (by simpa [Set.ncard_singleton] using (huniq k hkj₀).le) (Set.toFinite _)
    refine ⟨k, fun h ↦ ?_, fun s hw ↦ ?_, fun t hw ↦ ?_⟩
    · have h1 :
          (.inl (.inr k) : (Fin a ⊕ Fin b) ⊕ (completeBipartiteGraph (Fin a) (Fin b)).edgeSet) ∈
          (completeBipartiteGraph (Fin a) (Fin b)).barycentricSubdivision.closedNeighborSet
            (.inl (.inr k)) ∩ W :=
        ⟨(completeBipartiteGraph (Fin a)
          (Fin b)).barycentricSubdivision.self_mem_closedNeighborSet _, h⟩
      rw [← hNk, Set.mem_singleton_iff] at h1
      exact Sum.inl_ne_inr h1
    · have h1 :
          (.inr (bsBipartiteEdge a b m s) :
            (Fin a ⊕ Fin b) ⊕ (completeBipartiteGraph (Fin a) (Fin b)).edgeSet) ∈
          barycentricRow a b m ∩ W :=
        ⟨(inr_bsBipartiteEdge_mem_barycentricRow_iff a b m m s).mpr rfl, hw⟩
      rw [hu, Set.mem_singleton_iff, Sum.inr.injEq, bsBipartiteEdge_inj] at h1
      exact h1.2
    · have h1 :
          (.inr (bsBipartiteEdge a b t k) :
            (Fin a ⊕ Fin b) ⊕ (completeBipartiteGraph (Fin a) (Fin b)).edgeSet) ∈
          (completeBipartiteGraph (Fin a) (Fin b)).barycentricSubdivision.closedNeighborSet
            (.inl (.inr k)) ∩ W := ⟨mem_Np.mpr (Or.inr ⟨t, rfl⟩), hw⟩
      rw [← hNk, Set.mem_singleton_iff, Sum.inr.injEq, bsBipartiteEdge_inj] at h1
      exact h1.1

private lemma exists_ne_dist_eq_of_ncard_barycentricRow_le_one {a b : ℕ} (hb : 2 ≤ b)
    {W : Set ((Fin a ⊕ Fin b) ⊕ (completeBipartiteGraph (Fin a) (Fin b)).edgeSet)}
    (hcard : W.ncard = b - 1) {m n : Fin a} (hmn : m ≠ n)
    (hm : (barycentricRow a b m ∩ W).ncard ≤ 1) (hn : (barycentricRow a b n ∩ W).ncard ≤ 1) :
    ∃ x y, x ≠ y ∧ x ∉ W ∧ y ∉ W ∧ ∀ w ∈ W,
      (completeBipartiteGraph (Fin a) (Fin b)).barycentricSubdivision.dist w x =
        (completeBipartiteGraph (Fin a) (Fin b)).barycentricSubdivision.dist w y := by
  rcases exists_unique_landmark_or_sp_collision hb hcard
    with ⟨j₀, hj₀, huniq, -, hdisjL, -⟩ | ⟨j₁, j₂, hne, h1, h2, heq⟩
  · by_cases hboth0 : barycentricRow a b m ∩ W = ∅ ∧ barycentricRow a b n ∩ W = ∅
    · refine ⟨.inl (.inl m), .inl (.inl n), fun h ↦ hmn (Sum.inl.inj (Sum.inl.inj h)),
        fun h ↦ Set.disjoint_left.mp hdisjL h (inl_inl_mem_barycentricLeft a b m),
        fun h ↦ Set.disjoint_left.mp hdisjL h (inl_inl_mem_barycentricLeft a b n), fun w hw ↦ ?_⟩
      rcases mem_right_or_subdiv_of_disjoint_left hdisjL hw with ⟨s, rfl⟩ | ⟨t, s, rfl⟩
      · rw [barycentricSubdivision_completeBipartiteGraph_dist_inl_inr_inl,
          barycentricSubdivision_completeBipartiteGraph_dist_inl_inr_inl]
      · have hne_fn : ∀ r : Fin a, barycentricRow a b r ∩ W = ∅ → t ≠ r := fun r hr h ↦ by
          subst h
          have h1 :
              (.inr (bsBipartiteEdge a b t s) :
                (Fin a ⊕ Fin b) ⊕ (completeBipartiteGraph (Fin a) (Fin b)).edgeSet) ∈
              barycentricRow a b t ∩ W :=
            ⟨(inr_bsBipartiteEdge_mem_barycentricRow_iff a b t t s).mpr rfl, hw⟩
          rw [hr] at h1
          exact h1
        rw [d_uq, d_uq]
        simp [(hne_fn m hboth0.1).symm, (hne_fn n hboth0.2).symm]
    · obtain ⟨km, hpkm, hrm, hcm⟩ := row_le_one_witness hj₀ huniq hm
      obtain ⟨kn, hpkn, hrn, hcn⟩ := row_le_one_witness hj₀ huniq hn
      have hk_ne : km ≠ kn := fun h ↦ by
        subst h
        rcases not_and_or.mp hboth0 with hmne | hnne
        · obtain ⟨_, hwR, hwW⟩ := Set.nonempty_iff_ne_empty.mpr hmne
          obtain ⟨s, rfl⟩ := mem_barycentricRow_iff.mp hwR
          have hsk := hrm s hwW
          subst hsk
          exact hmn (hcn m hwW)
        · obtain ⟨_, hwR, hwW⟩ := Set.nonempty_iff_ne_empty.mpr hnne
          obtain ⟨s, rfl⟩ := mem_barycentricRow_iff.mp hwR
          have hsk := hrn s hwW
          subst hsk
          exact hmn (hcm n hwW).symm
      refine ⟨.inr (bsBipartiteEdge a b m kn), .inr (bsBipartiteEdge a b n km),
        fun h ↦ hmn (bsBipartiteEdge_inj.mp (Sum.inr.inj h)).1,
        fun h ↦ hk_ne.symm (hrm kn h), fun h ↦ hk_ne (hrn km h), fun w hw ↦ ?_⟩
      rcases mem_right_or_subdiv_of_disjoint_left hdisjL hw with ⟨s, rfl⟩ | ⟨t, s, rfl⟩
      · rw [d_pu, d_pu]
        simp [show s ≠ km from fun h ↦ hpkm (h ▸ hw), show s ≠ kn from fun h ↦ hpkn (h ▸ hw)]
      · rw [d_uu, d_uu]
        by_cases htm : t = m
        · subst htm
          have hsk := hrm s hw
          subst hsk
          simp [hmn, hk_ne]
        · by_cases htn : t = n
          · subst htn
            have hsk := hrn s hw
            subst hsk
            simp [hmn.symm, hk_ne.symm]
          · simp [htm, htn, show s ≠ km from fun h ↦ htm (hcm t (h ▸ hw)),
              show s ≠ kn from fun h ↦ htn (hcn t (h ▸ hw))]
  · exact ⟨.inl (.inr j₁), .inl (.inr j₂), fun h ↦ hne (Sum.inr.inj (Sum.inl.inj h)), h1, h2, heq⟩

private lemma exists_ne_dist_eq_of_disjoint_right_of_ncard_barycentricRow_le_one {a b : ℕ}
    (hb : 2 ≤ b)
    {W : Set ((Fin a ⊕ Fin b) ⊕ (completeBipartiteGraph (Fin a) (Fin b)).edgeSet)}
    (hcard : W.ncard = b - 1)
    (hdisjR : Disjoint W (barycentricRight a b)) {m : Fin a}
    (hm : (barycentricRow a b m ∩ W).ncard ≤ 1) :
    ∃ x y, x ≠ y ∧ x ∉ W ∧ y ∉ W ∧ ∀ w ∈ W,
      (completeBipartiteGraph (Fin a) (Fin b)).barycentricSubdivision.dist w x =
        (completeBipartiteGraph (Fin a) (Fin b)).barycentricSubdivision.dist w y := by
  rcases exists_unique_landmark_or_sp_collision hb hcard
    with ⟨j₀, hj₀, huniq, -, hdisjL, -⟩ | ⟨j₁, j₂, hne, h1, h2, heq⟩
  · obtain ⟨k, hpk, hrm, hck⟩ := row_le_one_witness hj₀ huniq hm
    refine ⟨.inl (.inl m), .inl (.inr k), fun h ↦ Sum.inl_ne_inr (Sum.inl.inj h),
      fun h ↦ Set.disjoint_left.mp hdisjL h (inl_inl_mem_barycentricLeft a b m), hpk, fun w hw ↦ ?_⟩
    rcases mem_right_or_subdiv_of_disjoint_left hdisjL hw with ⟨s, rfl⟩ | ⟨t, s, rfl⟩
    · exact False.elim (Set.disjoint_left.mp hdisjR hw (inl_inr_mem_barycentricRight a b s))
    · rw [d_uq, d_up]
      have heqv : t = m ↔ s = k := ⟨fun h ↦ hrm s (h ▸ hw), fun h ↦ hck t (h ▸ hw)⟩
      by_cases htm : t = m
      · simp [htm, heqv.mp htm]
      · simp [Ne.symm htm, Ne.symm (fun h ↦ htm (heqv.mpr h))]
  · exact ⟨.inl (.inr j₁), .inl (.inr j₂), fun h ↦ hne (Sum.inr.inj (Sum.inl.inj h)), h1, h2, heq⟩

end BipartiteCountingHelpers

/-! ### 2. Graph-Isomorphism Transport Helpers -/

section TransportHelpers

private lemma iso_isIndepSet_iff {V₁ V₂ : Type*} {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    (f : G₁ ≃g G₂) {S : Set V₁} : G₂.IsIndepSet (f '' S) ↔ G₁.IsIndepSet S := by
  simp only [isIndepSet_iff, Set.Pairwise, Set.mem_image, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂, f.injective.ne_iff, f.map_adj_iff]

private lemma metricCode_bsZdg_eq_iff_iso {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p < q)
    (W_b : Set (Ring.nonZeroZeroDivisors (ZMod (p * q)) ⊕
      (SimpleGraph.zeroDivisorGraph (ZMod (p * q))).edgeSet))
    (x y : Ring.nonZeroZeroDivisors (ZMod (p * q)) ⊕
      (SimpleGraph.zeroDivisorGraph (ZMod (p * q))).edgeSet) :
    metricCode (SimpleGraph.zeroDivisorGraph (ZMod (p * q))).barycentricSubdivision W_b x =
        metricCode (SimpleGraph.zeroDivisorGraph (ZMod (p * q))).barycentricSubdivision W_b y ↔
      ∀ w ∈ bsZdgIso hp hq hpq '' W_b,
        (completeBipartiteGraph (Fin (p - 1)) (Fin (q - 1))).barycentricSubdivision.dist w
            (bsZdgIso hp hq hpq x) =
          (completeBipartiteGraph (Fin (p - 1)) (Fin (q - 1))).barycentricSubdivision.dist w
            (bsZdgIso hp hq hpq y) := by
  rw [metricCode_eq_iff]
  simp only [Set.mem_image, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
  refine forall₂_congr fun w _ ↦ ?_
  rw [dist_comm (u := x) (v := w), dist_comm (u := y) (v := w),
    (bsZdgIso hp hq hpq).dist_eq, (bsZdgIso hp hq hpq).dist_eq]

private lemma closedNeighborSet_bsPVert_image {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpq : p < q) (i : Fin (q - 1)) :
    bsZdgIso hp hq hpq ''
        ((SimpleGraph.zeroDivisorGraph (ZMod (p * q))).barycentricSubdivision.closedNeighborSet
          (bsPVert hp hq hpq i)) =
      (completeBipartiteGraph (Fin (p - 1))
        (Fin (q - 1))).barycentricSubdivision.closedNeighborSet (.inl (.inr i)) := by
  rw [(bsZdgIso hp hq hpq).image_closedNeighborSet, bsZdgIso_bsPVert]

private lemma disjoint_closedNeighborSet_bsPVert_iff {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpq : p < q)
    (W_b : Set (Ring.nonZeroZeroDivisors (ZMod (p * q)) ⊕
      (SimpleGraph.zeroDivisorGraph (ZMod (p * q))).edgeSet))
    (i : Fin (q - 1)) :
    Disjoint
        ((SimpleGraph.zeroDivisorGraph (ZMod (p * q))).barycentricSubdivision.closedNeighborSet
          (bsPVert hp hq hpq i)) W_b ↔
      Disjoint
        ((completeBipartiteGraph (Fin (p - 1))
          (Fin (q - 1))).barycentricSubdivision.closedNeighborSet (.inl (.inr i)))
        (bsZdgIso hp hq hpq '' W_b) := by
  rw [← Set.disjoint_image_iff (bsZdgIso hp hq hpq).injective, closedNeighborSet_bsPVert_image]

private lemma ncard_closedNeighborSet_bsPVert_inter {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpq : p < q)
    (W_b : Set (Ring.nonZeroZeroDivisors (ZMod (p * q)) ⊕
      (SimpleGraph.zeroDivisorGraph (ZMod (p * q))).edgeSet))
    (k : Fin (q - 1)) :
    ((SimpleGraph.zeroDivisorGraph (ZMod (p * q))).barycentricSubdivision.closedNeighborSet
        (bsPVert hp hq hpq k) ∩ W_b).ncard =
      ((completeBipartiteGraph (Fin (p - 1))
          (Fin (q - 1))).barycentricSubdivision.closedNeighborSet (.inl (.inr k)) ∩
        (bsZdgIso hp hq hpq '' W_b)).ncard := by
  rw [← Set.ncard_image_of_injective _ (bsZdgIso hp hq hpq).injective,
    Set.image_inter (bsZdgIso hp hq hpq).injective, closedNeighborSet_bsPVert_image]

private lemma ncard_bsRow_inter {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p < q)
    (W_b : Set (Ring.nonZeroZeroDivisors (ZMod (p * q)) ⊕
      (SimpleGraph.zeroDivisorGraph (ZMod (p * q))).edgeSet))
    (j : Fin (p - 1)) :
    (bsRow hp hq hpq j ∩ W_b).ncard =
      (barycentricRow (p - 1) (q - 1) j ∩ (bsZdgIso hp hq hpq '' W_b)).ncard := by
  rw [← Set.ncard_image_of_injective _ (bsZdgIso hp hq hpq).injective,
    Set.image_inter (bsZdgIso hp hq hpq).injective, image_bsRow]

end TransportHelpers

/-! ### 3. Section 2 Counting, Independence, and Row-Obstruction Lemmas -/

section SectionTwoLemmas

/-- Any `(q - 2)`-element vertex subset of `BS(Γ(ℤ/(pq)ℤ))` misses the closed neighborhood of
at least one vertex `p_i ∈ S_p`. -/
theorem lemma1 {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p < q)
    {W_b : Set (Ring.nonZeroZeroDivisors (ZMod (p * q)) ⊕
      (SimpleGraph.zeroDivisorGraph (ZMod (p * q))).edgeSet)}
    (hcard : W_b.ncard = q - 2) :
    ∃ i : Fin (q - 1), Disjoint
      ((SimpleGraph.zeroDivisorGraph (ZMod (p * q))).barycentricSubdivision.closedNeighborSet
        (bsPVert hp hq hpq i)) W_b := by
  have hp2 := hp.two_le; have hq2 := hq.two_le
  have hcard' : (bsZdgIso hp hq hpq '' W_b).ncard = (q - 1) - 1 := by
    rw [Set.ncard_image_of_injective _ (bsZdgIso hp hq hpq).injective, hcard]
    omega
  obtain ⟨i, hi⟩ := exists_disjoint_closedNeighborSet_of_ncard_eq_sub_one
    (a := p - 1) (b := q - 1) (by omega) hcard'
  exact ⟨i, (disjoint_closedNeighborSet_bsPVert_iff hp hq hpq W_b i).mpr hi⟩

/-- If `|W_b| = q - 2`, `N[p_i] ∩ W_b = ∅`, and another closed neighborhood `N[p_k]` (`k ≠ i`)
fails to contain a unique element of `W_b`, then two distinct vertices of `S_p \ W_b` share the
same metric code with respect to `W_b`. -/
theorem lemma_mid_set {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p < q)
    {W_b : Set (Ring.nonZeroZeroDivisors (ZMod (p * q)) ⊕
      (SimpleGraph.zeroDivisorGraph (ZMod (p * q))).edgeSet)}
    (hcard : W_b.ncard = q - 2) {i : Fin (q - 1)}
    (hi : Disjoint
      ((SimpleGraph.zeroDivisorGraph (ZMod (p * q))).barycentricSubdivision.closedNeighborSet
        (bsPVert hp hq hpq i)) W_b)
    {k : Fin (q - 1)} (hk : k ≠ i)
    (hk1 :
      ((SimpleGraph.zeroDivisorGraph (ZMod (p * q))).barycentricSubdivision.closedNeighborSet
        (bsPVert hp hq hpq k) ∩ W_b).ncard ≠ 1) :
    ∃ a b : Fin (q - 1), a ≠ b ∧ bsPVert hp hq hpq a ∉ W_b ∧ bsPVert hp hq hpq b ∉ W_b ∧
      metricCode (SimpleGraph.zeroDivisorGraph (ZMod (p * q))).barycentricSubdivision W_b
          (bsPVert hp hq hpq a) =
        metricCode (SimpleGraph.zeroDivisorGraph (ZMod (p * q))).barycentricSubdivision W_b
          (bsPVert hp hq hpq b) := by
  have hp2 := hp.two_le; have hq2 := hq.two_le
  have hcard' : (bsZdgIso hp hq hpq '' W_b).ncard = (q - 1) - 1 := by
    rw [Set.ncard_image_of_injective _ (bsZdgIso hp hq hpq).injective, hcard]
    omega
  rw [disjoint_closedNeighborSet_bsPVert_iff] at hi
  rw [ncard_closedNeighborSet_bsPVert_inter] at hk1
  obtain ⟨a, b, hab, ha, hb, heq⟩ :=
    exists_ne_dist_eq_of_disjoint_of_ncard_ne_one hcard' hk hi hk1
  refine ⟨a, b, hab, fun h ↦ ha ⟨_, h, bsZdgIso_bsPVert hp hq hpq a⟩,
    fun h ↦ hb ⟨_, h, bsZdgIso_bsPVert hp hq hpq b⟩, ?_⟩
  rw [metricCode_bsZdg_eq_iff_iso, bsZdgIso_bsPVert, bsZdgIso_bsPVert]
  exact heq

/-- If `|W_b| = q - 2` misses `N[p_i]` and meets every other `N[p_k]` (`k ≠ i`) in exactly one
vertex, then `W_b` is independent in `BS(Γ(ℤ/(pq)ℤ))` and disjoint from `S_q`. -/
theorem lemma_IND {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p < q)
    {W_b : Set (Ring.nonZeroZeroDivisors (ZMod (p * q)) ⊕
      (SimpleGraph.zeroDivisorGraph (ZMod (p * q))).edgeSet)}
    (hcard : W_b.ncard = q - 2) {i : Fin (q - 1)}
    (hi : Disjoint
      ((SimpleGraph.zeroDivisorGraph (ZMod (p * q))).barycentricSubdivision.closedNeighborSet
        (bsPVert hp hq hpq i)) W_b)
    (huniq : ∀ k : Fin (q - 1), k ≠ i →
      ((SimpleGraph.zeroDivisorGraph (ZMod (p * q))).barycentricSubdivision.closedNeighborSet
        (bsPVert hp hq hpq k) ∩ W_b).ncard = 1) :
    (SimpleGraph.zeroDivisorGraph (ZMod (p * q))).barycentricSubdivision.IsIndepSet W_b ∧
      Disjoint W_b (bsSq p q) := by
  have hp2 := hp.two_le; have hq2 := hq.two_le
  have hcard' : (bsZdgIso hp hq hpq '' W_b).ncard = (q - 1) - 1 := by
    rw [Set.ncard_image_of_injective _ (bsZdgIso hp hq hpq).injective, hcard]
    omega
  rw [disjoint_closedNeighborSet_bsPVert_iff] at hi
  have huniq' : ∀ k : Fin (q - 1), k ≠ i →
      ((completeBipartiteGraph (Fin (p - 1))
          (Fin (q - 1))).barycentricSubdivision.closedNeighborSet (.inl (.inr k)) ∩
        (bsZdgIso hp hq hpq '' W_b)).ncard = 1 := fun k hk ↦ by
    rw [← ncard_closedNeighborSet_bsPVert_inter]; exact huniq k hk
  obtain ⟨_, hdisjL, hind⟩ := disjoint_left_and_isIndepSet_of_unique_landmark hcard' hi huniq'
  refine ⟨(iso_isIndepSet_iff (bsZdgIso hp hq hpq)).mp hind, ?_⟩
  rwa [← Set.disjoint_image_iff (bsZdgIso hp hq hpq).injective, image_bsSq]

/-- If `|W_b| = q - 2` and either `W_b` is not independent or `W_b` meets `S_q`, then two
distinct vertices of `S_p \ W_b` have equal metric codes with respect to `W_b`. -/
theorem lemma_ind_and_K {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p < q)
    {W_b : Set (Ring.nonZeroZeroDivisors (ZMod (p * q)) ⊕
      (SimpleGraph.zeroDivisorGraph (ZMod (p * q))).edgeSet)}
    (hcard : W_b.ncard = q - 2)
    (hbad : ¬ (SimpleGraph.zeroDivisorGraph (ZMod (p * q))).barycentricSubdivision.IsIndepSet W_b ∨
      (W_b ∩ bsSq p q).Nonempty) :
    ∃ a b : Fin (q - 1), a ≠ b ∧ bsPVert hp hq hpq a ∉ W_b ∧ bsPVert hp hq hpq b ∉ W_b ∧
      metricCode (SimpleGraph.zeroDivisorGraph (ZMod (p * q))).barycentricSubdivision W_b
          (bsPVert hp hq hpq a) =
        metricCode (SimpleGraph.zeroDivisorGraph (ZMod (p * q))).barycentricSubdivision W_b
          (bsPVert hp hq hpq b) := by
  have hp2 := hp.two_le; have hq2 := hq.two_le
  have hcard' : (bsZdgIso hp hq hpq '' W_b).ncard = (q - 1) - 1 := by
    rw [Set.ncard_image_of_injective _ (bsZdgIso hp hq hpq).injective, hcard]
    omega
  have hbad' :
      ¬ (completeBipartiteGraph (Fin (p - 1)) (Fin (q - 1))).barycentricSubdivision.IsIndepSet
          (bsZdgIso hp hq hpq '' W_b) ∨
        ¬ Disjoint (bsZdgIso hp hq hpq '' W_b) (barycentricLeft (p - 1) (q - 1)) := by
    rcases hbad with hdep | hne
    · exact Or.inl fun h ↦ hdep ((iso_isIndepSet_iff (bsZdgIso hp hq hpq)).mp h)
    · right
      rw [← image_bsSq hp hq hpq, Set.disjoint_image_iff (bsZdgIso hp hq hpq).injective]
      exact Set.not_disjoint_iff_nonempty_inter.mpr hne
  obtain ⟨a, b, hab, ha, hb, heq⟩ :=
    exists_ne_dist_eq_of_not_isIndepSet_or_not_disjoint (by omega) hcard' hbad'
  refine ⟨a, b, hab, fun h ↦ ha ⟨_, h, bsZdgIso_bsPVert hp hq hpq a⟩,
    fun h ↦ hb ⟨_, h, bsZdgIso_bsPVert hp hq hpq b⟩, ?_⟩
  rw [metricCode_bsZdg_eq_iff_iso, bsZdgIso_bsPVert, bsZdgIso_bsPVert]
  exact heq

/-- If `|W_b| = q - 2` and two distinct subdivision rows `U^{m+1}` and `U^{n+1}` each contain at
most one element of `W_b`, then two distinct vertices outside `W_b` have equal metric codes. -/
theorem lemmaD {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p < q)
    {W_b : Set (Ring.nonZeroZeroDivisors (ZMod (p * q)) ⊕
      (SimpleGraph.zeroDivisorGraph (ZMod (p * q))).edgeSet)}
    (hcard : W_b.ncard = q - 2) {m n : Fin (p - 1)} (hmn : m ≠ n)
    (hm : (bsRow hp hq hpq m ∩ W_b).ncard ≤ 1)
    (hn : (bsRow hp hq hpq n ∩ W_b).ncard ≤ 1) :
    ∃ a b : Ring.nonZeroZeroDivisors (ZMod (p * q)) ⊕
        (SimpleGraph.zeroDivisorGraph (ZMod (p * q))).edgeSet,
      a ≠ b ∧ a ∉ W_b ∧ b ∉ W_b ∧
      metricCode (SimpleGraph.zeroDivisorGraph (ZMod (p * q))).barycentricSubdivision W_b a =
        metricCode (SimpleGraph.zeroDivisorGraph (ZMod (p * q))).barycentricSubdivision W_b b := by
  have hp2 := hp.two_le; have hq2 := hq.two_le
  have hcard' : (bsZdgIso hp hq hpq '' W_b).ncard = (q - 1) - 1 := by
    rw [Set.ncard_image_of_injective _ (bsZdgIso hp hq hpq).injective, hcard]
    omega
  rw [ncard_bsRow_inter] at hm hn
  obtain ⟨x, y, hxy, hx, hy, heq⟩ :=
    exists_ne_dist_eq_of_ncard_barycentricRow_le_one (by omega) hcard' hmn hm hn
  refine ⟨(bsZdgIso hp hq hpq).symm x, (bsZdgIso hp hq hpq).symm y,
    (bsZdgIso hp hq hpq).symm.injective.ne hxy,
    fun h ↦ hx ⟨_, h, (bsZdgIso hp hq hpq).apply_symm_apply x⟩,
    fun h ↦ hy ⟨_, h, (bsZdgIso hp hq hpq).apply_symm_apply y⟩, ?_⟩
  rw [metricCode_bsZdg_eq_iff_iso, (bsZdgIso hp hq hpq).apply_symm_apply,
    (bsZdgIso hp hq hpq).apply_symm_apply]
  exact heq

/-- If `|W_b| = q - 2`, `W_b` is disjoint from `S_p`, and some subdivision row `U^{k+1}` meets
`W_b` in at most one vertex, then two distinct vertices outside `W_b` have equal metric codes. -/
theorem lemma_sp_empty_row {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p < q)
    {W_b : Set (Ring.nonZeroZeroDivisors (ZMod (p * q)) ⊕
      (SimpleGraph.zeroDivisorGraph (ZMod (p * q))).edgeSet)}
    (hcard : W_b.ncard = q - 2) (hsp : Disjoint W_b (bsSp p q))
    {k : Fin (p - 1)} (hk : (bsRow hp hq hpq k ∩ W_b).ncard ≤ 1) :
    ∃ a b : Ring.nonZeroZeroDivisors (ZMod (p * q)) ⊕
        (SimpleGraph.zeroDivisorGraph (ZMod (p * q))).edgeSet,
      a ≠ b ∧ a ∉ W_b ∧ b ∉ W_b ∧
      metricCode (SimpleGraph.zeroDivisorGraph (ZMod (p * q))).barycentricSubdivision W_b a =
        metricCode (SimpleGraph.zeroDivisorGraph (ZMod (p * q))).barycentricSubdivision W_b b := by
  have hp2 := hp.two_le; have hq2 := hq.two_le
  have hcard' : (bsZdgIso hp hq hpq '' W_b).ncard = (q - 1) - 1 := by
    rw [Set.ncard_image_of_injective _ (bsZdgIso hp hq hpq).injective, hcard]
    omega
  rw [← Set.disjoint_image_iff (bsZdgIso hp hq hpq).injective, image_bsSp] at hsp
  rw [ncard_bsRow_inter] at hk
  obtain ⟨x, y, hxy, hx, hy, heq⟩ :=
    exists_ne_dist_eq_of_disjoint_right_of_ncard_barycentricRow_le_one (by omega) hcard' hsp hk
  refine ⟨(bsZdgIso hp hq hpq).symm x, (bsZdgIso hp hq hpq).symm y,
    (bsZdgIso hp hq hpq).symm.injective.ne hxy,
    fun h ↦ hx ⟨_, h, (bsZdgIso hp hq hpq).apply_symm_apply x⟩,
    fun h ↦ hy ⟨_, h, (bsZdgIso hp hq hpq).apply_symm_apply y⟩, ?_⟩
  rw [metricCode_bsZdg_eq_iff_iso, (bsZdgIso hp hq hpq).apply_symm_apply,
    (bsZdgIso hp hq hpq).apply_symm_apply]
  exact heq

end SectionTwoLemmas

end Papers.arxiv_2609_09896
