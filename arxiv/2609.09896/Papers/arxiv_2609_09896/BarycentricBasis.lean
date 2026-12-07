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

public import Papers.arxiv_2609_09896.BarycentricLemmas

import PaperLib.Combinatorics.VertexSpan.Metric
import Mathlib.Tactic.FinCases

/-!
# Characterization of Metric Bases in `BS(Γ(ℤ/(pq)ℤ))`

Formalizes the main metric-basis characterization, structural corollaries, fiber projection, and
`ℤ/55ℤ` witness of Section 2 (`sec-2`) of *Metric Bases of Barycentric and Matching Subdivisions
of Zero-Divisor Graphs* (`arXiv:2609.09896v1`) on canonical
`SimpleGraph.zeroDivisorGraph (ZMod (p * q))` and `SimpleGraph.barycentricSubdivision` carriers
under standard Lean axioms (re-exporting the preparatory Section 2 lemmas `lemma1`–
`lemma_sp_empty_row` from `Papers.arxiv_2609_09896.BarycentricLemmas`):

1. Necessary and sufficient characterization `thm_barycentric_basis` of metric bases of
   `BS(Γ(ℤ/(pq)ℤ))` in the regime `2 * p - 1 ≤ q`, together with the independence and
   `S_q`-exclusion corollary `cor_basis_independent`.
2. The fiber projection `barycentricPiP` (`\pi_p : S_p ∪ U → S_p`), its evaluation lemmas, and the
   bijection proposition `prop_projection_basis`.
3. The concrete `9`-element metric basis `W_b_z55` on `BS(Γ(ℤ/55ℤ))` (`ex_barycentric_z55`).

## Main declarations

* `Papers.arxiv_2609_09896.thm_barycentric_basis`, `cor_basis_independent`.
* `Papers.arxiv_2609_09896.instDecidableMemBsSpUnionBsU`, `barycentricPiP`,
  `barycentricPiP_def`, `barycentricPiP_eq_iff_mem_closedNeighborSet`, `barycentricPiP_bsPVert`,
  `barycentricPiP_bsSubdivVert`, `prop_projection_basis`.
* `Papers.arxiv_2609_09896.W_b_z55`, `W_b_z55_def`, `ex_barycentric_z55`.

## Source correspondence

* `zero_divisor_subdivision_metric_dimension_v3.tex`
  (`arXiv:2609.09896v1`, Section 2, L273–328):
  * `\label{thm-barycentric-basis}`: `thm_barycentric_basis`.
  * `\label{cor-basis-independent}`: `cor_basis_independent`.
  * `\label{prop-projection-basis}`: `prop_projection_basis` (with `barycentricPiP`).
  * `\label{ex-barycentric-z55}`: `ex_barycentric_z55` (with `W_b_z55`).

## Formalization Notes

None for Section 2.
-/

public section

namespace Papers.arxiv_2609_09896

open SimpleGraph

/-! ### 1. Bipartite Pair-Separation and Transport Helpers -/

section SeparationHelpers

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

private lemma d_pp {a b : ℕ} (ha : 1 ≤ a) {j₁ j₂ : Fin b} (h : j₁ ≠ j₂) :
    (completeBipartiteGraph (Fin a) (Fin b)).barycentricSubdivision.dist
        (.inl (.inr j₁)) (.inl (.inr j₂)) = 4 :=
  barycentricSubdivision_completeBipartiteGraph_dist_inl_inr_inr_of_ne ha h

private lemma d_pq (a b : ℕ) (j : Fin b) (i : Fin a) :
    (completeBipartiteGraph (Fin a) (Fin b)).barycentricSubdivision.dist
        (.inl (.inr j)) (.inl (.inl i)) = 2 :=
  barycentricSubdivision_completeBipartiteGraph_dist_inl_inr_inl a b j i

private lemma mem_Np {a b : ℕ} {j : Fin b}
    {x : (Fin a ⊕ Fin b) ⊕ (completeBipartiteGraph (Fin a) (Fin b)).edgeSet} :
    x ∈ (completeBipartiteGraph (Fin a) (Fin b)).barycentricSubdivision.closedNeighborSet
        (.inl (.inr j)) ↔
      x = .inl (.inr j) ∨ ∃ i : Fin a, x = .inr (bsBipartiteEdge a b i j) :=
  mem_closedNeighborSet_barycentricSubdivision_completeBipartiteGraph_inl_inr_iff

private lemma conn_BS {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    (completeBipartiteGraph (Fin a) (Fin b)).barycentricSubdivision.Connected :=
  connected_barycentricSubdivision_completeBipartiteGraph (a := a) (b := b) ha hb

private lemma exists_two_in_row {a b : ℕ}
    {W : Set ((Fin a ⊕ Fin b) ⊕ (completeBipartiteGraph (Fin a) (Fin b)).edgeSet)} {m : Fin a}
    (h2 : 2 ≤ (barycentricRow a b m ∩ W).ncard) (j : Fin b) :
    ∃ s : Fin b, s ≠ j ∧ .inr (bsBipartiteEdge a b m s) ∈ W := by
  obtain ⟨u, hu, v, hv, huv⟩ := (Set.one_lt_ncard (Set.toFinite _)).mp (h2 : 1 < _)
  obtain ⟨s₁, rfl⟩ := mem_barycentricRow_iff.mp hu.1
  obtain ⟨s₂, rfl⟩ := mem_barycentricRow_iff.mp hv.1
  have hs12 : s₁ ≠ s₂ := fun h ↦ huv (by subst h; rfl)
  exact if hs1 : s₁ = j then ⟨s₂, fun h ↦ hs12 (hs1.trans h.symm), hv.2⟩ else ⟨s₁, hs1, hu.2⟩

private lemma exists_right_mem_of_nonempty {a b : ℕ}
    {W : Set ((Fin a ⊕ Fin b) ⊕ (completeBipartiteGraph (Fin a) (Fin b)).edgeSet)}
    (hne : (barycentricRight a b ∩ W).Nonempty) : ∃ r : Fin b, .inl (.inr r) ∈ W := by
  obtain ⟨_, hxR, hxW⟩ := hne
  obtain ⟨r, rfl⟩ := mem_barycentricRight_iff.mp hxR
  exact ⟨r, hxW⟩

private lemma sep_right_and_row {a b : ℕ}
    {W : Set ((Fin a ⊕ Fin b) ⊕ (completeBipartiteGraph (Fin a) (Fin b)).edgeSet)}
    (h3 : (barycentricRight a b ∩ W).Nonempty ∨ ∀ m : Fin a, 2 ≤ (barycentricRow a b m ∩ W).ncard)
    (j : Fin b) (m : Fin a) (k : Fin b)
    (hpj : .inl (.inr j) ∉ W) (hukm : .inr (bsBipartiteEdge a b m k) ∉ W) :
    ∃ w ∈ W,
      (completeBipartiteGraph (Fin a) (Fin b)).barycentricSubdivision.dist w (.inl (.inr j)) ≠
        (completeBipartiteGraph (Fin a) (Fin b)).barycentricSubdivision.dist w
          (.inr (bsBipartiteEdge a b m k)) := by
  rcases h3 with hne | hall
  · obtain ⟨r, hrW⟩ := exists_right_mem_of_nonempty hne
    refine ⟨.inl (.inr r), hrW, ?_⟩
    rw [d_pp ((Nat.zero_le _).trans_lt m.isLt) (show r ≠ j from fun h ↦ hpj (h ▸ hrW)), d_pu]
    split_ifs <;> decide
  · obtain ⟨s, hsj, hsW⟩ := exists_two_in_row (hall m) j
    refine ⟨.inr (bsBipartiteEdge a b m s), hsW, ?_⟩
    rw [d_up, d_uu]
    simp [hsj.symm, show s ≠ k from fun h ↦ hukm (h ▸ hsW)]

private lemma sep_right_and_left {a b : ℕ}
    {W : Set ((Fin a ⊕ Fin b) ⊕ (completeBipartiteGraph (Fin a) (Fin b)).edgeSet)}
    (h3 : (barycentricRight a b ∩ W).Nonempty ∨ ∀ m : Fin a, 2 ≤ (barycentricRow a b m ∩ W).ncard)
    (j : Fin b) (m : Fin a) (hpj : .inl (.inr j) ∉ W) :
    ∃ w ∈ W,
      (completeBipartiteGraph (Fin a) (Fin b)).barycentricSubdivision.dist w (.inl (.inr j)) ≠
        (completeBipartiteGraph (Fin a) (Fin b)).barycentricSubdivision.dist w
          (.inl (.inl m)) := by
  rcases h3 with hne | hall
  · obtain ⟨r, hrW⟩ := exists_right_mem_of_nonempty hne
    refine ⟨.inl (.inr r), hrW, ?_⟩
    rw [d_pp ((Nat.zero_le _).trans_lt m.isLt) (show r ≠ j from fun h ↦ hpj (h ▸ hrW)), d_pq]
    decide
  · obtain ⟨s, hsj, hsW⟩ := exists_two_in_row (hall m) j
    refine ⟨.inr (bsBipartiteEdge a b m s), hsW, ?_⟩
    rw [d_up, d_uq]
    simp [hsj.symm]

private lemma sep_row_and_left {a b : ℕ}
    {W : Set ((Fin a ⊕ Fin b) ⊕ (completeBipartiteGraph (Fin a) (Fin b)).edgeSet)}
    (h3 : (barycentricRight a b ∩ W).Nonempty ∨ ∀ m : Fin a, 2 ≤ (barycentricRow a b m ∩ W).ncard)
    (m : Fin a) (j : Fin b) (t : Fin a) (hujm : .inr (bsBipartiteEdge a b m j) ∉ W) :
    ∃ w ∈ W,
      (completeBipartiteGraph (Fin a) (Fin b)).barycentricSubdivision.dist w
          (.inr (bsBipartiteEdge a b m j)) ≠
        (completeBipartiteGraph (Fin a) (Fin b)).barycentricSubdivision.dist w
          (.inl (.inl t)) := by
  have hright : (barycentricRight a b ∩ W).Nonempty → ∃ w ∈ W,
      (completeBipartiteGraph (Fin a) (Fin b)).barycentricSubdivision.dist w
          (.inr (bsBipartiteEdge a b m j)) ≠
        (completeBipartiteGraph (Fin a) (Fin b)).barycentricSubdivision.dist w
          (.inl (.inl t)) := by
    rintro hne
    obtain ⟨r, hrW⟩ := exists_right_mem_of_nonempty hne
    refine ⟨.inl (.inr r), hrW, ?_⟩
    rw [d_pu, d_pq]
    split_ifs <;> decide
  by_cases hmt : m = t
  · subst hmt
    rcases h3 with hne | hall
    · exact hright hne
    · obtain ⟨s, hsj, hsW⟩ := exists_two_in_row (hall m) j
      refine ⟨.inr (bsBipartiteEdge a b m s), hsW, ?_⟩
      rw [d_uu, d_uq]
      simp [hsj]
  · by_cases hm_ne : (barycentricRow a b m ∩ W).Nonempty
    · obtain ⟨_, hwR, hwW⟩ := hm_ne
      obtain ⟨s, rfl⟩ := mem_barycentricRow_iff.mp hwR
      refine ⟨.inr (bsBipartiteEdge a b m s), hwW, ?_⟩
      rw [d_uu, d_uq]
      simp [show s ≠ j from fun h ↦ hujm (h ▸ hwW), Ne.symm hmt]
    · rw [Set.not_nonempty_iff_eq_empty] at hm_ne
      rcases h3 with hne | hall
      · exact hright hne
      · have h0 : (barycentricRow a b m ∩ W).ncard = 0 := by simp [hm_ne]
        have := hall m
        omega

private lemma sep_pairs_of_conditions {a b : ℕ}
    {W : Set ((Fin a ⊕ Fin b) ⊕ (completeBipartiteGraph (Fin a) (Fin b)).edgeSet)}
    {j₀ : Fin b}
    (huniq : ∀ k : Fin b, k ≠ j₀ →
      ((completeBipartiteGraph (Fin a) (Fin b)).barycentricSubdivision.closedNeighborSet
        (.inl (.inr k)) ∩ W).ncard = 1)
    {m₀ : Fin a} (hm₀ : ∀ m : Fin a, m ≠ m₀ → 2 ≤ (barycentricRow a b m ∩ W).ncard)
    (h3 : (barycentricRight a b ∩ W).Nonempty ∨ ∀ m : Fin a, 2 ≤ (barycentricRow a b m ∩ W).ncard)
    {x y : (Fin a ⊕ Fin b) ⊕ (completeBipartiteGraph (Fin a) (Fin b)).edgeSet}
    (hxy : x ≠ y) (hxW : x ∉ W) (hyW : y ∉ W) :
    ∃ w ∈ W,
      (completeBipartiteGraph (Fin a) (Fin b)).barycentricSubdivision.dist w x ≠
        (completeBipartiteGraph (Fin a) (Fin b)).barycentricSubdivision.dist w y := by
  have hdiff_uu : ∀ (a₁ a₂ : Fin a) (b₁ b₂ : Fin b), a₁ ≠ a₂ → a₁ ≠ m₀ →
      (.inr (bsBipartiteEdge a b a₁ b₁) :
        (Fin a ⊕ Fin b) ⊕ (completeBipartiteGraph (Fin a) (Fin b)).edgeSet) ∉ W →
      ∃ w ∈ W,
        (completeBipartiteGraph (Fin a) (Fin b)).barycentricSubdivision.dist w
            (.inr (bsBipartiteEdge a b a₁ b₁)) ≠
          (completeBipartiteGraph (Fin a) (Fin b)).barycentricSubdivision.dist w
            (.inr (bsBipartiteEdge a b a₂ b₂)) :=
    fun a₁ a₂ b₁ b₂ ha₁₂ ha1 hb₁ ↦ by
      obtain ⟨s, hsb₂, hsW⟩ := exists_two_in_row (hm₀ a₁ ha1) b₂
      refine ⟨.inr (bsBipartiteEdge a b a₁ s), hsW, ?_⟩
      rw [d_uu, d_uu]
      simp [show s ≠ b₁ from fun h ↦ hb₁ (h ▸ hsW), hsb₂, ha₁₂]
  induction x using bsBipartiteVertex_ind with
  | hq m₁ => induction y using bsBipartiteVertex_ind with
    | hq m₂ =>
      have hmne : m₁ ≠ m₂ := fun h ↦ hxy (h ▸ rfl)
      obtain ⟨m, hmm, hmm₀⟩ : ∃ m, (m = m₁ ∨ m = m₂) ∧ m ≠ m₀ :=
        if h1 : m₁ = m₀ then ⟨m₂, Or.inr rfl, h1 ▸ hmne.symm⟩ else ⟨m₁, Or.inl rfl, h1⟩
      obtain ⟨w, hwR, hwW⟩ := (Set.ncard_pos (Set.toFinite _)).mp
        (lt_of_lt_of_le (by decide) (hm₀ m hmm₀))
      obtain ⟨s, rfl⟩ := mem_barycentricRow_iff.mp hwR
      refine ⟨.inr (bsBipartiteEdge a b m s), hwW, ?_⟩
      rw [d_uq, d_uq]
      rcases hmm with rfl | rfl <;> simp [hmne, hmne.symm]
    | hp j => obtain ⟨w, hwW, hd⟩ := sep_right_and_left h3 j m₁ hyW; exact ⟨w, hwW, hd.symm⟩
    | hu m j => obtain ⟨w, hwW, hd⟩ := sep_row_and_left h3 m j m₁ hyW; exact ⟨w, hwW, hd.symm⟩
  | hp j₁ => induction y using bsBipartiteVertex_ind with
    | hq m => exact sep_right_and_left h3 j₁ m hxW
    | hp j₂ =>
      have hjne : j₁ ≠ j₂ := fun h ↦ hxy (h ▸ rfl)
      obtain ⟨k, hkj, hkj₀⟩ : ∃ k, (k = j₁ ∨ k = j₂) ∧ k ≠ j₀ :=
        if h1 : j₁ = j₀ then ⟨j₂, Or.inr rfl, h1 ▸ hjne.symm⟩ else ⟨j₁, Or.inl rfl, h1⟩
      obtain ⟨w, hwN, hwW⟩ := (Set.ncard_pos (Set.toFinite _)).mp (by rw [huniq k hkj₀]; decide)
      rcases mem_Np.mp hwN with rfl | ⟨r, rfl⟩
      · rcases hkj with rfl | rfl
        exacts [False.elim (hxW hwW), False.elim (hyW hwW)]
      · refine ⟨.inr (bsBipartiteEdge a b r k), hwW, ?_⟩
        rw [d_up, d_up]
        rcases hkj with rfl | rfl <;> simp [hjne, hjne.symm]
    | hu m k => exact sep_right_and_row h3 j₁ m k hxW hyW
  | hu m₁ j₁ => induction y using bsBipartiteVertex_ind with
    | hq t => exact sep_row_and_left h3 m₁ j₁ t hxW
    | hp j => obtain ⟨w, hwW, hd⟩ := sep_right_and_row h3 j m₁ j₁ hyW hxW; exact ⟨w, hwW, hd.symm⟩
    | hu m₂ j₂ =>
      by_cases hm : m₁ = m₂
      · subst hm
        have hjne : j₁ ≠ j₂ := fun h ↦ hxy (h ▸ rfl)
        obtain ⟨k, hkj, hkj₀⟩ : ∃ k, (k = j₁ ∨ k = j₂) ∧ k ≠ j₀ :=
          if h1 : j₁ = j₀ then ⟨j₂, Or.inr rfl, h1 ▸ hjne.symm⟩ else ⟨j₁, Or.inl rfl, h1⟩
        obtain ⟨w, hwN, hwW⟩ := (Set.ncard_pos (Set.toFinite _)).mp (by rw [huniq k hkj₀]; decide)
        rcases mem_Np.mp hwN with rfl | ⟨t, rfl⟩
        · refine ⟨.inl (.inr k), hwW, ?_⟩
          rw [d_pu, d_pu]
          rcases hkj with rfl | rfl <;> simp [hjne, hjne.symm]
        · have htm : t ≠ m₁ := fun h ↦ by subst h; rcases hkj with rfl | rfl <;> contradiction
          refine ⟨.inr (bsBipartiteEdge a b t k), hwW, ?_⟩
          rw [d_uu, d_uu]
          rcases hkj with rfl | rfl <;> simp [htm, hjne, hjne.symm]
      · by_cases h1 : m₁ = m₀
        · obtain ⟨w, hwW, hd⟩ := hdiff_uu m₂ m₁ j₂ j₁ (Ne.symm hm) (h1 ▸ Ne.symm hm) hyW
          exact ⟨w, hwW, hd.symm⟩
        · exact hdiff_uu m₁ m₂ j₁ j₂ hm h1 hxW

private lemma closedNeighborSet_bsPVert_image {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpq : p < q) (i : Fin (q - 1)) :
    bsZdgIso hp hq hpq ''
        ((SimpleGraph.zeroDivisorGraph (ZMod (p * q))).barycentricSubdivision.closedNeighborSet
          (bsPVert hp hq hpq i)) =
      (completeBipartiteGraph (Fin (p - 1))
        (Fin (q - 1))).barycentricSubdivision.closedNeighborSet (.inl (.inr i)) := by
  rw [(bsZdgIso hp hq hpq).image_closedNeighborSet, bsZdgIso_bsPVert]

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

end SeparationHelpers

/-! ### 2. Metric Basis Characterization and Structural Corollary -/

section MetricBasisCharacterization

/-- For primes `p < q` with `2 * p - 1 ≤ q`, a `(q - 2)`-element subset `W_b` of
`BS(Γ(ℤ/(pq)ℤ))` is a metric basis if and only if:
(1) a unique `p_i ∈ S_p` has `N[p_i] ∩ W_b = ∅` while every other `N[p_k]` meets `W_b` once;
(2) every subdivision row `U^{j+1}` except at most one meets `W_b` in at least two vertices;
(3) either `S_p ∩ W_b` is nonempty or every row `U^{j+1}` meets `W_b` in at least two vertices. -/
theorem thm_barycentric_basis {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p < q)
    (h2pq : 2 * p - 1 ≤ q)
    {W_b : Set (Ring.nonZeroZeroDivisors (ZMod (p * q)) ⊕
      (SimpleGraph.zeroDivisorGraph (ZMod (p * q))).edgeSet)}
    (hcard : W_b.ncard = q - 2) :
    (SimpleGraph.zeroDivisorGraph (ZMod (p * q))).barycentricSubdivision.IsMetricBasis W_b ↔
      (∃! i : Fin (q - 1),
        Disjoint
          ((SimpleGraph.zeroDivisorGraph (ZMod (p * q))).barycentricSubdivision.closedNeighborSet
            (bsPVert hp hq hpq i)) W_b ∧
        ∀ k : Fin (q - 1), k ≠ i →
          ((SimpleGraph.zeroDivisorGraph (ZMod (p * q))).barycentricSubdivision.closedNeighborSet
            (bsPVert hp hq hpq k) ∩ W_b).ncard = 1) ∧
      (∃ j₀ : Fin (p - 1), ∀ j : Fin (p - 1), j ≠ j₀ → 2 ≤ (bsRow hp hq hpq j ∩ W_b).ncard) ∧
      ((bsSp p q ∩ W_b).Nonempty ∨ ∀ j : Fin (p - 1), 2 ≤ (bsRow hp hq hpq j ∩ W_b).ncard) := by
  let _ : NeZero (p * q) := ⟨mul_ne_zero hp.ne_zero hq.ne_zero⟩
  have hp2 := hp.two_le; have hq2 := hq.two_le
  constructor
  · intro hW
    have hgen :
        (SimpleGraph.zeroDivisorGraph (ZMod (p * q))).barycentricSubdivision.IsMetricGenerator
          W_b := ((isMetricBasis_def _ _).mp hW).2.1
    have hinj : Function.Injective
        (metricCode (SimpleGraph.zeroDivisorGraph (ZMod (p * q))).barycentricSubdivision W_b) :=
      (injective_metricCode_iff_isMetricGenerator (connected_bsZdg hp hq hpq) W_b).mpr hgen
    have h1 : ∃! i : Fin (q - 1),
        Disjoint
          ((SimpleGraph.zeroDivisorGraph (ZMod (p * q))).barycentricSubdivision.closedNeighborSet
            (bsPVert hp hq hpq i)) W_b ∧
        ∀ k : Fin (q - 1), k ≠ i →
          ((SimpleGraph.zeroDivisorGraph (ZMod (p * q))).barycentricSubdivision.closedNeighborSet
            (bsPVert hp hq hpq k) ∩ W_b).ncard = 1 := by
      obtain ⟨i, hi⟩ := lemma1 hp hq hpq hcard
      have huniq : ∀ k : Fin (q - 1), k ≠ i →
          ((SimpleGraph.zeroDivisorGraph (ZMod (p * q))).barycentricSubdivision.closedNeighborSet
            (bsPVert hp hq hpq k) ∩ W_b).ncard = 1 :=
        fun k hk ↦ by_contra fun hk1 ↦ by
          obtain ⟨a, b, hab, -, -, heq⟩ := lemma_mid_set hp hq hpq hcard hi hk hk1
          exact hab ((bsPVert_inj hp hq hpq).mp (hinj heq))
      refine ⟨i, ⟨hi, huniq⟩, fun i' ⟨hi', _⟩ ↦ by_contra fun hne ↦ ?_⟩
      have h1' := huniq i' hne
      have h0 := (Set.ncard_eq_zero (Set.toFinite _)).mpr (Set.disjoint_iff_inter_eq_empty.mp hi')
      omega
    have h2 : ∃ j₀ : Fin (p - 1),
        ∀ j : Fin (p - 1), j ≠ j₀ → 2 ≤ (bsRow hp hq hpq j ∩ W_b).ncard := by
      by_contra hnot
      push Not at hnot
      obtain ⟨j₀, -, hj₀⟩ := hnot ⟨0, by omega⟩
      obtain ⟨j₁, hj10, hj₁⟩ := hnot j₀
      obtain ⟨a, b, hab, -, -, heq⟩ := lemmaD hp hq hpq hcard hj10 (by omega) (by omega)
      exact hab (hinj heq)
    have h3 : (bsSp p q ∩ W_b).Nonempty ∨
        ∀ j : Fin (p - 1), 2 ≤ (bsRow hp hq hpq j ∩ W_b).ncard := by
      by_cases hne : (bsSp p q ∩ W_b).Nonempty
      · exact Or.inl hne
      · right
        intro k
        by_contra hlt
        have hdisj : Disjoint W_b (bsSp p q) := by
          rw [Set.disjoint_iff_inter_eq_empty, Set.inter_comm]
          exact Set.not_nonempty_iff_eq_empty.mp hne
        obtain ⟨a, b, hab, -, -, heq⟩ :=
          lemma_sp_empty_row (k := k) hp hq hpq hcard hdisj (by omega)
        exact hab (hinj heq)
    exact ⟨h1, h2, h3⟩
  · rintro ⟨⟨i, ⟨-, huniq⟩, -⟩, ⟨j₀, hj₀⟩, h3⟩
    rw [isMetricBasis_def]
    refine ⟨Set.toFinite W_b, ?_, hcard.trans ((ET hp hq hpq).1 h2pq).symm⟩
    rw [← (bsZdgIso hp hq hpq).isMetricGenerator_iff]
    have hconn := conn_BS (a := p - 1) (b := q - 1) (by omega) (by omega)
    rw [hconn.isMetricGenerator_iff_dist]
    have huniq' : ∀ k : Fin (q - 1), k ≠ i →
        ((completeBipartiteGraph (Fin (p - 1))
            (Fin (q - 1))).barycentricSubdivision.closedNeighborSet (.inl (.inr k)) ∩
          (bsZdgIso hp hq hpq '' W_b)).ncard = 1 := fun k hk ↦ by
      rw [← ncard_closedNeighborSet_bsPVert_inter]; exact huniq k hk
    have hj₀' : ∀ j : Fin (p - 1), j ≠ j₀ →
        2 ≤ (barycentricRow (p - 1) (q - 1) j ∩ (bsZdgIso hp hq hpq '' W_b)).ncard := fun j hj ↦ by
      rw [← ncard_bsRow_inter]; exact hj₀ j hj
    have h3' : (barycentricRight (p - 1) (q - 1) ∩ (bsZdgIso hp hq hpq '' W_b)).Nonempty ∨
        ∀ j : Fin (p - 1),
          2 ≤ (barycentricRow (p - 1) (q - 1) j ∩ (bsZdgIso hp hq hpq '' W_b)).ncard := by
      rcases h3 with hne | hall
      · left
        rwa [← image_bsSp hp hq hpq, ← Set.image_inter (bsZdgIso hp hq hpq).injective,
          Set.image_nonempty]
      · right
        exact fun j ↦ by rw [← ncard_bsRow_inter]; exact hall j
    intro x y hxy
    by_cases hxW : x ∈ bsZdgIso hp hq hpq '' W_b
    · exact ⟨x, hxW, by rw [SimpleGraph.dist_self]; exact (hconn.pos_dist_of_ne hxy).ne⟩
    · by_cases hyW : y ∈ bsZdgIso hp hq hpq '' W_b
      · exact ⟨y, hyW, by rw [SimpleGraph.dist_self]; exact (hconn.pos_dist_of_ne hxy.symm).ne.symm⟩
      · exact sep_pairs_of_conditions huniq' hj₀' h3' hxy hxW hyW

/-- For primes `p < q` with `2 * p - 1 ≤ q`, every metric basis of `BS(Γ(ℤ/(pq)ℤ))` is an
independent subset of `S_p ∪ U` and contains no vertex of `S_q`. -/
theorem cor_basis_independent {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p < q)
    (h2pq : 2 * p - 1 ≤ q)
    {W_b : Set (Ring.nonZeroZeroDivisors (ZMod (p * q)) ⊕
      (SimpleGraph.zeroDivisorGraph (ZMod (p * q))).edgeSet)}
    (hW : (SimpleGraph.zeroDivisorGraph (ZMod (p * q))).barycentricSubdivision.IsMetricBasis W_b) :
    (SimpleGraph.zeroDivisorGraph (ZMod (p * q))).barycentricSubdivision.IsIndepSet W_b ∧
      W_b ⊆ bsSp p q ∪ bsU p q ∧ Disjoint W_b (bsSq p q) := by
  have hcard : W_b.ncard = q - 2 :=
    ((isMetricBasis_def _ _).mp hW).2.2.trans ((ET hp hq hpq).1 h2pq)
  obtain ⟨⟨i, ⟨hi, huniq⟩, -⟩, -, -⟩ := (thm_barycentric_basis hp hq hpq h2pq hcard).mp hW
  obtain ⟨hind, hdisj⟩ := lemma_IND hp hq hpq hcard hi huniq
  refine ⟨hind, fun x hxW ↦ ?_, hdisj⟩
  have huniv : x ∈ bsSq p q ∪ bsSp p q ∪ bsU p q := by
    rw [bsSq_union_bsSp_union_bsU_eq_univ hp hq hpq]; exact Set.mem_univ x
  rcases huniv with (hxSq | hxSp) | hxU
  · exact False.elim (Set.disjoint_left.mp hdisj hxW hxSq)
  · exact Or.inl hxSp
  · exact Or.inr hxU

end MetricBasisCharacterization

/-! ### 3. Fiber Projection `\pi_p` and Concrete `BS(Γ(ℤ/55ℤ))` Witness -/

section ProjectionAndWitness

/-- Decidable membership in `bsSp p q ∪ bsU p q`. -/
instance instDecidableMemBsSpUnionBsU (p q : ℕ)
    (x : Ring.nonZeroZeroDivisors (ZMod (p * q)) ⊕
      (SimpleGraph.zeroDivisorGraph (ZMod (p * q))).edgeSet) :
    Decidable (x ∈ bsSp p q ∪ bsU p q) :=
  match x with
  | .inl a => decidable_of_iff (Nat.gcd a.1.val (p * q) = p)
      (by simp [bsSp_def, mem_pSet, bsU_def])
  | .inr e => isTrue (Or.inr (by rw [bsU_def]; exact ⟨e, rfl⟩))

/-- The fiber projection `\pi_p : S_p ∪ U → S_p` mapping `p_i ↦ p_i` and `u_i^j ↦ p_i`. -/
def barycentricPiP {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p < q)
    (x : ↥(bsSp p q ∪ bsU p q)) : ↥(bsSp p q) :=
  match x with
  | ⟨.inl a, hx⟩ =>
    ⟨.inl a, hx.resolve_right (by rw [bsU_def]; rintro ⟨_, he⟩; exact Sum.inr_ne_inl he)⟩
  | ⟨.inr e, _⟩ =>
    ⟨bsPVert hp hq hpq
      ((bsBipartiteEdgeEquiv (p - 1) (q - 1)).symm
        ((zdgBipartiteIso hp hq hpq).mapEdgeSet e)).2,
     bsPVert_mem_bsSp hp hq hpq _⟩

/-- Definitional expansion of `barycentricPiP`. -/
theorem barycentricPiP_def {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p < q)
    (x : ↥(bsSp p q ∪ bsU p q)) :
    barycentricPiP hp hq hpq x =
      match x with
      | ⟨.inl a, hx⟩ =>
        ⟨.inl a, hx.resolve_right (by rw [bsU_def]; rintro ⟨_, he⟩; exact Sum.inr_ne_inl he)⟩
      | ⟨.inr e, _⟩ =>
        ⟨bsPVert hp hq hpq
          ((bsBipartiteEdgeEquiv (p - 1) (q - 1)).symm
            ((zdgBipartiteIso hp hq hpq).mapEdgeSet e)).2,
         bsPVert_mem_bsSp hp hq hpq _⟩ := by rfl

/-- `barycentricPiP` fixes `bsPVert hp hq hpq i`. -/
@[simp] theorem barycentricPiP_bsPVert {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p < q)
    (i : Fin (q - 1)) (h : bsPVert hp hq hpq i ∈ bsSp p q ∪ bsU p q) :
    (barycentricPiP hp hq hpq ⟨bsPVert hp hq hpq i, h⟩).1 = bsPVert hp hq hpq i := by
  simp [barycentricPiP, bsPVert_def]

/-- `barycentricPiP` sends `bsSubdivVert hp hq hpq i j` (`u_i^j`) to `bsPVert hp hq hpq i` (`p_i`).
-/
@[simp] theorem barycentricPiP_bsSubdivVert {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p < q)
    (i : Fin (q - 1)) (j : Fin (p - 1))
    (h : bsSubdivVert hp hq hpq i j ∈ bsSp p q ∪ bsU p q) :
    (barycentricPiP hp hq hpq ⟨bsSubdivVert hp hq hpq i j, h⟩).1 = bsPVert hp hq hpq i := by
  have heq : (zdgBipartiteIso hp hq hpq).mapEdgeSet
      ⟨s(qVert hp hq hpq j, pVert hp hq hpq i), qVert_adj_pVert hp hq hpq j i⟩ =
      bsBipartiteEdge (p - 1) (q - 1) j i := by
    apply Subtype.ext
    change Sym2.map (zdgBipartiteIso hp hq hpq) s(qVert hp hq hpq j, pVert hp hq hpq i) = _
    simp [bsBipartiteEdge_val]
  have hsub : (⟨bsSubdivVert hp hq hpq i j, h⟩ : ↥(bsSp p q ∪ bsU p q)) =
      ⟨.inr ⟨s(qVert hp hq hpq j, pVert hp hq hpq i), qVert_adj_pVert hp hq hpq j i⟩,
        (bsSubdivVert_eq hp hq hpq i j) ▸ h⟩ :=
    Subtype.ext (bsSubdivVert_eq hp hq hpq i j)
  rw [hsub]
  simp [barycentricPiP, heq]

/-- Fiber characterization of `barycentricPiP`: `\pi_p(x) = p_k` iff `x ∈ N[p_k]`. -/
theorem barycentricPiP_eq_iff_mem_closedNeighborSet {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpq : p < q) (x : ↥(bsSp p q ∪ bsU p q)) (k : Fin (q - 1)) :
    (barycentricPiP hp hq hpq x).1 = bsPVert hp hq hpq k ↔
      x.1 ∈ (SimpleGraph.zeroDivisorGraph (ZMod (p * q))).barycentricSubdivision.closedNeighborSet
        (bsPVert hp hq hpq k) := by
  rcases x with ⟨x, hx⟩
  induction x using bsZdgVertex_ind hp hq hpq with
  | hq_ind j =>
    exfalso
    rcases hx with hxSp | hxU
    · obtain ⟨i, hi⟩ := (mem_bsSp_iff hp hq hpq).mp hxSp
      exact bsQVert_ne_bsPVert hp hq hpq j i hi
    · obtain ⟨i, m, him⟩ := (mem_bsU_iff hp hq hpq).mp hxU
      exact bsQVert_ne_bsSubdivVert hp hq hpq j i m him
  | hp_ind i =>
    rw [barycentricPiP_bsPVert hp hq hpq i hx, (remark1 hp hq hpq).1 k]
    simp [eq_comm]
  | hu_ind i j =>
    rw [barycentricPiP_bsSubdivVert hp hq hpq i j hx, (remark1 hp hq hpq).1 k]
    simp [eq_comm]

/-- For primes `p < q` with `2 * p - 1 ≤ q` and any metric basis `W_b` of `BS(Γ(ℤ/(pq)ℤ))`, there
is a unique vertex `p_i ∈ S_p` with `N[p_i] ∩ W_b = ∅`, and `\pi_p` maps `W_b` bijectively onto
`S_p \ {p_i}`. -/
theorem prop_projection_basis {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p < q)
    (h2pq : 2 * p - 1 ≤ q)
    {W_b : Set (Ring.nonZeroZeroDivisors (ZMod (p * q)) ⊕
      (SimpleGraph.zeroDivisorGraph (ZMod (p * q))).edgeSet)}
    (hW : (SimpleGraph.zeroDivisorGraph (ZMod (p * q))).barycentricSubdivision.IsMetricBasis W_b) :
    (∃! i : Fin (q - 1), Disjoint
      ((SimpleGraph.zeroDivisorGraph (ZMod (p * q))).barycentricSubdivision.closedNeighborSet
        (bsPVert hp hq hpq i)) W_b) ∧
    ∃ (i : Fin (q - 1)) (hsub : W_b ⊆ bsSp p q ∪ bsU p q)
      (hi : Disjoint
        ((SimpleGraph.zeroDivisorGraph (ZMod (p * q))).barycentricSubdivision.closedNeighborSet
          (bsPVert hp hq hpq i)) W_b),
      Set.BijOn
        (fun x ↦ if hx : x ∈ bsSp p q ∪ bsU p q then (barycentricPiP hp hq hpq ⟨x, hx⟩).1 else x)
        W_b (bsSp p q \ {bsPVert hp hq hpq i}) ∧
      Function.Bijective (fun w : W_b ↦
        (⟨(barycentricPiP hp hq hpq ⟨w.1, hsub w.2⟩).1,
          (barycentricPiP hp hq hpq ⟨w.1, hsub w.2⟩).2, fun heq ↦
            Set.disjoint_left.mp hi ((barycentricPiP_eq_iff_mem_closedNeighborSet hp hq hpq
              ⟨w.1, hsub w.2⟩ i).mp heq) w.2⟩ :
          ↥(bsSp p q \ {bsPVert hp hq hpq i}))) := by
  let _ : NeZero (p * q) := ⟨mul_ne_zero hp.ne_zero hq.ne_zero⟩
  have hcard : W_b.ncard = q - 2 :=
    ((isMetricBasis_def _ _).mp hW).2.2.trans ((ET hp hq hpq).1 h2pq)
  obtain ⟨⟨i, ⟨hi, huniq⟩, -⟩, -, -⟩ := (thm_barycentric_basis hp hq hpq h2pq hcard).mp hW
  have huniq_miss : ∃! j : Fin (q - 1),
      Disjoint
        ((SimpleGraph.zeroDivisorGraph (ZMod (p * q))).barycentricSubdivision.closedNeighborSet
          (bsPVert hp hq hpq j)) W_b := by
    refine ⟨i, hi, fun j hj ↦ by_contra fun hji ↦ ?_⟩
    have h1 := huniq j hji
    have h0 := (Set.ncard_eq_zero (Set.toFinite _)).mpr (Set.disjoint_iff_inter_eq_empty.mp hj)
    omega
  have hsub : W_b ⊆ bsSp p q ∪ bsU p q := (cor_basis_independent hp hq hpq h2pq hW).2.1
  have hbij : Function.Bijective (fun w : W_b ↦
      (⟨(barycentricPiP hp hq hpq ⟨w.1, hsub w.2⟩).1,
        (barycentricPiP hp hq hpq ⟨w.1, hsub w.2⟩).2, fun heq ↦
          Set.disjoint_left.mp hi ((barycentricPiP_eq_iff_mem_closedNeighborSet hp hq hpq
            ⟨w.1, hsub w.2⟩ i).mp heq) w.2⟩ :
        ↥(bsSp p q \ {bsPVert hp hq hpq i}))) := by
    constructor
    · rintro ⟨w₁, hw₁⟩ ⟨w₂, hw₂⟩ heq
      have hv : (barycentricPiP hp hq hpq ⟨w₁, hsub hw₁⟩).1 =
          (barycentricPiP hp hq hpq ⟨w₂, hsub hw₂⟩).1 :=
        congrArg (fun z : ↥(bsSp p q \ {bsPVert hp hq hpq i}) ↦ z.1) heq
      obtain ⟨k, hk⟩ := (mem_bsSp_iff hp hq hpq).mp (barycentricPiP hp hq hpq ⟨w₁, hsub hw₁⟩).2
      have hm₁ := (barycentricPiP_eq_iff_mem_closedNeighborSet hp hq hpq ⟨w₁, hsub hw₁⟩ k).mp hk
      have hm₂ := (barycentricPiP_eq_iff_mem_closedNeighborSet hp hq hpq ⟨w₂, hsub hw₂⟩ k).mp
        (hv.symm.trans hk)
      obtain ⟨u, hu⟩ := Set.ncard_eq_one.mp
        (huniq k fun h ↦ by subst h; exact Set.disjoint_left.mp hi hm₁ hw₁)
      exact Subtype.ext ((Set.mem_singleton_iff.mp (by rw [← hu]; exact ⟨hm₁, hw₁⟩)).trans
        (Set.mem_singleton_iff.mp (by rw [← hu]; exact ⟨hm₂, hw₂⟩)).symm)
    · rintro ⟨x, hxSp, hxi⟩
      obtain ⟨k, rfl⟩ := (mem_bsSp_iff hp hq hpq).mp hxSp
      have hki : k ≠ i := fun h ↦ hxi (by simp [h])
      obtain ⟨w, hwN, hwW⟩ := (Set.ncard_pos (Set.toFinite _)).mp (by rw [huniq k hki]; decide)
      exact ⟨⟨w, hwW⟩, Subtype.ext
        ((barycentricPiP_eq_iff_mem_closedNeighborSet hp hq hpq ⟨w, hsub hwW⟩ k).mpr hwN)⟩
  refine ⟨huniq_miss, i, hsub, hi, ?_, hbij⟩
  refine ⟨fun x hxW ↦ ?_, fun x₁ hx₁ x₂ hx₂ heq ↦ ?_, fun y hy ↦ ?_⟩
  · dsimp only
    split_ifs with hx'
    · refine ⟨(barycentricPiP hp hq hpq ⟨x, hx'⟩).2, fun h ↦ Set.disjoint_left.mp hi ?_ hxW⟩
      exact (barycentricPiP_eq_iff_mem_closedNeighborSet hp hq hpq ⟨x, hx'⟩ i).mp h
    · exact absurd (hsub hxW) hx'
  · dsimp only at heq
    split_ifs at heq with hx₁' hx₂'
    · exact congrArg Subtype.val (hbij.1 (a₁ := ⟨x₁, hx₁⟩) (a₂ := ⟨x₂, hx₂⟩) (Subtype.ext heq))
    · exact absurd (hsub hx₂) hx₂'
    · exact absurd (hsub hx₁) hx₁'
    · exact absurd (hsub hx₁) hx₁'
  · obtain ⟨⟨w, hwW⟩, hfw⟩ := hbij.2 ⟨y, hy⟩
    refine ⟨w, hwW, ?_⟩
    dsimp only
    split_ifs with hw'
    · exact congrArg Subtype.val hfw
    · exact absurd (hsub hwW) hw'

/-- Explicit `9`-element metric basis
`{p_1, u_2^1, u_3^1, u_4^2, u_5^2, u_6^3, u_7^3, u_8^4, u_9^4}` (0-indexed in Lean) of
`BS(Γ(ℤ/55ℤ))`. -/
def W_b_z55 : Finset (Ring.nonZeroZeroDivisors (ZMod (5 * 11)) ⊕
    (SimpleGraph.zeroDivisorGraph (ZMod (5 * 11))).edgeSet) :=
  {bsPVert (p := 5) (q := 11) (by decide) (by decide) (by decide) 0,
   bsSubdivVert (p := 5) (q := 11) (by decide) (by decide) (by decide) 1 0,
   bsSubdivVert (p := 5) (q := 11) (by decide) (by decide) (by decide) 2 0,
   bsSubdivVert (p := 5) (q := 11) (by decide) (by decide) (by decide) 3 1,
   bsSubdivVert (p := 5) (q := 11) (by decide) (by decide) (by decide) 4 1,
   bsSubdivVert (p := 5) (q := 11) (by decide) (by decide) (by decide) 5 2,
   bsSubdivVert (p := 5) (q := 11) (by decide) (by decide) (by decide) 6 2,
   bsSubdivVert (p := 5) (q := 11) (by decide) (by decide) (by decide) 7 3,
   bsSubdivVert (p := 5) (q := 11) (by decide) (by decide) (by decide) 8 3}

/-- Definitional expansion of `W_b_z55`. -/
theorem W_b_z55_def :
    W_b_z55 =
      {bsPVert (p := 5) (q := 11) (by decide) (by decide) (by decide) 0,
       bsSubdivVert (p := 5) (q := 11) (by decide) (by decide) (by decide) 1 0,
       bsSubdivVert (p := 5) (q := 11) (by decide) (by decide) (by decide) 2 0,
       bsSubdivVert (p := 5) (q := 11) (by decide) (by decide) (by decide) 3 1,
       bsSubdivVert (p := 5) (q := 11) (by decide) (by decide) (by decide) 4 1,
       bsSubdivVert (p := 5) (q := 11) (by decide) (by decide) (by decide) 5 2,
       bsSubdivVert (p := 5) (q := 11) (by decide) (by decide) (by decide) 6 2,
       bsSubdivVert (p := 5) (q := 11) (by decide) (by decide) (by decide) 7 3,
       bsSubdivVert (p := 5) (q := 11) (by decide) (by decide) (by decide) 8 3} := by rfl

private def z55WitnessFn (k : Fin 10) :
    Ring.nonZeroZeroDivisors (ZMod (5 * 11)) ⊕
      (SimpleGraph.zeroDivisorGraph (ZMod (5 * 11))).edgeSet :=
  if k.1 = 0 then bsPVert (p := 5) (q := 11) (by decide) (by decide) (by decide) 0
  else if hk : (k.1 - 1) / 2 < 4 then
    bsSubdivVert (p := 5) (q := 11) (by decide) (by decide) (by decide) k ⟨(k.1 - 1) / 2, hk⟩
  else bsPVert (p := 5) (q := 11) (by decide) (by decide) (by decide) k

/-- Verification of the concrete metric basis `W_b_z55` on `BS(Γ(ℤ/55ℤ))` (`p = 5`, `q = 11`):
`dim(BS(Γ(ℤ/55ℤ))) = 9`, `|W_b_z55| = 9`, `W_b_z55` meets `N[p_k]` once for `k ≠ 9` and misses
`N[p_9]`, meets every row `U^{j+1}` in exactly two vertices, intersects `S_p` in `{p_0}`, and is
a metric basis. -/
theorem ex_barycentric_z55 :
    (SimpleGraph.zeroDivisorGraph (ZMod (5 * 11))).barycentricSubdivision.metricDim = 9 ∧
    W_b_z55.card = 9 ∧
    (∀ k : Fin 10, k ≠ 9 →
      ((SimpleGraph.zeroDivisorGraph (ZMod (5 * 11))).barycentricSubdivision.closedNeighborSet
          (bsPVert (p := 5) (q := 11) (by decide) (by decide) (by decide) k) ∩
        (W_b_z55 : Set _)).ncard = 1) ∧
    Disjoint
      ((SimpleGraph.zeroDivisorGraph (ZMod (5 * 11))).barycentricSubdivision.closedNeighborSet
        (bsPVert (p := 5) (q := 11) (by decide) (by decide) (by decide) 9)) (W_b_z55 : Set _) ∧
    (∀ j : Fin 4,
      (bsRow (p := 5) (q := 11) (by decide) (by decide) (by decide) j ∩
        (W_b_z55 : Set _)).ncard = 2) ∧
    bsSp 5 11 ∩ (W_b_z55 : Set _) =
      {bsPVert (p := 5) (q := 11) (by decide) (by decide) (by decide) 0} ∧
    (SimpleGraph.zeroDivisorGraph (ZMod (5 * 11))).barycentricSubdivision.IsMetricBasis
      (W_b_z55 : Set _) := by
  have hp : Nat.Prime 5 := by decide
  have hq : Nat.Prime 11 := by decide
  have hpq : 5 < 11 := by decide
  let _ : NeZero (5 * 11) := ⟨by decide⟩
  have hdim :
      (SimpleGraph.zeroDivisorGraph (ZMod (5 * 11))).barycentricSubdivision.metricDim = 9 :=
    (ET hp hq hpq).1 (by decide)
  have hf_mem : ∀ k : Fin 10,
      z55WitnessFn k ∈
        (SimpleGraph.zeroDivisorGraph (ZMod (5 * 11))).barycentricSubdivision.closedNeighborSet
          (bsPVert hp hq hpq k) := fun k ↦ by
    dsimp [z55WitnessFn]
    split_ifs with h0 hk
    · have hk0 : k = 0 := Fin.ext h0
      subst hk0
      exact (SimpleGraph.zeroDivisorGraph
        (ZMod (5 * 11))).barycentricSubdivision.self_mem_closedNeighborSet _
    · rw [(remark1 hp hq hpq).1 k]
      exact Set.mem_insert_of_mem _ ⟨⟨(k.1 - 1) / 2, hk⟩, rfl⟩
    · exact (SimpleGraph.zeroDivisorGraph
        (ZMod (5 * 11))).barycentricSubdivision.self_mem_closedNeighborSet _
  have hdisj_N : ∀ {k₁ k₂ : Fin 10}, k₁ ≠ k₂ →
      Disjoint
        ((SimpleGraph.zeroDivisorGraph (ZMod (5 * 11))).barycentricSubdivision.closedNeighborSet
          (bsPVert hp hq hpq k₁))
        ((SimpleGraph.zeroDivisorGraph (ZMod (5 * 11))).barycentricSubdivision.closedNeighborSet
          (bsPVert hp hq hpq k₂)) := fun {k₁ k₂} hne ↦ by
    rw [← Set.disjoint_image_iff (bsZdgIso hp hq hpq).injective,
      closedNeighborSet_bsPVert_image, closedNeighborSet_bsPVert_image]
    exact disjoint_closedNeighborSet_barycentricSubdivision_completeBipartiteGraph_inl_inr hne
  have hf_inj : Function.Injective z55WitnessFn := fun k₁ k₂ heq ↦ by_contra fun hne ↦
    Set.disjoint_left.mp (hdisj_N hne) (hf_mem k₁) (heq ▸ hf_mem k₂)
  have hW_eq : W_b_z55 = (Finset.univ.filter fun k : Fin 10 ↦ k.1 < 9).image z55WitnessFn := by
    ext x
    simp only [W_b_z55, Finset.mem_insert, Finset.mem_singleton, Finset.mem_image,
      Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
      · exact ⟨0, by decide, by simp [z55WitnessFn]⟩
      · exact ⟨1, by decide, by simp [z55WitnessFn]⟩
      · exact ⟨2, by decide, by simp [z55WitnessFn]⟩
      · exact ⟨3, by decide, by simp [z55WitnessFn]⟩
      · exact ⟨4, by decide, by simp [z55WitnessFn]⟩
      · exact ⟨5, by decide, by simp [z55WitnessFn]⟩
      · exact ⟨6, by decide, by simp [z55WitnessFn]⟩
      · exact ⟨7, by decide, by simp [z55WitnessFn]⟩
      · exact ⟨8, by decide, by simp [z55WitnessFn]⟩
    · rintro ⟨k, hklt, rfl⟩
      fin_cases k <;> simp_all [z55WitnessFn]
  have hcard : W_b_z55.card = 9 := by
    rw [hW_eq, Finset.card_image_of_injective _ hf_inj]
    decide
  have hdisj9 : Disjoint
      ((SimpleGraph.zeroDivisorGraph (ZMod (5 * 11))).barycentricSubdivision.closedNeighborSet
        (bsPVert hp hq hpq 9))
      (W_b_z55 : Set _) := by
    rw [Set.disjoint_left]
    intro x hxN hxW
    rw [hW_eq, Finset.coe_image, Set.mem_image] at hxW
    rcases hxW with ⟨k, hk, rfl⟩
    have hklt : k.1 < 9 := (Finset.mem_filter.mp (Finset.mem_coe.mp hk)).2
    exact Set.disjoint_left.mp
      (hdisj_N (show k ≠ 9 from fun h ↦ by have := congrArg Fin.val h; simp_all))
      (hf_mem k) hxN
  have huniq : ∀ k : Fin 10, k ≠ 9 →
      ((SimpleGraph.zeroDivisorGraph (ZMod (5 * 11))).barycentricSubdivision.closedNeighborSet
        (bsPVert hp hq hpq k) ∩ (W_b_z55 : Set _)).ncard = 1 := by
    intro k hk
    have hklt : k.1 < 9 := by have := k.isLt; have : k.1 ≠ 9 := fun h ↦ hk (Fin.ext h); omega
    have heq :
        (SimpleGraph.zeroDivisorGraph (ZMod (5 * 11))).barycentricSubdivision.closedNeighborSet
            (bsPVert hp hq hpq k) ∩ (W_b_z55 : Set _) =
          {z55WitnessFn k} := by
      ext x
      refine ⟨fun ⟨hxN, hxW⟩ ↦ ?_, fun hx ↦ ?_⟩
      · rw [hW_eq, Finset.coe_image, Set.mem_image] at hxW
        rcases hxW with ⟨k', _, rfl⟩
        rw [show k' = k from by_contra fun hne ↦ Set.disjoint_left.mp (hdisj_N hne) (hf_mem k') hxN]
        rfl
      · rw [Set.mem_singleton_iff.mp hx]
        refine ⟨hf_mem k, Finset.mem_coe.mpr ?_⟩
        rw [hW_eq]
        exact Finset.mem_image.mpr ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, hklt⟩, rfl⟩
    rw [heq, Set.ncard_singleton]
  have hrow : ∀ j : Fin 4, (bsRow hp hq hpq j ∩ (W_b_z55 : Set _)).ncard = 2 := by
    intro j
    let k1 : Fin 10 := ⟨2 * j.1 + 1, by omega⟩
    let k2 : Fin 10 := ⟨2 * j.1 + 2, by omega⟩
    have heq_row : bsRow hp hq hpq j ∩ (W_b_z55 : Set _) =
        {bsSubdivVert hp hq hpq k1 j, bsSubdivVert hp hq hpq k2 j} := by
      refine Set.Subset.antisymm (fun z ⟨hzR, hzW⟩ ↦ ?_) (fun z hz ↦ ?_)
      · obtain ⟨i, rfl⟩ := (mem_bsRow_iff hp hq hpq).mp hzR
        simp only [Finset.mem_coe, W_b_z55, Finset.mem_insert, Finset.mem_singleton] at hzW
        rcases hzW with h | h | h | h | h | h | h | h | h
        · exact False.elim (bsPVert_ne_bsSubdivVert hp hq hpq 0 i j h.symm)
        all_goals
          obtain ⟨rfl, rfl⟩ := (bsSubdivVert_inj hp hq hpq).mp h
          simp [k1, k2]
      · fin_cases j <;> rcases Set.mem_insert_iff.mp hz with rfl | hz2 <;>
          try rw [Set.mem_singleton_iff.mp hz2]
        all_goals
          refine ⟨bsSubdivVert_mem_bsRow hp hq hpq _ _, Finset.mem_coe.mpr ?_⟩
          simp [W_b_z55, k1, k2]
    have hne : bsSubdivVert hp hq hpq k1 j ≠ bsSubdivVert hp hq hpq k2 j := fun h ↦ by
      have := congrArg Fin.val ((bsSubdivVert_inj hp hq hpq).mp h).1
      dsimp [k1, k2] at this
      omega
    rw [heq_row, Set.ncard_pair hne]
  have hSp : bsSp 5 11 ∩ (W_b_z55 : Set _) = {bsPVert hp hq hpq 0} := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_singleton_iff, Finset.mem_coe, W_b_z55,
      Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hxSp, rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl⟩
      · rfl
      all_goals
        exfalso
        obtain ⟨k, hk⟩ := (mem_bsSp_iff hp hq hpq).mp hxSp
        exact bsPVert_ne_bsSubdivVert hp hq hpq k _ _ hk.symm
    · rintro rfl
      exact ⟨bsPVert_mem_bsSp hp hq hpq 0, Or.inl rfl⟩
  have hbasis :
      (SimpleGraph.zeroDivisorGraph (ZMod (5 * 11))).barycentricSubdivision.IsMetricBasis
        (W_b_z55 : Set _) := by
    have hncard :
        (W_b_z55 : Set (Ring.nonZeroZeroDivisors (ZMod (5 * 11)) ⊕
          (SimpleGraph.zeroDivisorGraph (ZMod (5 * 11))).edgeSet)).ncard = 11 - 2 := by
      rw [Set.ncard_coe_finset, hcard]
    refine (thm_barycentric_basis hp hq hpq (by decide) hncard).mpr
      ⟨?_, ⟨0, fun j _ ↦ by rw [hrow j]⟩, Or.inr fun j ↦ by rw [hrow j]⟩
    refine ⟨9, ⟨hdisj9, huniq⟩, fun i' ⟨hi', _⟩ ↦ by_contra fun hne ↦ ?_⟩
    have h1 := huniq i' hne
    have h0 := (Set.ncard_eq_zero (Set.toFinite _)).mpr (Set.disjoint_iff_inter_eq_empty.mp hi')
    omega
  exact ⟨hdim, hcard, huniq, hdisj9, hrow, hSp, hbasis⟩

end ProjectionAndWitness

end Papers.arxiv_2609_09896
