module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergey Ivanov, "The Class
   Edge-Reconstruction Number of a Maximal Planar Graph Is One or Two", arXiv:2609.02389 (v1),
   https://arxiv.org/abs/2609.02389. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_02389.CubicCase
public import Papers.arxiv_2609_02389.HighDegree
public import Papers.arxiv_2609_02389.Sharpness

/-!
# Main Theorem and Exact Value Set for Class Edge-Reconstruction of Maximal Planar Graphs

This module assembles the main theorem and its exact value-set corollary of Sergey Ivanov, *The
Class Edge-Reconstruction Number of a Maximal Planar
Graph Is One or Two* (`arXiv:2609.02389v1`, under standard Lean axioms):

* **Universal two-card identification (`exists_subdeck_card_le_two_identifiesWithinM`,
  `cernM_le_two`)**: every finite simple maximal planar graph `G` admits a selected subdeck of size
  at most `2` (and at least `1`) that identifies `G` among maximal planar graphs, proved by
  splitting on whether `G` has order at most `5`, contains a cubic vertex
  (`exists_subdeck_card_le_two_of_exists_vdeg_eq_three`), or has minimum degree at least `4`
  (`exists_subdeck_card_le_two_of_four_le_vdeg`).
* **Main theorem (`main_theorem`)**: every finite simple maximal planar graph is identified among
  maximal planar graphs from at most two selected edge cards, and some finite simple maximal planar
  graphs require two cards (witnessed by `SimpleGraph.octahedronGraph`).
* **Exact value-set corollary (`cernM_eq_one_or_eq_two`, `cernM_mem_pair`,
  `cernM_values_and_maximum`)**: for every finite simple maximal planar graph `G`,
  `cernM G ∈ ({1, 2} : Set ℕ)`, both values `1` and `2` are attained within the class of maximal
  planar graphs (`triangularDipyramidGraph`, `insertedBipyramidGraph m` for `4 ≤ m`, and
  `octahedronGraph`), and `2` is the sharp class-wide maximum.

## Main declarations

* `Papers.arxiv_2609_02389.exists_subdeck_card_le_two_identifiesWithinM`
* `Papers.arxiv_2609_02389.cernM_le_two`
* `Papers.arxiv_2609_02389.one_le_cernM_of_isMaximalPlanarGraph`
* `Papers.arxiv_2609_02389.cernM_eq_one_or_eq_two`
* `Papers.arxiv_2609_02389.cernM_mem_pair`
* `Papers.arxiv_2609_02389.main_theorem`
* `Papers.arxiv_2609_02389.cernM_values_and_maximum`

## Source correspondence

Formalizes  and  (Section 2) and their assembly proof in
 of
`maximal_planar_edge_reconstruction_v2.tex` (`arXiv:2609.02389v1`).

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2609_02389

open SimpleGraph

universe u

section MainResults

variable {V : Type u}

/-- Every finite simple maximal planar graph admits a selected subdeck of size at most `2` that
identifies it within the class of maximal planar graphs. -/
theorem exists_subdeck_card_le_two_identifiesWithinM [Finite V] {G : SimpleGraph V}
    (hG : G.IsMaximalPlanarGraph) :
    ∃ S : Multiset UnlabeledGraph, S.card ≤ 2 ∧ IdentifiesWithinM G S := by
  by_cases h5 : Nat.card V ≤ 5
  · obtain ⟨X, _, hSid⟩ := cernM_eq_one_iff.mp (cernM_eq_one_of_card_le_five hG h5)
    exact ⟨{X}, by simp, hSid⟩
  · have h4V : 4 ≤ Nat.card V := by omega
    by_cases hcub : ∃ v : V, vdeg G v = 3
    · exact exists_subdeck_card_le_two_of_exists_vdeg_eq_three hG hcub
    · push Not at hcub
      refine exists_subdeck_card_le_two_of_four_le_vdeg hG fun v ↦ ?_
      have h3 : 3 ≤ vdeg G v := by
        have hnc := three_le_ncard_neighborSet_of_isMaximalPlanarGraph h4V hG v
        rwa [vdeg_def, Nat.card_coe_set_eq]
      have hne3 : vdeg G v ≠ 3 := hcub v
      omega

/-- Every finite simple maximal planar graph has class edge-reconstruction number at most `2`. -/
theorem cernM_le_two [Finite V] {G : SimpleGraph V} (hG : G.IsMaximalPlanarGraph) :
    cernM G ≤ 2 :=
  cernM_le_two_of_exists_subdeck (exists_subdeck_card_le_two_identifiesWithinM hG)

/-- Every finite simple maximal planar graph has class edge-reconstruction number at least `1`
(ruling out the `sInf ∅ = 0` junk value unconditionally). -/
theorem one_le_cernM_of_isMaximalPlanarGraph [Finite V] {G : SimpleGraph V}
    (hG : G.IsMaximalPlanarGraph) : 1 ≤ cernM G := by
  obtain ⟨S, _, hSid⟩ := exists_subdeck_card_le_two_identifiesWithinM hG
  exact one_le_cernM ⟨S, hSid⟩

/-- For every finite simple maximal planar graph `G`, `cernM G` is either `1` or `2`. -/
theorem cernM_eq_one_or_eq_two [Finite V] {G : SimpleGraph V}
    (hG : G.IsMaximalPlanarGraph) : cernM G = 1 ∨ cernM G = 2 := by
  have h1 := one_le_cernM_of_isMaximalPlanarGraph hG
  have h2 := cernM_le_two hG
  omega

/-- Set-membership form of : for every finite simple maximal planar graph `G`,
`cernM G ∈ ({1, 2} : Set ℕ)`. -/
theorem cernM_mem_pair [Finite V] {G : SimpleGraph V}
    (hG : G.IsMaximalPlanarGraph) : cernM G ∈ ({1, 2} : Set ℕ) := by
  simpa [Set.mem_insert_iff, Set.mem_singleton_iff] using cernM_eq_one_or_eq_two hG

/-- **Main theorem**: every finite simple maximal planar graph can be
identified among maximal planar graphs from at most two selected edge cards, and there exists a
finite simple maximal planar graph requiring two cards (no subdeck of size at most `1` identifies
it within maximal planar graphs). -/
theorem main_theorem :
    (∀ {W : Type u} [Finite W] (G : SimpleGraph W), G.IsMaximalPlanarGraph →
      ∃ S : Multiset UnlabeledGraph, S.card ≤ 2 ∧ IdentifiesWithinM G S) ∧
    (∃ (n : ℕ) (G : SimpleGraph (Fin n)), G.IsMaximalPlanarGraph ∧
      (∃ S : Multiset UnlabeledGraph, S.card = 2 ∧ IdentifiesWithinM G S) ∧
      ¬ ∃ S : Multiset UnlabeledGraph, S.card ≤ 1 ∧ IdentifiesWithinM G S) := by
  refine ⟨fun G hG ↦ exists_subdeck_card_le_two_identifiesWithinM hG,
    6, SimpleGraph.octahedronGraph, isMaximalPlanarGraph_octahedronGraph, ?_, ?_⟩
  · obtain ⟨S, hcard, hSid⟩ :=
      exists_subdeck_of_pos_cernM (G := SimpleGraph.octahedronGraph)
        (by rw [cernM_octahedronGraph]; decide)
    exact ⟨S, hcard.trans cernM_octahedronGraph, hSid⟩
  · rintro ⟨S, hle1, hSid⟩
    have hle := (cernM_le_of_identifiesWithinM hSid).trans hle1
    rw [cernM_octahedronGraph] at hle
    omega

/-- **Exact values and sharp maximum**: for every finite simple maximal
planar graph `G`, `cernM G ∈ ({1, 2} : Set ℕ)`; both values `1` and `2` occur on maximal planar
graphs; and `2` is the maximum value attained across the class of maximal planar graphs. -/
theorem cernM_values_and_maximum :
    (∀ {W : Type u} [Finite W] (G : SimpleGraph W), G.IsMaximalPlanarGraph →
      cernM G ∈ ({1, 2} : Set ℕ)) ∧
    (∃ (n : ℕ) (G : SimpleGraph (Fin n)), G.IsMaximalPlanarGraph ∧ cernM G = 1) ∧
    (∃ (n : ℕ) (G : SimpleGraph (Fin n)), G.IsMaximalPlanarGraph ∧ cernM G = 2) ∧
    IsGreatest
      {k : ℕ | ∃ (n : ℕ) (G : SimpleGraph (Fin n)), G.IsMaximalPlanarGraph ∧ cernM G = k} 2 := by
  refine ⟨fun G hG ↦ cernM_mem_pair hG,
    ⟨5, SimpleGraph.triangularDipyramidGraph,
      SimpleGraph.isMaximalPlanarGraph_triangularDipyramidGraph,
      cernM_triangularDipyramidGraph⟩,
    ⟨6, SimpleGraph.octahedronGraph, isMaximalPlanarGraph_octahedronGraph,
      cernM_octahedronGraph⟩,
    ⟨⟨6, SimpleGraph.octahedronGraph, isMaximalPlanarGraph_octahedronGraph,
      cernM_octahedronGraph⟩, ?_⟩⟩
  rintro k ⟨n, G, hG, rfl⟩
  exact cernM_le_two hG

end MainResults

end Papers.arxiv_2609_02389
