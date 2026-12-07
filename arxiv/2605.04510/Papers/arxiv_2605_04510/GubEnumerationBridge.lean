module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leonard Boussioux, Alexandre Jacquillat,
   Ryne Reger, Jacob Wachspress, "Predictive and Prescriptive AI toward Optimizing Wildfire
   Suppression", arXiv:2605.04510 (v2), https://arxiv.org/abs/2605.04510v2. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Papers.arxiv_2605_04510.CutSeparation
public import Papers.arxiv_2605_04510.GubCutPool

import Mathlib.Tactic.Linarith

/-!
# Bridge from Minimal GUB Enumeration to the Robust Cut Pool

This module connects the finite minimal GUB cover enumeration procedure `enumerateMinimalGubCuts`
(from `CutSeparation.lean`) to the explicit finite pool `gubCutPool` of `RobustCut G J` cuts
(from `GubCutPool.lean`), showing that every enumerated violated tuple yields a member of
`gubCutPool` that is strictly violated by `(z, y)`.

## Main declarations

- `Papers.arxiv_2605_04510.mem_gubCutPool_of_mem_enumerateMinimalGubCuts`

## Source correspondence

Corresponds to Section 5.2 (Proposition 2, Theorem 1) and Electronic Companion Section B.5
(Algorithm 6) of `main.tex` (`arXiv:2605.04510v2`).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2605_04510

open Finset TauCeti

/-- Every minimal GUB cover tuple returned by `enumerateMinimalGubCuts` maps via
`gubCoverRobustCut` into `gubCutPool T J` and is strictly violated by `(z, y)`. -/
theorem mem_gubCutPool_of_mem_enumerateMinimalGubCuts {T J : ℕ} {G : Type*} [Fintype G]
    [DecidableEq G] (crews : Fin J → CrewSpec T G) (fires : G → FireSpec T J)
    (z : ∀ j : Fin J, CrewRoute (crews j) → ℝ) (y : ∀ g : G, FirePlan (fires g) → ℝ)
    (hz_sum : ∀ j : Fin J, ∑ p : CrewRoute (crews j), z j p = 1)
    (hz_nonneg : ∀ (j : Fin J) (p : CrewRoute (crews j)), 0 ≤ z j p)
    {t : ℕ} {G_u : Finset G} {J_u : Finset (Fin J)} {D : G → ℕ}
    (hmem : (t, G_u, J_u, D) ∈ enumerateMinimalGubCuts crews fires z y) :
    let u := gubCoverRobustCut T J t G_u J_u D
    u ∈ gubCutPool T J ∧ u.rhs < u.eval crews fires z y := by
  classical
  obtain ⟨⟨ht1, ht2⟩, hGu_ne, -, hcov, -, hviol⟩ :=
    mem_enumerateMinimalGubCuts_spec crews fires z y hz_sum hz_nonneg hmem
  rw [enumerateMinimalGubCuts_def] at hmem
  simp only [Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_powerset, Finset.subset_univ,
    true_and, Finset.mem_image, Finset.mem_filter, Fintype.mem_piFinset, Prod.mk.injEq] at hmem
  rcases hmem with ⟨t', -, G_u', D', ⟨hD, -⟩, rfl, rfl, rfl, rfl⟩
  have hDin : ∀ g ∈ G_u', D' g ≤ J := fun g hg ↦ by
    have hgD := hD g
    simp only [hg, ↓reduceIte, mem_activeFireDemands] at hgD
    omega
  have hDout : ∀ g ∉ G_u', D' g = 0 := fun g hg ↦ by
    have hgD := hD g
    simp only [hg, ↓reduceIte, Finset.mem_singleton] at hgD
    exact hgD
  dsimp only
  refine ⟨gubCoverRobustCut_mem_gubCutPool ht1 ht2 G_u' _ D' hDin hDout hcov, ?_⟩
  rw [gubCoverRobustCut_rhs, gubCoverRobustCut_eval crews fires t' G_u' _ D' hGu_ne z y]
  exact hviol

end Papers.arxiv_2605_04510
