module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christian Rosenke, Mark Scheibner,
   "Fanciful Figurines flip Free Flood-It -- Polynomial-Time Miniature Painting on Co-gem-free
   Graphs", arXiv:2602.00690 (v1), https://arxiv.org/abs/2602.00690. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_00690.HardnessCoComp
public import Papers.arxiv_2602_00690.HardnessGrids
public import Papers.arxiv_2602_00690.HardnessSplit
public import Papers.arxiv_2602_00690.HardnessTrees

/-!
# Corollary 7: `NP`-Completeness of Miniature Painting (`arXiv:2602.00690v1`)

This module aggregates the five `NP`-completeness results stated in Corollary 7
(`cor:painting_hardness`) of Rosenke and Scheibner (`arXiv:2602.00690v1`): **Miniature Painting** is
`NP`-complete when restricted to:

1. split graphs (`npComplete_miniaturePainting_split`),
2. co-comparability graphs (`npComplete_miniaturePainting_coComparability`),
3. asteroidal-triple-free (AT-free) graphs (`npComplete_miniaturePainting_atFree`),
4. trees with at most `3` colors (`npComplete_miniaturePainting_trees_threeColors`), and
5. grid graphs with at most `3` colors
   (`npComplete_miniaturePainting_grids_threeColors`).

## Main results

* `cor_painting_hardness`: full bundled statement of Corollary 7 across all five graph classes.
-/

public section

namespace Papers.arxiv_2602_00690

open SimpleGraph Cslib.Complexity

/-- **Corollary 7 (`cor:painting_hardness`)**: **Miniature Painting** is `NP`-complete on split
graphs, co-comparability graphs, AT-free graphs, trees with at most `3` colors, and grid graphs
with at most `3` colors. -/
theorem cor_painting_hardness :
    NPComplete encPaintingDecisionInstance
        (MiniaturePaintingLang (fun inst ↦ inst.graph.induced.IsSplit)) ∧
    NPComplete encPaintingDecisionInstance
        (MiniaturePaintingLang (fun inst ↦ IsCoComparabilityGraph inst.graph.induced)) ∧
    NPComplete encPaintingDecisionInstance
        (MiniaturePaintingLang (fun inst ↦ IsATFree inst.graph.induced)) ∧
    NPComplete encPaintingDecisionInstance
        (MiniaturePaintingLang (fun inst ↦ inst.graph.induced.IsTree ∧ AtMostThreeColors inst)) ∧
    NPComplete encPaintingDecisionInstance
        (MiniaturePaintingLang (fun inst ↦ IsGridGraph inst.graph.induced ∧
          AtMostThreeColors inst)) :=
  ⟨npComplete_miniaturePainting_split,
   npComplete_miniaturePainting_coComparability,
   npComplete_miniaturePainting_atFree,
   npComplete_miniaturePainting_trees_threeColors,
   npComplete_miniaturePainting_grids_threeColors⟩

end Papers.arxiv_2602_00690
