# Exact three-component covers in 2-coloured random bipartite graphs (`arXiv:2609.17567`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Exact three-component covers in 2-coloured random bipartite graphs*
- **Author(s)**: Xiao-Chuan Liu, Xu Yang
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2609.17567 (`arXiv:2609.17567v1`); arXiv math.CO (2026)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization proves the main result of `arXiv:2609.17567` (`three_component_bipartite`) and every lemma, proposition, corollary, and case in the compiled source (`3cps725.tex`), stated on `SimpleGraph.bipartiteRandom (Fin n) (Fin n) (p n)` (`G(n, n, p)`), `SimpleGraph.EdgeLabeling Bool`, and `SimpleGraph.ConnectedComponent`. All declarations are verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero additional axioms or sorrys.

## Main Theorem & Module Structure

- `Papers/arxiv_2609_17567.lean`: top-level import module re-exporting all sections of the formalization inside `namespace Papers.arxiv_2609_17567`.
- `Papers/arxiv_2609_17567/MonochromaticCover.lean` (Section 2 & Section 3):
  - `MonochromaticComponent`, `HasMonochromaticCover`, `hasMonochromaticCover_three_iff`, `exists_monochromaticComponent_of_connected_subgraph`
  - `completeGraph_twoColour_connected` (`lem:complete-graph-two-colour`) and `exists_monochromaticComponent_superset_of_pairwise_reachable`
  - `leftSide`, `rightSide`, boundary edge-colour dichotomies, `hasMonochromaticCover_compRight_not_iff`, `swapBipartiteGraph`, `swapEdgeLabeling`, and `hasMonochromaticCover_swap_iff`
- `Papers/arxiv_2609_17567/DegreeAndCodegree.lean` (Section 2):
  - `degree_codegree` (`degree_codegree`)
- `Papers/arxiv_2609_17567/UniformLognExpansion.lean` (Section 2):
  - `lognExpandRate`, `tendsto_lognExpandRate_atTop`, `logn_expanding_rate`, `logn_expanding` (`logn_expanding`), `union_codegree_lower_bound_of_lognExpanding_inl`, `union_codegree_lower_bound_of_lognExpanding_inr`
- `Papers/arxiv_2609_17567/CrossingsAndComponents.lean` (Section 3):
  - `crossEdgeSet`, `crossEdgeCount`, `inducedBipartiteGraph`, `no_large_crossings` (`no_large_crossings`), `big_component` (`big_component`)
- `Papers/arxiv_2609_17567/SmallComplementAndExtremal.lean` (Section 3):
  - `exists_monochromaticComponent_of_dense_bipartite`, `exists_three_cover_of_subset` (Case 1.1), `exists_three_cover_of_small_complement` (Case 1), `exists_three_cover_of_one_large_complement` (Case 2), and `exists_balanced_large_component`
- `Papers/arxiv_2609_17567/AlternatingExpansion.lean` (Section 3):
  - `exists_three_cover_of_both_large_complements` (Case 3, including the Claim and Subcases 3.1, 3.2, 3.3.1, and 3.3.2)
- `Papers/arxiv_2609_17567/ThreeComponentCover.lean` (Section 1 & Section 3):
  - `hasMonochromaticCover_three_of_pseudorandom` and `three_component_bipartite` (`thm:three-component-bipartite`)
