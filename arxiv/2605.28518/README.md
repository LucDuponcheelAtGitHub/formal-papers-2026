# Counterexamples to Clique Immersion Conjecture for Direct Products (`arXiv:2605.28518`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Chuanshu Wu and Zijian Deng, *Counterexamples to Clique Immersion Conjecture for Direct Products* (`arXiv:2605.28518`).

## Formalization Notes

**Paper**: Chuanshu Wu and Zijian Deng, *Counterexamples to Clique Immersion Conjecture for Direct Products*, `arXiv:2605.28518` (https://arxiv.org/abs/2605.28518).

None.

## Source & Attribution

- **Title**: *Counterexamples to Clique Immersion Conjecture for Direct Products*
- **Author(s)**: Chuanshu Wu, Zijian Deng
- **Copyright**: Copyright © 2026 Chuanshu Wu, Zijian Deng (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2605.28518 (`arXiv:2605.28518v2`); arXiv math.CO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, intermediate structural claims, counting formulas, and main results of `arXiv:2605.28518` are formalized unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero external axiomatized theorems.

Graphs are modeled directly on Mathlib's `SimpleGraph`, reusing weak and strong graph immersions (`SimpleGraph.IsImmersion`, `SimpleGraph.HasImmersion`, `SimpleGraph.HasCliqueImmersion`, `SimpleGraph.HasStrongCliqueImmersion`), graph bipartitions (`SimpleGraph.IsBipartite`, `SimpleGraph.IsBipartiteWith`), and the direct (tensor) product (`SimpleGraph.tensorProd`). All paper-specific declarations reside in `namespace Papers.arxiv_2605_28518`.

## Section-to-Module Mapping

| Paper Section | Module | Key Declarations |
|:--- |:--- |:--- |
| Section 1: Introduction & Direct-Product Conjecture | `Papers/arxiv_2605_28518/BipartiteSubdivision.lean` | `immersionNum`, `isImmersion_top_degree_ge`, `isImmersion_top_connectedComponentMk_eq`, `immersionNum_le_maxDegree_add_one`, `DirectProductCliqueImmersionConjecture`, `directProductCliqueImmersionConjecture_iff`, `directProductCliqueImmersionConjecture_iff_int` |
| Section 2 (Part 1): Construction & Properties of $B_t^{(p,q)}$ | `Papers/arxiv_2605_28518/BipartiteSubdivision.lean` | `subdivideEdgeSet`, `bipartiteSubdividedClique`, `card_bipartiteSubdividedVert`, `card_edgeFinset_bipartiteSubdividedClique`, `degree_bipartiteSubdividedClique_inl`, `degree_bipartiteSubdividedClique_inr`, `maxDegree_bipartiteSubdividedClique`, `isBipartiteWith_bipartiteSubdividedClique`, `ncard_partLeft`, `ncard_partRight`, `connected_bipartiteSubdividedClique`, `hasStrongCliqueImmersion_bipartiteSubdividedClique`, `immersionNum_bipartiteSubdividedClique` |
| Section 2 (Part 2) & Abstract: Direct Product $B_t^{(p,q)} \times B_r^{(s,u)}$, Main Proposition & Disproof | `Papers/arxiv_2605_28518/DirectProductCounterexample.lean` | `card_connectedComponent_bipartiteSubdividedClique_tensorProd`, `productParity`, `reachable_bipartiteSubdividedClique_tensorProd_iff`, `connectedComponent_supp_eq_or`, `mem_branchProdSet_iff_degree_ge`, `ncard_samePartBranchSet`, `ncard_diffPartBranchSet`, `gap_same_part_eq`, `gap_diff_part_eq`, `max_branch_count_lt`, `not_hasCliqueImmersion_bipartiteSubdividedClique_tensorProd`, `immersionNum_bipartiteSubdividedClique_tensorProd_lt`, `not_directProductCliqueImmersionConjecture`, `exists_connected_bipartite_counterexample_of_ge_four`, `smallest_counterexample_bipartiteSubdividedClique_two_two` |
| Paper Umbrella | `Papers/arxiv_2605_28518.lean` | Re-exports `BipartiteSubdivision` and `DirectProductCounterexample` |
