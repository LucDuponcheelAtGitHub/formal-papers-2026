# Variance of Random Greedy Independent Sets in Triangle-Free Graphs

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Mubin Shaikh, *"Variance of random greedy independent sets in triangle-free
graphs"*, `arXiv:2609.14826v1` (September 13, 2026).

## Formalization Notes

Source: Mubin Shaikh, *Variance of random greedy independent sets in triangle-free graphs*,
`arXiv:2609.14826v1` (September 13, 2026), https://arxiv.org/abs/2609.14826.

None.

## Source & Attribution

- **Title**: *Variance of random greedy independent sets in triangle-free graphs*
- **Author(s)**: Mubin Shaikh
- **Copyright**: Copyright © 2026 Mubin Shaikh (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.14826 (`arXiv:2609.14826v1`, `arXiv:2609.14826`, dated September 13, 2026); arXiv math.PR (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules (`Papers/arxiv_2609_14826.lean` and `Papers/arxiv_2609_14826/*.lean`) and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint `arXiv:2609.14826v1`. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

Every mathematical definition, lemma, proposition, theorem, corollary, proof argument, and
Section 4 identity in `variance-triangle-free-graphs.tex` (`arXiv:2609.14826v1`) is formalized on
canonical `Mathlib` and `PaperLib` simple-graph and probability carriers (`SimpleGraph V`,
`ProbabilityTheory.uniformOn`, `ProbabilityTheory.variance`, `SimpleGraph.CliqueFree`,
`SimpleGraph.IsTree`, `completeBipartiteGraph`, `SimpleGraph.starGraph`) under **standard Lean
axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero external megatheorems and zero
unproved conjecture hypotheses.

### Reusable Foundations (`PaperLib/Combinatorics/SimpleGraph/GreedyIndepSet/`)

- `PaperLib/Combinatorics/SimpleGraph/GreedyIndepSet/Basic.lean`: order-preserving restriction
  of vertex orderings (`SimpleGraph.restrictOrdering`), the random-order greedy independent set
  (`SimpleGraph.randomGreedyIndepSet`), residual subgraphs (`SimpleGraph.residualGraph`), mean
  (`SimpleGraph.greedyIndepMean`), variance (`SimpleGraph.greedyIndepVar`), first-choice
  conditioning, and the law of total variance decomposition.
- `PaperLib/Combinatorics/SimpleGraph/GreedyIndepSet/LowerBound.lean`: second-moment, Chebyshev,
  and Cantelli concentration bounds, existential independent-set lower bounds, Censor-Hillel,
  Haramaty, and Karnin vertex-deletion stability, and induced-subgraph `1`-Lipschitz continuity.

### Paper Modules (`Papers/arxiv_2609_14826/`)

All paper-specific declarations reside inside `namespace Papers.arxiv_2609_14826` and are
exported through `Papers/arxiv_2609_14826.lean`:

- `Papers/arxiv_2609_14826/Defs.lean`: Section 2 setup (`firstChoiceMean`, `firstChoiceBias`,
  `coeffSeq`), Equation (2) (`greedyIndepMean_eq_avg_firstChoiceMean`,
  `sum_firstChoiceBias_eq_zero`), Lemma 1 (`expected_symmDiff_erase_le_one`,
  `integral_card_symmDiff_erase_le_one`, `abs_greedyIndepMean_sub_erase_le_one`,
  `abs_greedyIndepMean_induce_sub_le`), Equation (5) (`abs_firstChoiceBias_le_degree`), and
  Equation (11) (`greedyIndepVar_eq_avg_add_bias_sq`).
- `Papers/arxiv_2609_14826/CenteredEstimate.lean`: Lemma 2 (`firstChoiceBias_of_subsingleton`,
  `firstChoiceBias_abs_le_coeffSeq_mul_degree`, `variance_firstChoiceMean_eq`,
  `avg_firstChoiceBias_sq_le`, `variance_firstChoiceMean_le`), proved via Equation (7)
  (`mul_firstChoiceBias_eq_sum_neighbor_add_sum_residual`) and Equation (8)
  (`sum_degree_residualGraph_eq`).
- `Papers/arxiv_2609_14826/EdgeLoss.lean`: Lemma 3
  (`avg_card_edgeFinset_residualGraph_add_avg_degree_sq_of_cliqueFree`), Proposition 4
  (`greedyIndepVar_le_card_edgeFinset`), and the general Section 4 triangle-corrected edge-loss
  identity (`avg_card_edgeFinset_residualGraph_add_avg_degree_sq`).
- `Papers/arxiv_2609_14826/CompleteBipartite.lean`: exact greedy independent set distribution,
  mean, variance (`greedyIndepVar_completeBipartiteGraph`), edge count, and equality criterion
  (`greedyIndepVar_completeBipartite_eq_iff`) on `completeBipartiteGraph A B`, together with star
  graph formulas (`greedyIndepVar_starGraph`, `greedyIndepVar_div_edgeFinset_starGraph`).
- `Papers/arxiv_2609_14826/MainTheorems.lean`: structural classification of triangle-free graphs
  with edgeless residual subgraphs (`exists_iso_completeBipartite_of_residualGraph_eq_bot`),
  Theorem 1 (`greedyIndepVar_le_of_cliqueFree`, `greedyIndepVar_eq_iff_of_cliqueFree`,
  `greedyIndepVar_eq_iff_bot_or_exists_starGraph`), the average-degree density bound
  (`variance_card_div_card_le_avgDegree`), Corollary 2 (`greedyIndepVar_le_of_isTree`,
  `greedyIndepVar_eq_iff_of_isTree`, `greedyIndepVar_eq_iff_exists_starGraph_of_isTree`), and
  Section 4 finite-order improvements and asymptotic baseline sharpness
  (`edgeFinset_sub_main_bound_eq`, `tree_baseline_sub_main_bound_eq`,
  `tendsto_tree_improvement_atTop`, `exists_starGraph_greedyIndepVar_gt_mul_edgeFinset`).
