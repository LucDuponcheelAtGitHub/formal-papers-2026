# The Critical Probability for Percolation on Finite Graphs (`arXiv:2608.19145`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Micha Christoph**, **Patryk Morawski**, and **Yuval Wigderson**, *"The critical probability for percolation on finite graphs"* (`arXiv:2608.19145`), inside `namespace Papers.arxiv_2608_19145`.

## Formalization Notes

- **`[Nonempty V]` convention in supercritical spectral theorems (`main_lambda_supercritical`, `main_large_lambda_supercritical`, and bundled `main_lambda`, `main_large_lambda`)**: The supercritical parts of Theorems 1.3 (`thm:main lambda`) and 1.4 (`thm:main large lambda`) include the implicit `[Nonempty V]` typeclass hypothesis on the finite vertex type `V`. On an empty graph (`|V| = 0`), $\lambda(G) = 0$ and there are no connected components; `[Nonempty V]` makes explicit the paper's convention that graphs in the supercritical statements are nonempty so that a connected component exists.
- **`MainResults.krivelevichSamotij_implies_avg_degree_ge_d0` and Conjecture 5.3 (`conj:long cycle`)**: The open Krivelevich–Samotij long-cycle conjecture (`SimpleGraph.KrivelevichSamotijLongCycleConjecture` in `PaperLib.Probability.Percolation.LongCycleConjecture`) asserts the existence of a cycle of length at least $\gamma d(G)$ when $d(G) \ge d_0$. `krivelevichSamotij_implies_avg_degree_ge_d0` records the specialization of `hconj` to a connected component of order at least $\gamma d(G)$ via `hconj.eventually_exists_component_card_ge`; this weaker component-order conclusion is already proved unconditionally for all $d(G) > 0$ (without `hconj`) by `AvgDegree.main_avg_degree`.

All compiled definitions, propositions, lemmas, and theorems in Micha Christoph, Patryk Morawski, and Yuval Wigderson, *"The critical probability for percolation on finite graphs"* (`arXiv:2608.19145`, `alternative.tex`), are formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *The critical probability for percolation on finite graphs*
- **Author(s)**: Micha Christoph, Patryk Morawski, Yuval Wigderson
- **Copyright**: Copyright © 2026 Micha Christoph, Patryk Morawski, Yuval Wigderson (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2608.19145 (`arXiv:2608.19145v1`); arXiv math.CO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, constructions, intermediate lemmas, propositions, and main theorems in this formalization are proved under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero external megatheorems and no axiomatized conjectures.

Homogeneous bond percolation ($G_\omega^{\mathrm{bond}}$ and $\mathbb{P}_{G, p}^{\mathrm{bond}}$), product Bernoulli measures, graph spectral radii (`SimpleGraph.adjSpectralRadius`), Perron–Frobenius eigenvectors, average degrees (`SimpleGraph.averageDegree`), and the open Krivelevich–Samotij long-cycle conjecture (`SimpleGraph.KrivelevichSamotijLongCycleConjecture`) use shared upstream carriers from Mathlib, `TauCeti`, and `PaperLib`:

- `PaperLib.Probability.Percolation.GraphPercolation`
- `PaperLib.Probability.Percolation.BernoulliProduct`
- `PaperLib.Probability.Percolation.CorrelationInequality`
- `PaperLib.Probability.Percolation.LongCycleConjecture`
- `PaperLib.Probability.Concentration.MultiplicativeChernoff`
- `PaperLib.Combinatorics.SpectralGraph.SpectralRadius`
- `PaperLib.Combinatorics.SpectralGraph.MultipartiteSpectrum`
- `PaperLib.Combinatorics.SpectralGraph.Nosal`
- `PaperLib.Combinatorics.SimpleGraph.MaxAverageDegree`
- `PaperLib.Combinatorics.SimpleGraph.Energy` and `PaperLib.Combinatorics.SimpleGraph.Energetic`

In `MainResults.lean`, `krivelevichSamotij_implies_avg_degree_ge_d0` takes `SimpleGraph.KrivelevichSamotijLongCycleConjecture` explicitly as a `Prop` hypothesis under standard Lean axioms, matching `conj:long cycle` in `alternative.tex`.

## Module Map

| Module | Contents & Source Correspondence (`arXiv:2608.19145`) |
|:--- |:--- |
| `PaperLib/Probability/Percolation/LongCycleConjecture.lean` | Paper-independent `SimpleGraph.HasCycleOfLengthGe` predicate, `SimpleGraph.KrivelevichSamotijLongCycleConjecture` (`Prop`), isomorphism invariance, universe transfer, component-order corollary, and unconditional base/sharpness results on trees, cycles, and complete graphs. |
| `Papers/arxiv-2608.19145/ExplorationConcentration.lean` | Filtered exponential supermartingale tail bounds for bounded sequential Bernoulli queries (`tail_bound_more_yes`, `tail_bound_more_no`, `exploration_tail_bounds`, `lemma:tail_bounds`) and `bernoulliHomMeasure` specializations. |
| `Papers/arxiv-2608.19145/SpectralWeights.lean` | Vertex weight sums and deletion bounds; Rayleigh-quotient attainment and $\ell_\infty$-normalized Perron–Frobenius eigenvector (`exists_linf_unit_nonneg_eigenvector_adjSpectralRadius`, `prop:perron_frobenius`); small-set weight expansion (`small_sets_expand_weight`, `lemma:small_sets_expand`); spectral-radius stability (`adjSpectralRadius_induce_compl_ge`, `lemma:spectral_radius_stability`); and walk-count subcritical weights (`exists_subcritical_weight_vector`, `lemma:weight_subcritical`). |
| `Papers/arxiv-2608.19145/DeferredIteration.lean` | Finite percolation clusters `clusterFinset`, touching-edge boundary characterization `clusterFinset_eq_iff`, conditional product-measure factorization via `splitSetMeasurableEquiv`, and the $\alpha^T + T \beta$ deferred-decision iteration tail bound (`iterRun_nowin_measureReal_le`). |
| `Papers/arxiv-2608.19145/ExplorationProcess.lean` | Sequential breadth-first edge exploration process (`ExploreState`, `exploreInit`, `exploreStep`, `exploreRun`, `definition:exploration_process`), exposed-edge invariant and exact cluster-distribution coupling (`observation_exposed_edges`, `explore_cluster_measureReal_eq`, `Observation`), and all three component tail inequalities (`subcritical_cluster_weight_tail`, `supercritical_cluster_weight_tail`, `cluster_degree_sum_tail`, `component_of_a_vertex`, `lemma:component_of_a_vertex`). |
| `Papers/arxiv-2608.19145/LargeSpectralRadius.lean` | Large spectral radius regime $\lambda(G) \ge K \sqrt{\Delta(G)}$ (`thm:main large lambda`): supercritical phase `main_large_lambda_supercritical` (both large-$K$ iteration and single-step small-$K$ regimes), uniform and general subcritical phases `main_large_lambda_subcritical_uniform` and `main_large_lambda_subcritical`, and bundled `main_large_lambda`. |
| `Papers/arxiv-2608.19145/SubcriticalLambda.lean` | Global path-counting and Markov inequality proof of the subcritical phase for arbitrary finite graphs (`main_lambda_subcritical`, `thm:main lambda` Part II), plus the $O(\log |V|)$ subcritical bound for $d$-regular graphs (`regular_graphs_subcritical`, `thm:regular graphs` Part II). |
| `Papers/arxiv-2608.19145/AvgDegree.lean` | Harris-monotonicity (`bondMeasure_real_exists_component_ncard_ge_mono`) and split dense/sparse proof of the supercritical phase transition at $1 / d(G)$ (`main_avg_degree`, `thm:main avg degree`). |
| `Papers/arxiv-2608.19145/MainResults.lean` | Supercritical and bundled phase transitions `main_lambda_supercritical` / `main_lambda` (`thm:main lambda`) and `regular_graphs_supercritical` / `regular_graphs` (`thm:regular graphs`), spectral regularity equality `adjSpectralRadius_eq_averageDegree_iff_isRegular` (Sec. 1.1), conditional `krivelevichSamotij_implies_avg_degree_ge_d0` (`conj:long cycle`), and extremal witnesses (`completeBipartiteGraph_spectral_ratio`, `star_deletion_sharpness`, `completeGraph_large_lambda_witness`, `completeBipartiteGraph_cube_spectral_eval`). |
| `Papers/arxiv-2608.19145.lean` | Top-level public umbrella re-exporting all formalization modules. |
