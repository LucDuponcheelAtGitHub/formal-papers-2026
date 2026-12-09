# Unimodality of Independence Polynomials for Sufficiently Large Forests (`arXiv:2609.20961`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`, `module` system) formalization of the paper *Unimodality of Independence Polynomials for Sufficiently Large Forests* by Ethan X. Fang, Junwei Lu, Eran Nevo, Yuan Yao, and Hailun Zheng (`arXiv:2609.20961`, compiled source `tree_unimodality_edited.tex`).

## Source & Attribution

- **Title**: *Unimodality of Independence Polynomials for Sufficiently Large Forests*
- **Author(s)**: Ethan X. Fang, Junwei Lu, Eran Nevo, Yuan Yao, Hailun Zheng
- **Copyright**: Copyright © 2026 Ethan X. Fang, Junwei Lu, Eran Nevo, Yuan Yao, Hailun Zheng (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.20961 (`arXiv:2609.20961v1`); arXiv math.CO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Formalized Scope**: All mathematical definitions, lemmas, propositions, and theorems in Sections 1 and 3–8 of `tree_unimodality_edited.tex` (Section 2 is an informal proof overview, and Section 9 states open concluding questions without formal claims).
- **Canonical Carriers**: Uses `SimpleGraph`, `SimpleGraph.IsAcyclic`, `SimpleGraph.IsTree`, `SimpleGraph.IsBipartite`, `SimpleGraph.indepNum`, `SimpleGraph.indepFinsets`, `SimpleGraph.indepSetCount`, `SimpleGraph.hardCorePartition`, `SimpleGraph.hardCorePMF`, `SimpleGraph.IsTree.exists_centroid_branch_le_half`, `SimpleGraph.IsRootedForest`, `ProbabilityTheory.abs_measureReal_sum_le_sub_cdf_gaussianReal_le`, `TauCeti.Probability.hasDerivAt_cdf_gaussianReal`, and `IsUnimodalFin`.
- **Entrypoint**: [`Papers/arxiv_2609_20961.lean`](Papers/arxiv_2609_20961/) (all declarations reside in `namespace Papers.arxiv_2609_20961`).

## Module Map & Source Correspondence

| Module | Source Section / Labels | Main Declarations (`Papers.arxiv_2609_20961.*`) |
|:--- |:--- |:--- |
| [`HardCore.lean`](Papers/arxiv_2609_20961/HardCore.lean) | §3 (`eq:measure`, `eq:derivatives`, `eq:absence`) | `fugacityInterval`, `partitionFun`, `hardCoreSizeLaw`, `hardCoreMean`, `hardCoreVar`, `hardCoreOccProb`, `hardCoreAbsentProb`, `hasDerivAt_log_partitionFun`, `hasDerivAt_hardCoreMean`, `continuousOn_hardCoreMean`, `strictMonoOn_hardCoreMean`, `absence_prob_ge` |
| [`GraphSubsets.lean`](Papers/arxiv_2609_20961/GraphSubsets.lean) | §3–§4 setup & forest degree/edge bounds | `indepFinsetsIn`, `deleteVertex`, `deleteClosedNhbd`, `bipartite_card_le_two_mul_indepNum`, `indepSetCount_pos_of_le_indepNum`, `acyclic_card_edgeFinset_le_card`, `acyclic_sum_degree_le_two_mul_card` |
| [`RootMoments.lean`](Papers/arxiv_2609_20961/RootMoments.lean) | §4 (`eq:root-recursion`, `eq:moment-recursion`, `lem:scalar-estimate`, `eq:scalar-p`, `eq:delta-bound`, `eq:gamma-bound`, `prop:root-moments`, `eq:root-moments`) | `rootOdds`, `rootLogRatio`, `rootMeanDiff`, `rootVarDiff`, `exists_scalar_estimate`, `exists_root_moment_bounds` |
| [`FourierBound.lean`](Papers/arxiv_2609_20961/FourierBound.lean) | §5 (`eq:variance-lower`), §6.1 (`lem:fourier`, `eq:fourier`, `eq:cond-modulus`, `eq:inhomogeneous-ratio`) | `exists_acyclic_hardCoreVar_lower_bound`, `inhomogPartitionFun`, `exists_forest_charFun_bound` |
| [`MonotoneEnds.lean`](Papers/arxiv_2609_20961/MonotoneEnds.lean) | §8 (`eq:extensions`, `lem:degree`, `eq:degree-polynomial`, `eq:degree-average`, `eq:d-recursion`, `eq:e-recursion`, `prop:ends`, `eq:prefix`, `eq:tail`) | `acyclic_sum_vertexDegree_indepSets_le`, `acyclic_indepSetCount_mono_prefix`, `bipartite_mul_indepSetCount_succ_le`, `bipartite_indepSetCount_anti_tail` |
| [`MeanRange.lean`](Papers/arxiv_2609_20961/MeanRange.lean) | §7 (`prop:mean`, `eq:mean-range`) | `meanRatioQ`, `qUpperBound`, `forest_hardCoreMean_quarter_le`, `forest_hardCoreMean_twelve_gt`, `forest_hardCoreMean_range` |
| [`ComponentDecomp.lean`](Papers/arxiv_2609_20961/ComponentDecomp.lean) | §3, §5 component independence | `hasSmallComponents`, `componentFinset`, `partitionFun_eq_prod_components`, `hardCoreMean_eq_sum_components`, `hardCoreVar_eq_sum_components`, `hardCoreSizeLaw_eq_map_sum_pi_components`, `hardCoreVar_le_of_hasSmallComponents_one` |
| [`CentroidReveal.lean`](Papers/arxiv_2609_20961/CentroidReveal.lean) | §5 centroid reveal process & variance decomposition | `RevealOutcome`, `outcomeMean`, `outcomeVar`, `RevealTree`, `buildRevealTree`, `step_moments_induce`, `hardCoreSizeLaw_eq_sum_revealOutcomes`, `hardCoreVar_eq_expected_terminal_add_meanVar` |
| [`RevealStability.lean`](Papers/arxiv_2609_20961/RevealStability.lean) | §5 (`eq:centroid-sums`, `eq:terminal-stability`, `eq:linear-variance`) | `revealTree_pathSizes_sum_le`, `exists_reveal_stability_bounds`, `exists_acyclic_hardCoreVar_upper_bound`, `exists_linear_variance_bounds` |
| [`FourierInversion.lean`](Papers/arxiv_2609_20961/FourierInversion.lean) | §6.2 comparison, Gaussian moment, kernel & unscaled inversion | `norm_charFun_sub_le_of_cdf_bound`, `integral_sq_mul_exp_neg_half_sq`, `two_mul_sq_one_sub_cos_bounds`, `lattice_fourier_inversion_unscaled` |
| [`CentralLimit.lean`](Papers/arxiv_2609_20961/CentralLimit.lean) | §5 (`eq:normal-comparison`, `prop:clt`, `eq:clt`) | `standardizedSizeLaw`, `abs_cdf_gaussianReal_sub_le`, `exists_uniform_forest_clt`, `exists_uniform_standardized_cdf_clt` |
| [`FourierCLT.lean`](Papers/arxiv_2609_20961/FourierCLT.lean) | §6.2 (`eq:standardized-fourier`) | `charFun_standardizedSizeLaw_eq`, `exists_uniform_compact_charFun_convergence`, `exists_standardized_charFun_gaussian_bound` |
| [`Curvature.lean`](Papers/arxiv_2609_20961/Curvature.lean) | §6.2 (`prop:curvature`, `eq:curvature-limit`, `eq:mean-lc`) | `lattice_fourier_inversion_second_diff`, `exists_curvature_limit`, `exists_mean_interval_logConcave` |
| [`MainResults.lean`](Papers/arxiv_2609_20961/MainResults.lean) | §1, §7, §8 (`thm:central`, `thm:main`), non-vacuity witnesses | `central_logConcave`, `forest_indepSeq_unimodal`, `exists_large_forest_witness`, `exists_large_tree_unimodal_witness` |

## Related formalizations

- [https://github.com/junwei-lu/Erdos_993_Tree_Independent_Set_Unimodality](https://github.com/junwei-lu/Erdos_993_Tree_Independent_Set_Unimodality) — Independent Lean 4 formalization referencing arXiv:2609.20961.
