# On the Identifiability of Mixed Ordinal and Exponential Family Causal DAGs under Linear Parametric Models

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical theory in **Sambit Mishra and Urbashi Mitra**, *"On the Identifiability of Mixed Ordinal and Exponential Family Causal DAGs under Linear Parametric Models"*, `arXiv:2609.17942v1` (2026).

## Source & Attribution

- **Title**: *On the Identifiability of Mixed Ordinal and Exponential Family Causal DAGs under Linear Parametric Models*
- **Author(s)**: Sambit Mishra, Urbashi Mitra
- **Copyright**: Copyright © 2026 Sambit Mishra, Urbashi Mitra (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.17942 (`arXiv:2609.17942v1`); arXiv cs.LG (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All declarations live in `namespace Papers.arxiv_2609_17942` and are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero imported megatheorems and zero unproved conjecture hypotheses.

- **Formalized scope**: Every mathematical definition, remark construction, lemma, proposition, theorem, and search procedure (Algorithm 1) in Sections 1.1–3.3 and Appendices A–B, together with the score-based orientation discovery framework (bipartite mask, parameter counts, BIC score additive decomposition, local single-arc reversal difference, global BIC minimizer existence, terminating greedy reversal search `greedyBicSearch`, and normalized structural Hamming distance $\rho$), the three-node bipartite Markov equivalence class analysis ($\mathcal{G}_1$ chain, $\mathcal{G}_2$ inverse fork, $\mathcal{G}_3$ fork, and reverse chain) instantiated across all seven distributions of Table 1, the softplus cutpoint reparametrization of Appendix C.2, and normalized `OneParamExpFamily` realizations for all seven parameterized exponential families of Table 1 plus the two-point Bernoulli family.
- **Unformalized empirical content**: Finite-sample synthetic Monte Carlo experiments, empirical decay curves, and numerical L-BFGS-B solver configurations in Section 4 and Appendices C–E are empirical illustrations rather than mathematical theorems and are not formalized.

## Section-to-Module Mapping

| Paper section / result (`arXiv:2609.17942v1`) | Lean module | Principal declarations |
|:--- |:--- |:--- |
| Sec. 1.1 & Sec. 2.1–2.3, Def. 1 | `Papers/arxiv_2609_17942/LinearParametricModel.lean` | `IsWeightedAdjMatrix`, `linearPredictor`, `IsProbDensityOn`, `LinearParametricModel`, `gaussianLPM`, `IsCategoricalDist`, `IsOrderedCutpoints`, `orderedLogitProb`, `IsStrictlyMonotoneLink`, `OneParamExpFamily` |
| Sec. 2.3.2, Prop. 1, App. A.1 | `Papers/arxiv_2609_17942/OrderedLogitMismatch.lean` | `IsOneParamExpFamilyOn`, `not_isOneParamExpFamilyOn_orderedLogitCondProb` |
| Sec. 3.1, Def. 2, Lems. 1 & 2, Apps. A.2–A.4 | `Papers/arxiv_2609_17942/BivariateLogOdds.lean` | `IsBivarIdentifiable`, `ForwardBivarModel`, `ReverseBivarModel`, `condLogOddsRatio`, `forward_condLogOddsRatio_eq_affine`, `strictConcaveOn_revLowerLogOddsExt`, `strictConvexOn_revUpperLogOddsExt` |
| Sec. 3.1, Thm. 1, Prop. 2, Apps. A.4 & A.5 | `Papers/arxiv_2609_17942/BivariateIdentifiability.lean` | `IsCumulativeLink`, `isBivarIdentifiable_generalLink`, `psiReparam`, `psiQuadratic`, `existsUnique_pos_root_psiQuadratic`, `isBivarIdentifiable_orderedLogit_expFamily` |
| Sec. 3.2, Thm. 2, Rem. 1, App. A.6 | `Papers/arxiv_2609_17942/TwoPointConverse.lean` | `IsAffineOn`, `IsNonAffineOn`, `exists_matching_forwardBivarModel_iff_two_step_const`, `exists_continuum_coincident_models_of_two_point_support`, `exists_two_param_family_coincident_models_of_two_point_support`, `not_isBivarIdentifiable_of_two_point_support` |
| Sec. 3.2, Thm. 3, Rem. 2, App. A.7 | `Papers/arxiv_2609_17942/TwoCategoryDichotomy.lean` | `reverseOfForwardTwoCat`, `forwardOfReverseTwoCat`, `isBivarIdentifiable_two_categories_iff_isNonAffineOn` |
| Sec. 2.1–2.3 & Sec. 3.3, Def. 3, Thm. 4, App. A.8 | `Papers/arxiv_2609_17942/MultivariateIdentifiability.lean` | `MultivariateNodeFamily`, `MultivariateLPM`, `MultivariateLPM.toLinearParametricModel`, `IsMultivariateEdgeIdentifiable`, `isMultivariateEdgeIdentifiable_fin2_iff_isBivarIdentifiable`, `isMultivariateEdgeIdentifiable_of_three_le` |
| Sec. 3.3, Thms. 5 & 6, Apps. A.9 & A.10 | `Papers/arxiv_2609_17942/OrientationIdentifiability.lean` | `acyclicOrientations`, `exists_nodeCond_ne_of_adj`, `exists_disagreeing_edge_nonDescendants`, `not_jointDist_eq_of_mem_acyclicOrientations`, `isMultivariateEdgeIdentifiable_of_ne_orientation`, `not_isMultivariateEdgeIdentifiable_of_isolated` |
| Sec. 4, Apps. B (Alg. 1) & C.2 | `Papers/arxiv_2609_17942/OrientationDiscovery.lean` | `bipartiteMask`, `nodeParamCount`, `totalParamCount`, `bicScore_eq_sum_nodeBicScore`, `bicScore_sub_of_eq_off_pair`, `bicScore_reverseArc_sub`, `orientationErrorRate`, `chainDAGFin3`, `invForkDAGFin3`, `forkDAGFin3`, `moralGraph_chainDAGFin3_eq_moralGraph_forkDAGFin3`, `softplusCutpoints`, `exists_softplusCutpoints_eq_of_isOrderedCutpoints`, `exists_isMinOn_acyclicOrientations`, `greedyBicSearch`, `isGreedyLocalOpt_greedyBicSearch` |
| Sec. 3.1–3.3, Sec. 4, App. B.1 Table 1 | `Papers/arxiv_2609_17942/ExponentialFamilyExamples.lean` | `poissonExpFamily`, `exponentialExpFamily`, `gaussianFixedVarExpFamily`, `gaussianUnitVarExpFamily`, `gammaFixedShapeExpFamily`, `binomialExpFamily`, `pascalExpFamily`, `gammaFixedRateExpFamily`, `bernoulliTwoPointExpFamily`, `isMultivariateEdgeIdentifiable_forkDAGFin3_chainDAGFin3` |
