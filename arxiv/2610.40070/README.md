# Graphical Modeling from Marginal Information via Optimal Transport

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Graphical Modeling from Marginal Information via Optimal Transport*
(`arXiv:2610.40070v1`).

## Source & Attribution

- **Title**: *Graphical Modeling from Marginal Information via Optimal Transport*
- **Author(s)**: Ulysse Naepels, Paul Freulon, Victor M. Panaretos
- **Copyright**: Copyright © 2026 Ulysse Naepels, Paul Freulon, Victor M. Panaretos (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2610.40070 (`arXiv:2610.40070v1`); arXiv stat.ME (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` file are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Architecture & Module Map

### Supporting Reusable `PaperLib/` Leaves

- `PaperLib/Analysis/Matrix/LogDetConcavity.lean`:
  Strict concavity of $\log\det$, directional derivatives, and Fréchet differentiability of matrix
  inverse and $\log\det$ on symmetric positive-definite matrices.
- `PaperLib/Probability/Concentration/GaussianCovariance.lean`:
  Sub-exponential norm bounds and non-asymptotic Frobenius concentration inequalities for Gaussian
  sample covariance matrices.
- `PaperLib/Statistics/Asymptotic/DeltaMethod.lean`:
  Multivariate delta method in distribution, tightness, and non-vanishing bounds for asymptotically
  Gaussian estimators in finite-dimensional normed spaces.

### Paper Modules (`namespace Papers.arxiv_2610_40070`)

- `Papers/arxiv_2610_40070.lean`: Umbrella module re-exporting all 19 formalization modules.
- `Papers/arxiv_2610_40070/Defs.lean`: Block-matrix inner products, coupling sets, Gaussian covariance
  constraint sets, graph/tensor Laplacians, total correlation, graphical model classes, weight
  tuples, and spectral bands.
- `Papers/arxiv_2610_40070/TransportReduction.lean`: Reduction of unregularized
  multi-marginal optimal transport between centered Gaussians to finite-dimensional SDP matrix
  optimization (`prop:unregularized-ot-gaussian`, `unregularizedOT_eq_cov`), coupling
  admissibility, and compactness/attainability (`exists_isLeast_unregularizedCovValue`).
- `Papers/arxiv_2610_40070/EntropicReduction.lean`: Equivalence between entropic optimal transport
  and KL projection onto Gaussian reference couplings (`prop:entropic-ot-gaussian`,
  `entropicOT_reduction`), unique existence (`lem:uniqueness_entropic`, `weightedSolution`,
  `graphSolution`, `entropicOT_unique_coupling`), dependence budget (`dependenceBudget_reduction`),
  and weighted-cost reduction (`weightedCost_reduction`).
- `Papers/arxiv_2610_40070/KKT.lean`: First-order Karush-Kuhn-Tucker conditions and inverse
  covariance sparsity (`thm:graph_transport_optimality_condition`, `subsec:weighted`).
- `Papers/arxiv_2610_40070/Duality.lean`: Entropic and unregularized weak/strong duality
  (`prop:dual_problem`, `eq:dual_noreg`) plus counterexample disproof and sharp repair for the
  additive constant $m_{\mathcal{D}}(\varepsilon)$.
- `Papers/arxiv_2610_40070/GaussianMarkov.lean` & `Papers/arxiv_2610_40070/MarkovCorollaries.lean`:
  Gaussian conditional-independence precision characterization (`appendix.tex:41-44`),
  disconnected-component independence (`multimargins_main.tex:143`), exact graph Markov
  equivalence (`cor:conditional_indep_eot`), banded-graph specialization (`ex:banded_graph`),
  weighted Markov characterization (`subsec:weighted`), and repulsive path sign-flip symmetry.
- `Papers/arxiv_2610_40070/Identifiability.lean`: Bijective parametrization
  $\chi : \mathcal{W}_d(G) \leftrightarrow \mathcal{M}^{++}(G, \underline{\Sigma})$
  (`prop:identifiability`, `identifiability_bijection`) and identifiability radius upper bound
  (`prop:bias-upper`).
- `Papers/arxiv_2610_40070/MarginalStabilityCore.lean`, `MarginalStabilityRegularity.lean`,
  `MarginalStabilitySpectral.lean`, & `MarginalStability.lean`: Smoothness of the marginal solution
  map $\varphi$ via the implicit function theorem (`lem:diff-structure`, `thm:regularity-implicit`)
  and operator-norm sensitivity bounds (`prop:bound-diff`, `eq:bound-diff`).
- `Papers/arxiv_2610_40070/WeightStability.lean`: Smoothness and Lipschitz continuity with respect to
  interaction weights (`thm:diff-graph`), graph misspecification bounds (`rem:misspec`), and joint
  differentiability (`rem:joint-differential`).
- `Papers/arxiv_2610_40070/Estimation.lean`: Non-asymptotic sample-complexity bound
  (`assum:sampling`, `thm:nonasymptotic`), specification error analysis (`eq:spec-error`,
  `cor:decomposition`), counterexample disproof for the literal $\lambda_+$ degree factor, and
  sharp repairs (`specificationError_bound_unconstrained`, `specificationError_bound_of_degree_le`).
- `Papers/arxiv_2610_40070/AsymptoticWishart.lean` & `Papers/arxiv_2610_40070/Asymptotic.lean`:
  Wishart fourth-moment covariance identity, asymptotic sample-covariance operator
  $\Gamma_i(H) = 2\Sigma_i^\star H \Sigma_i^\star$ and $p d^2$ trace bounds, Gaussian norm scaling
  (`lem:gauss-scale`), and asymptotic normality / convergence rates for $\widehat{C}_n$ (`thm:clt`,
  `eq:clt`, `eq:rate`).
- `Papers/arxiv_2610_40070/RegularizationAR1.lean`, `RegularizationCompleteGraph.lean`, &
  `ChoiceOfEpsilon.lean`: Joint homogeneity, AR(1) path-graph and equicorrelated complete-graph
  closed forms, default regularization $\varepsilon = \bar{\sigma}^2 \bar{\delta}/2$, exact
  recovery from one conditional cross-covariance (`prop:exact-epsilon`), and empirical precision
  averaging (`subsec:choice-epsilon`).

## Statement Coverage

| Source Label | Location | Lean Declaration (`Papers.arxiv_2610_40070.*`) | Module |
| :--- | :--- | :--- | :--- |
| Definition (`eq:adjacency_mat`, `eq:laplacian_mat`) | `appendix.tex:47-56` | `graphLaplacian`, `graphLaplacian_def`, `tensorLaplacian`, `tensorLaplacian_def` | `Defs.lean` |
| Proposition (`prop:unregularized-ot-gaussian`) | `multimargins_main.tex:101-107` | `unregularizedOTValue`, `unregularizedCovValue`, `unregularizedOT_eq_cov`, `exists_isLeast_unregularizedCovValue` | `TransportReduction.lean` |
| Proposition (`prop:entropic-ot-gaussian`) | `multimargins_main.tex:120-126` | `entropicOT_reduction`, `entropicCovObj_eq_weightedCovObj_add` | `EntropicReduction.lean` |
| Lemma (`lem:uniqueness_entropic`) | `multimargins_main.tex:129-131` | `existsUnique_weightedEntropicSolution`, `weightedSolution`, `graphSolution`, `entropicOT_unique_coupling` | `EntropicReduction.lean` |
| Dependence Budget (`eq:dependence-budget`) | `multimargins_main.tex:136-138` | `dependenceBudget_reduction` | `EntropicReduction.lean` |
| Theorem (`thm:graph_transport_optimality_condition`) | `multimargins_main.tex:145-154` | `exists_kkt_graphSolution`, `graphSolution_iff_kkt`, `blockOffDiag_inv_graphSolution`, `graphSolution_mem_graphicalModelClass` | `KKT.lean` |
| Gaussian Markov & Component Independence | `appendix.tex:41-44`, `multimargins_main.tex:143` | `gaussian_condIndepFun_iff_precision_zero`, `indepFun_of_connectedComponent_ne_graphSolution` | `GaussianMarkov.lean`, `MarkovCorollaries.lean` |
| Corollary (`cor:conditional_indep_eot`) | `multimargins_main.tex:158-160` | `condIndepFun_graphSolution`, `condIndepFun_graphSolution_iff` | `MarkovCorollaries.lean` |
| Example (`ex:banded_graph`, `fig:banded-graph-example`) | `multimargins_main.tex:166-180` | `bandedGraph`, `bandedGraph_one_eq_path`, `bandedGraph_sub_one_eq_top`, `bandedGraph_max_degree_eq`, `condIndepFun_bandedGraphSolution` | `GaussianMarkov.lean`, `MarkovCorollaries.lean` |
| Weighted/Signed Interactions (`subsec:weighted`) | `multimargins_main.tex:183-209` | `weightedCost_reduction`, `weightedSolution_iff_kkt`, `weightedSolution_smul_inv`, `condIndepFun_weightedSolution_iff`, `pathRepulsiveWeights`, `weightedSolution_pathRepulsiveWeights`, `multivariateGaussian_pathRepulsiveWeights` | `EntropicReduction.lean`, `KKT.lean`, `MarkovCorollaries.lean` |
| Proposition (`prop:identifiability`) | `multimargins_main.tex:232-244` | `chiMap_bijOn_covConstraintSet`, `chiMap_bijOn_graphicalModelClass`, `iotaMap_chiMap`, `chiMap_iotaMap`, `chiMap_smul_inv`, `identifiability_bijection` | `Identifiability.lean` |
| Proposition (`prop:bias-upper`) | `multimargins_main.tex:263-274` | `identifiabilityRadius_bounds`, `identifiabilityRadius_le_of_connected` | `Identifiability.lean` |
| Lemma (`lem:diff-structure`) | `appendix.tex:367-376` | `diagCLM_comp_marginalDeriv`, `marginalDeriv_gram`, `marginalDeriv_adjoint_comp_self`, `opNorm_marginalDeriv_sq_eq`, `one_le_opNorm_marginalDeriv` | `MarginalStabilityRegularity.lean` |
| Theorem (`thm:regularity-implicit`) | `multimargins_main.tex:300-307` | `contDiffOn_jointSolMap`, `hasFDerivAt_marginalSolMap`, `contDiffOn_marginalSolMap`, `marginalSolMap_injectiveOn`, `contDiffOn_graphSolMap`, `graphSolMap_injectiveOn`, `hasFDerivAt_graphSolMap` | `MarginalStabilityRegularity.lean` |
| Proposition (`prop:bound-diff`, `eq:bound-diff`) | `multimargins_main.tex:335-350` | `l2_opNorm_weightedSolution_le_lambdaPlus`, `l2_opNorm_inv_weightedSolution_le`, `opNorm_marginalDeriv_le`, `opNorm_graphMarginalDeriv_le` | `MarginalStability.lean` |
| Theorem (`thm:diff-graph`, `eq:opnorm-chi`) | `multimargins_main.tex:368-384` | `contDiff_weightSolMap`, `hasFDerivAt_weightSolMap`, `opNorm_weightDeriv_le` | `WeightStability.lean` |
| Remarks (`rem:misspec`, `rem:joint-differential`) | `multimargins_main.tex:389-402` | `lipschitz_weightSolMap_of_degree_le`, `lipschitz_weightSolMap`, `misspec_deleteEdges_bound`, `misspec_reverseSigns_bound`, `hasFDerivAt_jointSolMap`, `fderiv_jointSolMap_apply` | `WeightStability.lean` |
| Assumption (`assum:sampling`) & `eq:Kset` | `multimargins_main.tex:410-412,430-433` | `SpectralBandSet`, `convex_spectralBandSet_symTuple`, `spectralBandSet_symTuple_subset_posDefDomain` | `Defs.lean`, `Estimation.lean` |
| Theorem (`thm:nonasymptotic`) | `multimargins_main.tex:443-460` | `lipschitz_graphSolMap`, `nonasymptotic_estimation_error` | `Estimation.lean` |
| Lemma (`lem:gauss-scale`) | `appendix.tex:520-523` | `gaussScale_norm_bounds` | `Asymptotic.lean` |
| Theorem (`thm:clt`, `eq:clt`, `eq:rate`) | `multimargins_main.tex:468-486` | `graphSolMap_clt`, `trace_covarianceOperator_clt_bounds`, `graphSolMap_rate` | `Asymptotic.lean` |
| Wishart Covariance Specialization (`eq:rate`, `assum:sampling`) | `multimargins_main.tex:487-494` | `asympSampleCovOp`, `wishart_cov_frobInner`, `covarianceOperator_scaledSampleCov_eq_asympSampleCovOp`, `trace_asympSampleCovOp`, `trace_asympSampleCovOp_bounds`, `graphSolMap_sampleCov_rate` | `AsymptoticWishart.lean` |
| Corollary (`cor:decomposition`, `eq:spec-error`) | `multimargins_main.tex:511-533` | `not_specificationError_literal`, `not_specificationError_literal_forall` (disproofs), `specificationError_bound_unconstrained`, `specificationError_bound_of_degree_le`, `errorDecomposition_unconstrained`, `errorDecomposition_of_degree_le` | `Estimation.lean` |
| Regularization Choice (`subsec:choice-epsilon`) | `multimargins_main.tex:538-568` | `graphSolution_smul_both`, `graphSolution_path_eq_ar1CovMat`, `graphSolution_top_eq_equicorrCovMat`, `defaultRegularization`, `graphSolution_bandedGraph_one_defaultRegularization`, `exists_ar1Corr_eq_defaultRegularization`, `empiricalEpsilon_graphSolution` | `RegularizationAR1.lean`, `RegularizationCompleteGraph.lean`, `ChoiceOfEpsilon.lean` |
| Proposition (`prop:exact-epsilon`) | `multimargins_main.tex:557-565` | `exactEpsilon_eq`, `exactEpsilon_dim_one` | `ChoiceOfEpsilon.lean` |
| Proposition (`prop:dual_problem`, `eq:dual_noreg`) | `appendix.tex:61-70` | `not_prop_dual_problem_literal`, `not_prop_dual_problem_literal_forall` (disproofs), `entropic_weak_duality`, `entropic_strong_duality`, `entropicOT_strong_duality`, `unregularized_weak_duality`, `unregularized_strong_duality`, `unregularizedOT_strong_duality` | `Duality.lean` |

*Note on Section 5 (`sec:numerical-study`, `multimargins_main.tex:570-675`):* Section 5 reports synthetic simulation experiments and plots (`fig:opnorm_band`, `fig:solution_vs_graph`, `fig:opnorm_epsilon`, `fig:solution_vs_epsilon`, `fig:rates_n`, `fig:rates_d`) rather than mathematical theorems; Figure `fig:banded-graph-example` (`multimargins_main.tex:170`) illustrates Example `ex:banded_graph`, formalized in `MarkovCorollaries.lean`.

## Formalization Notes

Two minor mathematical discrepancies in `arXiv:2610.40070v1` were identified during formalization,
verified via concrete counterexample disproofs under standard Lean axioms, and sharply repaired
with all downstream consequences proved:

1. **Additive dual constant $m_{\mathcal{D}}(\varepsilon)$ in Proposition `prop:dual_problem`
   (`appendix.tex:64,112-118`, `arXiv:2610.40070v1`):**
   Equation `eq:primal_objective_and_const` (`appendix.tex:79`) sets
   $m_{\mathcal{P}}(\varepsilon) = \varepsilon \sum_{i=1}^p \log\det(\Sigma_i) =
   \varepsilon \log\det(\mathrm{diag}^*(\underline{\Sigma}))$, without a $-\varepsilon p d$ offset.
   Adding $\varepsilon p d (1 - \log \varepsilon)$ therefore yields
   $m_{\mathcal{D}}^{\mathrm{true}}(\varepsilon) =
   \varepsilon \sum_{i=1}^p \log\det(\varepsilon^{-1}\Sigma_i) + \varepsilon p d$,
   so the literal formula in `eq:dual_prob_laplace` (`appendix.tex:64`) omits $+\varepsilon p d$.
   - *Disproofs (`Duality.lean`):* `Papers.arxiv_2610_40070.not_prop_dual_problem_literal`
     (concrete instance $p = 2$, $d = 1$, $G = \bot$, $\Sigma_1 = \Sigma_2 = (1)$, $\varepsilon = 1$,
     where primal infimum is $0$ and literal dual supremum is $-2$) and
     `Papers.arxiv_2610_40070.not_prop_dual_problem_literal_forall`.
   - *Sharp repair (`Duality.lean`):* Including $+\varepsilon p d$ in `entropicDualConst` gives exact
     weak and strong duality at both matrix and Gaussian-measure levels
     (`Papers.arxiv_2610_40070.entropic_weak_duality`,
     `Papers.arxiv_2610_40070.entropic_strong_duality`,
     `Papers.arxiv_2610_40070.entropicOT_strong_duality`).

2. **Degree parameter in the specification error bound (`eq:spec-error` and Corollary
   `cor:decomposition`, `multimargins_main.tex:514,530`, `arXiv:2610.40070v1`):**
   Applying the path-integral Lipschitz bound along the segment between
   $\mathbf{1}_E \otimes I_d$ and $\underline{w}^{\mathrm{true}}$ requires bounding the row-sum
   operator norm $\max_i \sum_{j \neq i} \|w_{ij}\|_{\mathrm{op}}$ at both endpoints. Using only
   $\delta_{\max} \ge \max_i \deg_G(i)$ in $\lambda_{+}(p, \delta_{\max}, \sigma_{\max}^2, \varepsilon)$
   fails when $\delta_{\mathrm{true}} := \max_i \sum_{j \neq i} \|\underline{w}^{\mathrm{true}}_{ij}\|_{\mathrm{op}} > \delta_{\max}$.
   - *Disproofs (`Estimation.lean`):* `Papers.arxiv_2610_40070.not_specificationError_literal`
     (concrete instance $p = 5$, $d = 1$, $G = K_5$ with $\delta_{\max} = 4$, unit marginals,
     $\varepsilon = 266/15$, and equicorrelated $K_5$-Markov covariance $C^{\mathrm{true}}$ with
     off-diagonal entries $1/3$, where $\delta_{\mathrm{true}} = 76/5 > 4$ and
     $\|C^{\star} - C^{\mathrm{true}}\|_{\mathrm{F}} = \frac{4}{15}\sqrt{20}$ strictly exceeds the
     literal bound $\frac{2793}{10609}\sqrt{20}$) and
     `Papers.arxiv_2610_40070.not_specificationError_literal_forall`.
   - *Sharp repairs (`Estimation.lean`):* Replacing $\lambda_{+}(p, \delta_{\max}, \sigma_{\max}^2, \varepsilon)$
     in the specification term with either the universal eigenvalue bound $p\sigma_{\max}^2$
     (`Papers.arxiv_2610_40070.specificationError_bound_unconstrained`,
     `Papers.arxiv_2610_40070.errorDecomposition_unconstrained`) or
     $\lambda_{+}(p, \max(\delta_{\max}, \delta_{\mathrm{true}}), \sigma_{\max}^2, \varepsilon)$
     (`Papers.arxiv_2610_40070.specificationError_bound_of_degree_le`,
     `Papers.arxiv_2610_40070.errorDecomposition_of_degree_le`) restores the bound and its
     error-decomposition corollary.
