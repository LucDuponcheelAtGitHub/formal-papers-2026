# Low-Rank Dependence Decomposition via Accelerated Symmetric Non-negative Matrix Factorization

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical definitions, optimization identities, regular-variation
and tail-dependence theory, clustering equivalences, spectral diagnostics, and angular collapse
results from `arXiv:2607.24518v1`.

## Source & Attribution

- **Title**: *Low-Rank Dependence Decomposition via Accelerated Symmetric Non-negative Matrix Factorization*
- **Author(s)**: Lavinia Ghita, Dhruv Desai, Jake Goldberg, Roman Yokunda Enzmann
- **Copyright**: Copyright © 2026 Lavinia Ghita, Dhruv Desai, Jake Goldberg, Roman Yokunda Enzmann (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2607.24518 (`arXiv:2607.24518v1`); arXiv cs.LG (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All formal definitions, lemmas, propositions, theorems, and corollaries are formalized in
`namespace Papers.arxiv_2607_24518` under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`), with zero `sorry`s and zero extra axioms.

This formalization covers all compiled mathematical definitions, optimization formulas,
convergence/KKT characterizations, extreme-value and regular-variation theorems, TPDM results,
K-means / spherical K-means SymNMF equivalences, spectral diagnostics, and angular collapse
theorems in Sections 2–4, Section 6, and Appendices A–B (`arXiv:2607.24518v1`). Empirical GPU
timings, wall-clock measurements, hyperparameter sweeps, Figure 1 (`symnmf.pdf`, an illustrative
100x100 benchmark matrix heatmap), and experimental narrative in Section 5, Section 6.2,
Appendices B–D, and Section 8 report computational measurements rather than mathematical claims.

## Module Map

Root aggregator: [Papers/arxiv-2607.24518.lean](Papers/arxiv_2607_24518/).

1. [`SymNMF.lean`](Papers/arxiv_2607_24518/SymNMF.lean) — SymNMF objective $\|S - H H^\top\|_F^2$, orthogonal and column
   permutation symmetries (`Matrix.orthogonalGroup`, `Equiv.Perm.permMatrix`), rigidity of
   entrywise non-negative (`Matrix.IsEntrywiseNonneg`) orthogonal matrices
   (`mem_orthogonalGroup_and_isEntrywiseNonneg_iff_exists_permMatrix`), strict positivity
   (`Matrix.IsStrictlyPositive`), absence of diagonal scaling invariance, $O(nk)$-intermediate
   trace reformulation (`symnmfLoss_eq_trace_identity`), unit-diagonal trace inequality, and exact
   Fréchet derivative / gradient $\nabla_H f(H) = 4(H(H^\top H) - SH)$.
2. [`AlgorithmFamilies.lean`](Papers/arxiv_2607_24518/AlgorithmFamilies.lean) — Clamping projection onto $\mathbb{R}_+^{n \times k}$,
   PGD Armijo descent, FISTA momentum step, multiplicative updates (`muStep`), trace-normalized MU
   loss, exponentiated gradient (`expGradStep`), softplus LogSpace reparameterization (`Real.softplus`,
   `Real.sigmoid`), HALS column optimality, ADMM normal-equation update (`admmHStep`), entrywise SVRG
   decomposition, AdaGrad vs. RMSProp zero-gradient masking, and dual averaging (`dualAvgProxMatrix`).
3. [`ConvergenceCriterion.lean`](Papers/arxiv_2607_24518/ConvergenceCriterion.lean) — KKT conditions (`IsSymnmfKKT`) and
   nonlinear complementarity equivalence (`Complementarity.IsNCPSolution`), projected gradient
   $\nabla_{\mathrm{proj}} f(H)$, LogSpace gradient contraction (`norm_logspaceGrad_le_norm_projGrad`),
   the three-criterion stopping rule (`SymnmfConverged`), scaled KKT thresholds, and mutual
   independence witnesses for the three criteria.
4. [`CorrelationMatrices.lean`](Papers/arxiv_2607_24518/CorrelationMatrices.lean) — Unit-diagonal normalization
   (`unitDiagNormalize`), rank invariance under positive diagonal scaling, linear factor-model
   covariance and correlation matrices (`factorModelCov`, `factorModelCorr`), entrywise absolute
   correlation (`absFactorModelCorr`, backed by `Matrix.entrywiseAbs`) with a concrete `Fin 4 × Fin 2`
   witness proving loss of positive semidefiniteness (`exists_not_posSemidef_absFactorModelCorr`),
   and Ledoit–Wolf shrinkage (`ledoitWolfShrinkage`) restoring positive definiteness.
5. [`RegularVariation.lean`](Papers/arxiv_2607_24518/RegularVariation.lean) — Univariate regular variation (`IsResnickRegularlyVarying`
   and equivalence with `Asymptotics.IsRegularlyVarying`), Pareto survival scaling, positive-orthant
   unit sphere $\mathbb{S}_+^{n-1}$ (`posOrthantSphere`), unit-Fréchet MEV exponent/distribution and
   max-stability (`mevDistribution_max_stable`), polar exponent measure $\nu_{\bm{X}}$ (`polarExponentMeasure`),
   homogeneous scaling, upper-corner sets $[0, \bm{x}]^c$, and polar cone uniqueness.
6. [`VagueConvergence.lean`](Papers/arxiv_2607_24518/VagueConvergence.lean) — Punctured positive orthant
   (`PuncturedPosOrthant`), vague convergence of locally finite Radon measures (`MeasureTheory.TendstoVaguely`),
   angular measure uniqueness (`eq_of_angularTailMeasure_eq`), and Resnick Theorem 6.1 bidirectional
   equivalence with upper-corner tail convergence (`tendsto_upperCornerSet_iff_tendstoVaguely`).
7. [`FactorRegularVariation.lean`](Papers/arxiv_2607_24518/FactorRegularVariation.lean) — Multivariate regular variation
   $\bm{X} \in RV_+^n(\alpha)$ (`IsMultivariateRegularlyVarying`), equivalence with
   `MeasureTheory.TendstoVaguely` (`isMultivariateRegularlyVarying_iff_tendstoVaguely`), closure under
   zero vector, non-negative scalar multiplication, independent sums (`isMultivariateRegularlyVarying_add`),
   rank-one scalar loading (`isMultivariateRegularlyVarying_scalar_smul`), and linear factor-model
   propagation (`isMultivariateRegularlyVarying_factorModel`) with discrete angular measure
   `factorAngularMeasure`.
8. [`TailDependenceMatrix.lean`](Papers/arxiv_2607_24518/TailDependenceMatrix.lean) — Tail pairwise dependence matrix
   (`tpdm`) on `EuclideanSpace ℝ n`, positive semidefiniteness (`posSemidef_tpdm`), asymptotic
   independence characterization (`tpdm_eq_zero_iff`), exact Pareto($2$) factor-model Gram identity
   `tpdm_factorAngularMeasure_two`, normalized SymNMF target properties and per-row scaled exact
   recovery (`unitDiagNormalize_tpdm_factorAngularMeasure_two`), and empirical exceedance estimators
   (`empiricalAngularMeasure`, `empiricalTPDM`, `normEmpiricalTPDM`) with $\mathrm{rank} \le n_{\mathrm{exc}}$.
9. [`ClusteringEquivalences.lean`](Papers/arxiv_2607_24518/ClusteringEquivalences.lean) — Binary assignment matrices
   (`IsBinaryAssignmentMatrix`), Voronoi partition bridge (`ProbabilityTheory.IsClusterPartition`,
   `partitionWCSS`), exact Euclidean K-means vs. orthogonally-constrained SymNMF equivalence
   (`thm_snmf_kmeans_iff`, `thm_snmf_kmeans_joint_argmin_iff`), spherical K-means vs. SymNMF
   equivalences (`thm_snmf_spkmeans_part1_joint_iff`, `thm_snmf_spkmeans_part2_iff`), and the
   Cauchy–Schwarz cardinality-weighting gap (`sq_sum_clusterSumLp_norm_div_le`,
   `sq_sum_clusterSumLp_norm_div_eq_iff`, `exists_nonneg_unit_cols_strict_spkmeans_gap`).
10. [`SpectralCollapse.lean`](Papers/arxiv_2607_24518/SpectralCollapse.lean) — Spectral diagnostics (`spectralEffectiveRank`,
    `spectralGapRatio`, `posConditionNumber`, `topKVarianceFraction`) linked to canonical
    `Matrix.effectiveRank` and operator-norm spectrum (`one_le_spectralEffectiveRank`,
    `spectralEffectiveRank_le_effectiveRank`, `effectiveRank_le_sq_spectralEffectiveRank`,
    `topKVarianceFraction_eigenvalues₀_eq_one_of_rank_le`), Eq. (14) angular collapse inequality on
    arbitrary PSD matrices (`angularCollapseRatio_le_sq_spectralEffectiveRank_sub_one`),
    Perron–Frobenius specialization (`perronVecLp`, `inner_rowLp_perronVecLp_pos`), spherical K-means
    near-rank-1 bound and exact rank-1 collapse (`sphericalKmeansObj_normalizedRowMatrix_eq_zero_of_spectralEffectiveRank_eq_one`),
    and joint non-vacuity witnesses (`spectralCollapse_benchmarkFactorLoading`,
    `exactRankOne_spectralCollapse_fin_two`).

## Source-to-Lean Correspondence

| Compiled source reference | Main Lean declaration(s) |
|:--- |:--- |
| Section 2 (Eq. (1)) | `symnmfLoss`, `symnmfLoss_mul_orthogonalGroup`, `symnmfLoss_mul_permMatrix`, `mem_orthogonalGroup_and_isEntrywiseNonneg_iff_exists_permMatrix`, `mul_diagonal_ne_self_of_orthonormal_cols` |
| Section 2.1 (Eq. (2)) | `symnmfLoss_eq_trace_identity`, `symnmfGrad`, `hasFDerivAt_symnmfLoss`, `hasDerivAt_symnmfLoss_line`, `hasDerivAt_symnmfLoss_coord` |
| Section 2.2 / Appendix C | `pgdStep`, `fistaTauStep`, `muStep`, `expGradStep`, `halsColUpdate`, `admmHStep`, `entryPairGrad`, `adagradZeroMaskStep`, `rmspropZeroMaskStep`, `dualAvgProxMatrix` |
| Section 2.3 (Eq. (4)) | `softplusMatrix`, `hasDerivAt_softplus_sigmoid`, `logspaceGrad`, `hasDerivAt_symnmfLoss_softplusMatrix_coord` |
| Section 3.1 / Appendix B | `unitDiagNormalize`, `factorModelCov`, `factorModelCorr`, `absFactorModelCorr`, `exists_not_posSemidef_absFactorModelCorr`, `ledoitWolfShrinkage` |
| Section 3.2 (Eq. (5), Polar decomposition) | `IsResnickRegularlyVarying`, `posOrthantSphere`, `mevExponent`, `mevDistribution`, `mevDistribution_max_stable`, `polarExponentMeasure`, `tendsto_upperCornerSet_iff_tendstoVaguely`, `IsMultivariateRegularlyVarying` |
| Appendix A (Propositions A.1–A.2, Corollaries A.1–A.2) | `isMultivariateRegularlyVarying_add`, `isMultivariateRegularlyVarying_smul`, `isMultivariateRegularlyVarying_scalar_smul`, `isMultivariateRegularlyVarying_factorModel` |
| Sections 3.3–3.5 | `tpdm`, `posSemidef_tpdm`, `tpdm_eq_zero_iff`, `tpdm_factorAngularMeasure_two`, `unitDiagNormalize_tpdm_factorAngularMeasure_two`, `exceedanceMatrix`, `empiricalAngularMeasure`, `empiricalTPDM`, `normEmpiricalTPDM`, `normEmpiricalTPDM_rank_le` |
| Section 4.1 (Eqs. (6)–(12)) | `IsSymnmfKKT`, `isSymnmfKKT_iff_isNCPSolution`, `projGrad`, `norm_logspaceGrad_le_norm_projGrad`, `normReconError`, `perElementKKTResidual`, `scaledKKTThreshold`, `stagnationRatio`, `SymnmfConverged` |
| Section 4.2 (Table 3) | `spectralEffectiveRank`, `spectralGapRatio`, `posConditionNumber`, `topKVarianceFraction`, `eigenvalues₀_eq_zero_of_rank_le`, `topKVarianceFraction_eigenvalues₀_eq_one_of_rank_le` |
| Section 6.1 (Theorems 6.1–6.2) / Appendix A | `thm_snmf_kmeans_iff`, `thm_snmf_kmeans_joint_argmin_iff`, `thm_snmf_spkmeans_part1_joint_iff`, `thm_snmf_spkmeans_part2_iff`, `sq_sum_clusterSumLp_norm_div_le`, `sq_sum_clusterSumLp_norm_div_eq_iff` |
| Section 6.2 (Eq. (14)) | `angularCollapseRatio`, `angularCollapseRatio_le_sq_spectralEffectiveRank_sub_one`, `perronVecLp`, `sphericalKmeansObj_normalizedRowMatrix_le_perronVecLp`, `sphericalKmeansObj_normalizedRowMatrix_eq_zero_of_spectralEffectiveRank_eq_one` |

## Building and Checking

```bash
lake build
lake exe runLinter --no-build
lake exe module-system 'Papers.arxiv_2607_24518'
lake exe axioms --module 'Papers.arxiv_2607_24518'
```
