# Lean 4 Formalization of arXiv:2605.14565

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

- **Title:** *A Bayesian Longitudinal Spatial Normative Model for Individualized Brain Deviation Mapping*
- **Author:** J. T. Korley
- **Source:** `arXiv:2605.14565v2` (https://arxiv.org/abs/2605.14565)
- **Root module:** `Papers.arxiv_2605_14565` ([`Papers/arxiv-2605.14565.lean`](Papers/arxiv_2605_14565/))

This package formalizes all mathematical definitions, model assumptions, propositions, corollaries, and supplementary theoretical results in `arXiv:2605.14565v2` on canonical `Mathlib` and `TauCeti` carriers (`Matrix.PosDef`, `SimpleGraph.adjMatrix`, `EuclideanSpace ℝ R`, `ProbabilityTheory.gaussianReal`, `ProbabilityTheory.multivariateGaussian`, `ProbabilityTheory.condDistrib`, `ProbabilityTheory.posterior`, `ProbabilityTheory.IsArgminEstimator`, `ProbabilityTheory.IsBayesEstimator`, and `MeasureTheory.condExp`), together with an explicit non-vacuity realization on a four-region cycle graph. Empirical simulation studies (Section 3, Sections S3–S4) and OASIS-3 structural MRI analyses (Section 4, Section S5, including Figures 1–4 and S1–S6) are numerical experiments rather than formal theorem statements; the mathematical deviation metrics and abnormal-signal injection model introduced in those sections are formalized alongside the theoretical results.

## Modules

1. `Papers.arxiv_2605_14565.SpatialModel` (`SpatialModel.lean`) — CAR precision matrix $\bm{Q}(\rho) = \bm{D} - \rho \bm{W}$, admissible parameter interval, scalar and vector hierarchical model equations, residualized visits, posterior and predictive precision/covariance/mean operators, standardized deviation score $Z_{itr}$, abnormality burden $A_i^{(m)}$, deviation-map MSE, `NormativeHierarchy`, and canonical product-space realization (`exists_normativeHierarchy`).
2. `Papers.arxiv_2605_14565.MomentsAndSubmodels` (`MomentsAndSubmodels.lean`) — Marginal mean and covariance (Proposition 1), nested submodel reductions (Supplementary Proposition S1, parts 1–4), deviation burden and MSE bounds, and a concrete four-region cycle graph witness (`exists_normativeHierarchy_cycle4_witness`).
3. `Papers.arxiv_2605_14565.PosteriorDeviation` (`PosteriorDeviation.lean`) — Supplementary Section S2.2 quadratic completion of the square, Gaussian prior-likelihood density factorization, conditional posterior distribution of subject-specific spatial deviations (Proposition 2, via both `posterior` and `condDistrib`, for fixed-intercept and full `NormativeHierarchy` settings), precision monotonicity in visit count, and abnormal-signal posterior shift.
4. `Papers.arxiv_2605_14565.PredictiveAndCalibration` (`PredictiveAndCalibration.lean`) — Posterior predictive distribution (Supplementary Proposition S2), oracle standardization $Z_{itr}^{\circ} \sim \mathcal{N}(0, 1)$ both conditionally and marginally (Supplementary Proposition S3), calibration mean and variance, and abnormal-signal standardized-score shift.
5. `Papers.arxiv_2605_14565.BayesOptimality` (`BayesOptimality.lean`) — Bayes optimality of the posterior mean under squared error loss (Corollary 1 and Supplementary Proposition S4) via squared-error Pythagorean expansion, `condExp`, `IsArgminEstimator`, `IsBayesEstimator`, global `lintegral`, and $L^2$ uniqueness over all measurable estimators.

## Paper-to-Lean Correspondence

| Paper Item | Location (`main.tex`) | Lean Declaration(s) |
| --- | --- | --- |
| Model equations (1)–(3), CAR precision $\bm{Q}(\rho)$ | Section 2.1, L301–346 | `Papers.arxiv_2605_14565.carPrecision`, `admissibleRho`, `normativeVectorResponse`, `NormativeHierarchy` |
| Standardized score $Z_{itr}$ & burden $A_i^{(m)}$ | Section 2.2, L358–376 | `Papers.arxiv_2605_14565.standardizedScore`, `abnormalityBurden` |
| Assumptions 1–3 (`ass:regularity`, `ass:indep`, `ass:adj`) | Section 2.3, L382–395 | `Papers.arxiv_2605_14565.NormativeHierarchy`, `exists_normativeHierarchy`, `exists_normativeHierarchy_cycle4_witness` |
| Proposition 1 (`prop:moments`) | Section 2.3, L397–418 | `Papers.arxiv_2605_14565.marginalMean_vector`, `marginalMean_scalar`, `marginalCovariance`, `marginalCovariance_same_subject`, `marginalCovariance_ne_subject`, `marginalVariance` |
| Proposition 2 (`prop:posterior_ui`) & Section S2.2 | Section 2.3, L435–475; Section S2.2, L1202–1382 | `Papers.arxiv_2605_14565.quadratic_completion_posterior`, `posterior_visitLikelihoodKernel`, `condDistrib_deviation_fixed_intercept`, `condDistrib_deviation_normativeHierarchy` |
| Corollary 1 (`cor:bayes_estimator`) & Supp. Prop. S4 (`prop:s_bayes_optimal`) | Section 2.3, L481–491; Section S2.5, L1519–1635 | `Papers.arxiv_2605_14565.isArgminEstimator_posteriorMean`, `isBayesEstimator_posteriorMean`, `condExp_deviation_fixed_intercept`, `condExp_deviation_normativeHierarchy`, `condDistrib_sqErrorLoss_optimal_normativeHierarchy_ae`, `lintegral_sqErrorLossENN_posteriorMean_le_normativeHierarchy`, `integral_sqErrorLoss_pythagorean_normativeHierarchy`, `integral_sqErrorLoss_eq_posteriorMean_iff_normativeHierarchy` |
| Abnormal signal injection & Map-MSE | Sections 3.2 & 3.5, L546–560, L657–669 | `Papers.arxiv_2605_14565.abnormalResponse`, `abnormalVectorResponse`, `posteriorMean_abnormalVectorResponse`, `hasLaw_oracleStandardizedScore_abnormalVectorResponse_normativeHierarchy`, `mapMSE`, `mapMSE_eq_zero_iff` |
| Supplementary Proposition S1 (Nested submodels, parts 1–4) | Section S2.1, L1130–1200 | `Papers.arxiv_2605_14565.response_ae_eq_of_tau_eq_zero`, `marginalCovariance_of_tau_eq_zero`, `response_ae_eq_of_sigma_b_eq_zero`, `marginalCovariance_of_sigma_b_eq_zero`, `marginalCovariance_of_crossSectional`, `iIndepFun_response_of_crossSectional`, `hasLaw_nonparametricResponse`, `iIndepFun_nonparametricResponse` |
| Supplementary Proposition S2 (Posterior predictive distribution) | Section S2.3, L1385–1454 | `Papers.arxiv_2605_14565.condDistrib_predictive_fixed_intercept`, `condDistrib_predictive_normativeHierarchy`, `condDistrib_predictive_coord_normativeHierarchy`, `conditionalMoments_predictive_coord_normativeHierarchy` |
| Supplementary Proposition S3 (Oracle standardization) | Section S2.4, L1458–1513 | `Papers.arxiv_2605_14565.hasLaw_standardizedScore`, `condDistrib_oracleStandardizedScore_fixed_intercept`, `hasLaw_oracleStandardizedScore_fixed_intercept`, `condDistrib_oracleStandardizedScore_normativeHierarchy`, `hasLaw_oracleStandardizedScore_normativeHierarchy`, `integral_oracleStandardizedScore_normativeHierarchy`, `variance_oracleStandardizedScore_normativeHierarchy` |

## Formalization Notes

None.

## Source & Attribution

- **Original Work:** J. T. Korley, *A Bayesian Longitudinal Spatial Normative Model for Individualized Brain Deviation Mapping* (2026).
- **Source Identifier:** `arXiv:2605.14565v2` (https://arxiv.org/abs/2605.14565).
- **Copyright:** Copyright © 2026 the author(s).
- **License:** Creative Commons Attribution 4.0 International (CC BY 4.0), https://creativecommons.org/licenses/by/4.0/ (legal code: https://creativecommons.org/licenses/by/4.0/legalcode).
- **Warranty Disclaimer:** In accordance with Section 5 of CC BY 4.0, the original work and this adaptation are provided as-is without warranties of any kind.
- **Adaptation Notice:** This directory contains an AI-generated Lean 4 formalization adapting the mathematical definitions, statements, and proofs from the original paper. No endorsement by the original author is implied.
