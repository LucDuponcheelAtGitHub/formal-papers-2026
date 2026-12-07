# Kling-Gupta Linear Regression (`arXiv:2606.09391`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical theory of **Kling-Gupta linear regression** by Hristos
Tyralis and Georgia Papacharalampous (`arXiv:2606.09391`). All definitions, propositions,
theorems, analytical benchmark models, and proofs are verified inside
`namespace Papers.arxiv_2606_09391` strictly under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`), with zero `sorry`s and zero external axioms.

## Source & Attribution

- **Title**: *Kling-Gupta linear regression*
- **Author(s)**: Hristos Tyralis, Georgia Papacharalampous
- **Copyright**: Copyright © 2026 Hristos Tyralis, Georgia Papacharalampous (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2606.09391 (`arXiv:2606.09391v2`); arXiv math.ST (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

Every mathematical definition, parameter estimator, finite-sample optimality theorem, constrained
estimation regime, asymptotic limit theorem, performance identity, and analytical Gaussian or
finite-sample benchmark in `main.tex` (Sections 1–3, Section 4.2
component formulas, Section 5.1 analytical comparisons, Appendix A, and Appendix B Proofs B.1–B.6)
is formalized unconditionally under standard Lean axioms. Section 4 (empirical daily streamflow
forecasting on ten French catchments from the `airGRdatasets` R package) and Appendix C (R package
citations) report empirical dataset evaluations rather than mathematical theorems; the non-squared
Kling-Gupta error components defined in Section 4.2 (`kgeBiasComp`, `kgeVarComp`, `kgeCorrComp`)
are included in `KlingGuptaLoss.lean`.

Empirical sample statistics (`sampleMean`, `centerVec`, `sampleVariance`, `sampleStdDev`,
`sampleCovariance`, `empiricalCorrelation`), ordinary least squares carriers (`gramMatrix`,
`olsObjective`, `multipleOlsEstimate`, `olsSlope`, `olsIntercept`, `olsPredict`, `olsFitted`),
scoring-function consistency (`Statistics.IsConsistent`, `Statistics.IsStrictlyConsistent`,
`Statistics.sampleMSE`, `Statistics.varianceAccountedFor`), and measure-theoretic probability
functionals (`MeasureTheory.integral`, `ProbabilityTheory.variance`,
`ProbabilityTheory.covariance`, `ProbabilityTheory.gaussianReal`, `Measure.infinitePi`) reuse
shared upstream definitions directly.

## Module Overview

| Module | Contents & Source Sections |
| :--- | :--- |
| `Papers/arxiv_2606_09391/KlingGuptaLoss.lean` | Sections 1, 2.1–2.6, 4.2, Appendix A (MSE & Cauchy–Schwarz), Proof B.1: `squaredErrorLoss`, `sampleAvgLoss`, `sampleMSEVec`, `nashSutcliffeEfficiency`, `IsConsistentLoss`, `IsStrictlyConsistentLoss`, Steiner optimality and consistency in probability of `sampleMean`, `kgeBiasComp`/`kgeVarComp`/`kgeCorrComp`, `klingGuptaLoss`, `klingGuptaEfficiency`, degree-zero scaling homogeneity, and unique global optimality `z = y` on `{z \| 0 < sampleVariance z}`. |
| `Papers/arxiv_2606_09391/LinearModelOLS.lean` | Sections 2.7.1–2.7.2, 2.8.1–2.8.2, eq. (3.5), Appendix A: `centeringMatrix`, `colSampleMean`, `centerCols`, `augmentOnes`, `linearPred`, `sampleCovMatrix`, `sampleCrossCovVec`, Amrhein et al. (1996) full-rank equivalence (`injective_centerCols_iff`), `posDef_sampleCovMatrix`, `olsSlopeVec`, `olsInterceptVal`, `olsTrainPred`, `olsTestPred`, `olsStdDev`, `olsCorr`, `olsCorrZero`, and single-predictor `Fin 1` bridges. |
| `Papers/arxiv_2606_09391/KlingGuptaRegression.lean` | Sections 3.1.1–3.1.2, Proof B.2, Section 5.1(i): `kgInterceptFor`, `kgSlopeLoss`, `IsKgMinimizer`, `kgSlopeVec`, `kgInterceptVal`, `kgTrainPred`, `kgTestPred`, Rayleigh-quotient coercivity (`tendsto_kgSlopeLoss_atTop`), origin discontinuity bounds (`one_le_liminf_kgSlopeLoss_of_tendsto_zero`, `tendsto_kgSlopeLoss_two_of_sampleCrossCovVec_eq_zero`), unique global optimality when $s_p \neq 0$, ellipsoid minimizers when $s_p = 0$, unified prediction moments, single-predictor `kgSlope`/`kgIntercept`/`kgFitted`, and convergence to OLS as $\|\rho\| \to 1$. |
| `Papers/arxiv_2606_09391/TrainingPerformance.lean` | Abstract, Section 3.3, Table 2, Proof B.3, Section 5.1(v): all 16 finite-sample training-set identities (`MSE`, `NSE`, `L_KG`, `KGE` for multiple- and single-predictor OLS and Kling–Gupta regression), `NSE`/`KGE` trade-offs and negative-efficiency thresholds ($\rho_{\mathrm{OLS}_{(0)}} < 1/2$ and $\rho_{\mathrm{OLS}_{(0)}} < 1 - 1/\sqrt{2}$), `not_exists_simultaneous_max_nse_kge`, `exists_simultaneous_max_nse_kge_iff`, and linear `NSE = 2 KGE - 1` identities. |
| `Papers/arxiv_2606_09391/ConstrainedEstimation.lean` | Sections 3.6, 3.7, 3.7.1 (Figure 4), Proofs B.5 & B.6: fixed-slope intercept equivalence (`fixedSlopeIntercept`, `isMinOn_klingGuptaLoss_fixedSlope_iff`, `isMinOn_sampleMSEVec_fixedSlope_iff`), fixed-intercept reduced loss (`fixedIntLoss`), jump discontinuity at `a = 0`, all four branches of `eq:slope_estimate_fixed_b_KG` (`isMinOn_fixedIntLoss_iff`, `isMinOn_klingGuptaLoss_fixedIntercept_iff`), fixed-intercept OLS (`fixedIntOlsSlope`), and Figure 4 panel (a)/(b) witnesses. |
| `Papers/arxiv_2606_09391/SampleConvergence.lean` | Appendix A, Section 3.1.3 (Table 1), Section 3.2 (OLS), Proof B.4 moments: `popMeanVec`, `popCovMatrix`, `popCrossCovVec`, `popCorr`, `popCorrVec`, strong-law almost-sure convergence of sample moments and `ae_eventually_fullRank_of_posDef`, population OLS limits (`popOlsSlopeVec`, `popOlsInterceptVal`, `popOlsStdDev`, `popOlsCorr`, `popOlsCorrZero`, `ae_tendsto_ols*`), `gaussianPDFReal_eq_normal_pdf`, and `section313_gaussian_model_moments`. |
| `Papers/arxiv_2606_09391/AsymptoticEstimators.lean` | Section 3.2 (Kling–Gupta), Section 3.5, Proof B.4: `popKgSlopeVec`, `popKgInterceptVal`, strong consistency (`ae_tendsto_kgSlopeVec`, `ae_tendsto_kgInterceptVal`, `ae_tendsto_kgSlope`, `ae_tendsto_kgIntercept`), zero cross-covariance ellipsoid accumulation points (`ae_mapClusterPt_kg_ellipsoid`, `ae_exists_and_forall_mapClusterPt_kg_ellipsoid`, `ae_mapClusterPt_kg_single_pm`), and independent test-set limits (`ae_tendsto_test_*`). |
| `Papers/arxiv_2606_09391/AsymptoticPerformance.lean` | Sections 3.4 (Table 3), 3.5, 3.5.1 (Figure 3): infinite-training-data limits (`ae_tendsto_train_*`), asymptotic trade-off inequalities and negative-efficiency thresholds (`pop_nse_kg_le_ols`, `pop_nse_kg_lt_zero_iff`, `pop_kge_ols_le_kg`, `pop_kge_ols_lt_zero_iff`), and exact equality of infinite training-set and independent test-set limits (`ae_tendsto_train_and_test_ols_same_limits`, `ae_tendsto_train_and_test_kg_same_limits`). |
| `Papers/arxiv_2606_09391/GaussianWitnesses.lean` | Sections 3.1.3, 3.2, 3.4.1, 3.5.2 (Figure 2): joint intended-domain instantiations on infinite i.i.d. Gaussian product spaces (`section313_iid_gaussian_asymptotic_witness`, `iid_gaussian_zero_crossCov_asymptotic_witness`). |
| `Papers/arxiv_2606_09391.lean` | Top-level umbrella re-exporting all nine leaf modules. |

## Formalization Notes

None.
