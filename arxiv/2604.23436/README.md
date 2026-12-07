# Inference of Online Newton Methods with Nesterov's Accelerated Sketching

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical definitions, algorithms, lemmas, propositions, theorems, and online inference guarantees in Wang, Du, and Na (`arXiv:2604.23436v2`).

## Source & Attribution

- **Title**: *Inference of Online Newton Methods with Nesterov's Accelerated Sketching*
- **Author(s)**: Haoxuan Wang, Xinchen Du, Sen Na
- **Copyright**: Copyright © 2026 Haoxuan Wang, Xinchen Du, Sen Na (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2604.23436 (`arXiv:2604.23436v2`); arXiv stat.ML (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- Every compiled mathematical definition, algorithm, assumption, lemma, proposition, theorem, and asymptotic confidence-interval statement across Sections 2–4 and Appendices A–B of `arXiv:2604.23436v2` is formalized inside `namespace Papers.arxiv_2604_23436`.
- All declarations are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
- Section 5 and Appendix C of the source paper consist of empirical simulation studies (QQ plots and summary tables) with no mathematical theorems and are outside the theorem scope.
- All standing assumptions and main results (Theorem 4.3, Theorem 4.6, and online confidence-interval coverage) are jointly instantiated on a concrete 2-dimensional stochastic Kaczmarz regression model in `kaczmarzRegressionModel_main_theorems`.

## Module Map

| Module | Contents |
|---|---|
| `Papers/arxiv-2604.23436.lean` | Umbrella module re-exporting all 25 formalization leaves |
| `AcceleratedSketching.lean` | Projection operators `sketchProj`, Eq. (2.6)–(2.9) parameters `μ, ν, γ, α, β`, Algorithm 1 (`naSketch`), block recursion and deterministic inner transition (Lemma 3.5) |
| `MatrixAndStepBounds.lean` | Pseudoinverse / projector perturbation bounds (Lemma B.1), matrix inverse square-root Lipschitz bounds (Lemma B.2), parameter perturbation (`abs_paramNu_sub_le`, `abs_paramAlpha_sub_le`, `abs_paramBeta_sub_le`, `abs_paramGamma_sub_le`) |
| `SpectralRecursion.lean` | `2 × 2` eigendirection matrices, spectral polynomial recurrence and radius bounds (Lemma 3.6), block-diagonal powers (Lemma A.1), operator-norm contraction for `expectedMarginalOp` (Lemma 3.7) |
| `StepBoundsAndLyapunov.lean` | Step sizes `stepSize`, Robbins–Monro properties, scalar product sums (Lemma B.13 `weighted_prod_sum_rate`), continuous Lyapunov equation solver (`lyapunovCov`, `lyapunovCov_spec`, exact/unaccelerated formulas) |
| `OnlineNewton.lean` | Strongly convex smooth objectives, stochastic objectives, online Hessian average `hessianAvg`, Assumptions 3.1–3.4 (`GradNoiseMomentBound`, `HessNoiseMomentBound`, `SketchAssumption`), `IsOnlineNewtonTrajectory`, conditional expectations (Lemma 3.5) |
| `GlobalConvergence.lean` | One-step objective-gap descent and global almost-sure iterate convergence (Theorem 3.8 `tendsto_iterate_ae_of_onlineNewton`) |
| `ParameterConvergence.lean` | Deterministic perturbation of sketching parameters/operators, limiting projection lower bound `expectedSketchProj_xStar_lo_of_onlineNewton`, and almost-sure convergence `B_t → H(x⋆)`, `K_t → K⋆` (Lemma 4.1 `tendsto_hessianAvg_and_sketchOps_ae`) |
| `ErrorRecursion.lean` | Linearized iterate error recursion `x_{t+1} - x⋆`, Newton noise `newtonNoise`, remainder `newtonRemainder` (Lemma B.3), and conditional `q_g`-th moment bound (Lemma B.4) |
| `LocalConvergenceRates.lean` | Stopping-time localization (`localizeStopTime`) and localized `L²` iterate and Hessian convergence rates (Lemma 4.2 `lemma_local_convergence_rates`) |
| `SampleRealization.lean` | Sample-realization model `IsSampleRealizationModel`, limiting covariance matrices `avgSgdCov`, `sketchedNoiseCov`, `newtonAsymptoticCov`, stationary noise `stationaryNewtonNoise` |
| `NoiseCovarianceLimit.lean` | Almost-sure convergence of conditional gradient/sandwich covariances, centered sketching sandwich covariance (Lemma B.7), and Newton noise covariance (Lemma B.6) |
| `MultivariateMartingaleCLT.lean` | Cramér–Wold multivariate Hall–Heyde martingale CLT (Lemma B.5 `multivariate_hall_heyde_clt`), matrix transition products `stepTransProd`, and damping-rate bounds |
| `AsymptoticNormalityDecomp.lean` | Four-term decomposition `I₁ + I₂ + I₃ + I₄` of scaled iterate error, almost-sure vanishing of `I₁` and `I₄` |
| `AsymptoticNormalityClaims.lean` | Rotated Lyapunov covariance limit and weak convergence of the main martingale term `I₂` |
| `AsymptoticNormality.lean` | Vanishing in probability of `I₃`, asymptotic normality (Theorem 4.3 `asymptotic_normality_onlineNewton`), and exact/unaccelerated covariance comparisons (Proposition 4.4) |
| `FourthMomentRates.lean` | Fourth-moment martingale inequality, squared descent lemma, and `L⁴` / `L²` iterate and Hessian-average convergence rates (Lemma 4.5 `lemma_fourth_moment_rates`) |
| `CovarianceBiasVariance.lean` | Error decompositions `L_{1,i}`, `L_{2,i}`, `L̃_{1,i}`, `L̂_{1,i}` and auxiliary spectral/moment properties for Section 4.2 |
| `CovarianceBiasVarianceRate.lean` | Coordinate orthogonalization, fourth-moment martingale expansions, and bias-variance rate helpers for stationary covariance averages |
| `CovarianceStationaryRates.lean` | Scalar variance-case rate bounds and coordinatewise `L²` error bounds for stationary outer-product averages |
| `CovarianceStationaryLimit.lean` | `L¹` convergence rate of the stationary outer-product average to `Σ⋆` (Lemma B.11 `lemma_cov_stationary_limit`) |
| `CovarianceRemainderAndMean.lean` | Iterate mean `iterateMean`, `L²` remainder average rate (Lemma B.15 `lemma_cov_remainder_bound`), and mean-error rate (Lemma B.10 `lemma_cov_mean_error_bound`) |
| `CovarianceApproxError.lean` | Noise approximation error bound (Lemma B.14 `lemma_noise_approx_error_sq`) and covariance approximation error bound (Lemma B.12 `lemma_cov_approx_error_bound`) |
| `CovarianceEstimation.lean` | Online covariance estimator `weightedSampleCovEstimator`, Lemmas B.8 & B.9, Theorem 4.6 (`theorem_cov_estimator_rate`), confidence-interval coverage (`confidence_interval_coverage`, `confidence_interval_coverage_quantile`), and concrete `d = 2` non-vacuity instantiation (`kaczmarzRegressionModel_main_theorems`) |
| `KaczmarzSketching.lean` | Concrete 2-dimensional Kaczmarz sketching distribution, exact parameters `μ = 1/5`, `ν = 2`, `τ = 26`, stochastic quadratic objective, and product probability space |
| `KaczmarzRegressionModel.lean` | Verification of all standing assumptions (Assumptions 3.1–3.4 and sample-realization conditions) and strict positive-definiteness of `Σ⋆` on the 2-dimensional Kaczmarz model |

## Paper-to-Lean Theorem Correspondence

| Paper Reference (`arXiv:2604.23436v2`) | Lean Declaration (`Papers.arxiv_2604_23436.*`) | Module |
|---|---|---|
| Algorithm 1 (`NASketch`) & Eq. (2.6)–(2.9) | `naSketch`, `sketchProj`, `paramMu`, `paramNu`, `paramGamma`, `paramAlpha`, `paramBeta`, `one_le_paramNu_and_le_inv_paramMu`, `paramBeta_le_one_sub_mu_le_one_sub` | `AcceleratedSketching.lean` |
| Online Newton recursion & Assumptions 3.1–3.4 | `IsStronglyConvexSmoothObjective`, `IsStochasticObjective`, `GradNoiseMomentBound`, `HessNoiseMomentBound`, `SketchAssumption`, `IsOnlineNewtonTrajectory`, `IsSampleRealizationModel`, `hessianAvg_online_update` | `OnlineNewton.lean`, `SampleRealization.lean` |
| Lemma 3.5 (`main.tex:342–352`) | `naSketchState_fst_sub_eq_sketchMarginalOp_mulVec`, `naSketch_eq_neg_one_sub_sketchMarginalOp_mulVec`, `sketchMarginalOp_gamma_one`, `condExp_onlineNewtonDir_eq`, `condExp_sketchResidual_eq_zero` | `AcceleratedSketching.lean`, `OnlineNewton.lean` |
| Lemma 3.6 (`main.tex:367–381`) | `spectralPoly_zero`, `spectralPoly_one`, `spectralPoly_recurrence`, `sSup_spectralRadius2x2_eigendirectionMat_le`, `sSup_abs_spectralPoly_le` | `SpectralRecursion.lean` |
| Lemma 3.7 (`main.tex:388–393`) | `norm_expectedMarginalOp_le`, `norm_expectedMarginalOp_le_uniform` | `SpectralRecursion.lean` |
| Lemma A.1 (`appendix.tex:363–367`) | `expectedBlockStep_diagonal_pow`, `expectedBlockStep_diagonal_pow_toBlocks` | `SpectralRecursion.lean` |
| Theorem 3.8 (`main.tex:401–403`) | `tendsto_iterate_ae_of_onlineNewton`, `tendsto_integral_objective_gap_and_l2_bound` | `GlobalConvergence.lean` |
| Lemma 4.1 (`main.tex:422–426`) | `tendsto_hessianAvg_and_sketchOps_ae`, `expectedSketchProj_xStar_lo_of_onlineNewton` | `ParameterConvergence.lean` |
| Lemma 4.2 (`main.tex:432–437`) | `lemma_local_convergence_rates` | `LocalConvergenceRates.lean` |
| Theorem 4.3 (`main.tex:457–467`) | `asymptotic_normality_onlineNewton` | `AsymptoticNormality.lean` |
| Proposition 4.4 (`main.tex:474–488`) | `proposition_covariance_comparison_exact`, `asymptotic_normality_exact_newton_harmonic_one`, `proposition_covariance_comparison_unaccelerated` | `AsymptoticNormality.lean` |
| Lemma 4.5 (`main.tex:517–523`) | `lemma_fourth_moment_rates`, `fourth_moment_iterate_rate`, `fourth_moment_hessianAvg_rate` | `FourthMomentRates.lean` |
| Online estimator $\hat{\Sigma}_t$ (`main.tex:507–510`) | `weightedSampleCovEstimator`, `weightedSampleCovEstimator_eq_online_decomp`, `weightedSampleCovEstimator_eq_centered_decomp` | `CovarianceEstimation.lean` |
| Theorem 4.6 (`main.tex:528–533`) | `theorem_cov_estimator_rate` | `CovarianceEstimation.lean` |
| Online CI coverage (`main.tex:538–540`) | `confidence_interval_coverage`, `confidence_interval_coverage_quantile` | `CovarianceEstimation.lean` |
| Lemma B.1 (`appendix.tex:567–571`) | `norm_sketchProj_sub_le`, `norm_sketchProj_sub_le_mul_norm_inv` | `MatrixAndStepBounds.lean` |
| Lemma B.2 (`appendix.tex:608–613`) | `norm_inv_cfcSqrt_sub_inv_cfcSqrt_le_mul_sqrt`, `norm_inv_cfcSqrt_sub_inv_cfcSqrt_le` | `MatrixAndStepBounds.lean` |
| Lemma B.3 (`appendix.tex:763–785`) | `iterate_sub_eq_linear_recursion`, `isMartingaleDifference_newtonNoise`, `norm_newtonRemainder_le` | `ErrorRecursion.lean` |
| Lemma B.4 (`appendix.tex:853–858`) | `condExp_norm_newtonNoise_rpow_le` | `ErrorRecursion.lean` |
| Lemma B.5 (`appendix.tex:1024–1031`) | `multivariate_hall_heyde_clt`, `multivariate_hall_heyde_clt_of_ae` | `MultivariateMartingaleCLT.lean` |
| Lemma B.6 (`appendix.tex:1037–1042`) | `tendsto_condExp_newtonNoise_cov_ae` | `NoiseCovarianceLimit.lean` |
| Lemma B.7 (`appendix.tex:1325–1331`) | `tendsto_condExp_centered_sketchMarginalOp_sandwich_ae` | `NoiseCovarianceLimit.lean` |
| Lemma B.8 (`appendix.tex:1531–1536`) | `lemma_cov_martingale_limit` | `CovarianceEstimation.lean` |
| Lemma B.9 (`appendix.tex:1541–1549`) | `lemma_cov_sample_centered_bound` | `CovarianceEstimation.lean` |
| Lemma B.10 (`appendix.tex:1552–1559`) | `lemma_cov_mean_error_bound` | `CovarianceRemainderAndMean.lean` |
| Lemma B.11 (`appendix.tex:1606–1610`) | `lemma_cov_stationary_limit` | `CovarianceStationaryLimit.lean` |
| Lemma B.12 (`appendix.tex:1613–1618`) | `lemma_cov_approx_error_bound` | `CovarianceApproxError.lean` |
| Lemma B.13 (`appendix.tex:1703–1710`) | `weighted_prod_sum_rate` | `StepBoundsAndLyapunov.lean` |
| Lemma B.14 (`appendix.tex:1787–1792`) | `lemma_noise_approx_error_sq` | `CovarianceApproxError.lean` |
| Lemma B.15 (`appendix.tex:1870–1875`) | `lemma_cov_remainder_bound` | `CovarianceRemainderAndMean.lean` |
| Non-vacuity witness (`d = 2`) | `kaczmarzRegressionModel_joint_assumptions`, `kaczmarzRegressionModel_main_theorems` | `KaczmarzRegressionModel.lean`, `CovarianceEstimation.lean` |

## Verification

```bash
lake build
lake exe runLinter --no-build
lake exe module-system 'Papers.arxiv_2604_23436'
lake exe axioms --module 'Papers.arxiv_2604_23436'
```

## Formalization Notes

Source paper: Haoxuan Wang, Xinchen Du, and Sen Na,
*Inference of Online Newton Methods with Nesterov's Accelerated Sketching*,
`arXiv:2604.23436v2` (`https://arxiv.org/abs/2604.23436`).
