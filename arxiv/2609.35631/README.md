# Accelerated Algorithms for Stochastic Monotone Inclusions with Fixed Queries

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Sucheol Lee and Donghwan Kim, *Accelerated Algorithms for Stochastic Monotone Inclusions with Fixed Queries* (`arXiv:2609.35631`).

## Scope

- **Mathematical coverage**: All definitions, assumptions, lemmas, propositions, theorems, corollaries, and constructive algorithms in Sections 2, 4, 5, and 6 and Appendices A.1, B, C, D, E.4 (Problem 3 composite benchmark), and F are formalized on general real Hilbert spaces (using canonical `Mathlib` / `TauCeti` / `PaperLib` carriers for maximal monotone operators, resolvents, Bochner integrals, conditional expectations, and KL divergences).
- **Empirical experiments**: The numerical plots and empirical trajectories in Section 7 and Appendix E (`fig:main-experiments`, `fig:rrseg-schedule`, `fig:vraf-stepsize-sensitivity`, `fig:rps-gap`, and the empirical benchmark timings) are computational experiments rather than theorems; Problem 3 of Appendix E.4 is formalized analytically in `Benchmarks.lean` and `RRSEGExtensions.lean` to provide a non-degenerate two-dimensional composite witness jointly instantiating VRAF and RRSEG.

## Source & Attribution

- **Title**: *Accelerated Algorithms for Stochastic Monotone Inclusions with Fixed Queries*
- **Author(s)**: Sucheol Lee, Donghwan Kim
- **Copyright**: Copyright © 2026 Sucheol Lee, Donghwan Kim (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.35631 (`arXiv:2609.35631v1`); arXiv math.OC (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Map

All declarations reside in `namespace Papers.arxiv_2609_35631`, with submodules in `Papers/arxiv_2609_35631/` exported via `Papers/arxiv_2609_35631.lean`.

| Module | Paper Sections | Key Declarations |
| --- | --- | --- |
| `ProblemSetting.lean` | Section 2 (Assumptions 2.1–2.4) | `inclusionOp`, `edistResidual`, `residual`, `IsMonotoneLipschitzInclusion`, `IsUnbiasedBoundedOracle`, `IsMeanSquareLipschitzNoise`, `effectiveLip`, independent-seed freezing lemmas |
| `VRAFSchedule.lean` | Section 4 (Remark 4.2), Appendix B.1–B.4 (Lemma B.2) | `vrafAlpha`, `vrafBeta`, `vrafGamma`, `vrafScale`, `isTheta_vrafAlpha`, `vrafScale_sq_ge_pi`, `vrafQHat_sos_identity`, `vraf_deterministic_tightness_lemma` |
| `VRAFStream.lean` | Section 4, Appendix B.1 | `vrafZ`, `vrafV`, `IsVRAFSampleSeq`, adaptedness, $L^2$ stability, residual measurability |
| `VRAF.lean` | Section 4 (Theorem 4.1), Appendix B.1–B.3 (Proposition B.1) | `integral_residual_sq_vrafZ_le`, `vrafPotential_succ_le`, `vrafPotential_one_le`, `vrafPotential_le`, `vraf_inclusion_rate`, `vraf_oracle_complexity` |
| `NoisyBinarySearch.lean` | Appendix C.1–C.2 (Lemmas C.1–C.2) | `hardMeanOp`, `hardSampleOp`, `hardSampleLaw`, `AdaptiveMatrixAlgo`, `adaptiveMatrixAlgo_query_lower_bound`, `hard_residual_query_lower_bound` |
| `LowerBound.lean` | Section 5 (Theorem 5.1, Corollary 5.2), Appendix C.1, C.3–C.5 (Lemma C.3) | `AdaptiveOracleAlgo`, `FixedQueryMethod`, `vrafFixedQueryMethod`, `hard_family_parameters`, `hard_family_query_lower_bound`, `impossibility_simultaneous_optimality`, `no_sublogarithmic_fixed_query_rate` |
| `RRSEGCore.lean` | Section 6, Appendix D.1–D.4 (Lemmas D.1, D.2, D.4, Proposition D.3) | `regOp`, `regZero`, `regSelection`, `fbf_one_step_contraction`, `rrsegZ`, `rrsegC`, `rrsegRoot`, `norm_rrsegZ_succ_sub_rrsegRoot_succ_le`, `sqrt_integral_residual_rrsegRoot_sq_le`, `mul_sqrt_integral_sub_fb_sq_le` |
| `RRSEGTracking.lean` | Appendix D.5–D.7 (Lemmas D.5–D.7, Proposition D.8, Corollary D.9) | `IsRRSEGSampleSeq`, `rrsegPowerA`, `rrsegPowerEta`, `rrsegPowerLam`, `rrsegPower_det_closure`, `rrsegPower_noise_closure`, `rrsegPower_tracking_bound`, `rrsegPowerA_eq_of_traversal`, `rrsegPower_core_bound`, `rrsegPower_equation_last_iterate_bound` |
| `RRSEGMain.lean` | Section 6 (Theorem 6.1, Corollary 6.2), Appendix D.6–D.7 (Lemmas D.10–D.11) | `rrsegQ`, `rrsegWindowM`, `rrsegAvgOracle`, `rrsegOutput`, `rrsegPower_output_average_bound`, `residual_rrsegHat_le`, `rrseg_main_theorem`, `rrseg_explicit_corollary`, `rrseg_explicit_asymptotic_rate`, `rrseg_explicit_equation_bound` |
| `RRSEGExtensions.lean` | Appendix D.8, Appendix F.1, Section 6 | `rrsegExplicitA_mono`, `rrsegExplicitA_increment_eq`, `rrsegExplicitA_increment_mono`, `rrsegDoublingHorizon`, `rrsegDoubling_horizon_gt_quarter`, `rrsegDoubling_asymptotic_rate`, `rrsegFixedQueryMethod`, `problem3_rrseg_explicit_convergence` |
| `RAINSubroutine.lean` | Appendix A.1 | `rain_regularization_norm_le`, `rainLambda`, `rainStageOp`, `rainStageRoot`, `norm_G_rainStage_le`, `integral_norm_G_sq_le_of_stage_errors_sixteen`, `segIter`, `IsRAINSampleSeq`, `integral_segIter_sub_root_sq_le` |
| `RAIN.lean` | Appendix A.1 (Proposition A.1) | `rainNumStages`, `rainStageSteps`, `rainTotalQueries`, `rainOutput`, `rain_squared_residual_accuracy`, `rain_oracle_complexity_bound`, `rain_squared_residual_proposition` |
| `PointwiseFailure.lean` | Appendix F.2 (Proposition F.1) | `vrafPointwise_sub_measure_gt_ge_half`, `not_tendstoInMeasure_vrafPointwiseZ_sub`, `vraf_pointwise_failure`, `vraf_pointwise_failure_infinitePi` |
| `Benchmarks.lean` | Appendix E.4 (Problem 3) | `problem3F`, `problem3A`, `problem3Oracle`, `problem3SeedLaw`, `problem3_isMonotoneLipschitzInclusion`, `problem3_isUnbiasedBoundedOracle`, `problem3_isMeanSquareLipschitzNoise`, `problem3_vraf_convergence_explicit` |

## Formalization Notes

None.
