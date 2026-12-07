# Adaptive Runge–Kutta Step Control Buys Training Loss, Not Generalization (`arXiv:2607.14516v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical definitions, Bogacki–Shampine 3(2) embedded Runge–Kutta
Butcher tableau analysis, step-size controller saturation theorem (Proposition 1), repaired
accept/reject controllers (`PureRK3(2)` and `FixedRK3Adam`), and preconditioned SGLD update from
`arXiv:2607.14516v1`, verified under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Source & Attribution

- **Title**: *Adaptive Runge-Kutta Step Control Buys Training Loss, Not Generalization: An Honest Compute-Matched Study of RK-Adam Optimizers*
- **Author(s)**: Akhilesh Gogikar
- **Copyright**: Copyright © 2026 Akhilesh Gogikar (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2607.14516 (`arXiv:2607.14516v1`); arXiv cs.LG (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` file are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Notes

None.

## Scope

This formalization covers all mathematical definitions, equations, structural diagnostics, and
Proposition 1 in `arXiv:2607.14516v1` under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`), with no imported megatheorems or custom axioms. The empirical
MNIST multi-layer perceptron training experiments reported in Tables 1–5 and Figures 1–4 are
experimental evaluations rather than mathematical theorems.

## Section-to-Module Mapping

| Source Section (`arXiv:2607.14516v1`) | Lean Module | Key Declarations |
| :--- | :--- | :--- |
| Section 2: Bogacki–Shampine 3(2) embedded Runge–Kutta pair | `PaperLib.NumericalAnalysis.TimeIntegration.BogackiShampine` | `NumericalAnalysis.bogackiShampineTableau`, `bogackiShampineTableau_isExplicit`, `bogackiShampineTableau_isNodeConsistent`, `bogackiShampineTableau_isStifflyAccurate`, `bogackiShampineTableau_isOrderThree`, `bogackiShampineTableau_embedded_isOrderTwo`, `not_bogackiShampineTableau_embedded_isOrderThree`, `bogackiShampineTableau_fsal_stage_eq_stageOut` |
| Section 1 (including Section 1.1), Section 2 (Eq. (1), Eq. (2)), & Section 5 | `Papers.arxiv_2607_14516.BogackiShampineAdam` | `bsStage1`, `bsStage2`, `bsStage3`, `rk3AveragedGrad`, `rk2EmbeddedGrad`, `bogackiShampineTableau_stageOut_neg_grad`, `bogackiShampineTableau_embeddedStageOut_neg_grad`, `bogackiShampineTableau_errorEstimate_neg_grad`, `pureRK3_fsal_stage_valid`, `minibatch_fsal_reuse_grad3_perturbation`, `adamPreconditioned_vs_rawRK3_displacement`, `adamPostStep_sub_rawRK3_explicitStage3`, `scaledErrorComponent`, `rmsNormalizedError`, `rmsNormalizedError_anti_rho`, `growthFactor`, `clipStep`, `controllerNextStep`, `rk3AdamGrad3`, `rk3AdamGrad2`, `rk3AdamNormalizedError`, `rk3AdamStep`, `rk3AdamRollout`, `fixedScheduleRK3AdamStep`, `fixedScheduleRK3AdamRollout` |
| Section 5 (Proposition 1) & Section 5.1 | `Papers.arxiv_2607_14516.ControllerSaturation` | `saturationThreshold`, `saturationThreshold_eq`, `abs_saturationThreshold_sub_approx`, `le_saturationThreshold_iff_two_le`, `growthFactor_eq_two_iff`, `controllerNextStep_eq_min_two_mul`, `saturatedStep_hmax_fixedPoint`, `saturatedStep_iterate_eq_min_two_pow`, `saturatedStep_eq_hmax_of_int_ceil_logb_le`, `saturatedStep_eq_hmax_of_nat_ceil_logb_le`, `saturatedStep_default_two_lr_eq_hmax`, `saturatedStep_eight_lr_eq_hmax`, `rk3AdamRollout_eq_fixedSchedule_of_saturated`, `rk3AdamRollout_snd_eq_hmax_of_saturated`, `proposition_controller_saturation`, `proposition_controller_saturation_of_mem_Icc`, `rk3AdamRollout_bitIdentical_of_saturated`, `rk3AdamRollout_bitIdentical_of_le_of_tighter_saturated`, `exists_fin2_rk3Adam_saturated_bitIdentical` |
| Section 2, Section 5, & Section 5.1 | `Papers.arxiv_2607_14516.TrajectoryDiagnostics` | `rk3AdamFSALStep`, `rk3AdamFSALRollout`, `rk3AdamFSALRollout_autonomous_eq`, `rk3AdamFSALRollout_bitIdentical_of_saturated`, `rk3AdamFSALStep_minibatch_perturbation`, `stochasticRK3EvalCount`, `fullBatchFSALEvalCount`, `fullBatchFSALEvalCount_lt_stochastic`, `rk3AdamStep_always_accepts`, `rk3AdamStep_accepts_despite_large_error`, `rk3AdamGrad2_sub_rawRK2`, `rk3AdamErrorVec_sub_bogackiShampine`, `rk3AdamRollout_eq_adamRollout_of_saturated_from_pinning`, `rk3AdamRollout_eq_adamRollout_of_pinned_at`, `saturatedStep_eq_hmax_from_step`, `section5_sweep_cube_pinned` |
| Section 5 (Proposition 1) | `Papers.arxiv_2607_14516.InfiniteHorizonWitness` | `exists_fin2_rk3Adam_allSteps_saturated` |
| Section 6 & Section 7 (Eq. (3)) | `Papers.arxiv_2607_14516.RepairedController` | `growthFactor_le_nine_tenths_of_one_lt`, `pureRK3NormalizedError`, `repairedPureRK3Step`, `repairedPureRK3Step_fst_of_accept`, `repairedPureRK3Step_fst_of_reject`, `repairedPureRK3Step_snd_lt_of_reject`, `adamAppliedDirection`, `fixedRK3AdamAppliedError`, `repairedRK3AdamStep`, `fixedRK3AdamStep`, `fixedRK3AdamStep_fst_of_accept`, `fixedRK3AdamStep_fst_of_reject`, `fixedRK3AdamStep_snd_lt_of_reject`, `pSGLDPreconditioner`, `pSGLDPreconditioner_pos`, `pSGLDPreconditioner_le_inv_eps`, `pSGLDStep`, `pSGLDStep_temp_zero`, `pSGLDStep_temp_zero_indep_noise`, `exists_fin2_repairedPureRK3_tolerance_separation`, `exists_fin2_fixedRK3Adam_tolerance_separation` |
| Section 6, Table 4, & Section 7 (Eq. (3)) | `Papers.arxiv_2607_14516.RepairedRolloutsAndSGLD` | `adamStep_params_eq_sub_appliedDirection`, `fixedRK3AdamAppliedError_eq_params_diff`, `repairedPureRK3Step_fsal_valid_of_accept`, `repairedPureRK3Step_fsal_stage_eq_of_accept`, `fixedScheduleRK3AdamRollout_const_of_init_hmax`, `repairedPureRK3Rollout`, `repairedPureRK3Rollout_fst_of_rejects`, `repairedPureRK3Rollout_snd_le_of_rejects`, `repairedPureRK3Rollout_snd_eq_hmax_of_saturated`, `rk3AdamStep_ne_fixedRK3AdamStep_of_reject`, `fixedRK3AdamRollout`, `fixedRK3AdamRollout_fst_of_rejects`, `fixedRK3AdamRollout_snd_le_of_rejects`, `fixedRK3AdamAcceptCount`, `fixedRK3AdamRejectCount`, `fixedRK3AdamAcceptCount_eq_of_accepts`, `fixedRK3AdamAcceptCount_add_rejectCount`, `fixedRK3AdamRollout_step_eq_acceptCount`, `fixedRK3AdamRollout_eq_fixedSchedule_of_saturated`, `pSGLDVariance`, `pSGLDVariance_strictMono_temp`, `pSGLDStep_gaussian_law`, `pSGLDStep_gaussian_law_temp_zero`, `pSGLDStep_pi_gaussian_law` |
