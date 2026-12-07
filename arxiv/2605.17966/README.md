# Control-Channel Informativity for Koopman EDMDc under Behavior-Policy Data (`arXiv:2605.17966`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Yue Wu, *"Control-Channel Informativity for Koopman EDMDc under Behavior-Policy Data"* (`arXiv:2605.17966`, 2026-05-18, `math.OC`), placed strictly inside `namespace Papers.arxiv_2605_17966` and verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Control-Channel Informativity for Koopman EDMDc under Behavior-Policy Data*
- **Author(s)**: Yue Wu
- **Copyright**: Copyright © 2026 Yue Wu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2605.17966 (`arXiv:2605.17966v1`); arXiv math.OC
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every mathematical definition, assumption, lemma, proposition, theorem, corollary, and proof argument from Sections 2–6 and Appendices A–C of `arXiv:2605.17966` is formalized `sorry`-free under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with joint non-vacuity witnesses exercising the main algebraic, probabilistic, information-theoretic, and feedback-margin theorems.

- Section 1 (`Figure 1` / `\label{fig:concept}`) is a conceptual summary diagram, and Section 7 together with Appendix D and the companion code repository report numerical simulation sweeps (scalar OLS, clipped Duffing/Van der Pol/Lorenz rollouts) rather than formal mathematical claims; empirical plots and numerical tables are not formalized.
- The fixed-design sub-Gaussian bound (`fixedDesign_subgaussian_bound`) proves the explicit universal constant `c = 2 * Real.sqrt 6`, and the closed-loop martingale bound (`thm_martingale`) proves the existential `∃ c > 0` statement via the explicit `c = Real.sqrt 2` theorem `thm_martingale_sqrt_two`.

## Module Map & Paper Correspondence

| Lean Module | Paper Reference | Main Declarations (`Papers.arxiv_2605_17966.*`) |
| --- | --- | --- |
| [arxiv-2605.17966.lean](Papers/arxiv_2605_17966/) | Top-level re-export | Publicly re-exports all 7 submodules below |
| [Defs.lean](Papers/arxiv_2605_17966/Defs.lean) | §2 (`eq:edmdc`, Defs. 1–2, `eq:cint`), §3 (`eq:bhat`), §4 (`eq:regschur`) | `jointFeatureMatrix`, `empInfoMatrix`, `creg`, `stateProj`, `stateProjCompl`, `residualInput`, `cint`, `edmdcObjective`, `IsEDMDcMinimizer`, `IsControlSampleIdentifiable`, `bHat`, `ridgeGramMatrix`, `ridgeEstimator`, `ridgeEstimatorA`, `ridgeEstimatorB`, `regSchurComplement` |
| [Schur.lean](Papers/arxiv_2605_17966/Schur.lean) | §2 Prop. 1 (`prop:schur`, `eq:schur`), App. A | `empResidualCov_eq_schur`, `empInfoMatrix_posDef_iff_empResidualCov_posDef`, `creg_pos_iff_cint_pos`, `inv_jointFeatureGram_toBlocks₂₂`, `prop_schur` |
| [Deterministic.lean](Papers/arxiv_2605_17966/Deterministic.lean) | §3 Thm. 1 (`thm:deterministic`, `eq:bhat`, `eq:berr`, `eq:counterfactual`, `eq:fixeddesign`), App. B | `isEDMDcMinimizer_b_eq_bHat`, `bHat_sub_eq`, `isControlSampleIdentifiable_iff_cint_pos`, `counterfactual_error_of_cint_eq_zero`, `thm_deterministic`, `l2_opNorm_residual_pinv`, `l2_opNorm_residual_bias_le`, `fixedDesign_subgaussian_bound` |
| [ClosedLoop.lean](Papers/arxiv_2605_17966/ClosedLoop.lean) | §4 Assump. 1 (`ass:adapted`), Thm. 2 (`thm:martingale`, `eq:martbound`), App. C | `regSchurComplement_posDef`, `inv_ridgeGramMatrix_toBlocks₂₂`, `ridgeInvSqrt`, `l2_opNorm_ridgeInvSqrt_mul_inj`, `norm_ridgeEstimatorB_sub_le`, `IsAdaptedTransitionNoise`, `thm_martingale_sqrt_two`, `thm_martingale`, `nonvacuity_witness_thm_martingale` |
| [ScalarModel.lean](Papers/arxiv_2605_17966/ScalarModel.lean) | §5 (`eq:u_perp_var`, dither scaling) | `ScalarLatent`, `scalarTrajectory`, `scalarTrajectory_confound_shift`, `scalarTrajectory_eq_of_dither_zero`, `scalarLatentMeasure`, `scalarTrajLaw`, `scalarConfoundedLaw`, `not_identifiable_of_dither_zero`, `integral_residual_sq_eq_dither_sq`, `cint_scalar_dither`, `cint_unit_eq_mean_sq_of_orthog` |
| [ScalarDither.lean](Papers/arxiv_2605_17966/ScalarDither.lean) | §5 Prop. 2 (`prop:scaling`, `eq:crlb`) | `pairShiftedMeasure`, `hasScoreAt_scalarConfoundedLaw`, `fisherInfo_scalarConfoundedLaw`, `fisherInfo_scalarConfoundedLaw_dither_zero`, `prop_scaling_crlb`, `prop_scaling_crlb_unbiased`, `condFixedXLaw`, `hasScoreAt_condFixedXLaw`, `fisherInfo_condFixedXLaw`, `condFixedXLaw_crlb`, `nonvacuity_witness_prop_scaling` |
| [Feedback.lean](Papers/arxiv_2605_17966/Feedback.lean) | §6 Cor. 1 (`cor:feedback`) | `closedLoopOp`, `cor_feedback`, `edmdc_feedback_robustness_deterministic`, `edmdc_feedback_robustness_fixedDesign`, `edmdc_feedback_robustness_martingale`, `nonvacuity_witness_edmdc_feedback`, `nonvacuity_witness_edmdc_feedback_fin2`, `nonvacuity_witness_confounding`, `nonvacuity_witness_fixedDesign_feedback`, `nonvacuity_witness_martingale_feedback` |
