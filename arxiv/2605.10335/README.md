# PowerStep: Memory-Efficient Adaptive Optimization via $\ell_p$-Norm Steepest Descent

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *PowerStep: Memory-Efficient Adaptive Optimization via $\ell_p$-Norm Steepest Descent*
- **Author(s)**: Yao Lu, Dengdong Fan, Shixun Zhang, Yonghong Tian
- **Copyright**: Copyright © 2026 Yao Lu, Dengdong Fan, Shixun Zhang, Yonghong Tian (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2605.10335 (`arXiv:2605.10335v2`); arXiv cs.LG (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview and Scope

This directory contains a complete Lean 4 formalization of the mathematical theory of **PowerStep** from `arXiv:2605.10335v2`, built on canonical Euclidean carriers (`EuclideanSpace ℝ (Fin d)`, `Convex.lpNorm`, `TauCeti.HasLipschitzGrad`, `Optimization.HasHolderGradOn`) and probability spaces (`MeasureTheory.Measure Ω`, `ProbabilityTheory.iCondIndepFun`, `Measure.infinitePi`) strictly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero custom axioms or external megatheorems. PowerStep applies the coordinate-wise signed power transform

$$\Phi_\beta(\mathbf{x}) = \mathrm{sign}(\mathbf{x}) \odot |\mathbf{x}|^\beta \qquad (\beta \in [0, 1])$$

directly to a heavy-ball momentum buffer $\mathbf{m}_t = \gamma \mathbf{m}_{t-1} + \mathbf{g}_t$, achieving coordinate-wise adaptive preconditioning $\mathbf{D}_t = \mathrm{diag}(|\mathbf{m}_t|^{\beta - 1})$ without storing a second-moment accumulator.

All definitions, assumptions (`assum:regularity` and `assum:oracle` in the dual $(p, q)$ norm pair), Lemmas 1–4, Theorem 1 (`\label{thm:convergence}`, finite-horizon $O(T^{-1/2})$ stationarity bound plus explicit $C_\beta$-weighted noise residual), Corollaries 1–3 (`cor:vanishing`, `cor:growth`, `cor:batch`), Euclidean-to-native dimension conversions, Section 4 and Appendix C quantization sensitivity / overshoot analyses, the momentum variance-reduction calculation in Appendix B.5, and non-vacuity witnesses for every main regime are formally proved. Section 5 (`main.tex`) and the remaining experimental subsections in Appendices A–B report empirical Transformer pretraining and fine-tuning results and contain no formal mathematical theorems.

## Formalization Notes

None.

## Section-to-Module Mapping

| Source Section (`arXiv:2605.10335v2`) | Lean Module | Key Declarations |
| :--- | :--- | :--- |
| Section 2.1 (`main.tex`): Steepest descent on $\ell_p$-norm geometry | `Papers/arxiv_2605_10335/SignedPower.lean` | `Convex.lpNorm` comparisons, `lpSteepestDir`, `lpNorm_lpSteepestDir_eq_one`, `inner_lpSteepestDir_eq`, `inner_lpSteepestDir_le_of_lpNorm_le_one` |
| Section 2.2–2.3 & Algorithm 1 (`main.tex`) | `Papers/arxiv_2605_10335/SignedPower.lean`, `Papers/arxiv_2605_10335/Assumptions.lean` | `scalarSignedPower`, `signedPower`, `signedPower_beta_zero_apply`, `signedPower_beta_one`, `precondDiag`, `signedPower_apply_eq_precondDiag_mul`, `powerStepStep`, `powerStepRollout`, `powerStepRollout_momentum_unroll`, `powerStepStep_fst_eq_decoupled_wd`, `not_commute_signedPower_heavyBall` |
| Section 3 & Appendix D (`theory_main.tex`, `proofs.tex`) | `Papers/arxiv_2605_10335/SignedPower.lean` | `dualExp`, `inner_signedPower_self`, `lpNorm_dual_signedPower`, `abs_scalarSignedPower_sub_le`, `lpNorm_dual_signedPower_sub_le`, `youngConst`, `two_rpow_mul_abs_le_half_rpow_add_youngConst`, `lpNorm_sum_rpow_le_weighted`, `norm_sq_le_rpow_mul_lpNorm_rpow` |
| Section 3 & Appendix D (`theory_main.tex`, `proofs.tex`) | `Papers/arxiv_2605_10335/Assumptions.lean` | `IsDualSmooth`, `IsBoundedBelow`, `HasBoundedDualGrad`, `isDualSmooth_of_isLSmooth`, `hasBoundedDualGrad_of_hasBoundedGradient`, `stochTheta`, `stochMomentum`, `gradNoise`, `signalTerm`, `noiseTerm`, `driftTerm`, `driftTerm_lpNorm_le`, `HasCondLpNoiseBound`, `hasCondLpNoiseBound_of_condEuclideanVariance`, `integrable_obj_stochTheta` |
| Appendix D (`proofs.tex`, descent) | `Papers/arxiv_2605_10335/MomentumDescent.lean` | `theoryM`, `theoryD`, `theoryA`, `theoryB`, `theoryC1`, `theoryC2`, `theoryCBeta`, `theoryRT`, `driftRMSBound`, `expected_update_lpNorm_sq_le`, `expected_noiseTerm_lpNorm_rpow_le`, `sum_expected_noiseTerm_lpNorm_rpow_le`, `sqrt_expected_driftTerm_lpNorm_sq_le`, `expected_driftTerm_mul_update_le`, `expected_driftTerm_lpNorm_rpow_le`, `expected_alignment_ge`, `telescoped_expected_inner_le` |
| Section 3 & Appendix D (`theory_main.tex`, `proofs.tex`) | `Papers/arxiv_2605_10335/Convergence.lean` | `master_stationarity_bound`, `finite_horizon_stationarity_bound`, `avg_expected_grad_norm_sq_le_stationarity`, `min_step_expected_grad_norm_sq_le_stationarity`, `vanishing_noise_zero_rate`, `vanishing_noise_tendsto_zero`, `HasCondRelativeNoiseBound`, `relative_noise_stationarity_bound`, `relative_noise_avg_grad_norm_sq_le` |
| Appendix D (`proofs.tex`) | `Papers/arxiv_2605_10335/Corollaries.lean` | `minibatchGrad`, `minibatch_condEuclideanVariance_le`, `minibatch_hasCondLpNoiseBound`, `minibatch_noise_lpNorm_rpow_le`, `minibatch_vanishing_residual_tendsto_zero`, `minibatch_linear_batch_rate`, `minibatch_cor_nonvacuous`, `euclidean_finite_horizon_stationarity_bound` |
| Standing-hypothesis non-vacuity witnesses & scalar unbiased-noise example (`proofs.tex:198`) | `Papers/arxiv_2605_10335/Witnesses.lean` | `witness3DObj`, `witness3DGrad`, `cyclicMeasure`, `cyclicFiltration`, `powerStep_standing_hypotheses_nonvacuous`, `vanishing_noise_zero_nonvacuous`, `relative_noise_nonvacuous`, `integral_signedPower_unbiasedAsymmetricRV_ne_zero` |
| Section 4 & Appendix C (`main.tex`, `quantization_analysis.tex`, `\label{eq:quant-recursion}`–`\label{eq:relative-power-sensitivity}`) | `Papers/arxiv_2605_10335/Quantization.lean` | `lowPrecisionPowerStepStep`, `IsInt8Quantized`, `int8QuantizeCode`, `int8DynamicQuantize`, `memory_bytes_per_param_int8`, `quantizedBuffer`, `quantizedAccumulator`, `quantStateErr`, `lpNorm_quantStateErr_le`, `lpNorm_dual_signedPower_quantizedAccumulator_sub_le`, `abs_scalarSignedPower_add_sub_div_le`, `adamRecipSqrt`, `adamRecipSqrt_round_zero_ratio`, `adamSecondMomentRollout_smul` |
| Appendix C & Appendix B.5 (`sign_sensitivity.tex`, `additional_experiments.tex`) | `Papers/arxiv_2605_10335/Sensitivity.lean` | `sign_zero_crossing_jump`, `signedPower_zero_crossing_jump`, `scalarQuad`, `scalarQuad_signStep_lt_iff`, `signStep_two_cycle`, `scalarQuad_signedPowerStep_lt_iff`, `scalarQuad_signedPowerStep_overshoot_near_zero`, `heavyBallUnroll_smul`, `norm_heavyBall_increment_eq_inv_one_sub_mul_ema`, `signedPower_constGrad_momentum`, `expected_normalized_constGrad_momentum_noise_norm_sq_le` |
