# Autoregression-Free Neural Operators for Time-Dependent PDEs (`arXiv:2605.25413v3`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of the theoretical error-propagation analysis, Fourier neural operator spectral bounds, parameter-conditioned latent flow dynamics, and training loss characterizations from *Autoregression-Free Neural Operators for Time-Dependent PDEs*.

## Formalization Notes

**Paper**: *Autoregression-Free Neural Operators for Time-Dependent PDEs* (`arXiv:2605.25413v3`)

- **Proposition 3 ratio bounds and step decomposition (Appendix B.3, `arxiv.tex:1959-1985, 2007-2058`)**: To avoid degenerate division-by-zero behavior in Lean (`x / 0 = 0`), the ratio bounds `rollout_error_ratio_ge`, `rollout_error_ratio_isOmega`, `rollout_error_ratio_isOmega_of_tendsto`, and `rollout_error_ratio_isOmega_from_prop2` make explicit the denominator-positivity guard (`0 < cumulativeRolloutError eA K` and eventual positivity as `K → ∞`), complemented by the division-free cross-multiplied comparison `rollout_error_ratio_mul_le`. For abstract sequences `eA`, the per-step decomposition `eA i ≤ (1 - w) * η + DA i` used in the proof of Proposition 3 is stated explicitly, while `afno_cumulative_error_from_prop2` and `rollout_error_ratio_isOmega_from_prop2` derive it directly from Proposition 2 (`IsDecoderLipschitz` and `reconResidual ≤ (1 - w) * η`).
- **Induced latent flow commutation residual (Section 4.3 & Appendix B.2, `arxiv.tex:420-443, 593-597, 1726-1843`)**: The general Proposition 2 bound `afno_physical_rollout_error_le` (`z = rolloutIterate ΨStep z₀`) matches the paper without extra assumptions. When specializing to the Section 4.3 induced flow `inducedLatentFlow` (`Ψ = Enc ∘ ΦStep ∘ Dec`) along `z_k = Enc (u_k)`, `afno_physical_error_le_induced` explicitly retains the `Dec ∘ Enc` projection residual; under exact autoencoder inversion (`Dec (Enc u') = u'`), `afno_physical_error_le_induced_exact` eliminates this residual and recovers the clean bound.

## Source & Attribution

- **Title**: *Autoregression-Free Neural Operators for Time-Dependent PDEs*
- **Author(s)**: Jiaquan Zhang, Caiyan Qin, Haoyu Bian, Libin Cai, Yi Lu, Chaoning Zhang, Wei Dong, Yuanfang Guo, Yang Yang, Heng Tao Shen
- **Copyright**: Copyright © 2026 Jiaquan Zhang, Caiyan Qin, Haoyu Bian, Libin Cai, Yi Lu, Chaoning Zhang, Wei Dong, Yuanfang Guo, Yang Yang, Heng Tao Shen (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2605.25413 (`arXiv:2605.25413v3`); arXiv cs.LG (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode).
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` constitute an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Formalized mathematical scope**: Covers all compiled mathematical assumptions, definitions, propositions, remarks, FNO spectral/conditioning constructions, training loss functionals, and proofs in Sections 3–4 and Appendix B of `arxiv.tex` (`arXiv:2605.25413v3`), plus architectural stability bridges and a concrete non-degenerate `ZMod 4` Fourier semigroup joint realization.
- **Excluded non-theorem material**: Experimental PDEBench benchmarks, GPU runtime/FLOP tables, training hyperparameters, and qualitative visualizations in Section 5 and Appendix A are empirical/engineering content outside the mathematical theorem scope.

## Module Map

- `Papers/arxiv_2605_25413/Defs.lean`: Semigroup flows (`SemigroupFlow`), autoregressive and explicit-Euler latent rollouts, local consistency and reconstruction errors, FNO `spectralMultiplier` / `spectralConv` / `FourierLayer` / `stackedFourierLayers` on finite abelian periodic grids (`PiLp 2`, `AddChar.dft`, `AddChar.dftInv`), periodic `centralDiff`, and loss functionals (`flowMatchingLoss`, `reconLoss`, `rolloutLoss`, `totalLoss`).
- `Papers/arxiv_2605_25413/ErrorPropagation.lean`: Section 3 and Appendix B analysis—Assumptions 1–5, Propositions 1–3, Remarks 1–2, uniform local-error and geometric-series bounds, `exp(L_v T)` horizon scaling, neutral `Θ(K² η)` vs linear `O(K η)` accumulation, and guarded `Ω(K)` ratio bounds.
- `Papers/arxiv_2605_25413/SpectralOperators.lean`: Section 4.2–4.5 Parseval–Plancherel `L²` operator and Lipschitz bounds for mode-truncated spectral convolutions and stacked Fourier layers, parameter-uniform Lipschitz bounds for `latentVectorField`, discrete periodic `H¹` stability bounds, and vanishing characterizations of `reconLoss`, `flowMatchingLoss`, `rolloutLoss`, and `totalLoss`.
- `Papers/arxiv_2605_25413/JointStability.lean`: End-to-end Section 3–4 architecture stability bridges and `joint_nonvacuity_fourier_semigroup`, a non-degenerate `ZMod 4` dispersive Fourier semigroup witness jointly realizing Assumptions 1–5 and Propositions 1–3.

## Paper-to-Lean Correspondence

| Source Reference (`arxiv.tex`, `arXiv:2605.25413v3`) | Lean 4 Declarations (`Papers.arxiv_2605_25413`) |
|:--- |:--- |
| Semigroup flow & uniform-step iteration (Sec. 3.1, eqs. (1)–(2)) | `SemigroupFlow`, `SemigroupFlow.iterate_eq`, `rolloutIterate`, `rolloutError`, `localApproxError` |
| Assumption 1 (Sec. 3.1, App. B.1) | `IsAutoregressiveLipschitz`, `isAutoregressiveLipschitz_iff`, `IsAutoregressiveLipschitz.norm_sub_le` |
| Proposition 1 & uniform/geometric bounds (Sec. 3.1, App. B.1) | `autoregressive_one_step_error_le`, `autoregressive_rollout_error_le`, `autoregressive_rollout_error_le_gronwall`, `autoregressive_rollout_error_le_semigroup`, `autoregressive_rollout_error_le_uniform`, `autoregressive_rollout_error_le_uniform_geom`, `autoregressive_rollout_error_le_one` |
| Remark 1: amplification & `Dec ∘ Enc` feedback (Sec. 3.1) | `autoregressive_homogeneous_tendsto_atTop`, `reconResidualMap`, `autoregressive_encoder_decoder_feedback_le`, `autoregressive_encoder_decoder_post_feedback_le` |
| Assumptions 2–3 (Sec. 3.2, App. B.2) | `IsLatentDynamicsLipschitz`, `IsDecoderLipschitz` |
| Proposition 2 & induced latent flow (Sec. 3.2, Sec. 4.3, App. B.2) | `eulerStep`, `latentRollout`, `latentConsistencyError`, `decodedError`, `reconResidual`, `inducedLatentFlow`, `latent_one_step_error_le`, `latent_rollout_error_le`, `latent_rollout_error_le_uniform`, `decoded_error_le`, `decoded_rollout_error_le`, `afno_physical_error_le`, `afno_physical_rollout_error_le`, `afno_physical_error_le_induced`, `afno_physical_error_le_induced_exact` |
| Remark 2: `exp(L_v T)` scaling (Sec. 3.2, App. B.2) | `latent_amplification_le_exp_horizon`, `latent_amplification_ceil_div_le_exp`, `latent_amplification_tendsto_exp`, `afno_amplification_lt_autoregressive_and_tendsto_zero` |
| Assumptions 4–5 (App. B.3) | `IsFairOneStepConsistency`, `HasBoundedLatentGain` |
| Proposition 3: `Θ(K² η)` vs `O(K η)` & `Ω(K)` ratio (App. B.3) | `cumulativeRolloutError`, `afno_cumulative_error_le`, `afno_cumulative_error_isBigO`, `afno_cumulative_error_from_prop2`, `sum_Icc_one_nat_mul`, `fno_cumulative_error_isTheta`, `fno_cumulative_error_isEquivalent_and_isTheta`, `fno_neutral_realization_from_prop1`, `rollout_error_ratio_mul_le`, `rollout_error_ratio_ge`, `rollout_error_ratio_isOmega`, `rollout_error_ratio_isOmega_of_tendsto`, `rollout_error_ratio_isOmega_from_prop2` |
| FNO spectral layers & mode truncation (Sec. 4.2) | `IsModeTruncated`, `spectralMultiplier`, `spectralConv`, `FourierLayer`, `fourierLayerMap`, `stackedFourierLayers`, `norm_dft_piLp_sq`, `norm_dftInv_piLp_sq`, `norm_spectralMultiplier_le`, `norm_spectralConv_le`, `lipschitzWith_spectralMultiplier`, `lipschitzWith_spectralConv`, `lipschitzWith_fourierLayerMap`, `lipschitzWith_stackedFourierLayers` |
| Parameter conditioning & residual latent field (Sec. 4.4) | `alignParam`, `concatLatentParam`, `isometry_concatLatentParam`, `residualSpecLayer`, `lipschitzWith_residualSpecLayer`, `latentVectorField`, `lipschitzWith_latentVectorField`, `lipschitzWith_latentVectorField_of_opNNNorm`, `lipschitzWith_latentVectorField_split` |
| Central differences & loss functionals (Sec. 4.3, Sec. 4.5) | `centralDiff`, `norm_centralDiff_le`, `flowMatchingLoss`, `reconLoss`, `reconLoss_ge_norm_sq`, `reconLoss_le_mul_norm_sq`, `reconLoss_eq_zero_iff`, `flowMatchingLoss_eq_zero_iff`, `latentConsistencyError_eq_zero_of_flowMatchingLoss_eq_zero`, `rolloutLoss`, `rolloutLoss_eq_zero_iff`, `totalLoss`, `totalLoss_eq_zero_iff`, `totalLoss_components_eq_zero_iff` |
| Sec. 3–4 bridges & joint non-vacuity realization | `isDecoderLipschitz_stackedFourierLayers`, `isLatentDynamicsLipschitz_latentVectorField`, `afno_spectral_rollout_error_le`, `reconResidual_le_of_reconLoss_le`, `afno_rollout_exact_of_totalLoss_zero`, `joint_nonvacuity_fourier_semigroup` |
