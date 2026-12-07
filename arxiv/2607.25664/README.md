# Contextual Deconvolution for Variance-Stable Demand Sensing: Kernel-Modulated Operators in Promotional Retail

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical theory and algorithms from Mohammad Forouhesh, *"Contextual Deconvolution for Variance-Stable Demand Sensing: Kernel-Modulated Operators in Promotional Retail"* (`arXiv:2607.25664v1`).

## Source & Attribution

- **Title**: *Contextual Deconvolution for Variance-Stable Demand Sensing: Kernel-Modulated Operators in Promotional Retail*
- **Author(s)**: Mohammad Forouhesh
- **Copyright**: Copyright © 2026 Mohammad Forouhesh (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2607.25664 (`arXiv:2607.25664v1`); arXiv cs.LG (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Formalized Version**: `arXiv:2607.25664v1` (compiled LaTeX source `main.tex` and `sections/{abstract,introduction,related_work,method,experiments,conclusion,appendix}.tex`).
- **Mathematical Scope**: All formalizable mathematical definitions, algorithms, and theoretical guarantees across the main text and appendices are formalized in `namespace Papers.arxiv_2607_25664`:
  1. Parametric supply-chain kernel families (impulse, exponential decay, and surge-and-vacuum difference-of-exponentials), causal context-modulated banded operators, discrete first- and second-difference smoothers, IRLS tridiagonal normal matrices, and Henrici departure-from-normality bounds for single-event Toeplitz operators.
  2. Convexity of the contextual deconvolution objective, positive semidefiniteness of the block Hessian via Schur complements, and spectral Lipschitz smoothness bounds.
  3. Exact profiling reduction of the joint baseline-plus-shock objective to a profiled Lasso via the Tikhonov smoother $S_\lambda = (I + \lambda_s L^\top L)^{-1}$ and projection $P = I - S_\lambda$, together with effective noise decomposition and smoothing-bias bounds.
  4. Two-stage estimation: Stage 1 Huber detrending convexity, coset strong convexity, and IRLS normal-equation uniqueness; Stage 2 distributed-lag ridge regression closed-form solution and finite-sample sub-Gaussian $\ell_2$ estimation bound; and Stage 4 two-stream forecasting error bounds.
  5. Support recovery, sign recovery under $\beta$-min, and three-term baseline error decomposition under mutual incoherence and restricted eigenvalue conditions (`AssumptionA`), together with nullspace characterizations of the smoothing bias.
  6. Error propagation for estimated kernels in the two-stage pipeline, temporal Variance Ratio inflation bounds, and a concrete non-degenerate intended-domain joint witness on a multi-lag carryover configuration with a second-difference smoother.
  7. Coordinatewise sample median partial pooling, exponential concentration under a category median margin condition, and excess-risk bounds.
- **Out-of-Scope Material**: Empirical benchmark evaluations, dataset preprocessing pipelines, and numerical tables on the M5 and Favorita retail datasets (`sections/experiments.tex` and experimental appendices) are empirical experiments rather than formal mathematical statements and are not formalized.

## Module Overview & Source Correspondence

| Module | Source Sections & Labels | Key Lean Declarations (`Papers.arxiv_2607_25664.*`) |
|:--- |:--- |:--- |
| [`Operators.lean`](Papers/arxiv_2607_25664/Operators.lean) | `sec:method` (`tab:kernel_families`, `eq:operator`), `app:convergence`, `app:edmd` | `impulseKernel`, `expDecayKernel`, `doeKernel`, `causalShiftMatrix`, `contextModulatedOp`, `isUnit_contextModulatedOp`, `l2_opNorm_contextModulatedOp_le_l1`, `l2_opNorm_contextModulatedOp_le_l2`, `firstDiffMatrix`, `secondDiffMatrix`, `tridiagNormalMatrix_entries`, `henriciNumber`, `singleEventToeplitz`, `henriciNumber_singleEventToeplitz_eq` |
| [`Convexity.lean`](Papers/arxiv_2607_25664/Convexity.lean) | `sec:method` (`eq:convex_decomp`), `app:convexity`, `app:complexity`, `app:convergence` | `cdSmoothPart`, `cdObjective`, `cdHessian`, `convexOn_cdSmoothPart`, `convexOn_cdObjective`, `posDef_smoothPrior`, `posSemidef_schurComplement`, `posSemidef_cdHessian`, `l2_opNorm_cdHessian_le`, `cdSmoothPart_quadratic_expansion` |
| [`Profiling.lean`](Papers/arxiv_2607_25664/Profiling.lean) | `app:theory-setup` (`lem:profile`, `eq:profiled`, `eq:effective-noise`, `eq:hbound`) | `psdSqrt`, `smootherMatrix`, `profileProjMatrix`, `profileProjSqrt`, `profiledDesign`, `profiledLassoObjective`, `cdObjective_eq_profiledLassoObjective_add`, `isMinOn_cdObjective_iff_profiled`, `effectiveNoise_decomp`, `smoothingBias_norm_le`, `l2_opNorm_smootherMatrix_le_one`, `l2_opNorm_profileProjSqrt_le_one` |
| [`PartialPooling.lean`](Papers/arxiv_2607_25664/PartialPooling.lean) | `sec:method` (Partial Pooling), `app:theory` (`ass:margin`, `thm:pooling`, `eq:pool-conc`, `eq:excess-risk`) | `sampleMedian`, `coordSampleMedian`, `IsMedianMargin`, `isMedianMargin_maxDev_half`, `descent_lemma_segment`, `pooling_concentration`, `excess_risk_of_linf_le`, `pooling_concentration_and_excess_risk` |
| [`TwoStageEstimation.lean`](Papers/arxiv_2607_25664/TwoStageEstimation.lean) | `sec:method` (Two-Stage, Two-Stream), `app:convergence`, `app:theory` (`prop:ridge`, `eq:ridge-bound`), `app:architecture` | `huberLoss`, `stage1HuberObjective`, `strongConvexOn_stage1HuberObjective`, `posDef_tridiagNormalMatrix`, `tridiagNormalMatrix_unique_solution`, `stage2DesignMatrix`, `stage2RidgeEstimator`, `stage2RidgeEstimator_isMinOn_and_unique`, `ridge_kernel_estimation_bound`, `twoStreamForecast`, `twoStreamForecast_error_le`, `twoStreamForecast_error_le_l2` |
| [`Identifiability.lean`](Papers/arxiv_2607_25664/Identifiability.lean) | `app:theory-setup`, `app:theory` (`ass:A`, `thm:identifiability`, `eq:baseline-bound`) | `profileProjSqrt_mulVec_eq_zero_iff`, `profileProjSqrt_secondDiff_eq_zero_iff`, `AssumptionA`, `lasso_primal_dual_recovery`, `effectiveNoise_and_smoother_prob_bound`, `identifiability_and_baseline_error`, `identifiability_and_baseline_error_contextModulated`, `exists_assumptionA_witness` |
| [`VarianceRatio.lean`](Papers/arxiv_2607_25664/VarianceRatio.lean) | `sec:vr_justification`, `app:theory` (`thm:twostage`, `eq:A5prime`, `eq:E-def`, `cor:vr`, `eq:vr-final`), `app:vr_justification` | `l2_opNorm_contextModulatedOp_sub_le`, `norm_contextModulatedOp_sub_mulVec_le`, `twoStage_error_propagation_of_opNorm`, `twoStage_error_propagation`, `centeringProj`, `temporalStd`, `temporalVar`, `varianceRatio`, `temporal_vr_bound`, `twoStage_temporal_vr_bound`, `exists_intended_domain_cd_witness` |
| [`../arxiv-2607.25664.lean`](Papers/arxiv_2607_25664/) | Full paper umbrella | Re-exports all seven formalization modules |

## Building and Checking

To build the formalization and inspect its axiom usage:

```bash
lake build
lake exe axioms --module 'Papers.arxiv_2607_25664'
```
