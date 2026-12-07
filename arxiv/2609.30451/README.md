# Practical Algebraic Parameter Estimation for Noisy Data via Gaussian Process Regression (`arXiv:2609.30451v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical theory, differential-algebraic error bounds, kernel noise-gain analysis, and ODE examples in *Practical Algebraic Parameter Estimation for Noisy Data via Gaussian Process Regression* (`arXiv:2609.30451v1`) by Oren Bassik, Alexander Demin, and Alexey Ovchinnikov.

## Formalization Notes

Source: Oren Bassik, Alexander Demin, Alexey Ovchinnikov, *Practical Algebraic Parameter Estimation for Noisy Data via Gaussian Process Regression*, `arXiv:2609.30451v1`.

None.

## Source & Attribution

- **Title**: *Practical Algebraic Parameter Estimation for Noisy Data via Gaussian Process Regression*
- **Author(s)**: Oren Bassik, Alexander Demin, Alexey Ovchinnikov
- **Copyright**: Copyright © 2026 Oren Bassik, Alexander Demin, Alexey Ovchinnikov (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.30451 (`arXiv:2609.30451v1`); arXiv eess.SY (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope and Coverage

The formalization covers all mathematical definitions, error decompositions, theorems, asymptotic limits, and analytical ODE examples in `arXiv:2609.30451v1` (Sections 2.1–2.3, Section 3 mathematical formulations, Section 4.1–4.3 error and noise-gain theory, and Section 5 CSTR dynamics). Sections 6–8 and the Appendix report computational benchmark setups, numerical solver timings, and empirical tables/plots across 25 normalized ODE models rather than formal mathematical theorems.

## Module Overview

- `Papers/arxiv-2609.30451.lean`: root umbrella module re-exporting the four paper formalization modules.
- `Papers/arxiv-2609.30451/GPRDerivatives.lean`: single-output GPR posterior predictive mean and variance (`gprPosteriorMean`, `gprPosteriorVar`) bridged to `simpleKrigingPredMean` and `simpleKrigingPredCov`, higher-order time derivatives (`iteratedDeriv_gprPosteriorMean`), stacked multi-output estimator (`gprStackedDerivEst`), affine error decomposition (`gprStackedDerivEst_error_decomp`), reconstruction bias (`gprReconstructionBias`), propagated covariance (`gprDerivCov`), and multivariate Gaussian law (`hasLaw_gprStackedDerivEst_error`).
- `Papers/arxiv-2609.30451/LocalErrorBound.lean`: partial Jacobians (`jacobianZ`, `jacobianD`), sensitivity matrix $S = -P J_z^{-1} J_d$ (`sensitivityMatrix`) equipped with Mathlib's row-sum $\ell^\infty$ matrix operator norm, confidence radius $r_\delta$ (`fixedDesignRadius`), Mills' ratio and union-bound $\ell^\infty$ derivative error probability bound (`deriv_error_linfty_prob_ge`), $C^2$ implicit function theorem with quadratic Taylor remainder (`local_implicit_root_taylor_bound`), Theorem 1 (`fixed_design_local_error_bound`), multivariate polynomial specialization (`fixed_design_local_error_bound_mvPolynomial`), and linearized parameter error Gaussian law (`hasLaw_sensitivity_algebraic_error`).
- `Papers/arxiv-2609.30451/KernelNoiseGain.lean`: infinite differentiability of the squared-exponential and rational quadratic kernels (`contDiff_squaredExpKernel_uncurry`, `contDiff_rationalQuadKernel_uncurry`), exact diagonal noise-gain identity under `indepObsCov` (`gprDerivCov_indepObsCov_diag_eq_norm_sq`), finite-difference proof of positive semidefiniteness for $C^{2j}$ derivative-augmented covariance block matrices (`posSemidef_fromBlocks_derivKernel`, `posSemidef_derivAugmentedBlock`), Schur-complement and Loewner kernel envelope $\|\boldsymbol w_{j,t}\|_2 \le \kappa_j / \sigma_{\mathrm{GP}}$ (`norm_gprDerivWeightVec_le_kernel_envelope`), explicit noise-gain constants `seKernelNoiseConst` and `rqKernelNoiseConst` (`kernelCrossDerivSq_squaredExpKernel`, `kernelCrossDerivSq_rationalQuadKernel`), kernel-envelope local error corollary (`fixed_design_local_error_bound_kernel_envelope`), SE–RQ ordering (`seKernelNoiseConst_lt_rqKernelNoiseConst`), $\alpha_{\mathrm{RQ}} \to \infty$ convergence (`tendsto_rqKernelNoiseConst_atTop`), and Stirling asymptotics (`stirling_seKernelNoiseConst`).
- `Papers/arxiv-2609.30451/DifferentialAlgebraicExample.lean`: state-space ODE trajectory predicate (`IsStateSpaceTrajectory`), exponentially warped shooting grid (`warpedShootingPoint`), trajectory SSE validation objective (`trajectorySSE`), end-to-end GPR-coupled Theorem 1 corollaries (`fixed_design_local_error_bound_gpr`, `fixed_design_local_error_bound_mvPolynomial_gpr`), the Riccati differential-algebraic system $x' = a x^2 + b, \; y = x$ (`toyDaeSystem`, `toyOdeSol`, `toyDaeSystem_explicit_local_root_bound`, and joint non-vacuity witnesses `toyDae_squaredExp_gpr_nonvacuity` and `toyDae_rationalQuad_gpr_nonvacuity`), and the controlled CSTR ODE model with compound latent-factor scaling invariance (`cstrHeatBalance_scale_invariant`).

### Supporting PaperLib Module

- `PaperLib/Statistics/GaussianProcess/RationalQuadratic.lean`: paper-independent isotropic rational quadratic covariance kernel (`ProbabilityTheory.rationalQuadKernel`), Gamma scale-mixture representation (`rationalQuadKernel_eq_integral_squaredExpKernel`), infinite-dimensional strict positive definiteness (`isStrictlyPosDef_rationalQuadKernel`), Gram matrix invertibility and nugget regularization, canonical Kolmogorov Gaussian process law (`rationalQuadProcessLaw`), squared-exponential $\alpha \to \infty$ limit (`tendsto_rationalQuadKernel_atTop`), and parameter-sharpness and planar Gram witnesses.
