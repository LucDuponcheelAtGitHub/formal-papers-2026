# On Data-Driven Koopman Representations of Nonlinear Delay Differential Equations

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

**Authors**: Santosh Mohan Rajkumar, Dibyasri Barman, Kumar Vikram Singh, and Debdipta Goswami
**Source**: [`arXiv:2604.03086v2`](https://arxiv.org/abs/2604.03086) (`main.tex`)
**Lean Namespace**: `Papers.arxiv_2604_03086` (`Papers/arxiv_2604_03086.lean`)

## Source & Attribution

- **Title**: *On Data-Driven Koopman Representations of Nonlinear Delay Differential Equations*
- **Author(s)**: Santosh Mohan Rajkumar, Dibyasri Barman, Kumar Vikram Singh, Debdipta Goswami
- **Copyright**: Copyright © 2026 Santosh Mohan Rajkumar, Dibyasri Barman, Kumar Vikram Singh, Debdipta Goswami (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2604.03086 (`arXiv:2604.03086v2`); 2026 65th IEEE Conference on Decision and Control
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Notes

None.

## Mathematical Overview

The formalization covers `arXiv:2604.03086v2` (`main.tex`), establishing the Koopman surrogate pipeline with $R_{\mathrm{se}} = R_s + R_e$ in Theorem 1, $B_p = 1 + C_1 \|\mathbf{C} K_{\mathds{X}}^{-1}\| \|\boldsymbol{\Psi}\|_{\mathcal{H}}$ with fill-distance scaling $B_p h_{\mathds{X}}$ in Proposition 1, local design conditions $\mathrm{rank}(\bar{\mathbf{Z}}_\ell) = nM + 1$, $\rho > 0$, and $d \ge nM + 1$ in Assumption 3, the Section IV Hill and tumor–immune DDE models (`0.0441` and `0.0384`), and step-wise mean prediction error over $N_{\mathrm{test}} = 100$ test trajectories:

1. **History Space, Semi-Flow & Uniform Delay Grid** (`HistorySpace`): Retarded DDEs $\dot{x}(t) = f(x_t)$ on the Banach space $\mathscr{C} = \mathcal{C}([-\tau_d, 0], \mathbb{R}^n)$ (`HistorySpace`), forward-invariant semi-flows (`IsForwardInvariantSemiflow`, `IsDDESemiflow`), the compact convex operational domain $W(\gamma, L_\theta)$, the block supremum norm $\|z\|_{b,\infty}$ (`blockSupNorm`), uniform grid $\Theta_M$ with $\delta(M) = \tau_d / (M - 1)$, and the compact convex discretized domain $\mathcal{Z} \subset \mathbb{R}^{nM}$ (`discretizedDomain`) with $\mathcal{Z} = \overline{\mathrm{int}\,\mathcal{Z}}$.
2. **Sampling, Reconstruction & Induced Flow** (`DiscretizationOperators`, `InducedFlow`): Bounded linear operators $\mathcal{Q}$ (`samplingCLM`) and piecewise-affine $\mathcal{R}$ (`reconstructionCLM`), **Lemma 1 (i)–(iii)** for $\mathcal{R}$ and $\mathcal{P} = \mathcal{R} \circ \mathcal{Q}$, exact discretized dynamics $z^+ = \mathcal{Q}(F(\phi))$, induced flow $\tilde{F} = \mathcal{Q} \circ F \circ \mathcal{R}$ (`inducedFlow`), $C^2$ regularity (`HasRegularFlowMap`), **Lemma 2** (`norm_iteratedFDeriv_two_inducedFlow_le`) with Hessian bound $D_F = \sqrt{M}\,\bar{D}_F$, Taylor remainder estimates, dataset validity (`IsValidTransitionDataset`), fill distance $h_{\mathds{X}}$ (`centerFillDistance` on `Metric.fillDistance`), and full-row-rank local design matrices (`HasValidLocalDesign`, $\mathrm{rank}(\bar{\mathbf{Z}}_\ell) = nM + 1$).
3. **Wendland $C^2$ Kernel, Observable Spaces & Nodal Projection** (`WendlandKernel`, `KoopmanObservables`): Kernel matrix $K_{\mathds{X}}$, Wendland $C^2$ radial profile $\Phi_{nM,1}$ and kernel `wendlandKernel1`, $C^2$ smoothness and Lipschitz bounds `wendlandKernelLipConst` / `wendlandLipConst` (all standard Lean axioms), strict positive definiteness and collocation invertibility on `WendlandRKHS`, Lipschitz observable spaces $\mathrm{Lip}(W)$ and $\mathrm{Lip}(\mathcal{Z})$, **Lemma 3** (`lipNormOnZ_inducedObservable_le`), **Lemma 4** (`lipNormOnZ_rkhs_le`, `exists_lipNormOnZ_rkhs_le_of_contDiffOn`), **Corollary 1** (`lipNormOnW_sampledObservable_rkhs_le`), Koopman operators $(\mathcal{K}, \tilde{\mathcal{K}})$, matrix representation $\tilde{K} = K_{\mathds{X}}^{-1} K_{\tilde{F}(\mathds{X})} K_{\mathds{X}}^{-1}$ on `RKHS.nodalSubspace`, and direct fill-distance interpolation estimates (`norm_inducedKoopman_sub_nodalProjectedKoopmanVec_le_fillDistance`).
4. **Local Regression, Surrogate & State Error Bounds** (`LocalRegression`, `SurrogateError`, `StateReconstruction`, `BenchmarksAndWitnesses`): Exact global optimality and uniqueness of $\Phi_\ell = \mathbf{Z}_\ell^+ \bar{\mathbf{Z}}_\ell^\dagger$ (`existsUnique_isMin_frobeniusNorm_localRegression`), Taylor residual decomposition for both exact-induced and general trajectory training histories, kernel perturbation $\Delta_K$, **Theorem 1** (`norm_surrogateResidualVec_le`, `norm_surrogateResidualVec_wendlandKernel1_le`), **Proposition 1** (`norm_exactDiscretizedStep_sub_predictedNextStateVec_le`, `_combined_le`, `_wendlandKernel1_le`), **Remark 2** multi-step error propagation (`norm_iter_sub_multiStepPredictedStateVec_le`, `_combined_le`), Section IV benchmark DDEs (`hillDDERhs`, `tumorImmuneDDERhs`, `stepwiseMeanPredictionError`), joint non-vacuity (`exists_joint_nonvacuous_dde_koopman_model`) realized on a genuine `IsDDESemiflow` solving $\dot{x}(t) = 0$, and concrete `WendlandRKHS` witness (`exists_wendlandKernel1_surrogate_and_reconstruction_witness`).

## Module Structure

- **Root export barrel**: `Papers/arxiv_2604_03086.lean`
- **Paper-specific modules (`Papers/arxiv_2604_03086/`)**:
  1. `HistorySpace.lean` — Section I, II-A & II-B (`HistorySpace`, `DiscretizedSpace`, `IsDDESolution`, `IsForwardInvariantSemiflow`, `IsDDESemiflow`, `blockSupNorm`, `discretizedDomain`)
  2. `DiscretizationOperators.lean` — Section II-B (`samplingCLM`, `reconstructionCLM`, `projectionCLM`, Lemma 1)
  3. `InducedFlow.lean` — Section II-C & Appendix V-A (`exactDiscretizedStep`, `inducedFlow`, `HasRegularFlowMap`, Lemma 2, `centerFillDistance`, `HasValidLocalDesign`)
  4. `WendlandKernel.lean` — Section II-D (`kernelMatrix`, `wendlandProfile1`, `wendlandKernel1`, `wendlandLipConst`, `wendlandKernelLipConst`, `isUnit_kernelMatrix_wendlandKernel1`, `WendlandRKHS`)
  5. `KoopmanObservables.lean` — Section III & III-A (`lipNormOnW`, `lipNormOnZ`, Lemmas 3–4, Corollary 1, Koopman operators, `nodalProjectionElem`, interpolation error bounds)
  6. `LocalRegression.lean` — Section III-B & Appendix V-B (`frobeniusNorm`, `localRegressionMatrix`, `estimatedLocalFlow`, Taylor factorization, general-training regression bounds)
  7. `SurrogateError.lean` — Section III-B & Appendix V-B (`kernelPerturbationMatrix`, `surrogateResidualVec`, Theorem 1 & Wendland specialization)
  8. `StateReconstruction.lean` — Section III-B, Remark 2 & Appendix V-C (`centerCoordMatrix`, `reconstructedStateVec`, `predictedNextStateVec`, `stateReconstructionLipschitzConst`, Proposition 1, `multiStepPredictedStateVec`, multi-step error bounds)
  9. `BenchmarksAndWitnesses.lean` — Section IV (`hillDDERhs`, `tumorImmuneDDERhs`, `stepwiseMeanPredictionError`) and joint non-vacuity / Wendland witnesses
- **Reusable library foundations (`PaperLib/`)**:
  - `PaperLib/NumericalAnalysis/ScatteredData/C2KernelFeatures.lean` — general $C^2$ kernel feature bounds (`RKHS.exists_norm_kerFun_le_of_isCompact`, `RKHS.exists_norm_kerFun_sub_le_of_isCompact`) and Taylor remainder bounds on convex sets (`ContDiffOn.norm_taylorRemainder_two_le_of_convex`)
  - `PaperLib/NumericalAnalysis/RadialKernel/WendlandC2.lean` — arbitrary-dimension $C^2$ Wendland RBF (`RadialBasis.wendlandC2Profile`, `RadialBasis.wendlandC2Kernel`, smoothness, global Lipschitz estimates, and `RadialBasis.isStrictlyPosDefKernel_wendlandC2Kernel`)

## Fidelity Inventory

| Source Item (`main.tex`) | Lean Identifier(s) (`Papers.arxiv_2604_03086`) | Notes |
| --- | --- | --- |
| Sec. I, $\mathscr{C}, \mathbb{R}^{nM}, \|\cdot\|_{b,\infty}, \|\cdot\|_F$ (`main.tex:364–366`) | `HistorySpace`, `DiscretizedSpace`, `blockProj`, `blockSupNorm`, `frobeniusNorm` | Norm equivalences `blockSupNorm_le_norm`, `norm_le_sqrt_mul_blockSupNorm`, `l2_opNorm_le_frobeniusNorm` |
| Sec. II-A, Eq. (1) `\label{eq:dde1}` (`main.tex:374–380`) | `historySegment`, `IsDDESolution`, `IsDDESolution.hasDerivAt_of_pos` | Right-hand derivative on $[0, t_\alpha)$ matching retarded DDEs |
| Sec. II-A, Assm. 1 `\label{assm1}` (`main.tex:389–397`) | `operationalDomain`, `IsForwardInvariantSemiflow`, `IsDDESemiflow` | $W(\gamma, L_\theta)$ convexity & $\Phi^t$-invariance on $[0, t_f]$ |
| Sec. II-B, Grid $\Theta_M$, $\mathcal{Z}$, Eqs. (2)–(3) (`main.tex:403–418`) | `gridSpacing`, `gridPointVal`, `gridPoint`, `discretizedDomain`, `samplingCLM`, `reconstructionCLM` | Exact Fréchet derivatives $D\mathcal{R} = \mathcal{R}$, $D^2\mathcal{R} = 0$, $\mathcal{Z} = \overline{\mathrm{int}\,\mathcal{Z}}$ |
| Sec. II-B, Lemma 1 (i)–(iii) `\label{lem1}` (`main.tex:421–432`) | `reconstructionCLM_mem_operationalDomain`, `norm_reconstructionCLM_sub_le`, `samplingCLM_comp_reconstructionCLM`, `projectionCLM`, `norm_sub_projectionCLM_le` | All three parts plus operator norm bounds in Appendix V-A |
| Sec. II-C, Eqs. (4)–(6) (`main.tex:516–535`) | `sampledStepIndices`, `exactDiscretizedStep`, `inducedFlow`, `norm_exactDiscretizedStep_sub_inducedFlow_le` | $\tilde{F} = \mathcal{Q} \circ F \circ \mathcal{R}$ and $\mathcal{O}(\delta(M))$ consistency |
| Sec. II-C, Assm. 2 & Lemma 2 `\label{lem:tildeF_hessian}` (`main.tex:542–554`) | `HasRegularFlowMap`, `inducedFlowHessianBound`, `norm_iteratedFDeriv_two_inducedFlow_le`, `norm_inducedFlow_taylorRemainder_le` | Uniqueness of $D^2\tilde{F}$ on $\mathcal{Z}$ via `eqOn_iteratedFDeriv_two_of_contDiffOn_open` |
| Sec. II-C, Eqs. (7)–(8), Assm. 3 `\label{assm3}` (`main.tex:564–604`) | `IsValidTransitionDataset`, `trajectoryDataset`, `centerFillDistance`, `localSuccessorMatrix`, `localDesignMatrix`, `HasValidLocalDesign` | Full row rank $\mathrm{rank}(\bar{\mathbf{Z}}_\ell) = nM + 1$, radius $\rho > 0$, $d \ge nM + 1$ |
| Sec. II-D, Eqs. (9)–(10) (`main.tex:610–627`) | `kernelMatrix`, `wendlandProfile1`, `wendlandKernel1`, `contDiff_wendlandKernel1`, `isUnit_kernelMatrix_wendlandKernel1`, `WendlandRKHS` | $C^2$ smoothness & Lipschitz bounds proved; SPD uses Wendland 2004 Thm. 9.13 / Cor. 9.14 |
| Sec. III, Eqs. (11)–(12), Lemma 3, Lemma 4, Cor. 1 (`main.tex:635–910`) | `lipNormOnW`, `lipNormOnZ`, `inducedObservable`, `lipNormOnZ_inducedObservable_le`, `HasBoundedLipschitzKernelFeatures`, `lipNormOnZ_rkhs_le`, `sampledObservable`, `lipNormOnW_sampledObservable_rkhs_le` | Includes direct $C^2$-kernel embedding `exists_lipNormOnZ_rkhs_le_of_contDiffOn` |
| Sec. III-A, Eqs. (13)–(15) `\label{eq:koop_ev}`, `\label{eq:K_F}` (`main.tex:916–968`) | `koopmanOp`, `inducedKoopmanOp`, `nodalProjectionElem`, `exactOperatorMatrix`, `crossKernelMatrix`, `nodalProjectedKoopmanVec_eq_exactOperatorMatrix` | Compatible with `RKHS.nodalSubspace` & `RKHS.kernelInterpolant` |
| Sec. III-B, Eq. (16) `\label{eq:edmd_ls}`, Eqs. (17)–(19) (`main.tex:973–997`) | `localRegressionMatrix`, `estimatedLocalFlow`, `estimatedLocalJacobian`, `existsUnique_isMin_frobeniusNorm_localRegression`, `liftedFeatureVec`, `dataSurrogateMatrix` | Uniqueness via Pythagorean Frobenius decomposition |
| Sec. III-B, Theorem 1 `\label{thm1}`, Eqs. (20)–(22) (`main.tex:1001–1027`) | `surrogateResidualVec`, `discretizationErrorConstS`, `discretizationErrorConstE`, `totalDiscretizationErrorConst`, `interpolationErrorConst`, `regressionErrorConst`, `norm_surrogateResidualVec_le`, `norm_surrogateResidualVec_wendlandKernel1_le` | Separates $R_{\mathrm{se}}\delta(M) + R_i h_{\mathds{X}} + R_d\rho^2$ with $R_{\mathrm{se}} = R_s + R_e$ |
| Sec. III-B, Proposition 1 `\label{prop1}`, Eq. (23) (`main.tex:1048–1063`) | `centerCoordMatrix`, `reconstructedStateVec`, `predictedNextStateVec`, `stateReconstructionLipschitzConst`, `statePredictionError_eq_sum`, `norm_exactDiscretizedStep_sub_predictedNextStateVec_le`, `_combined_le`, `_wendlandKernel1_le` | Unconditional bound $B_p h_{\mathds{X}} + \|\mathbf{C} K_{\mathds{X}}^{-1}\| \|\mathbf{r}_\phi\|$ |
| Sec. III-B, Remark 2 (`main.tex:1073–1075`) | `multiStepPredictedStateVec`, `liftedFeatureVec_iter_sub_matPow_mulVec_eq_sum`, `norm_liftedFeatureVec_sub_matPow_mulVec_le`, `norm_iter_sub_multiStepPredictedStateVec_le`, `_combined_le` | Multi-step error propagation through powers $\mathbf{A}^m$ |
| Sec. IV, Hill & Tumor–Immune DDEs, $\mu_{z_k}$ (`main.tex:1173–1200`) | `hillDDERhs`, `hillDDEDrift`, `tumorImmuneDDERhs`, `tumorImmuneDDEDrift`, `stepwiseMeanPredictionError` | Exact coefficients (`0.0441`, `0.0384`) and $N_{\mathrm{test}} = 100$ |
| Joint Non-Vacuity & Wendland Witness | `exists_joint_nonvacuous_dde_koopman_model`, `exists_wendlandKernel1_surrogate_and_reconstruction_witness` | Genuine `IsDDESemiflow` shift semiflow solving $\dot{x}(t) = 0$; standard-axiom core witness plus `WendlandRKHS` witness |
