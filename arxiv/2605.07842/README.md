# Stable Phase Retrieval from Short-Time Linear Canonical Transforms of Signals in Gaussian Shift-Invariant Spaces (`arXiv:2605.07842`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Stable phase retrieval from short-time linear canonical transforms of signals in Gaussian shift-invariant spaces*
- **Author(s)**: Cheng Cheng, Baixiang Wu, Jun Xian
- **Copyright**: Copyright © 2026 Cheng Cheng, Baixiang Wu, Jun Xian (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2605.07842 (`arXiv:2605.07842v1`); arXiv math.FA
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This directory contains a complete Lean 4 formalization of `arXiv:2605.07842` inside
`namespace Papers.arxiv_2605_07842`. Every definition, proposition, lemma, theorem, corollary,
reconstruction algorithm, and mathematical remark in `stlct_pr_arXiv.tex`
is proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`)
with zero external megatheorems.

Reusable Fourier-domain Riesz basis and biorthogonal dual-generator infrastructure for general
shift-invariant subspaces of $L^2(\mathbb{R})$ is developed in the companion module
`PaperLib/Analysis/Gabor/ShiftInvariantRiesz.lean`, while the Trefethen–Weideman strip
trapezoidal quadrature bound is imported from
`PaperLib/NumericalAnalysis/Approximation/StripTrapezoidal.lean` and Cauchy contour-shift
exponential decay from `PaperLib/Analysis/Distribution/SchwartzSpace/FourierContourShift.lean`.

## Module Map

| Lean Module | Contents | Source Sections |
| :--- | :--- | :--- |
| `Papers/arxiv_2605_07842.lean` | Top-level umbrella module re-exporting all paper modules | All |
| `Papers/arxiv_2605_07842/Transforms.lean` | LCT (`lct`), STLCT (`stlct`, `stlctLp`), `chirpMod`, `windowedChirp`, `tensorProd`, `l2Inner`, `gaussianGen`, `MemGenShiftInvariantInfty`, `MemShiftInvariantInfty`, `gaussianShiftSubspace`, `tensorGaussianShiftSubspace` | §2.1–§2.2 |
| `Papers/arxiv_2605_07842/JacobiTheta.lean` | `jacobiThetaThree`, Poisson modular transformation, Jacobi triple product, real-axis extrema, horizontal strip lower bound, `periodizationPsi_gaussian`, `periodizationPsi_tensorGaussian` | §2.2, App. A.1 |
| `Papers/arxiv_2605_07842/GaussianDualDecay.lean` | `dualTensorGaussian` ($\widetilde{\varphi_\xi}$), `dualGaussian` ($\widetilde{\varphi}$), `dualDecayRate` ($\nu$), `dualDecayConst` ($K$), Cauchy contour-shift decay (`norm_fourierInv_lambdaFun_le`, `norm_dualTensorGaussian_le`), Fourier multiplier identities | §2.2, §4 Eq. (21), App. A.1 |
| `Papers/arxiv_2605_07842/DualShiftBounds.lean` | Shifted exponential lattice sums (`summable_and_tsum_exp_neg_abs_sub_mul_le`), tail estimates (`tsum_tail_exp_neg_abs_sub_mul_le`), `dualShiftConst`, uniform dual translate sum bounds | §4, App. A.5 |
| `Papers/arxiv_2605_07842/GaussianRiesz.lean` | `isRieszBasis_gaussianShift`, `isRieszBasis_tensorGaussianShift`, `dualTensorGaussianLp_eq_dualGeneratorLp`, `l2Inner_translate_dualTensorGaussian_eq_ite`, `l2Inner_translate_dualGaussian_eq_ite` | §2.2 Prop. 2.2, App. A.1 Lemma A.1 |
| `Papers/arxiv_2605_07842/GaussianBiorthogonal.lean` | Closed-form Gaussian Gram matrix, `biorthogonal_expansion_tensorGaussian`, `tendstoUniformlyOn_biorthogonal_expansion_tensorGaussian`, `biorthogonal_expansion_gaussian`, `tendstoUniformlyOn_biorthogonal_expansion_gaussian` | §2.2 Prop. 2.1 |
| `Papers/arxiv_2605_07842/TensorShift.lean` | Shifted Gaussian lattice sum bound (`summable_and_tsum_exp_neg_mul_add_sq_le`), continuity and $L^\infty$ regularity, `tensorShiftCoeff`, `memGenShiftInvariantInfty_tensorProd` | §3.1 Lemma 3.1 |
| `Papers/arxiv_2605_07842/Uniqueness.lean` | `l2Inner_tensorProd_eq_fourier_stlct`, `tensorProd_eq_tsum_stlct`, `norm_eq_sqrt_tsum_stlct`, `stlct_reconstruction_formula`, `phaseEquiv_iff_stlct_semiDiscrete_eq`, `gabor_reconstruction_formula`, `phaseEquiv_iff_stft_semiDiscrete_eq` | §3.1–§3.2 Lemma 3.2, Thm. 3.3, Cor. 3.4, App. A.2 |
| `Papers/arxiv_2605_07842/LocalStability.lean` | `MemShiftInvariantLp` ($1 \le p \le \infty$), `SatisfiesConditionP`, `maxAnchorGap`, `stabilityConst` ($C(\sigma,\beta)$), `mixedNorm`, `linftyNormOn`, `phaseDistOn`, `local_stability_stlct`, `local_stability_gabor` | §2.2, §4 Thm. 4.1 |
| `Papers/arxiv_2605_07842/GlobalStability.lean` | `norm_unitPhase_sub_le`, `global_stability_stlct`, `global_stability_gabor` | §4 Thm. 4.2, Rem. 4.3, Lemma 4.4, App. A.3 |
| `Papers/arxiv_2605_07842/EntireMagnitude.lean` | `stlctMag`, `samplingLattice`, `noisyStlctSamples`, `seqSupNorm`, `sampleMatrixInfNorm`, `trigCoeff`, `norm_trigCoeff_le`, `stlctMagComplex`, `entire_extension_stlctMag`, `trapezoidal_rule_strip_error` | §5.1–§5.2 Lemma 5.2, Lemma 5.3, App. A.4 |
| `Papers/arxiv_2605_07842/DiscreteError.lean` | `localDiscApprox` ($\mathcal{G}_p$), `local_discrete_error_of_int_offset`, `local_discrete_error` | §5.2 Thm. 5.1, App. A.5 |
| `Papers/arxiv_2605_07842/Algorithm.lean` | `anchorDetector` ($\mathcal{A}$), `IsValidAnchorSelection`, `anchorMag` ($A_j$), `localRecon` ($R_j$), `phaseTransition` ($\rho_j$), `stlctReconstruct` ($\mathcal{R}$), `localDiscError` ($E_j$), `discConstD1`–`discConstD4`, `localDiscError_uniform_le` | §5.1–§5.2 Alg. 1, Eq. (5.9)–(5.10) |
| `Papers/arxiv_2605_07842/Reconstruction.lean` | `condFactor` ($\kappa_{f,\gamma}$), `algorithm_robustness`, `algorithm_robustness_noiseless`, `algorithm_robustness_gabor`, `exists_algorithm_robustness_witness` | §5.3–§5.4 Thm. 5.4, Rem. 5.5–5.6 |

## Complete Source-to-Lean Claim Correspondence

| Source Item (`stlct_pr_arXiv.tex`) | Lean Declaration(s) (`Papers.arxiv_2605_07842.*`) |
| :--- | :--- |
| Eq. (2.1)–(2.7): LCT $\mathcal{F}_{\mathbf{A}}$, STLCT $S_\omega^{\mathbf{A}} f$, $\check{\omega}$, $f^{\omega,x}$, $f_\xi$ | `lctKernel`, `lct`, `stlct`, `stlctLp`, `chirpMod`, `windowedChirp`, `tensorProd`, `stlct_eq_stft`, `stlct_eq_fourier_windowedChirp`, `norm_stlct_sq_eq`, `stlct_gabor_norm` |
| Eq. (2.8)–(2.9): Gaussian shift-invariant spaces $V_\beta^p(\varphi)$ ($1 \le p \le \infty$) | `gaussianGen`, `shiftInvariantSeries`, `MemGenShiftInvariantInfty`, `MemShiftInvariantInfty`, `MemShiftInvariantLp`, `memShiftInvariantLp_mono`, `memLp_of_memShiftInvariantLp`, `gaussianShiftSubspace`, `tensorGaussianShiftSubspace` |
| Proposition 2.1: Pointwise & compactly uniform biorthogonal expansion in $V_\beta^\infty(\varphi)$ and $V_{\beta/2}^\infty(\varphi_\xi)$ | `biorthogonal_expansion_gaussian`, `tendstoUniformlyOn_biorthogonal_expansion_gaussian`, `biorthogonal_expansion_tensorGaussian`, `tendstoUniformlyOn_biorthogonal_expansion_tensorGaussian` |
| Proposition 2.2: Riesz basis property of $(T_{\beta n}\varphi)$, $(T_{(\beta/2)n}\varphi_\xi)$ and explicit dual generator $\widetilde{\varphi_\xi}$ | `isRieszBasis_gaussianShift`, `isRieszBasis_tensorGaussianShift`, `dualTensorGaussian`, `dualTensorGaussianLp_eq_dualGeneratorLp`, `l2Inner_translate_dualTensorGaussian_eq_ite`, `l2Inner_translate_dualGaussian_eq_ite` |
| Lemma A.1: Fourier multiplier formula for Riesz dual generator | `Gabor.fourier_dualGeneratorLp` (`PaperLib.Analysis.Gabor.ShiftInvariantRiesz`), `fourier_dualTensorGaussian`, `fourier_dualGaussian` |
| Lemma 3.1: $f \in V_\beta^\infty(\varphi) \implies f_\xi \in V_{\beta/2}^\infty(\varphi_\xi)$ | `tensorShiftCoeff`, `memGenShiftInvariantInfty_tensorProd` |
| Lemma 3.2: $e^{-2\pi i a x \xi / b} \langle f_\xi, T_x \omega_\xi \rangle = (\mathcal{F}|S_{\check{\omega}}^{\mathbf{A}} f(x,\cdot)|^2)(\xi/b)$ | `l2Inner_tensorProd_eq_fourier_stlctLp`, `l2Inner_tensorProd_eq_fourier_stlct` |
| Theorem 3.3 & Eq.: Semi-discrete STLCT uniqueness & explicit reconstruction on $(\beta/2)\mathbb{Z} \times \mathbb{R}$ | `tensorProd_eq_tsum_stlct`, `norm_sq_eq_tsum_stlct`, `norm_eq_sqrt_tsum_stlct`, `stlct_reconstruction_formula`, `phaseEquiv_of_stlct_semiDiscrete_eq`, `phaseEquiv_iff_stlct_semiDiscrete_eq` |
| Corollary 3.4: Gabor STFT uniqueness & explicit reconstruction on $(\beta/2)\mathbb{Z} \times \mathbb{R}$ | `gabor_reconstruction_formula`, `phaseEquiv_of_stft_semiDiscrete_eq`, `phaseEquiv_iff_stft_semiDiscrete_eq` |
| Section 4 Condition $(\mathbf{P})$, $C(\sigma,\beta)$, exponential decay, and mixed norm $\|\cdot\|_{\alpha,\infty}$ | `SatisfiesConditionP`, `maxAnchorGap`, `stabilityConst`, `dualDecayRate`, `dualDecayConst`, `norm_fourierInv_lambdaFun_le`, `norm_dualTensorGaussian_le`, `mixedNorm`, `linftyNormOn`, `phaseDistOn` |
| Theorem 4.1: Local STLCT phase-retrieval stability | `norm_tensorProd_sub_le`, `abs_norm_sq_sub_le`, `local_stability_stlct`, `local_stability_gabor` |
| Theorem 4.2: Global STLCT phase-retrieval stability under Condition $(\mathbf{P})$ | `global_stability_stlct` |
| Remark 4.3: Gabor STFT specialization of Theorem 4.2 | `global_stability_gabor` |
| Lemma 4.4: Unit-phase perturbation bound $|z_1/|z_1| - z_2/|z_2|| \le 2|z_1 - z_2|/|z_1|$ | `norm_unitPhase_sub_le` |
| Section 5.1 Algorithm 1: Noisy STLCT data, anchor detector $\mathcal{A}$, local reconstructions $R_j$, phase transitions $\rho_j$, global output $\mathcal{R}$ | `samplingLattice`, `noisyStlctSamples`, `sampleMatrixInfNorm`, `anchorDetector`, `IsValidAnchorSelection`, `anchorMag`, `localRecon`, `phaseTransition`, `stlctReconstruct` |
| Theorem 5.1: Explicit three-term local discretization error for $\mathcal{G}_p(\xi)$ | `localDiscApprox`, `local_discrete_error_of_int_offset`, `local_discrete_error` |
| Lemma 5.2: Trigonometric expansion and entire continuation of $t \mapsto |S_{\check{\varphi}}^{\mathbf{A}} f(x,t)|^2$ | `trigCoeff`, `norm_trigCoeff_le`, `trigSeriesComplex`, `stlctMagComplex`, `stlctMag_eq_stlctMagComplex`, `differentiable_stlctMagComplex`, `entire_extension_stlctMag` |
| Lemma 5.3: Exponentially accurate trapezoidal rule on horizontal strips | `stripU`, `stripL1Sup`, `trapezoidalTrunc`, `trapezoidalInf`, `trapezoidal_rule_strip_error` |
| Eq. (5.9)–(5.10): Uniform anchor-interval bound on $\|E_j\|_{L^\infty([0, p_{j+1}-p_j])}$ | `localDiscError`, `discConstD1`, `discConstD2`, `discConstD3`, `discConstD4`, `localDiscError_uniform_le` |
| Theorem 5.4: Quantitative robustness of Algorithm 1 | `condFactor`, `algorithm_robustness`, `exists_algorithm_robustness_witness` |
| Remark 5.5: Noiseless reconstruction bound $(33/16)\,\varepsilon\,\kappa_{f,\gamma}$ | `algorithm_robustness_noiseless` |
| Remark 5.6: Gabor STFT specialization of Theorem 5.4 | `algorithm_robustness_gabor` |

## Formalization Notes

- **Source Paper**: Cheng Cheng, Baixiang Wu, Jun Xian, *"Stable phase retrieval from short-time linear canonical transforms of signals in Gaussian shift-invariant spaces"*, `arXiv:2605.07842` (https://arxiv.org/abs/2605.07842), Copyright © 2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/; legal code: https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties. Adaptation notice: AI-generated Lean 4 formalization and companion documentation; no endorsement by the original authors is implied.

None. All definitions, propositions, lemmas, theorems, corollaries, algorithms, and quantitative
constants in `stlct_pr_arXiv.tex` hold as stated under standard
Lean axioms.
