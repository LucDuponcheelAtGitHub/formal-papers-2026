# Bootstrap-Calibrated Spectral Divergence Tests for Online Detection of Covariance Matrix Changes (`arXiv:2609.14506v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

All formalization notes below refer to the compiled LaTeX source `main.tex` of **Mehmet Sıddık Çadırcı and Martin Singull**, *Bootstrap-Calibrated Spectral Divergence Tests for Online Detection of Covariance Matrix Changes*, `arXiv:2609.14506v1`.

### 1. Local Scaling Ratios in Section 2.4 (`main.tex` lines 326–329)

- **Compiled source text** (`main.tex` lines 316–329): Equations (14)–(17) state for $\lambda_j = 1 + h_j / \sqrt{k}$ ($h_j = O(1)$) as $k \to \infty$:
  $$k\,D_{\mathrm{KL}}(P_1 \| P_0)(\Psi) = \tfrac{1}{4}\sum_{j=1}^p h_j^2 + O(k^{-1/2}), \qquad k\,D_{\mathrm{KL}}(P_0 \| P_1)(\Psi) = \tfrac{1}{4}\sum_{j=1}^p h_j^2 + O(k^{-1/2}),$$
  $$k\,D_{\mathrm{J}}(\Psi) = \tfrac{1}{2}\sum_{j=1}^p h_j^2 + O(k^{-1/2}), \qquad k\,D_{\mathrm{B}}(\Psi) = \tfrac{1}{16}\sum_{j=1}^p h_j^2 + O(k^{-1/2}).$$
  Immediately following Equations (14)–(17), the prose commentary on lines 326–329 writes:
  > *"Specifically, the Jeffreys statistic is four times as large as each unidirectional KL statistic in the local regime, and the Bhattacharyya statistic is four times smaller than the Jeffreys statistic."*

- **Note**: Equations (14)–(17) (and their derivation in Appendix A, `main.tex` lines 892–911) are exact, with leading quadratic coefficients $1/4$, $1/4$, $1/2$, and $1/16$. Because $D_{\mathrm{J}}(\Psi) = D_{\mathrm{KL}}(P_1 \| P_0)(\Psi) + D_{\mathrm{KL}}(P_0 \| P_1)(\Psi)$, the local ratio of the Jeffreys statistic to each unidirectional KL statistic is $(1/2) / (1/4) = 2$ (rather than $4$), while the local ratio of the Bhattacharyya statistic to the Jeffreys statistic is $(1/16) / (1/2) = 1/8$ (it is $1/4$ of each unidirectional KL statistic, $(1/16) / (1/4) = 1/4$).

- **Formalized resolution and counterexamples** (`Papers/arxiv_2609_14506/LocalExpansion.lean` and `Papers/arxiv_2609_14506/LocalScaling.lean`):
  - Equations (14)–(17) are proved verbatim as `isBigO_monitoringStat_kl10_local`, `isBigO_monitoringStat_kl01_local`, `isBigO_monitoringStat_jeffreys_local`, and `isBigO_monitoringStat_bhattacharyya_local`.
  - The exact local scaling limits ($2$, $1/8$, and $1/4$) for any non-vanishing local perturbation ($\sum_{j=1}^p h_{k,j}^2 \to s^2 > 0$) are proved in `tendsto_jeffreys_div_kl10_local`, `tendsto_bhattacharyya_div_jeffreys_local`, and `tendsto_bhattacharyya_div_kl10_local`.
  - On the concrete two-dimensional positive-definite local alternative $\Psi_k = \mathrm{diag}(1 + k^{-1/2}, 1)$ (`localCounterexampleMat`, `posDef_localCounterexampleMat`) with $h = (1, 0)$, `not_tendsto_jeffreys_div_kl10_four` and `not_tendsto_bhattacharyya_div_jeffreys_quarter` prove that $T_{\mathrm{J}}(k)(\Psi_k) / T_{\mathrm{KL}}^{1\to 0}(k)(\Psi_k) \not\to 4$ and $T_{\mathrm{B}}(k)(\Psi_k) / T_{\mathrm{J}}(k)(\Psi_k) \not\to 1/4$ as $k \to \infty$.

## Source & Attribution

- **Title**: *Bootstrap-Calibrated Spectral Divergence Tests for Online Detection of Covariance Matrix Changes*
- **Author(s)**: Mehmet Sıddık Çadırcı, Martin Singull
- **Copyright**: Copyright © 2026 Mehmet Sıddık Çadırcı, Martin Singull (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.14506 (`arXiv:2609.14506v1`); arXiv stat.ME (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope & Verification Summary

This directory formalizes the mathematical definitions, constructions, local expansions, algorithms, and theorems of `arXiv:2609.14506v1` (Sections 2–3 and Appendix A) in Lean 4 inside `namespace Papers.arxiv_2609_14506`, proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero custom axioms.

Sections 4 and 5 (and Appendix B) report numerical Monte Carlo simulation experiments and empirical financial return applications (`EuStockMarkets`, Fama–French 10-Sector Portfolios, and `gafa_stock`) and contain no additional mathematical theorems, propositions, lemmas, or corollaries.

## Module Map

| Module | Paper Section(s) | Main Formalized Content |
|:--- |:--- |:--- |
| `MonitoringModel.lean` | §2.1, §2.3 (Eqs. (1)–(4), Eq. (13)) | `GaussianChangeProcess` (+ 2D witness `finTwoWitness`), `windowSample`, `windowMatrix`, `windowSampleCov`, `windowSampleMean`, `centeredWindowSampleCov` (with translation invariance & affine congruence equivariance), `relativeCov` ($S_0^{-1/2} S_1 S_0^{-1/2}$), null equivalence `relativeCov_eq_one_iff`, orthogonal congruence similarity, and `shrinkageCov` bridged to `ProbabilityTheory.covShrinkage` |
| `SpectralDivergence.lean` | §2.2–§2.3 (Eqs. (5)–(12), Remark 1) | `klDiv10`, `klDiv01`, `jeffreysDiv`, `bhattacharyyaDiv`, `DivergenceKind`, `spectralDivergence`, eigenvalue-sum formulas `*_eq_sum_eigenvalues`, nonnegativity, `spectralDivergence_eq_zero_iff`, nonsingular congruence/affine invariance, Remark 1 global-inflation asymmetry `klDiv01_lt_klDiv10_of_scalar_gt_one`, and `monitoringStat` |
| `GaussianDivergences.lean` | §2.2 (Eqs. (5)–(8)) | Exact measure-theoretic identifications of `klDiv10`, `klDiv01`, `jeffreysDiv`, and `bhattacharyyaDiv` with `InformationTheory.klDiv`, `InformationTheory.jeffreysDiv`, `InformationTheory.ehellingerAffinity`, and `InformationTheory.bhattacharyyaDist` on `TauCeti.Probability.multivariateGaussian`, plus affine pushforward invariance |
| `LocalExpansion.lean` | §2.4, Appendix A (Eqs. (14)–(17)) | Scalar cubic remainder bounds (`abs_*_scalar_sub_le`) and asymptotic local spectral expansions (`isBigO_monitoringStat_*_local`, `isBigO_monitoringStat_matrixPerturb_local`) with leading coefficients $1/4$, $1/4$, $1/2$, and $1/16$ |
| `LocalScaling.lean` | §2.4 | Exact local scaling limits ($D_{\mathrm{J}} / D_{\mathrm{KL}} \to 2$, $D_{\mathrm{B}} / D_{\mathrm{J}} \to 1/8$, $D_{\mathrm{B}} / D_{\mathrm{KL}} \to 1/4$) and positive-definite 2D counterexamples to the §2.4 prose ratio statement (see [Formalization Notes](#formalization-notes)) |
| `BootstrapCalibration.lean` | §3.1 (Eqs. (18)–(19)) | Conditional parametric bootstrap product Gaussian laws (`bootstrapReplicateLaw`, `bootstrapJointLaw`, `iIndepFun_bootstrapReplicates`), `bootstrapRelativeCov`, `bootstrapStat`, empirical quantile threshold `bootstrapCriticalValue` bridged to `ProbabilityTheory.empiricalCdfOfFintype` and `MeasureTheory.Measure.quantile`, Borel measurability, and `alertIndicator` |
| `MonitoringControl.lean` | §3.2–§3.3 (Eqs. (20)–(23), Theorem 1, Algorithm 1) | `windowBlockCount`, `bonferroniLevel`, Theorem 1 family-wise false-alarm control (`fwer_control`, `fwer_control_monitoring`, `fwer_control_bootstrap`, `GaussianChangeProcess.fwer_control`) with finite-sample non-vacuity witnesses (`exists_fwer_control_witness`, `exists_bootstrap_fwer_witness`), power-driven window selection (`windowPower`, `requiredWindows`, `one_sub_pow_ge_iff_requiredWindows_le`, `prob_exists_alert_independent_windows`, `optimalWindow`), and Algorithm 1 (`monitoringStepAlarm`, `monitoringHorizonAlarm`, `fwer_control_algorithm`) |
| `MatrixProbabilityTools.lean` | §3.4 background | Filter continuity and Borel measurability of `Matrix.covSqrt`, `Matrix.posDefInvSqrt`, `relativeCov`, `spectralDivergence`, and `shrinkageCov`; `TendstoInProbAtTop`, `IsBoundedInProb`, and subspace continuous mapping for `MeasureTheory.TendstoInMeasure` |
| `Consistency.lean` | §3.4 (Assumption 1, Theorem 2) | Relative covariance and spectral divergence consistency under Assumption 1, Theorem 2 fixed-alternative consistency (`fixed_alternative_consistency`, `fixed_alternative_consistency_coupled`, `fixed_alternative_consistency_shrinkage`), Strong Law consistency of `windowSampleCov` and `centeredWindowSampleCov` on Gaussian streams and `GaussianChangeProcess`, and 2D intended-domain witnesses (`exists_consistency_witness`) |
