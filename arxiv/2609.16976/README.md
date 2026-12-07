# Exact Finite-Sample Inference for Multi-Mixed Fractional Brownian Motion with Drift (`arXiv:2609.16976v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Afrah Al-Harby and Ezzedine Mliki, *"Exact finite-sample inference for multi-mixed fractional Brownian motion with drift"* (`arXiv:2609.16976v1`).

## Source & Attribution

- **Title**: *Exact finite-sample inference for multi-mixed fractional Brownian motion with drift*
- **Author(s)**: Afrah Al-Harby, Ezzedine Mliki
- **Copyright**: Copyright © 2026 Afrah Al-Harby, Ezzedine Mliki (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.16976v1 (`arXiv:2609.16976v1`); arXiv math.ST
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Notes

1. **Sample-size hypothesis `2 ≤ N` in Theorem 3.1 (`manuscript.tex:394`, `arXiv:2609.16976v1`)**:
   - Theorem 3.1 states that the Gaussian log-likelihood $\ell(\theta, \alpha^2; \mathbf{Z})$ admits the unique global maximizer $(\widehat{\theta}, \widehat{\alpha}^2)$ on $\mathbb{R} \times (0, \infty)$ almost surely, without explicitly stating the sample-size condition $N \ge 2$.
   - When $N = 1$, the observation vector $z \in \mathbb{R}^1$ is collinear with the single-point time vector $\mathbf{T} = (h)^\top$, so the residual quadratic form vanishes identically ($Q(\widehat{\theta}) = 0$, $\widehat{\alpha}^2 = 0 \notin (0, \infty)$), the profile log-likelihood $s \mapsto \ell(\widehat{\theta}, s; z)$ diverges to $+\infty$ as $s \to 0^+$, and no global maximizer exists on $\mathbb{R} \times (0, \infty)$. We formalize both the $N = 1$ counterexample (`quadResidual_thetaHat_fin_one`, `alphaSqHat_fin_one`, `tendsto_profileLogLik_fin_one`, `not_exists_maximizer_logLik_fin_one` in `CanonicalReduction.lean`) and the sharp repair under `2 ≤ N` (`ae_pos_alphaSqHat`, `ae_unique_global_maximizer_logLik` in `FiniteSample.lean`). Every subsequent finite-sample statement in the paper (Theorem 3.6, Corollary 3.8, Theorem 3.9, Proposition 3.10, Corollary 3.12, Corollary 3.13) already explicitly assumes $N \ge 2$.
2. **Full Hurst parameter range `H_r ∈ (0, 1)` (Remark 2.2, `manuscript.tex:261`)**:
   - Following Remark 2.2, all theorems in `Papers.arxiv_2609_16976` are proved for arbitrary Hurst vectors $H \in (0, 1)^m$ (`IsValidHurstVector H`), which strictly contains the long-memory assumption $H \in (1/2, 1)^m$ of Assumption 2.1 (`IsLongMemoryHurstVector.isValidHurstVector`). In particular, the matching lower variance bound `exists_lower_bound_thetaVariance` (Remark 4.4) is proved via compactly supported Schwartz Fourier inversion across all $H_r \in (0, 1)$ and all $N \ge 1$.
3. **Simulation study (Section 5, `manuscript.tex:1228–1607`)**:
   - Section 5 presents numerical Monte Carlo experiments and empirical plots (`fig1.pdf`–`fig3.pdf`). All exact theoretical quantities evaluated in those experiments (the bias factor `biasFactor`, exact moments and MSEs, and exact pivotal coverage probabilities) are formalized in `FiniteSample.lean` and `IntervalsAndTests.lean`.

## Module Structure

| Module | Content |
| --- | --- |
| `Papers.arxiv_2609_16976.Defs` | Standing grid `obsTime`/`obsTimeVec`, difference matrices `cumSumMatrix`/`firstDiffMatrix`, Hurst regimes `IsValidHurstVector`/`IsLongMemoryHurstVector`, process `mmfbmProcess`/`driftedMmfbmProcess`, covariance matrices `mmfbmCovMatrix`/`incrCovMatrix`, and estimators `thetaHat`, `alphaSqHat`, `alphaSqTilde`, `biasFactor`, `logLik`. |
| `Papers.arxiv_2609_16976.Nondegeneracy` | Harmonic spectral representation of fBm covariance quadratic forms, positive definiteness of `Γ_H` and `C_N`, `d_N > 0`, and `Γ_H = A C_N Aᵀ` (Lemma 2.3). |
| `Papers.arxiv_2609_16976.Likelihood` | Gaussianity, stationary increments, Toeplitz increment covariance `C_N` (Lemma 2.4), non-self-similarity (Remark 2.5), and exact Gaussian log-likelihood (Theorem 2.6). |
| `Papers.arxiv_2609_16976.CanonicalReduction` | GLS bridge (Remark 3.2), `N = 1` counterexample and pointwise global MLE maximization when `0 < α̂²` (Theorem 3.1), Toeplitz increment form (Proposition 3.3), and `Γ_H^{-1/2}` whitening reduction (Lemma 3.4, Remark 3.5). |
| `Papers.arxiv_2609_16976.FiniteSample` | Almost-sure MLE uniqueness for `2 ≤ N` (Theorem 3.1), exact Gaussian and `χ²_{N-1}` laws and independence (Theorem 3.6), pivotal invariance (Remark 3.7), exact moments/MSEs and `b_N` monotonicity/limit (Corollary 3.8), and MSE comparison (Remark 3.11). |
| `Papers.arxiv_2609_16976.Optimality` | Exponential-family completeness, spherical-disintegration sufficiency, and unique UMVUE optimality of `θ̂`, `α̃²`, and `α̂ / b_N` via Lehmann–Scheffé (Theorem 3.9). |
| `Papers.arxiv_2609_16976.FisherInformation` | Differentiability in quadratic mean, diagonal Fisher information matrix `I_N(θ, α²)`, Cramér–Rao attainment for `θ̂`, and strict Cramér–Rao non-attainment for `α²` (Proposition 3.10). |
| `Papers.arxiv_2609_16976.IntervalsAndTests` | Exact `(1 - β)` confidence intervals for `α²` and `θ`, Student `t_{N-1}` pivot (Corollary 3.12), Toeplitz half-width representation (Remark 3.14), and exact size `β` of the two-sided `t`-test and chi-square test (Corollary 3.13). |
| `Papers.arxiv_2609_16976.HypothesisTestUMPU` | Exact UMPU optimality of the two-sided Student `t`-test `twoSidedTTest` for `H₀ : θ = θ₀` with unknown nuisance scale `α > 0` (Corollary 3.13(i)). |
| `Papers.arxiv_2609_16976.VarianceAndConsistency` | Kantorovich inequality (Lemma 4.1), non-asymptotic drift variance bounds and `L²` convergence (Proposition 4.3), matching two-sided sharp order `(N h)^{2 H_max - 2}` (Remark 4.4), Gaussian hypercontractivity (Equation (4.5)), and strong consistency of `θ̂^{(N)}` and `α̂_N²` (Theorems 4.6 & 4.7). |
| `Papers.arxiv_2609_16976.IndependentIncrements` | Joint Gaussianity and covariance `Cov(ξ_N, ξ_{N'}) = v_{N ∨ N'}` (Theorem 4.8), Brownian time-change law identity (Corollary 4.9), moment-free strong consistency (Remark 4.10), lag-1 increment dependence contrast (Remark 4.11), and joint non-vacuity witness. |
| `Papers.arxiv_2609_16976.MalliavinIsonormal` | Coordinate-free Hilbert-space Malliavin formulation of Lemma 4.13 (second Wiener chaos membership, `L²` norm, and pointwise a.e. `‖D G̃_N‖_ℌ² = 2 α̂_N² / α²` on an arbitrary complete real inner product space `ℌ` with an isonormal Gaussian process `W`), quantitative Nourdin–Peccati `W₁` and Kolmogorov bounds, second proof of Theorem 4.12 (`F_N →^d N(0, 1)`), and an infinite-dimensional witness on `L²(ℝ)`. |
| `Papers.arxiv_2609_16976.AsymptoticNormality` | Exact and asymptotic normality (Theorem 4.12), canonical `Fin N → ℝ` and ambient Hilbert-space second Wiener chaos / Malliavin norm-squared identity (Lemma 4.13, Equation (4.10)), second proof of scale asymptotic normality via Nourdin–Peccati (Equation (4.9)), special cases (Remark 4.14), and joint non-vacuity witness. |

## Source-to-Lean Correspondence

| Source Reference | Description | Lean Declaration(s) |
| --- | --- | --- |
| Assumption 2.1 (`manuscript.tex:254`) | Standing model, grid, and long-memory Hurst regime | `obsTime`, `IsLongMemoryHurstVector`, `IsMultiMixedFbmFamily`, `driftedMmfbmProcess` |
| Remark 2.2 (`manuscript.tex:261`) | Validity for general Hurst vectors $H_r \in (0, 1)$ | `IsValidHurstVector`, `IsLongMemoryHurstVector.isValidHurstVector` |
| Lemma 2.3 (`manuscript.tex:290`) | Positive definiteness of $\Gamma_H$, $C_N$, and $d_N > 0$ | `posDef_mmfbmCovMatrix`, `posDef_incrCovMatrix`, `infoScalar_pos`, `thetaVariance_pos` |
| Lemma 2.4 (`manuscript.tex:312`) | Gaussianity, stationary increments, and Toeplitz $C_N$ | `mmfbmProcess_isGaussianProcess`, `mmfbmProcess_hasStationaryIncrements`, `cov_gridIncr_mmfbmProcess` |
| Remark 2.5 (`manuscript.tex:360`) | Failure of self-similarity for distinct $H_r$ | `not_selfSimilar_mmfbmProcess` |
| Theorem 2.6 (`manuscript.tex:370`) | Exact Gaussian log-likelihood | `hasLaw_gridSampleLp_modelLaw`, `logLik_eq_log_multivariateGaussianPDFReal` |
| Theorem 3.1 (`manuscript.tex:394`) | $N = 1$ counterexample; unique global MLE for $N \ge 2$ | `not_exists_maximizer_logLik_fin_one`, `ae_pos_alphaSqHat`, `ae_unique_global_maximizer_logLik` |
| Remark 3.2 (`manuscript.tex:432`) | GLS equivalence and scale-free $\widehat{\theta}$ | `thetaHat_eq_glsEstimator_smul` |
| Proposition 3.3 (`manuscript.tex:449`) | Increment representation of $d_N$ and $\widehat{\theta}$ | `infoScalar_eq_incr`, `thetaHat_eq_incr`, `thetaHat_gridSample_eq_incr` |
| Lemma 3.4 & Remark 3.5 (`manuscript.tex:486`) | Canonical whitening reduction via $\Gamma_H^{-1/2}$ | `whitenMap`, `canonUnitVec`, `canonProjMatrix`, `hasLaw_whitenMap_modelLaw`, `canon_thetaHat_eq`, `canon_alphaSqHat_eq` |
| Theorem 3.6 (`manuscript.tex:548`) | Exact finite-sample laws and independence | `hasLaw_thetaHat`, `hasLaw_alphaSqHat_scaled`, `indepFun_thetaHat_alphaSqHat` |
| Remark 3.7 (`manuscript.tex:579`) | Pivotal invariance of $\widehat{\alpha}^2 / \alpha^2$ | `map_scaled_alphaSqHat_modelLaw_eq`, `map_alphaSqHat_div_alphaSq_invariance` |
| Corollary 3.8 (`manuscript.tex:590`) | Moments, bias, variance, MSE, and $b_N \uparrow 1$ | `integral_alphaSqHat_modelLaw`, `variance_alphaSqHat_modelLaw`, `mse_alphaSqHat_modelLaw`, `integral_alphaHat_modelLaw`, `biasFactor_mem_Ioo`, `strictMonoOn_biasFactor`, `tendsto_biasFactor`, `integral_alphaSqTilde_modelLaw`, `variance_alphaSqTilde_modelLaw` |
| Theorem 3.9 (`manuscript.tex:635`) | Completeness, sufficiency, and UMVUEs | `isCompleteFamily_thetaHat_alphaSqHat_modelLaw`, `sufficiency_thetaHat_alphaSqHat_modelLaw`, `thetaHat_umvue`, `alphaSqTilde_umvue`, `alphaHat_div_biasFactor_umvue` |
| Proposition 3.10 (`manuscript.tex:675`) | Fisher matrix, CR attainment for $\widehat{\theta}$, non-attainment for $\alpha^2$ | `hasLinearScoreOpAt_modelLawVec`, `fisherMatrix_mmfbmScoreOp`, `fisherMatrix_offDiag_eq_zero`, `thetaHat_attains_cramerRao_modelLaw`, `alphaSqTilde_cramerRao_comparison` |
| Remark 3.11 (`manuscript.tex:710`) | MSE ordering on $\{c \widehat{\alpha}^2 : c > 0\}$ | `mse_smul_opt_le_mse_const_mul_alphaSqHat_modelLaw`, `mse_comparison_chain_modelLaw` |
| Corollary 3.12 & Remark 3.14 (`manuscript.tex:730`) | Exact $(1 - \beta)$ CIs and Student pivot | `measureReal_alphaSq_mem_confInterval`, `hasLaw_studentPivot`, `measureReal_theta_mem_abs_confInterval`, `measureReal_theta_mem_pivotalConfInterval`, `studentCIHalfWidth_eq_incr` |
| Corollary 3.13 (`manuscript.tex:756`) | Exact size $\beta$ and UMPU optimality of two-sided $t$-test; exact size $\beta$ chi-square test | `testPower_twoSidedTTest_null_modelLaw`, `measureReal_twoSidedTTest_reject_null`, `isUMPU_twoSidedTTest_modelLaw`, `measureReal_chiSqTest_reject_null` |
| Lemma 4.1 & Remark 4.2 (`manuscript.tex:807`) | Kantorovich inverse quadratic form inequality | `kantorovich_inv_quadForm_le` |
| Proposition 4.3 & Remark 4.5 (`manuscript.tex:833`) | Non-asymptotic drift variance bounds and $L^2$ convergence | `thetaVariance_le_sharp`, `thetaVariance_le`, `thetaVariance_le_maxHurst`, `tendsto_thetaVariance_zero`, `tendsto_l2_thetaHat` |
| Remark 4.4 (`manuscript.tex:895`) | Two-sided sharp variance order $(Nh)^{2H_{\max} - 2}$ | `exists_lower_bound_thetaVariance`, `exists_two_sided_order_thetaVariance` |
| Theorem 4.6 & Theorem 4.7 (`manuscript.tex:945`) | Hypercontractivity and almost-sure strong consistency | `hypercontractivity_gaussian_firstChaos`, `hypercontractivity_diag_quad_stdGaussian`, `ae_tendsto_thetaHat`, `ae_tendsto_alphaSqHat` |
| Theorem 4.8 (`manuscript.tex:1013`) | Covariance $v_{N \vee N'}$ and independent increments of $\widehat{\theta}^{(N)}$ | `cov_driftErrorSeq`, `indepFun_thetaHat_incr`, `iIndepFun_thetaHat_incr` |
| Corollary 4.9 & Remark 4.10 (`manuscript.tex:1071`) | Brownian time-change law identity and moment-free consistency | `thetaVariance_antitone`, `exists_brownian_timeChange_law`, `ae_tendsto_thetaHat_of_brownian_timeChange` |
| Remark 4.11 (`manuscript.tex:1106`) | Positive lag-1 covariance of observed increments | `cov_observed_incr_pos_of_longMemory`, `not_indepFun_observed_incr_of_longMemory` |
| Theorem 4.12 (`manuscript.tex:1117`) | Joint asymptotic normality with diagonal covariance | `hasLaw_driftAsympStat`, `tendstoInDistribution_driftAsympStat`, `tendstoInDistribution_scaleAsympStat`, `tendstoInDistribution_joint_asymptoticNormality`, `tendstoInDistribution_scaleAsympStat_isonormal` |
| Lemma 4.13 (`manuscript.tex:1164`) | 2nd Wiener chaos, $\|D\widetilde{G}_N\|_{\mathfrak{H}}^2 = 2\widehat{\alpha}_N^2/\alpha^2$ pointwise a.e. on arbitrary Hilbert space $\mathfrak{H}$, and Malliavin CLT proof | `malliavinScaleChaosIsonormal_mem_isonormalWienerChaos`, `integral_malliavinScaleChaosIsonormal_sq`, `hasIsonormalDeriv_malliavinScaleChaosIsonormal`, `isonormalDeriv_norm_sq_malliavinScaleChaosIsonormal`, `isonormalDeriv_norm_sq_malliavinScaleChaosIsonormal_of_whiten`, `integral_isonormalDeriv_norm_sq_sub_two_sq`, `tendsto_integral_isonormalDeriv_norm_sq_sub_two_sq`, `tendstoInDistribution_scaleAsympStat_isonormal`, `exists_infiniteDimensional_isonormal_malliavinScaleChaos_witness`, `malliavinScaleChaos_mem_wienerChaosSubmodule`, `integral_malliavinScaleChaos_sq`, `malliavinDeriv_norm_sq_malliavinScaleChaos`, `hasLaw_malliavinDeriv_norm_sq_eq_two_mul_alphaSqHat_div_process`, `tendstoInDistribution_scaleAsympStat_malliavin` |
| Remark 4.14 (`manuscript.tex:1213`) | Special cases (Brownian, single fBm, mixed fBm, double fBm) | `remark_special_cases` |
