# Sub-Gaussian Concentration and Entropic Normality of the Maximum Likelihood Estimator (`arXiv:2605.07107v4`)

> This formalization is of v4 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Leighton P. Barnes and Alex Dytso, *"Sub-Gaussian Concentration and Entropic Normality of the Maximum Likelihood Estimator"*, `arXiv:2605.07107v4`.

## Formalization Notes

**Paper:** Leighton P. Barnes and Alex Dytso, *"Sub-Gaussian Concentration and Entropic Normality of the Maximum Likelihood Estimator"*, `arXiv:2605.07107v4` (2026), https://arxiv.org/abs/2605.07107.

Two minor intermediate statements in Section IV-C of `ITW_v3_extended.tex` (`arXiv:2605.07107v4`) require minor repairs; both are verified by concrete counterexamples under standard Lean axioms, and both admit sharp repairs under which all main theorems (Theorem 1, Theorem 2, and Corollary 1) hold in full:

1. **Proposition 2 (`ITW_v3_extended.tex:748-757`, `arXiv:2605.07107v4`):**
   Proposition 2 states that for a random variable $Z_n$ with variance $\sigma_n^2$ and standardized Fisher information $J(Z_n) = \sigma_n^2 \mathbb{E}[(p'_n(Z_n)/p_n(Z_n) + Z_n/\sigma_n^2)^2]$, the Ornstein–Uhlenbeck smoothing drop satisfies $D(Z_n \| Z) - D(\widetilde{Z}_n \| Z) \le \frac{\varepsilon}{2} J(Z_n)$. For $\sigma_n^2 \ne 1$, this bound fails: for $Z_n \sim \mathcal{N}(0, 2)$ and $\varepsilon = 1/2$, we have $\mathbb{E}[Z_n] = 0$, $\mathrm{Var}(Z_n) = 2$, $J(Z_n) = 0$, yet $D(Z_n \| Z) - D(\widetilde{Z}_n \| Z) = \frac{1}{4} - \frac{1}{2}\log(4/3) > 0 = \frac{\varepsilon}{2} J(Z_n)$ (`Papers.arxiv_2605_07107.counterexample_barron_prop2_nonunit_variance`).
   - **Sharp repair:** Under zero mean and unit variance ($\mathbb{E}[Z_n] = 0$, $\sigma_n^2 = 1$), the stated inequality holds verbatim (`Papers.arxiv_2605_07107.klDiv_sub_klDiv_smoothed_le_standardizedFisherInfo`). For general finite second moment $\mathbb{E}[Z_n^2]$, the exact Ornstein–Uhlenbeck bound carries the additional second-moment defect term $\frac{\varepsilon}{2}(\mathbb{E}[Z_n^2] - 1)$ (`Papers.arxiv_2605_07107.klDiv_sub_klDiv_smoothed_le`), which vanishes as $n \to \infty$ since $\mathbb{E}[Z_n^2] \to 1$, leaving Corollary 1 completely intact.

2. **Equation `\eqref{eq:property2}` (`ITW_v3_extended.tex:771-773`, `arXiv:2605.07107v4`):**
   In the bounded-derivative branch of Corollary 1, the paper states that $|p'_n(z)| < R$ implies $\sup_z p_n(z) \le R$. For $0 < R < 1$, this fails: the standard normal density $\phi$ satisfies $|\phi'(z)| \le (2\pi e)^{-1/2} < 1/4 = R$ for all $z \in \mathbb{R}$, yet $\phi(0) = (2\pi)^{-1/2} > 1/3 > 1/4 = R$ (`Papers.arxiv_2605_07107.counterexample_sup_density_le_deriv_bound`).
   - **Sharp repair:** Every differentiable probability density $p$ with $|p'(z)| \le R$ ($R > 0$) satisfies the sharp uniform bound $\sup_z p(z) \le \sqrt{R}$ (`Papers.arxiv_2605_07107.density_le_sqrt_of_abs_deriv_le`, and hence also $\le \max(R, 1)$ in `Papers.arxiv_2605_07107.density_le_max_of_abs_deriv_le`). Using $\sqrt{R}$ in place of $R$ preserves the entire downstream proof of Corollary 1.

## Source & Attribution

- **Title:** Sub-Gaussian Concentration and Entropic Normality of the Maximum Likelihood Estimator
- **Authors:** Leighton P. Barnes and Alex Dytso
- **Copyright:** Copyright © 2026 Leighton P. Barnes and Alex Dytso (retained under the Creative Commons Attribution 4.0 International license)
- **Source:** https://arxiv.org/abs/2605.07107 (`arXiv:2605.07107v4`, submitted 2026-08-30, updated 2026-09-01)
- **Source Paper License:** Creative Commons Attribution 4.0 International (CC BY 4.0) — https://creativecommons.org/licenses/by/4.0/ (legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties:** Pursuant to Section 5 of the Creative Commons Attribution 4.0 International legal code (https://creativecommons.org/licenses/by/4.0/legalcode), the original work is licensed "as-is" and "as-available", without representations or warranties of any kind.
- **Modifications / Adaptation Notice:** These Lean 4 modules (`Papers/arxiv_2605_07107.lean` and `Papers/arxiv_2605_07107/*.lean`) and companion documentation (`README.md`) are an AI-generated formalization adapted from `arXiv:2605.07107v4`, translating and formalizing the mathematical definitions, regularity conditions, parametric examples, propositions, theorems, and proofs in Lean 4. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope & Verification

All definitions, examples, lemmas, propositions, theorems, and corollaries of `arXiv:2605.07107v4` are formalized inside `namespace Papers.arxiv_2605_07107` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero additional megatheorem axioms or open-conjecture assumptions:

1. **Sub-Gaussian Moments, Slutsky Division & Uniform Integrability (`SubgaussianBridge.lean`)**:
   - Sub-Gaussian $L^p$-moment growth predicate `Papers.arxiv_2605_07107.HasSubGaussianMoments`, equivalence bridges with Mathlib's `ProbabilityTheory.HasSubgaussianMGF` (`hasSubgaussianMGF_of_integral_eq_zero`, `hasSubGaussianMoments_of_hasSubgaussianMGF`), exponential tail bounds, Slutsky division for Gaussian limits (`tendstoInDistribution_div_gaussianReal_std`), and uniform-integrability moment convergence (`tendsto_integral_abs_rpow_of_tendstoInDistribution`, `tendsto_integral_pow_of_tendstoInDistribution`).

2. **Problem Setup & Regularity Conditions (Sections I, II, II-A, II-B; `Defs.lean`)**:
   - Standard normal density $\phi(z) = (2\pi)^{-1/2} e^{-z^2/2}$ (`stdNormalPDF`) and relative entropy $D(W \| V) = \int_{\mathbb{R}} f_W(x) \log(f_W(x)/f_V(x))\,dx$ (`densityKLDiv`).
   - Normalized empirical log-likelihood $L_n(\theta)$ (`normLogLikelihood`), population log-likelihood $L(\theta)$ (`expectedLogLikelihood`), compact-domain MLE $\widehat{\theta}_n \in \arg\max_{\theta \in K} L_n(\theta)$ (`IsMLEOn`), existence of maximizers on compact domains (`exists_maximizer_normLogLikelihood`), and interior stationary-score equation $L'_n(\widehat{\theta}_n) = 0$ (`empScore_eq_zero_of_isMLEOn`).
   - Score function $s_\theta(x)$ (`scoreFun`), score derivative $s'_\theta(x)$ (`scoreDerivFun`), Fisher information $I_X(\theta_0) = -\mathbb{E}_{X \mid \theta_0}[s'_{\theta_0}(X)]$ (`modelFisherInfo`), normalized MLE error $Z_n = \sqrt{I_X(\theta_0) n}(\widehat{\theta}_n - \theta_0)$ (`normalizedMLEError`), and Gaussian-smoothed estimator $\widetilde{Z}_n = \sqrt{1 - \varepsilon}\,Z_n + \sqrt{\varepsilon}\,Z$ (`smoothedEstimator`, `smoothedDensity`).
   - Assumption 1 (`HasSubGaussianLogLikLipschitz`), Remark 1 (`abs_log_sub_log_le_of_abs_scoreFun_le`, `HasSubGaussianLogLikLipschitz.isSubgaussianMomentBounded_scoreFun`), Assumption 2 (`HasSubExponentialScoreDerivLipschitz`), and Assumption 3 (`HasUniformBoundedFisherInfo`, `HasUniformBoundedDensityDeriv`, `HasSmoothNormalizedDensity`).

3. **Non-Exponential-Family Maximum Likelihood Models (Section II-C & Appendices A, B, C; `Examples.lean`)**:
   - **Pearson Type IV Location Family**: kernel, integrability, normalized density (`pearsonTypeIVPDF`, `isProbabilityDensity_pearsonTypeIVPDF`), closed-form score and score derivatives, Appendix A bounds (`abs_scoreFun_pearsonTypeIVPDF_le`), and verifications of Assumptions 1 and 2 (`hasSubGaussianLogLikLipschitz_pearsonTypeIVPDF`, `hasSubExponentialScoreDerivLipschitz_pearsonTypeIVPDF`).
   - **Logistic Location Family**: normalized density (`logisticPDF`, `isProbabilityDensity_logisticPDF`), closed-form hyperbolic score $s_\theta(x) = \tanh((x - \theta)/2)$ and score derivative $s'_\theta(x) = -\frac{1}{2}\mathrm{sech}^2((x - \theta)/2)$, Appendix B bound $|s_\theta(x)| \le 1$, centered score and positive Fisher information $I_X(\theta_0) = 1/3 > 0$, and verifications of Assumptions 1 and 2 (`hasSubGaussianLogLikLipschitz_logisticPDF`, `hasSubExponentialScoreDerivLipschitz_logisticPDF`).
   - **Cauchy Scale Family**: normalized density (`cauchyScalePDF`, `isProbabilityDensity_cauchyScalePDF`), closed-form score and score derivatives, Appendix C bound $|s_\theta(x)| \le \theta_{\min}^{-1}$ on $\theta \ge \theta_{\min} > 0$, and verifications of Assumptions 1 and 2 (`hasSubGaussianLogLikLipschitz_cauchyScalePDF`, `hasSubExponentialScoreDerivLipschitz_cauchyScalePDF`).

4. **Exponential Consistency, Score Linearization & Sub-Gaussian Moment Convergence (Section III Theorem 1 & Section IV-A; `Concentration.lean`)**:
   - Population log-likelihood maximization at $\theta_0$ via KL divergence non-negativity (`expectedLogLikelihood_le_self`, `exists_pos_gap_expectedLogLikelihood_diff_ball`), compact $\delta$-net subcover, and exponential consistency $\mathbb{P}(|\widehat{\theta}_n - \theta_0| \ge \varepsilon) \le C_\varepsilon \exp(-c_\varepsilon n)$ (`HasSubGaussianLogLikLipschitz.exists_measureReal_abs_sub_ge_le_exp_of_isMLEOn`).
   - Mean-value score linearization, Bartlett's identity $I_X(\theta_0) = \mathrm{Var}(s_{\theta_0}(X))$, Slutsky normal convergence $Z_n \xrightarrow{d} \mathcal{N}(0, 1)$, uniform $O(1)$ sub-Gaussianity of $Z_n$, and end-to-end **Theorem 1** (`\label{thm:sub_gauss}`, `subGaussian_and_tendsto_moments_normalizedMLEError_of_isMLEOn`).

5. **Relative-Entropy Decomposition, Fourier–Plancherel Tail Bounds, De Bruijn Smoothing & Entropic CLT (Sections III, IV-B, IV-C; `KLBounds.lean`, `EntropicCLT.lean`, `MainTheorems.lean`)**:
   - **Proposition 1** (`\label{prop1}`, `bobkov_klDiv_gaussian_le`), Plancherel's identity and symmetric frequency split, Cauchy–Schwarz / Markov fourth-moment spatial tail bounds, characteristic-function Taylor expansion, and low-frequency $L^2([-M, M])$ convergence.
   - **Proposition 2** (sharp repairs `klDiv_sub_klDiv_smoothed_le` and `klDiv_sub_klDiv_smoothed_le_standardizedFisherInfo`, counterexample `counterexample_barron_prop2_nonunit_variance`), sharp bounded-derivative density supremum bound `density_le_sqrt_of_abs_deriv_le` (counterexample `counterexample_sup_density_le_deriv_bound`), and $O(1/M)$ Fourier tail decay (`setIntegral_Ici_norm_densityCharFun_sq_le_div`).
   - General-base-measure strict KL identifiability (`expectedLogLikelihood_lt_self_of_not_ae_eq`) and automatic continuity of $L(\theta)$ under Assumption 1 (`continuousOn_expectedLogLikelihood_of_hasSubGaussianLogLikLipschitz`).
   - End-to-end **Theorem 2** (`\label{thm1}`, `tendsto_klDiv_smoothedEstimator_of_isMLEOn`) directly from `IsMLEOn` + Assumptions 1–2 without assuming $Z_n$ has a Lebesgue density (using `ProbabilityTheory.gaussianSmoothedPDF` and `InformationTheory.klDiv` on the Ornstein–Uhlenbeck convolution law), alongside the density-level form `tendsto_densityKLDiv_smoothedDensity_stdNormalPDF_zero_of_moments`.
   - End-to-end **Corollary 1** (`\label{prop:without_smooth}`, `tendsto_klDiv_normalizedMLEError_of_isMLEOn`) directly from `IsMLEOn` + Assumptions 1–3, alongside the density-level form `tendsto_densityKLDiv_stdNormalPDF_zero_of_hasSmoothNormalizedDensity_of_moments`.

6. **Intended-Domain Non-Vacuity Witnesses (`Witnesses.lean`)**:
   - Unconditional end-to-end instantiation of **Theorem 1** on the logistic location family (`logisticPDF_theorem1_witness`), proving Bartlett's identity (`bartlett_logisticPDF`), strict identifiability (`expectedLogLikelihood_logisticPDF_lt_self`), and existence of a continuous unique compact-domain MLE (`exists_continuous_isMLEOn_logisticPDF`).
   - Unconditional instantiation of both branches of **Corollary 1** (`HasUniformBoundedFisherInfo` and `HasUniformBoundedDensityDeriv`) on the non-constant Gaussian variance sequence $\mathcal{N}(0, 1 + 1/(n+1))$ (`corollary1_gaussian_variance_witness`).

## Section-to-Module Mapping

| Paper Section / Result (`arXiv:2605.07107v4`) | Lean 4 Module | Key Declarations (in `Papers.arxiv_2605_07107`) |
|:--- |:--- |:--- |
| Sub-Gaussian moment/MGF bridges, Slutsky & uniform integrability | `Papers/arxiv_2605_07107/SubgaussianBridge.lean` | `HasSubGaussianMoments`, `HasSubGaussianMoments.hasSubgaussianMGF_of_integral_eq_zero`, `hasSubGaussianMoments_of_hasSubgaussianMGF`, `tendstoInDistribution_div_gaussianReal_std`, `tendsto_integral_abs_rpow_of_tendstoInDistribution` |
| Sections I, II, II-A, II-B (Setup, MLE, Score, Fisher Info, Assumptions 1–3) | `Papers/arxiv_2605_07107/Defs.lean` | `normLogLikelihood`, `IsMLEOn`, `scoreFun`, `modelFisherInfo`, `normalizedMLEError`, `smoothedEstimator`, `smoothedDensity`, `HasSubGaussianLogLikLipschitz`, `HasSubExponentialScoreDerivLipschitz`, `HasSmoothNormalizedDensity` |
| Section II-C & Appendices A, B, C (Pearson Type IV, Logistic, Cauchy Scale Examples) | `Papers/arxiv_2605_07107/Examples.lean` | `pearsonTypeIVPDF`, `hasSubGaussianLogLikLipschitz_pearsonTypeIVPDF`, `logisticPDF`, `modelFisherInfo_logisticPDF_pos`, `hasSubGaussianLogLikLipschitz_logisticPDF`, `cauchyScalePDF`, `hasSubGaussianLogLikLipschitz_cauchyScalePDF` |
| Section III Theorem 1 & Section IV-A | `Papers/arxiv_2605_07107/Concentration.lean` | `HasSubGaussianLogLikLipschitz.exists_measureReal_abs_sub_ge_le_exp_of_isMLEOn`, `tendstoInDistribution_normalizedMLEError_of_isMLEOn`, `isUniformSubGaussianSeq_normalizedMLEError_of_isMLEOn`, `subGaussian_and_tendsto_moments_normalizedMLEError_of_isMLEOn` |
| Sections IV-B & IV-C (Proposition 1, Plancherel, Proposition 2, Derivative Bounds) | `Papers/arxiv_2605_07107/KLBounds.lean` | `bobkov_klDiv_gaussian_le`, `setIntegral_Icc_sq_sub_mul_exp_le`, `klDiv_sub_klDiv_smoothed_le`, `klDiv_sub_klDiv_smoothed_le_standardizedFisherInfo`, `density_le_sqrt_of_abs_deriv_le`, `setIntegral_Ici_norm_densityCharFun_sq_le_div` |
| Sections IV-B & IV-C (Fourier Taylor Expansion & Density-Level Entropic CLT) | `Papers/arxiv_2605_07107/EntropicCLT.lean` | `norm_densityCharFun_sub_taylor_sum_le`, `tendsto_densityKLDiv_stdNormalPDF_zero_of_fourier_and_tails`, `tendsto_densityKLDiv_smoothedDensity_stdNormalPDF_zero_of_moments`, `tendsto_densityKLDiv_stdNormalPDF_zero_of_hasSmoothNormalizedDensity_of_moments` |
| Section III Theorem 2, Corollary 1, Identifiability & Counterexamples | `Papers/arxiv_2605_07107/MainTheorems.lean` | `expectedLogLikelihood_lt_self_of_not_ae_eq`, `continuousOn_expectedLogLikelihood_of_hasSubGaussianLogLikLipschitz`, `tendsto_klDiv_smoothedLaw_zero_of_tendstoInDistribution`, `tendsto_klDiv_smoothedEstimator_of_isMLEOn`, `tendsto_klDiv_normalizedMLEError_of_isMLEOn`, `counterexample_barron_prop2_nonunit_variance`, `counterexample_sup_density_le_deriv_bound` |
| Non-Vacuity & Intended-Domain Witnesses | `Papers/arxiv_2605_07107/Witnesses.lean` | `bartlett_logisticPDF`, `expectedLogLikelihood_logisticPDF_lt_self`, `exists_continuous_isMLEOn_logisticPDF`, `logisticPDF_theorem1_witness`, `corollary1_gaussian_variance_witness` |
| Paper Umbrella | `Papers/arxiv_2605_07107.lean` | Re-exports all paper modules |
