# Semiparametric Efficiency of Residual Correlation Testing under Gaussian Additive Noise Models

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 (`v4.36.0`) of Yin Tang, Yanyuan Ma, and Bing Li, *Semiparametric Efficiency of Residual Correlation Testing under Gaussian Additive Noise Models* (`arXiv:2606.01011v2`, `math.ST`, 2026; source: `semi-ci-test.tex`), inside `namespace Papers.arxiv_2606_01011`.

## Source & Attribution

- **Title**: *Semiparametric Efficiency of Residual Correlation Testing under Gaussian Additive Noise Models*
- **Author(s)**: Yin Tang, Yanyuan Ma, Bing Li
- **Copyright**: Copyright © 2026 Yin Tang, Yanyuan Ma, Bing Li (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2606.01011 (`arXiv:2606.01011v2`); arXiv `math.ST` (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- All formalized definitions, lemmas, propositions, theorems, remarks, inference guarantees, non-vacuity witnesses, and counterexamples/repairs compile with zero `sorry` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) using canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers (`bivariateStdGaussian`, `pearsonCorr`, `zeroMeanL2`, `efficientScore`, `efficientInfoMatrix`, `TendstoInDistribution`, Gaussian CDF/quantile convergence, and Hilbert-space orthogonal projection).
- Sections 4, 5, and S.2 of `semi-ci-test.tex` consist of numerical Monte Carlo simulation experiments and an empirical U.S. stock-return data application (tables and plots) rather than mathematical theorems; the nonlinear Model 3 regression functions (`model3Mx`, `model3My`) from Section 4 are formalized as a complete end-to-end joint witness (`model3_endToEnd_witness`, `model3_endToEnd_null_witness`).

## Formalization Notes

Five minor mathematical discrepancies in `semi-ci-test.tex` (`arXiv:2606.01011v2`) were identified during formalization; each has a compiling genuine-carrier disproof and a formalized repair under the paper's standing assumptions:

1. **Sign of $\log(2\pi)$ in the displayed log-likelihood (`semi-ci-test.tex`, Section 3.1, displayed log-likelihood following Eq. (9))**: Because $2\pi$ appears in the denominator of the density Eq. (9), its logarithm contributes $-\log(2\pi)$ rather than $+\log(2\pi)$ (differing by $2\log(2\pi) \neq 0$ everywhere, though canceling upon differentiation in all score vectors). Disproof & witness: [`erratum_logLikelihood_const_sign`](Papers/arxiv_2606_01011/TestingWitnessAndErrata.lean), [`erratum_logLikelihood_const_sign_witness`](Papers/arxiv_2606_01011/TestingWitnessAndErrata.lean). Repair: [`ganmLogLikelihood`](Papers/arxiv_2606_01011/Model.lean) and [`ganmLogLikelihood_eq_log_ganmDensity`](Papers/arxiv_2606_01011/Model.lean).
2. **Subspace assignment in the proof of Proposition 3 (`semi-ci-test.tex`, Section S.1, Proof of Proposition 3)**: In the proof of Proposition 3, the residual polynomial $r(\tilde\epsilon_x, \tilde\epsilon_y)$ is assigned to $\Lambda_5$ (`nuisanceTangentFZ M`), whereas it is orthogonal to $\Lambda_5$ with squared $L^2$ norm $(1 - \rho^2)^{-2} > 0$. Instead $r(\tilde\epsilon_x, \tilde\epsilon_y) = \frac{\sigma_x}{2(1-\rho^2)} S_{\sigma_x} + \frac{\sigma_y}{2(1-\rho^2)} S_{\sigma_y} \in \Lambda_1 + \Lambda_2 \subseteq \Lambda$, so Proposition 3 itself holds intact. Disproof & witness: [`erratum_prop3_nuisance_subspace_step`](Papers/arxiv_2606_01011/TestingWitnessAndErrata.lean), [`erratum_prop3_nuisance_subspace_step_witness`](Papers/arxiv_2606_01011/TestingWitnessAndErrata.lean). Repair: [`prop3ResidualLp_eq_add`](Papers/arxiv_2606_01011/TestingWitnessAndErrata.lean), [`prop3ResidualLp_mem_nuisanceTangentSpace`](Papers/arxiv_2606_01011/TestingWitnessAndErrata.lean), [`efficientScoreLp_eq_starProjection`](Papers/arxiv_2606_01011/SemiparametricEfficiency.lean).
3. **Signs of squared quadratic terms in the Taylor remainder (`semi-ci-test.tex`, Section S.1, Proof of Theorem 1)**: For $g(u, v, w) = w u^{-1/2} v^{-1/2}$, $\partial_u^2 g = +\frac{3}{4} w u^{-5/2} v^{-1/2}$ and $\partial_v^2 g = +\frac{3}{4} w u^{-1/2} v^{-5/2}$, so the diagonal squared remainder terms in the Taylor remainder formula carry positive coefficients $+\frac{3\sigma_{xy*}}{8\sigma_{x*}^5\sigma_{y*}}(\hat\sigma_{x2}^2-\sigma_x^2)^2$ and $+\frac{3\sigma_{xy*}}{8\sigma_{x*}\sigma_{y*}^5}(\hat\sigma_{y2}^2-\sigma_y^2)^2$ rather than minus signs. Disproof: [`erratum_remainder_sign_counterexample`](Papers/arxiv_2606_01011/AsymptoticExpansion.lean). Repair: [`rho2_taylor_decomp`](Papers/arxiv_2606_01011/AsymptoticExpansion.lean).
4. **Remainder convergence order in Theorem 1, Eq. (17) (`semi-ci-test.tex`, Section 3.6, Theorem 1)**: Under the $o_p(n_1^{-1/4})$ nuisance rate Eq. (16) alone, the remainder in $n^{1/2}(\hat\rho - \rho)$ is $o_p(1)$ (which suffices for Theorem 2), not necessarily $O_p(n^{-1/2})$ unless $\hat m_{xk}, \hat m_{yk}$ converge at rate $O_p(n^{-1/2})$. Disproof: [`erratum_remainder_order_counterexample`](Papers/arxiv_2606_01011/WitnessAndErrata.lean). Repairs: sharp $o_p(1)$ expansion [`thm_rho2_if`](Papers/arxiv_2606_01011/CrossFittingRates.lean) (from which Theorem 2 [`thm_asymp_dist`](Papers/arxiv_2606_01011/AsymptoticInference.lean), [`waldTest_asymptotic_level`](Papers/arxiv_2606_01011/AsymptoticInference.lean), and [`waldConfInterval_asymptotic_coverage`](Papers/arxiv_2606_01011/AsymptoticInference.lean) follow) and $O_p((2m)^{-1/2})$ expansion [`thm_rho2_if_parametric_rate`](Papers/arxiv_2606_01011/CrossFittingRates.lean) under $O_p(m^{-1/2})$ nuisance rates.
5. **Variance/covariance bias formulas in Remark 1 (`semi-ci-test.tex`, Section 3.6, Remark 1)**: Because residuals $X_i - \hat m_{x1}(\mathbf{Z}_i)$ are not centered by their empirical mean before squaring, asymptotic biases $\delta_x = m_x^* - m_x$ and $\delta_y = m_y^* - m_y$ contribute uncentered second moments $E[\delta_x(\mathbf{Z})^2]$, $E[\delta_y(\mathbf{Z})^2]$, and $E[\delta_x(\mathbf{Z})\delta_y(\mathbf{Z})]$ rather than $\mathrm{var}\{\delta_x(\mathbf{Z})\}$, $\mathrm{var}\{\delta_y(\mathbf{Z})\}$, and $\mathrm{cov}\{\delta_x(\mathbf{Z}), \delta_y(\mathbf{Z})\}$ whenever $E[\delta_x(\mathbf{Z})] \neq 0$ or $E[\delta_y(\mathbf{Z})] \neq 0$. Disproof: [`erratum_remark_reg_bias_constant`](Papers/arxiv_2606_01011/TestingWitnessAndErrata.lean). Repair: [`remark_reg_bias`](Papers/arxiv_2606_01011/CrossFittingRates.lean) (proving both the general uncentered limits and the zero-mean-bias $\mathrm{var}/\mathrm{cov}$ specialization).

## Module Map

| Module | Contents |
| --- | --- |
| [`Papers/arxiv_2606_01011.lean`](Papers/arxiv_2606_01011/) | Top-level public export of all seven paper modules |
| [`Model.lean`](Papers/arxiv_2606_01011/Model.lean) | `GANMModel`, conditional independence characterizations, order `≤ 4` bivariate Gaussian moments, joint density/log-likelihood, and parametric submodel score derivatives |
| [`SemiparametricEfficiency.lean`](Papers/arxiv_2606_01011/SemiparametricEfficiency.lean) | Score vectors in `zeroMeanL2 P`, nuisance tangent spaces $\Lambda_1, \dots, \Lambda_5, \Lambda$, Propositions 1–3, and efficient estimating equation coincidence (Section 3.4) |
| [`AsymptoticExpansion.lean`](Papers/arxiv_2606_01011/AsymptoticExpansion.lean) | Cross-fitted estimators (`rhoHat1`, `rhoHat2`, `rhoHatCrossFit`), second-order Lagrange Taylor expansion (`rho2_taylor_decomp`), quadratic remainder bound (`taylor_quad_bound`), and Taylor remainder sign counterexample |
| [`CrossFittingRates.lean`](Papers/arxiv_2606_01011/CrossFittingRates.lean) | Conditional Chebyshev/Markov nuisance rate bounds, Theorem 1 (`thm_rho2_if` with `o_p(1)` remainder and `thm_rho2_if_parametric_rate` with `O_p((2m)^{-1/2})` remainder), and Remark 1 (`remark_reg_bias`) |
| [`WitnessAndErrata.lean`](Papers/arxiv_2606_01011/WitnessAndErrata.lean) | Oracle estimator (`rhoHatOracle`), static Model 3 `GANMModel` witnesses (`nonlinearGANMWitness`), and Theorem 1 remainder-order counterexample (`erratum_remainder_order_counterexample`) |
| [`AsymptoticInference.lean`](Papers/arxiv_2606_01011/AsymptoticInference.lean) | Unconditional closedness/projection of `nuisanceTangentSpace`, oracle CLT, Theorem 2 (`thm_asymp_dist`, `thm_asymp_dist_null`, `thm_asymp_dist_from_condIndep`), Wald test Type I error control (`waldTest_asymptotic_level`), consistency, and plug-in CI coverage (`waldConfInterval_asymptotic_coverage`) |
| [`TestingWitnessAndErrata.lean`](Papers/arxiv_2606_01011/TestingWitnessAndErrata.lean) | Log-likelihood constant sign counterexample, Proposition 3 subspace counterexample, Remark 1 `var`/`cov` bias counterexample, and end-to-end sample-dependent Model 3 cross-fitting witness |

## Paper-to-Lean Correspondence

| Paper Location (`semi-ci-test.tex`) | Lean Declaration(s) |
| --- | --- |
| Section 2.1, Eqs. (1)–(3); Section 3.1, Eq. (9) | `GANMModel`, `GANMModel.pearsonCorr_err`, `GANMModel.err_indep_iff_rho_eq_zero`, `GANMModel.condIndep_iff_err_indep`, `GANMModel.condIndep_iff_corr_eq_zero` |
| Section 2.2, Eq. (4) | `rhoHatOracle`, `rhoHatOracle_eq_sum_ratio`, `oracle_if`, `oracle_clt`, `oracle_null_clt` |
| Section 3.1, Eq. (9), log-likelihood & scores | `ganmDensity`, `ganmLogLikelihood`, `ganmLogLikelihood_eq_log_ganmDensity`, `hasDerivAt_ganmLogLikelihood_{rho,sigmaX,sigmaY,mx,my,fZ}` |
| Section 3.2, Proposition 1 | `nuisanceTangentSigmaX_eq_span`, `nuisanceTangentSigmaY_eq_span`, `mem_nuisanceTangent{Mx,FZ,Space}_iff`, `nuisanceTangentSpace_le_zeroMeanL2` |
| Section 3.2, Proposition 2 | `nuisanceTangentSigmaYOrth_eq_span`, `mem_nuisanceTangentMyOrth_iff`, `pairwise_orthogonal_nuisanceTangent`, `mem_orthogonal_nuisanceTangentSpace_iff` |
| Section 3.3, Proposition 3, Eqs. (10)–(11) | `efficientScoreFormula`, `efficientScoreLp_eq_starProjection`, `efficientScoreLp_eq_starProjection_uncond`, `inv_integral_efficientScoreFormula_sq`, `semiparametricEfficiencyBound`, `efficientInfluenceFormula`, `integral_efficientInfluenceFormula_sq` |
| Section 3.4, Eqs. (12)–(13) (Efficient Estimating Equation) | `efficientEstimatingEq_iff_rho_eq`, `plugInEfficientEstimator_eq_residualPearsonCorr` |
| Section 3.5, Eqs. (14)–(15) (Sample Splitting and Cross-Fitting) | `rhoHat1`, `rhoHat2`, `rhoHatCrossFit`, `rhoHatCrossFit_oracle_eq` |
| Section 3.6, Theorem 1, Eqs. (16)–(17) | `thm_rho2_if_fold`, `thm_rho1_if_fold`, `thm_rho2_if` (`o_p(1)` remainder), `thm_rho2_if_parametric_rate` (`O_p((2m)^{-1/2})` remainder) |
| Section 3.6, Remark 1 | `remark_reg_bias` (uncentered second-moment limits + zero-mean `var`/`cov` specialization) |
| Section 3.7, Theorem 2, Eq. (18) | `thm_asymp_dist`, `thm_asymp_dist_null`, `thm_asymp_dist_from_condIndep` |
| Section 3.7, Wald test & CI | `waldCriticalValue`, `waldReject`, `waldPValue`, `waldPValue_lt_iff_waldReject`, `waldTest_asymptotic_level`, `waldConfInterval`, `waldConfInterval_asymptotic_coverage` |
| Section 4.5 (Model 3) | `model3Mx`, `model3My`, `model3Mx_nonlinear`, `nonlinearGANMWitness`, `model3_endToEnd_witness`, `model3_endToEnd_null_witness` |
