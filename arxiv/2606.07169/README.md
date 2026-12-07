# When Can a Posterior Predictive Check Identify the Learning Rate? (`arXiv:2606.07169v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a complete, `sorry`-free Lean 4 formalization of Nam Anh Le's paper
*When can a posterior predictive check identify the learning rate? Exact degeneracy in Gaussian
models and implications for Generalised Bayesian Inference* (`arXiv:2606.07169v1`, 2026-06-05),
verified entirely in Lean under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Source & Attribution

- **Title**: *When can a posterior predictive check identify the learning rate? Exact degeneracy in Gaussian models and implications for Generalised Bayesian Inerence*
- **Author(s)**: Nam Anh Le
- **Copyright**: Copyright © 2026 Nam Anh Le (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2606.07169 (`arXiv:2606.07169v1`, submitted 2026-06-05); arXiv stat.ME (2026) (`main.tex`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

Consider the Gaussian linear model $y = X\beta + \varepsilon$ with $\varepsilon \sim N(0, \sigma^2 I_n)$ and full column-rank design matrix $X \in \mathbb{R}^{n \times d}$. For learning rate $\eta > 0$, the power (Gibbs) posterior is $\pi_\eta(\theta \mid y) \propto \pi(\theta)\, p(y \mid \theta)^\eta$, and the log-likelihood posterior predictive check (PPC) $p$-value is
$$p(\eta) = \mathrm{P}\bigl(T(y^{\mathrm{rep}}, \theta) < T(y, \hat{\theta}_\eta)\bigr), \qquad \theta \sim \pi_\eta(\cdot \mid y),\ \ y^{\mathrm{rep}} \mid \theta \sim p(\cdot \mid \theta),$$
with selector $\eta^\star = \min\{\eta \in \mathcal{G} : p(\eta) \ge \alpha\}$. All theoretical claims of `arXiv:2606.07169v1` are formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Known-variance degeneracy (`KnownVariance.lean`, Theorem 1 / `\label{thm:known}`)**:
   with known variance $\sigma_0^2 > 0$ and flat prior $\pi(\beta) \propto 1$, the power posterior is $N(\hat{\beta}, (\sigma_0^2 / \eta)(X^\top X)^{-1})$, $\hat{\theta}_\eta = \hat{\beta}$ is $\eta$-invariant, and $p(\eta) = 1 - F_{\chi^2_n}(\mathrm{RSS}/\sigma_0^2)$ for every $\eta > 0$. Consequently, `ppcSelector` accepts all of $\mathcal{G}$ (returning $\min \mathcal{G}$) when $\mathrm{RSS}/\sigma_0^2 \le \chi^2_{n, 1-\alpha}$ and rejects all of $\mathcal{G}$ (`⊤`) otherwise. Both scale-location invariance and the $d = 1$ location-model specialization ($X = \mathbf{1}_n$) are proved.
2. **Two-sided asymptotic non-identifiability (`Asymptotics.lean`, Corollary 1 / `\label{cor:twosided}` & Figure 1B)**:
   under both Gaussian and general pairwise-i.i.d. mean-zero finite-variance errors with variance ratio $r = \mathrm{Var}_{\mathrm{DGP}}(Y) / \sigma_0^2$, $\mathbb{E}[\mathrm{RSS}/\sigma_0^2] = (n - d) r$ and $\mathrm{RSS}/(n\sigma_0^2) \to r$ in probability, driving $p_n(\eta) \to 0$ (and total rejection) when $r > 1$ and $p_n(\eta) \to 1$ (and grid-floor collapse) when $r < 1$.
3. **Unknown-variance exact data-free law (`UnknownVariance.lean`, Theorem 2 / `\label{thm:unknown}`, Corollary 2 / `\label{cor:datafree}`, Remark 1 / `\label{rem:plugin}`)**:
   under the reference prior $\pi(\beta, \sigma^2) \propto (\sigma^2)^{-1} \mathbf{1}_{\sigma^2 > 0}$ and full column rank with $\mathrm{RSS}(X, y) > 0$, the power posterior factors as $\sigma^2 \mid y \sim \mathrm{IG}((\eta n - d)/2, \eta\,\mathrm{RSS}/2)$ and $\beta \mid \sigma^2, y \sim N(\hat{\beta}, (\sigma^2/\eta)(X^\top X)^{-1})$, the posterior mean of $\sigma^2$ is finite if and only if $\eta n > d + 2$ (characterizing $\mathcal{G}_+$), and
   $$p(\eta) = p_{n,d}(\eta) = \mathrm{P}\Bigl(W + n \log\frac{\eta n - d - 2}{V} > \frac{\eta n - d - 2}{\eta}\Bigr), \qquad W \sim \chi^2_n \perp V \sim \chi^2_{\eta n - d},$$
   completely independent of $(X, y)$ and the DGP. The same data-free invariance is proved for every scale-equivariant plug-in $\hat{\sigma}^2_\eta = \kappa\,\mathrm{RSS}$ and instantiated at the posterior mean, mode, median, and arbitrary $q$-quantiles.
4. **Ridge prior sensitivity (`PriorSensitivity.lean`, Section 4)**:
   under a proper isotropic ridge prior $\beta \sim N(0, \tau^2 I_d)$, the power posterior is conjugate Gaussian without rank assumptions; $p(\eta)$ is constant in $\eta$ when $X^\top y = 0$ and strictly increasing in $\eta$ when $X^\top y \ne 0$ and $n > 0$; $p(\eta)$ converges uniformly on $[\eta_0, \infty)$ to the flat-prior $p$-value as $\tau \to \infty$, forcing eventual grid-floor collapse whenever $\mathrm{RSS}/\sigma_0^2 < \chi^2_{n, 1-\alpha}$.
5. **Predictive calibration (`Calibration.lean`, Section 5 & Figure 4)**:
   we prove strict monotonicity of Student-$t$ CDFs and quantiles in the degrees of freedom, identify the exact Student-$t$ predictive law `predictiveLawUnknown`, establish strict half-width inflation (`1 < widthRatio` and `predictiveHalfWidth_strictAnti_eta`), prove exact $1 - \alpha$ frequentist coverage at $\eta = 1$ under a well-specified Gaussian DGP, and prove strict over-coverage ($> 1 - \alpha$) for $d/n < \eta < 1$.
6. **Pre-screening diagnostic and convex-order extremality (`Diagnostic.lean`, Section 6)**:
   defines the data-free bounds `pUnknownMin`, `pUnknownMax`, and `pUnknownRange`, characterizes grid-floor collapse $\underline{p} \ge \alpha$, and proves that `ppcPValueUnknown` has a degenerate Dirac sampling law minimal in `ProbabilityTheory.ConvexOrder` among all laws sharing its expectation.
7. **Intended-domain non-vacuity (`Examples.lean`)**:
   instantiates all standing hypotheses simultaneously on a concrete non-orthogonal rank-2 regression model (`n = 8, d = 2`), a product-Gaussian DGP measure, and infinite-product i.i.d. error sequences.

Note: Monte Carlo numerical plots (Figures 1–4) are empirical illustrations of the proved theoretical results; all underlying theorems and structural properties are formalized directly.

## Section-to-Module Mapping

| Paper Section / Result (`main.tex`) | Lean Module | Main Declarations |
|:--- |:--- |:--- |
| §2–4 Model setup (`\label{eq:ppc}`, $\mathcal{G}_+$) | [`Papers/arxiv_2606_07169/Defs.lean`](Papers/arxiv_2606_07169/Defs.lean) | `olsBetaHat`, `rss`, `leverage`, `gaussLogLikKnown`, `gaussLogLikUnknown`, `ppcPValue`, `ppcSelector`, `effectiveGrid`, `powerPosteriorKnown`, `powerPosteriorUnknown`, `ppcPValueUnknownExact`, `powerPosteriorRidge`, `ppcPValueUnknownPlugin` |
| §3 Known-variance degeneracy | [`Papers/arxiv_2606_07169/KnownVariance.lean`](Papers/arxiv_2606_07169/KnownVariance.lean) | `powerPosteriorKnown_eq_multivariateGaussian`, `integral_id_powerPosteriorKnown`, `ppcPValueKnown_eq`, `ppcPValueKnown_const_in_eta`, `ppcSelector_ppcPValueKnown_eq_min`, `ppcSelector_ppcPValueKnown_eq_top_iff`, `ppcPValueKnown_locationModel`, `ppcPValueKnown_scale_location_invariant` |
| §3 & §5 Asymptotics & Fig 1(B) | [`Papers/arxiv_2606_07169/Asymptotics.lean`](Papers/arxiv_2606_07169/Asymptotics.lean) | `tendsto_quantile_chiSquaredMeasure_div`, `tendsto_one_sub_cdf_chiSquaredMeasure_figure1B`, `hasLaw_rss_div_chiSquared_of_multivariateGaussian`, `integral_rss_div_of_pairwise_iid`, `tendstoInMeasure_rss_div_of_pairwise_iid`, `tendstoInMeasure_ppcPValueKnown_zero_of_pairwise_iid`, `tendstoInMeasure_ppcPValueKnown_one_of_pairwise_iid` |
| §4 Unknown-variance data-free law | [`Papers/arxiv_2606_07169/UnknownVariance.lean`](Papers/arxiv_2606_07169/UnknownVariance.lean) | `powerPosteriorUnknown_eq_bind`, `map_snd_powerPosteriorUnknown`, `integrable_snd_powerPosteriorUnknown_iff`, `integral_snd_powerPosteriorUnknown`, `ppcPValueUnknown_eq_exact`, `ppcSelector_effectiveGrid_unknown`, `ppcSelector_effectiveGrid_unknown_eq_min`, `ppcPValueUnknownPlugin_eq`, `ppcPValueUnknownPlugin_mode_eq`, `ppcPValueUnknownPlugin_quantile_eq`, `ppcPValueUnknownPlugin_median_eq` |
| §4 Ridge prior sensitivity | [`Papers/arxiv_2606_07169/PriorSensitivity.lean`](Papers/arxiv_2606_07169/PriorSensitivity.lean) | `ridgeBetaHat`, `powerPosteriorRidge_eq_multivariateGaussian`, `ppcPValueRidge_eq`, `ppcPValueRidge_eq_of_transpose_mulVec_eq_zero`, `norm_sq_sub_ridgeBetaHat_strictAnti_eta`, `ppcPValueRidge_strictMono`, `norm_sq_sub_ridgeBetaHat_sub_rss_le`, `tendsto_ppcPValueRidge_uniform_on_Ici`, `ppcSelector_ppcPValueRidge_eq_min_eventually` |
| §5 Predictive calibration & Fig 4 | [`Papers/arxiv_2606_07169/Calibration.lean`](Papers/arxiv_2606_07169/Calibration.lean) | `cdf_studentTMeasure_strictMono_df`, `quantile_studentTMeasure_strictAnti_df`, `predictiveLawUnknown_eq_map_studentT`, `predictiveLawUnknown_coverage`, `predictiveHalfWidth_strictAnti_eta`, `hasLaw_predictivePivot_gaussianDGP`, `predictiveCoverage_one_gaussianDGP`, `one_lt_widthRatio`, `predictiveCoverage_gt_of_lt_one_gaussianDGP` |
| §6 Pre-screening diagnostic & convex order | [`Papers/arxiv_2606_07169/Diagnostic.lean`](Papers/arxiv_2606_07169/Diagnostic.lean) | `pUnknownMin`, `pUnknownMax`, `pUnknownRange`, `alpha_le_pUnknownMin_iff`, `ppcSelector_effectiveGrid_unknown_eq_min_of_le_pUnknownMin`, `hasLaw_ppcPValueUnknown_dirac`, `convexOrder_dirac_ppcPValueUnknown`, `integral_convex_ppcPValueUnknown_le` |
| Intended-domain witness (`n = 8, d = 2`) | [`Papers/arxiv_2606_07169/Examples.lean`](Papers/arxiv_2606_07169/Examples.lean) | `exampleDesign`, `exampleResponse`, `example_known_variance_invariance`, `example_unknown_variance_and_plugin`, `example_prior_sensitivity_strictMono`, `example_calibration_and_convex_order`, `example_asymptotic_two_sided_iid` |
| Root umbrella module | [`Papers/arxiv_2606_07169.lean`](Papers/arxiv_2606_07169/) | Re-exports all modules above |
