# Bayesian Adversarial Privacy (`arXiv:2603.04199v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Cameron Bell, Timothy Johnston, Antoine Luciano, and Christian P Robert,
*Bayesian Adversarial Privacy* (`arXiv:2603.04199v2`). All definitions and theorems live inside
`namespace Papers.arxiv_2603_04199` and are proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Formalization Notes

None.

## Source & Attribution

- **Title**: *Bayesian Adversarial Privacy*
- **Author(s)**: Cameron Bell, Timothy Johnston, Antoine Luciano, Christian P Robert
- **Copyright**: Copyright © 2026 Cameron Bell, Timothy Johnston, Antoine Luciano, Christian P Robert (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2603.04199 (`arXiv:2603.04199v2`, updated 2026-09-10); arXiv math.ST
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Summary

This formalization covers all analytical definitions, structural theorems, derivations, closed-form
characterizations, asymptotic limits, and comparisons across Sections 1–5 (with Conclusion in
Section 6) and Supplementary Material Sections S1–S10 (of Sections S1–S11) of `arXiv:2603.04199v2`
on canonical `Mathlib`, `TauCeti`, and `PaperLib` probability, statistics, differential privacy,
and decision-theoretic carriers (`ProbabilityTheory.Kernel`, `ProbabilityTheory.posterior`,
`ProbabilityTheory.avgRisk`, `ProbabilityTheory.bayesRisk`, `ProbabilityTheory.IsBlackwellSufficient`,
`ProbabilityTheory.IsSufficientStatistic`, `InformationTheory.IsDifferentiallyPrivate`,
`ProbabilityTheory.bernoulliMeasure`, `ProbabilityTheory.gaussianReal`,
`ProbabilityTheory.multivariateGaussian`, `ProbabilityTheory.sampleMean`,
`ProbabilityTheory.centralSampleMedian`).

- Purely numerical plots (`Figures 2–5`, `Figures S1–S8`; `Figure 1` is the schematic R–U map),
  Gauss–Hermite quadrature tables, and empirical Monte Carlo tables (`Tables 2–3`, `Table S1`) are
  not numerically simulated; instead, the exact integral representations, closed-form optimality
  boundaries, universal corner bounds, and finite-sample Monte Carlo estimator bounds driving them
  are formalized in full.

## Module Structure

| Module | Source correspondence | Main results formalized |
|:--- |:--- |:--- |
| `Papers/arxiv_2603_04199.lean` | Umbrella | Re-exports all ten modules below. |
| `Papers/arxiv_2603_04199/Framework.lean` | Sections 2.1, 3 (`sections/introduction_v6.tex`, `sections/agents_v5.tex`) | Induced posteriors (`dataPosterior`, `paramPosterior`, `paramPosterior_ae_eq_comp`), posterior/ex-ante risks (`aliceIntegratedRisk_eq_sub`, `{bob,eve}IntegratedRisk_eq_postRisk`, `aliceIntegratedRisk_eq_aliceBayesRiskReal`), $0$-$1$ and quadratic Bayes optimality, mechanism-level calibration (`calibrationLambda`, `aliceRisk_full_eq_null_of_calibrationLambda`), $\lambda = 0$ and large-$\lambda$ regimes, sufficiency, decision-sufficiency, and coarsening weak-dominance theorems (`sufficiency_weak_dominance`, `decisionSufficiency_weak_dominance`, `optimalDecisionRelease_weak_dominance`, `decisionSufficiency_coarsening_dominance`), non-locality counterexample (`nonlocality_counterexample`), and $(\epsilon, \delta)$-DP definitions. |
| `Papers/arxiv_2603_04199/CoinToss.lean` | Section 4, Sections 4.1–4.2 (`sections/coin_toss_v6.tex:1-75`) | Two-coin model (`coinPrior`, `coinLikelihood`, `coinLikelihood_comp_coinPrior`), full release ($R_B = 1/4, R_E = 0, R_A = 1/4$), null release ($R_B = 1/2, R_E = 3/4, \lambda = 1/3$ via `calibrationLambda_coin`), randomised response $q^{(\omega)}$, $\omega \leftrightarrow 1 - \omega$ symmetry, `[0, 1]` Bayes decision rules (`coinRandBobRule`, `coinRandEveRule`), closed-form risks, optimal $\omega^\star(\lambda)$ regimes, and strict dominance at $\lambda = 1/3$. |
| `Papers/arxiv_2603_04199/CoinTossLP.lean` | Sections 4.3–4.4 (`sections/coin_toss_v6.tex:84-141`) | Posterior-averaged loss $\tilde{L}_B(x, i)$, direct-revelation LP (`IsFeasibleCoinLP`, `coinDirectMechanism`), general revelation principle across arbitrary measurable release spaces (`coin_revelation_principle`), explicit optimum $\rho^\star$ and mechanism $q^{(\rho^\star)}$ (`coinOptMechanism`), LP duality lower bound and global mechanism optimality (`coinLPMinRisk_le_aliceBayesRiskReal`), strict improvement over randomised response for $\lambda > 1/10$, and exact rational Table 1 values (`3/40 < 3/26 < 1/4`). |
| `Papers/arxiv_2603_04199/TradeoffAndComparison.lean` | Sections 3.1–3.4, 4.2–4.3 (`sections/agents_v5.tex`, `sections/ru_map.tex`, `sections/coin_toss_v6.tex`) | Multiple Bobs/Eves weighted-sum optimality and `min` counterexample (`not_isArgminEstimator_min_zeroOne`); misaligned-agent bound and ranking reversal (`misaligned_agent_ranking_reversal`); R–U coordinates, indifference lines of slope $1/\lambda$, universal corner $2R_B^{\mathrm{full}} - R_B^\dagger$ (`corner_lower_bound_calibrated`, `optimalDecisionRelease_attains_corner`), and Bob-invariance (`IsBobInvariant`); $\epsilon$-DP two-point posterior/risk bounds (`epsDP_bool_posterior_bounds_ae`, `epsDP_bool_eveBayesRiskReal_ge`) and `PaperLib` DP bridge; coin-toss DP reading ($\epsilon(\omega) = \log\frac{1-\omega}{\omega}$, `satisfiesEpsilonDP_coinRandKernel_opt`, `satisfiesEpsilonDP_coinRandKernel_half`) and $q^{(\rho^\star)}$ boundary posteriors; SDC constrained-program equivalence via tagged-mixture convexity (`taggedMixtureKernel`, `attainableRiskRegion`, `convex_attainableRiskRegion`) and mechanism-level Slater supporting multiplier (`exists_lagrange_multiplier_of_sdc_optimal`). |
| `Papers/arxiv_2603_04199/GaussianConjugate.lean` | Section 5, Supplementary Section S1 (`sections/gaussian_example_v5.tex`, `supp_body.tex:1-108`) | Conjugate Normal–Normal model (`gaussPrior`, `gaussDataKernel`), posterior parameter formulas and equivalences, 1D Normal–Normal conjugacy and bivariate conditioning, joint Gaussian $(\theta, X)$ law, full-data posterior (`gaussDataKernel_posterior`), sufficiency of $\bar X$ (`isSufficientStatistic_sampleMean_gaussDataKernel`), conditional laws $X \mid (\theta, Y)$ and $X \mid \eta$, residual independence (`indepFun_gaussResidual_theta_mean_noisyMean`), and $0$-$1$ Bayes risk reductions. |
| `Papers/arxiv_2603_04199/GaussianBasicCases.lean` | Supplementary Sections S2–S5 (Cases 1–4), Section 5 (`supp_body.tex:109-648`, `sections/gaussian_example_v5.tex`) | Exact risk reductions for full release, null release, noisy full release, and noisy mean release (Bob, mean adversary, max adversary); exact $q_\sigma^{\mathrm{full}}$ vs. $q_{\sigma/\sqrt{n}}^{\mathrm{mean}}$ equivalence; Blackwell $\sigma$-monotonicity; $\sigma = 0$ noisy-mean weak dominance; exact correlated covariance of the Case 3 prior-predictive marginal (`gaussNoisyFull_marginal_covMatrix`, `gaussNoisyFull_marginal_ne_diagonal`); and exact residual formula vs. naive $\theta \mid \eta$ marginalisation for Case 4 maximum adversary (`gaussNoisyMean_max_naive_overestimates`). |
| `Papers/arxiv_2603_04199/GaussianAdvancedCases.lean` | Supplementary Sections S6–S7 (Cases 5–6), Section 5 (`supp_body.tex:649-956`, `sections/gaussian_example_v5.tex`) | Noisy median release (`gaussNoisyMedKernel`), histogram regression estimator with Jeffreys smoothing (`gaussHistProbHat`, `gaussMcHistRisk`), agreement with noisy mean at $n \in \{1, 2\}$ and separation at $n = 3$, Blackwell $\sigma$-monotonicity; one-bit release (`gaussOneBitKernel`), mean-thresholding equivalence (`lt_gaussFullBobSuccessProb_iff`), endpoint null recovery ($\tau \le 0, \tau \ge 1$), $\tau = 1/2$ full-decision dominance, full-disclosure threshold $\tau^\star$ for the mean adversary, Bob 1D expectations, Eve truncated-normal closed forms, Eve max-adversary MC estimator bounds, and $\tau \leftrightarrow 1 - \tau$ symmetry at $c_B = c_E = 0$. |
| `Papers/arxiv_2603_04199/GaussianLimits.lean` | Section 5 (`sections/gaussian_example_v5.tex`) | $\sigma \to \infty$ convergence to `nullRelease` Bayes risks (Bob, Eve mean, Eve max, and Alice) for both `gaussNoisyMeanKernel` and `gaussNoisyFullKernel`, and strict $n \ge 2$ maximum-adversary separation (`0 < R_E^{\max}$ and strict Alice dominance for $\lambda > 0$) for `gaussNoisyMeanKernel n 0` and `gaussOneBitKernel n σ₀ c_B (1 / 2)`. |
| `Papers/arxiv_2603_04199/GaussianMultipleEves.lean` | Supplementary Sections S8 (Case 7), S5 (Case 4 MC), Section 5 (`supp_body.tex:626-647, 957-1028`, `sections/gaussian_example_v5.tex:90`) | Multiple-Eve criterion (`gaussEveMultiLoss`, $L_E = \min(L_E^1, L_E^2)$) and joint-cell minimum risk (`gaussMultiEve_eveBayesRiskReal_eq_integral`); nested degeneracy ($c_2 \le c_1 \implies R_E = 0$); residual-add joint-cell integrals ($P_{00}, P_{11}, P_{10}, P_{01}$) specialized to null, noisy mean, and one-bit releases; $n \ge 2$ strict positivity for $c_1 < c_2$; Case 4 MC $D$-estimator bounds; and Blackwell equivalence of posterior-sample (`gaussPostSampleKernel`) and synthetic-data (`gaussSyntheticKernel`) releases to noisy mean. |
| `Papers/arxiv_2603_04199/GaussianOneBitOptimality.lean` | Supplementary Section S10, Section 5 (`supp_body.tex:1097-1183`, `sections/gaussian_example_v5.tex:102-107`) | Concavity of `binaryBayesRiskFun` and Jensen bound $R_E \le \min(p, 1-p)$; universal corner $R_A^\star = 2 R_B^{\mathrm{full}} - \min(\pi, 1-\pi)$ (`gaussCornerRisk_le_aliceBayesRiskReal`); $\tau = 1/2$ same-side plateau and lost-corner band characterization; closed-form mean-adversary band $(\beta/2, (1+\beta)/2)$ and exact plateau edges $\tau_{\min}(p), \tau_{\max}(p)$; and main-text witness $n = 5, \sigma_0 = 1, c_B = 0, c_E = 1/2$ (`gaussOneBit_mainText_mean_corner_strictly_lost`). |

## Verification

Build and inspect the formalization from the repository root with:

```bash
lake build
lake exe axioms --module Papers.arxiv_2603_04199
```
