# Variance Reduction Note 2: The Convergence of SPIDER (`arXiv:2610.25304v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete Lean 4 formalization of Alina Lodhi, *"Variance Reduction Note 2: The Convergence of SPIDER"* (`arXiv:2610.25304v1`), verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers inside `namespace Papers.arxiv_2610_25304`.

## Formalization Notes

No mathematical discrepancies were noted in formalizing the compiled text of Alina Lodhi, *"Variance Reduction Note 2: The Convergence of SPIDER"* (`arXiv:2610.25304v1`).

### Formalization Clarifications (`arXiv:2610.25304v1`)

- **Measurability, square-integrability, and Hilbert space completeness**: Assumption 1 (`ass:oracle`) in `arXiv:2610.25304v1` is stated on $\mathbb{R}^d$ with implicit measurability and square-integrability of $g(x; \xi)$. In Lean 4, the formalization generalizes $\mathbb{R}^d$ to any real separable Hilbert space `E` (`[NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]`), explicitly bundles joint strong measurability of `Function.uncurry g` and `MemLp (g x) 2 μ` into `IsStochasticGradientOracle`, and formalizes the filtration independence assumption (*"All new samples are independent of the past and of one another"*) via `IsIndependentBatchStream`.
- **Two-argument independence of the stopping index $R$**: In Theorem 1 (`thm:main`, line 116), $R$ is uniform on $\{0, \dots, T-1\}$ and independent of the algorithm's stochastic run. Both the stopping-variable formulation (`theorem1_expected_stationarity`, requiring `IndepFun R (fun ω ↦ ‖gradF (x_k ω)‖) P` for each `k < T`) and the product-space formulation (`theorem1_expected_stationarity_prod`, over `P.prod (uniformFinMeasure T hT)`) are formalized.

## Source & Attribution

- **Title**: *Variance Reduction Note 2: The Convergence of SPIDER*
- **Author(s)**: Alina Lodhi
- **Copyright**: Copyright © 2026 Alina Lodhi (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2610.25304 (`arXiv:2610.25304v1`); arXiv math.OC (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview of Formalized Results

1. **Oracle setup, smoothness, and SPIDER-SFO recursion (`Papers/arxiv_2610_25304/Defs.lean`)**:
   - Stochastic first-order oracle `IsStochasticGradientOracle` (`ass:oracle`, `eq:problem`, `eq:oracle`), bounded-variance predicate `HasBoundedGradientVariance` (`eq:variance`), and Jensen's inequality derivation `IsStochasticGradientOracle.hasLipschitzGrad` showing mean-square smoothness implies global `L`-smoothness (`TauCeti.HasLipschitzGrad`).
   - Finite-sum objective specialization `finiteSumObj`, `finiteSumGrad`, and `isStochasticGradientOracle_finiteSum` over `ProbabilityTheory.uniformFinMeasure`.
   - Discrete gradient-path telescoping identity `grad_eq_grad_refresh_add_sum_Ioc` from the last refresh index `ProbabilityTheory.spiderRefreshIndex q t = t - t % q`.
   - Clipped normalized step `spiderStepsize` / `spiderNextIterate` (`eq:update`), step properties `0 < α_t ≤ 1 / (2 L)` and `‖x_{t+1} - x_t‖ ≤ δ / L` (`eq:step-properties`), SPIDER-SFO trajectory `spiderIterate` / `spiderEstimator` / `spiderError` (`eq:estimator`), and filtration progressive measurability `stronglyMeasurable_spiderTrajectory`.

2. **Convergence proof (`Papers/arxiv_2610_25304/Convergence.lean`)**:
   - Filtration-adapted i.i.d. mini-batch stream `IsIndependentBatchStream` (`ass:oracle`) and conditional expectation disintegration for fresh independent batches.
   - **Lemma 1 (`lem:error`, `eq:error`)** (`lemma1_error_accumulation`):
     $$Q_t \le \nu^2 + \frac{L^2}{b}\sum_{k=s+1}^{t}\mathbb{E}\|x_k - x_{k-1}\|^2 \le \nu^2 + \frac{q\delta^2}{b},$$
     where $s = q\lfloor t/q\rfloor$, $\nu^2 = \sigma^2 / B$ in the online setting, and $\nu^2 = 0$ for exact finite-sum refreshes.
   - **Lemma 2 (`lem:descent`, `eq:descent`)** (`pointwise_spider_descent`, `lemma2_descent`): whenever $Q_t \le \delta^2$,
     $$\mathbb{E}[F(x_{t+1})] \le \mathbb{E}[F(x_t)] - \frac{\delta}{4L}\mathbb{E}\|v_t\| + \frac{\delta^2}{2L}.$$
   - **Theorem 1 (`thm:main`, `eq:rate`, `eq:target`)** (`theorem1_expected_stationarity`, `theorem1_expected_stationarity_prod`, `theorem1_target_accuracy`): for $\Delta = F(x_0) - F_\star$, under $\nu^2 + q\delta^2 / b \le \delta^2$,
     $$\mathbb{E}\|\nabla F(x_R)\| \le \frac{4L\Delta}{\delta T} + 3\delta,$$
     and choosing $\delta = \varepsilon / 4$ and $T = \max\{1, \lceil 4L\Delta / \delta^2 \rceil\}$ yields $\mathbb{E}\|\nabla F(x_R)\| \le \varepsilon$.

3. **Oracle complexity & non-vacuity (`Papers/arxiv_2610_25304/Complexity.lean`)**:
   - **Online oracle complexity (`eq:online`, `eq:online-cost`)** (`online_budget_le`, `online_zero_noise_params`, `onlineOracleCalls_le`, `onlineOracleCalls_complexity_le`, `theorem_online_spider_complexity`): $B = \max\{1, \lceil 2\sigma^2 / \delta^2 \rceil\}$, $q = \max\{1, \lceil \sigma / \delta \rceil\}$, $b = 2q$ satisfy $\sigma^2/B + q\delta^2/b \le \delta^2$ (including $\sigma = 0$, where $q = B = 1$, $b = 2$) with $N_{\mathrm{on}} = mB + 2b(T - m) \le B + (B/q + 2b)T = O(1 + \sigma^2/\varepsilon^2 + (1 + \sigma/\varepsilon)L\Delta/\varepsilon^2)$.
   - **Finite-sum oracle complexity (`eq:finite-cost`)** (`finiteSum_budget_eq`, `finiteSumOracleCalls_le`, `finiteSumOracleCalls_complexity_le`, `theorem_finiteSum_spider_complexity`): exact refreshes ($\nu = 0$) with $q = b = \lceil\sqrt{n}\rceil$ achieve $\mathbb{E}\|\nabla F(x_R)\| \le \varepsilon$ without a bounded-variance assumption in $N_{\mathrm{fin}} = mn + 2b(T - m) \le n + (n/q + 2b)T = O(n + \sqrt{n}\,L\Delta/\varepsilon^2)$ component gradient evaluations.
   - **Non-vacuity witness** (`exists_nontrivial_spider_sfo_instance`): explicit 1-dimensional smooth quadratic objective with Rademacher gradient noise satisfying all hypotheses simultaneously with $F(x_0) - F_\star = 1/2 > 0$.

## Paper-to-Lean Correspondence

| Paper Reference (`arXiv:2610.25304v1`) | Lean 4 Declaration (`Papers.arxiv_2610_25304`) |
|:--- |:--- |
| Section 1, path identity (lines 58–61) | `grad_eq_grad_refresh_add_sum_Ioc` |
| Section 2, Assumption 1 (`ass:oracle`, `eq:problem`, `eq:oracle`, `eq:variance`) | `IsStochasticGradientOracle`, `HasBoundedGradientVariance`, `IsIndependentBatchStream` |
| Section 2, Jensen $L$-smoothness remark (lines 89–90) | `IsStochasticGradientOracle.hasLipschitzGrad` |
| Section 2, finite-sum specialization (lines 90–94) | `finiteSumObj`, `finiteSumGrad`, `isStochasticGradientOracle_finiteSum` |
| Section 2, estimator & clipped update (`eq:estimator`, `eq:update`) | `spiderStepsize`, `spiderNextIterate`, `spiderIterate`, `spiderEstimator`, `spiderError` |
| Section 2, step bounds (`eq:step-properties`) | `spiderStepsize_pos`, `spiderStepsize_le_inv_two_mul`, `norm_spiderNextIterate_sub_le`, `norm_spiderIterate_succ_sub_le` |
| Section 3, Lemma 1 (`lem:error`, `eq:error`) | `spiderErrorMeanSq`, `spiderRefreshVarianceBound`, `lemma1_error_accumulation` |
| Section 3, Lemma 2 (`lem:descent`, `eq:descent`) | `pointwise_spider_descent`, `lemma2_descent` |
| Section 3, Theorem 1 (`thm:main`, `eq:rate`, `eq:target`) | `spiderTargetSteps`, `theorem1_expected_stationarity`, `theorem1_expected_stationarity_prod`, `theorem1_target_accuracy` |
| Section 3, Online complexity (`eq:online`, `eq:online-cost`) | `onlineBatchB`, `onlinePeriodQ`, `onlineInnerBatchB`, `online_budget_le`, `online_zero_noise_params`, `onlineOracleCalls_le`, `onlineOracleCalls_complexity_le`, `theorem_online_spider_complexity` |
| Section 3, Finite-sum complexity (`eq:finite-cost`) | `finiteSumPeriodQ`, `finiteSum_budget_eq`, `finiteSumOracleCalls_le`, `finiteSumOracleCalls_complexity_le`, `theorem_finiteSum_spider_complexity` |
