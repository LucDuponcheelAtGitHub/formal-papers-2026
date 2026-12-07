# Mini-Batch Stochastic Krasnosel'skiĭ-Mann Algorithm for Nonexpansive Fixed Point Problems (`arXiv:2604.06909v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The notes below record mathematical discrepancies and modeling clarifications identified in the compiled LaTeX source of Hideaki Iiduka, *Mini-Batch Stochastic Krasnosel'skiĭ-Mann Algorithm for Nonexpansive Fixed Point Problems* (`arXiv:2604.06909v1`, `iiduka2026_v1.tex`) during formal verification in Lean 4, together with formalized counterexamples, RHS-discrepancy checks, and adjusted formulations under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

### 1. Variance bound in Example 2.1(ii)(A2) (`Section 2`, line 210)

- **Compiled statement (`arXiv:2604.06909v1`, line 210)**: For $\beta \in (0, 2\gamma)$, $\bm{x}^\star \in \bigcap_{i=1}^n A_i^{-1}(\bm{0})$, and $\bm{x} \in B_r(\bm{x}^\star)$, the paper states
  $$\mathbb{V}_{\xi \sim \mathrm{DU}(n)}[\bm{x} - \beta A_\xi(\bm{x})] \leq r^2 (\beta (2\gamma - \beta))^{-1}.$$
- **Counterexample (`Papers.arxiv_2604_06909.not_varianceMap_cocoerciveStepFamily_le_paper_bound` in `ProblemAndExamples.lean`)**: Take $H = \mathbb{R}$, $n = 2$, $A_0(x) = \tfrac{1}{2}x$, $A_1(x) = 0$ (both $2$-cocoercive, so $\gamma = 2$), $\beta = 3 \in (0, 2\gamma)$, $\bm{x}^\star = 0$, $r = 2$, and $\bm{x} = 2 \in B_2(0)$. Then $T_0(2) = -1$, $T_1(2) = 2$, and $\mathbb{E}[T_\xi(2)] = \tfrac{1}{2}$, so
  $$\mathbb{V}_{\xi \sim \mathrm{DU}(2)}[2 - 3 A_\xi(2)] = \frac{1}{2}\left(-1 - \frac{1}{2}\right)^2 + \frac{1}{2}\left(2 - \frac{1}{2}\right)^2 = \frac{9}{4} > \frac{4}{3} = r^2 (\beta (2\gamma - \beta))^{-1}.$$
- **Adjusted formulation (`Papers.arxiv_2604_06909.varianceMap_cocoerciveStepFamily_le` in `ProblemAndExamples.lean`)**: Since $\|A_i(\bm{x})\|^2 \leq \frac{1}{2\gamma_{\min} - \beta}(\|\bm{x} - \bm{x}^\star\|^2 - \|T_i(\bm{x}) - \bm{x}^\star\|^2)$ and $T_i$ is nonexpansive, scaling by $\beta^2$ gives
  $$\mathbb{V}_{\xi \sim \mathrm{DU}(n)}[\bm{x} - \beta A_\xi(\bm{x})] \leq \frac{\beta r^2}{2\gamma_{\min} - \beta}.$$

### 2. Polynomial batch-size exponent and constant $B$ (`Section 3.1`, lines 826 and 833)

- **Compiled statement (`arXiv:2604.06909v1`, lines 826 and 833)**: For $b_k = (a k + b_0)^c$ with $a > 0$ and $c > 1$, the paper states $\sum_{k=0}^{+\infty} 1 / \sqrt{b_k} < +\infty$ and
  $$\sum_{k=0}^{K-1} \frac{1}{\sqrt{b_k}} \leq \frac{2c - 1}{(c - 1) \min\{a, b_0\}}.$$
- **Counterexamples (`BatchSchedules.lean`)**:
  - `not_summable_inv_sqrt_polyBatchReal_of_le_two` and `not_summable_inv_sqrt_polyBatchNat_two`: For any $c \in (0, 2]$ (such as $c = 2 \in (1, \infty)$), $1 / \sqrt{(a k + b_0)^c} = (a k + b_0)^{-c/2}$ has exponent $c / 2 \leq 1$, so the series diverges.
  - `sum_inv_sqrt_polyBatchNat_two_gt_paper_bound`: For $a = 1$, $b_0 = 1$, $c = 2$, and $K = 11$, the displayed bound is $(2c - 1)/((c - 1)\min\{a, b_0\}) = 3$, whereas $\sum_{k=0}^{10} \frac{1}{k + 1} = \frac{83711}{27720} > 3$.
- **Adjusted formulation (`summable_inv_sqrt_polyBatchReal`, `sum_inv_sqrt_polyBatchReal_le_min`, `sum_inv_sqrt_polyBatchNat_le_min` in `BatchSchedules.lean`)**: Requiring $c > 2$ ensures convergence and yields, for both $b_k = (a k + b_0)^c$ and $b_k = \lceil (a k + b_0)^c \rceil$,
  $$\sum_{k=0}^{K-1} \frac{1}{\sqrt{b_k}} \leq b_0^{-c/2} + \frac{2}{(c - 2) a b_0^{c/2 - 1}} \leq \frac{c}{(c - 2) \min\{a, b_0\}^{c/2}}.$$

### 3. Exponential batch-size constant $B$ (`Section 3.1`, line 834)

- **Compiled statement (`arXiv:2604.06909v1`, line 834)**: For $b_k = b_0 \delta^k$ with $\delta > 1$ and $b_0 > 0$, the paper states
  $$\sum_{k=0}^{K-1} \frac{1}{\sqrt{b_k}} \leq \frac{\delta}{(\delta - 1) b_0}.$$
- **Counterexamples (`sum_inv_sqrt_expBatchNat_gt_paper_bound` and `sum_inv_sqrt_expBatchNat_four_four_range_one_gt` in `BatchSchedules.lean`)**:
  - For $b_0 = 1$, $\delta = 4$, and $K = 3$, $\sum_{k=0}^{2} 1/\sqrt{4^k} = 1 + \tfrac{1}{2} + \tfrac{1}{4} = \frac{7}{4} > \frac{4}{3} = \frac{\delta}{(\delta - 1) b_0}$.
  - For $b_0 = 4$, $\delta = 4$, and $K = 1$, the single term $1/\sqrt{b_0} = \frac{1}{2} > \frac{1}{3} = \frac{\delta}{(\delta - 1) b_0}$.
- **Adjusted formulation (`sum_inv_sqrt_expBatchReal_le` and `sum_inv_sqrt_expBatchNat_le` in `BatchSchedules.lean`)**: Summing the geometric series with ratio $\delta^{-1/2}$ gives
  $$\sum_{k=0}^{K-1} \frac{1}{\sqrt{b_k}} \leq \frac{\sqrt{\delta}}{(\sqrt{\delta} - 1) \sqrt{b_0}}.$$

### 4. Diminishing step-size rate exponent for $a \in (0, 1/2)$ (`Section 3.2.1`, line 925)

- **Compiled statement (`arXiv:2604.06909v1`, line 925)**: For $\alpha_k = 1 / (k + 1)^a$ with $a \in (0, 1/2)$, line 925 displays the asymptotic rate $O(1 / \sqrt{K^{1 - 2a}})$.
- **Sharp rate (`isBigO_diminishingStepSize_rate_of_lt_half_sharp` and `isBigO_inf_integral_norm_sub_expectedMap_diminishing_lt_half_sharp` in `BatchSchedules.lean` and `ConvergenceAndRates.lean`)**: Because $\alpha_k (1 - \alpha_k) \sim k^{-a}$ as $k \to \infty$, we have $\sum_{k=0}^{K-1} \alpha_k (1 - \alpha_k) = \Theta(K^{1 - a})$ rather than $\Theta(K^{1 - 2a})$. Consequently, Theorem 3.2 yields the sharper rate
  $$\min_{k \in [0:K-1]} \mathbb{E}[\|\bm{x}_k - T(\bm{x}_k)\|] = O\left(\frac{1}{\sqrt{K^{1 - a}}}\right),$$
  which also implies the looser bound $O(1 / \sqrt{K^{1 - 2a}})$ (`isBigO_inf_integral_norm_sub_expectedMap_diminishing_lt_half`).

### 5. Explicit rate denominators in Section 3.3 (`Section 3.3`, lines 979 and 994)

- **Compiled statements (`arXiv:2604.06909v1`, lines 979 and 994)**:
  - Line 979 (Example 2.1(ii)) writes $\min_{k \in [0:K-1]} \mathbb{E}[\|\frac{1}{n}\sum_{i=1}^n A_i(\bm{x}_k)\|] \leq \sqrt{(\|\bm{x}_0 - \bm{x}^\star\|^2 + r^2 \beta^{-1} (2\gamma - \beta)^{-1} \alpha B) / (\alpha (1 - \alpha) \beta K)}$.
  - Line 994 (Example 2.1(iii)) writes $\min_{k \in [0:K-1]} \mathbb{E}[\|\nabla f(\bm{x}_k)\|] \leq \sqrt{(\|\bm{x}_0 - \bm{x}^\star\|^2 + \eta^2 \sigma_g^2 \alpha B) / (\alpha (1 - \alpha) \eta K)}$.
- **RHS-discrepancy checks (`zeroPoint_paper_rhs_lt_repaired_rhs` and `convexMinimization_paper_rhs_lt_repaired_rhs` in `ApplicationsAndWitness.lean`)**: Since $\|\bm{x}_k - T(\bm{x}_k)\| = \beta \|\frac{1}{n}\sum_{i=1}^n A_i(\bm{x}_k)\|$ (respectively $\eta \|\nabla f(\bm{x}_k)\|$), dividing Eq. (27) by $\beta$ (respectively $\eta$) brings $\beta^2$ (respectively $\eta^2$) into the square-root denominator. For $\beta = 3 \in (0, 2\gamma)$ ($\gamma = 2$), $\bm{x}_0 = \bm{x}^\star = 0$, $r = 2$, $\alpha = 1/2$, $B = 2$, and $K = 1$, the displayed RHS on line 979 evaluates to $4/3 < 4/\sqrt{3}$; similarly, for any $\eta \in (0, 1)$ and $D = \|\bm{x}_0 - \bm{x}^\star\|^2 > 0$, the displayed RHS on line 994 is strictly smaller than the repaired upper bound.
- **Adjusted formulations (`inf_integral_norm_zeroPoint_residual_le` and `inf_integral_norm_convexMinimization_residual_le` in `ApplicationsAndWitness.lean`)**:
  $$\min_{k \in [0:K-1]} \mathbb{E}\left[\left\|\frac{1}{n} \sum_{i=1}^n A_i(\bm{x}_k)\right\|\right] \leq \sqrt{\frac{\|\bm{x}_0 - \bm{x}^\star\|^2 + \beta r^2 (2\gamma_{\min} - \beta)^{-1} \alpha B}{\alpha (1 - \alpha) \beta^2 K}},$$
  $$\min_{k \in [0:K-1]} \mathbb{E}[\|\nabla f(\bm{x}_k)\|] \leq \sqrt{\frac{\|\bm{x}_0 - \bm{x}^\star\|^2 + \eta^2 \sigma_g^2 \alpha B}{\alpha (1 - \alpha) \eta^2 K}}.$$

### 6. Invariant-ball localization of bounded variance in Section 3.3 applications of Example 2.1(i)–(ii)

- **Clarification (`AlgorithmAndLemmas.lean`, `ConvergenceAndRates.lean`, `ApplicationsAndWitness.lean`)**: In Section 2, Example 2.1(i)(A2) and Example 2.1(ii)(A2) establish variance bounds locally on any closed ball $B_r(\bm{x}^\star)$ around a common fixed point $\bm{x}^\star \in \bigcap_{i=1}^n \mathrm{Fix}(T_i)$, whereas the abstract statements of Assumption 2.1(A2), Theorem 3.1, and Theorem 3.2 assume a global variance bound (`HasBoundedVariance`). Because every step of Algorithm 1 is a convex combination of nonexpansive operators sharing $\bm{x}^\star$, any closed ball $B_r(\bm{x}^\star)$ containing the initial points is invariant along the entire trajectory (`miniBatchKMProcess_mem_closedBall`). Using the invariant-set generalizations (`HasBoundedVarianceOn`, `*_on` variants of Lemmas 3.1–3.2 and Theorems 3.1–3.2), the Section 3.3 applications of Example 2.1(i)–(ii) (`ae_tendsto_convexFeasibility_miniBatchKM`, `inf_integral_norm_convexFeasibility_residual_le`, `isBigO_inf_integral_norm_convexFeasibility_residual`, `ae_tendsto_zeroPoint_miniBatchKM`, `inf_integral_norm_zeroPoint_residual_le`, `isBigO_inf_integral_norm_zeroPoint_residual`) are proved without any global `HasBoundedVariance` assumption (only `x₀ ∈ Metric.closedBall xStar r` in the explicit-$r$ rate bounds), covering unbounded constraint sets and unbounded cocoercive operators.

## Source & Attribution

- **Title**: *Mini-Batch Stochastic Krasnosel'skiĭ-Mann Algorithm for Nonexpansive Fixed Point Problems*
- **Author(s)**: Hideaki Iiduka
- **Copyright**: Copyright © 2026 Hideaki Iiduka (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2604.06909 (`arXiv:2604.06909v1`); arXiv math.OC (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This directory contains a complete, `sorry`-free Lean 4 formalization of Hideaki Iiduka, *Mini-Batch Stochastic Krasnosel'skiĭ-Mann Algorithm for Nonexpansive Fixed Point Problems* (`arXiv:2604.06909v1`, compiled from `iiduka2026_v1.tex`) under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`).

All declarations live inside `namespace Papers.arxiv_2604_06909` and build directly on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers (Hilbert spaces, orthogonal projections, cocoercive and convex-gradient operators, Krasnosel'skiĭ–Mann averaging, filtrations, conditional expectations, Robbins–Siegmund almost-supermartingales, and asymptotic `Asymptotics.IsBigO` notation).

## Module Map

- **`Papers/arxiv_2604_06909/StepSchedules.lean`**: Step-size condition implications (Eq. (20)), weighted step-sum ratios, constant step-size schedule (`constStepSize`), and diminishing power-law step-size schedules (`diminishingStepSize`, $\alpha_k = 1 / (k + 1)^a$ across $a \in (0, 1/2)$, $a = 1/2$, $a \in (1/2, 1)$, and $a = 1$).
- **`Papers/arxiv_2604_06909/BatchSchedules.lean`**: Polynomial (`polyBatchReal`, `polyBatchNat`, $b_k = (a k + b_0)^c$) and exponential (`expBatchReal`, `expBatchNat`, $b_k = b_0 \delta^k$) increasing batch-size schedules, sharp partial-sum upper bounds `B`, counterexamples to `c > 1` and the displayed constants `B`, and asymptotic rate comparisons.
- **`Papers/arxiv_2604_06909/ProblemAndExamples.lean`**: Stochastic fixed-point problem (`Problem 2.1`), expected mapping `expectedMap`, variance `varianceMap`, `Assumption 2.1` (`HasBoundedVariance`, `HasBoundedVarianceOn`, `SatisfiesAssumption1`), and `Example 2.1(i)–(iii)` (convex feasibility via Hilbert projections, zero-point problem for cocoercive operators, and smooth convex minimization via Baillon–Haddad).
- **`Papers/arxiv_2604_06909/MiniBatchMapping.lean`**: Mini-batch empirical mapping `miniBatchMap` ($T_{B_k, \bm{\xi}_k}$), `Proposition 2.1(i)–(ii)` (unbiasedness and $\sigma^2 / b_k$ variance reduction), residual inequalities (Eqs. (13)–(14)), and finite-range conditional-expectation disintegration.
- **`Papers/arxiv_2604_06909/AlgorithmAndLemmas.lean`**: Mini-batch stochastic Krasnosel'skiĭ-Mann process `miniBatchKMProcess` (`Algorithm 1`), filtration conditions `IsMiniBatchKMFiltration`, adaptedness, integrability, closed-ball invariance (`miniBatchKMProcess_mem_closedBall`), and both global and invariant-set (`*_on`) versions of `Lemma 3.1` (Robbins–Siegmund descent and $\liminf_{k \to \infty} \|\bm{x}_k - T(\bm{x}_k)\| = 0$ a.s.) and `Lemma 3.2` (almost-sure convergence of $\|\bm{x}_k - T(\bm{x}_k)\|$).
- **`Papers/arxiv_2604_06909/ConvergenceAndRates.lean`**: Global and invariant-set (`*_on`) versions of `Theorem 3.1` (almost-sure convergence of `Algorithm 1` to $\mathrm{Fix}(T)$ in finite-dimensional Hilbert spaces, with specializations to constant/diminishing step sizes and polynomial/exponential batch sizes), `Theorem 3.2` (non-asymptotic and $O(1 / \sqrt{\sum_{k=0}^{K-1} \alpha_k (1 - \alpha_k)})$ rates), Section 3.2.1 concrete rates, and the constant batch-size bound.
- **`Papers/arxiv_2604_06909/ApplicationsAndWitness.lean`**: Section 3.3 applications of `Theorem 3.1` and `Theorem 3.2` to `Example 2.1(i)` (convex feasibility, localized to an invariant closed ball), `Example 2.1(ii)` (cocoercive zero-point problem, localized to an invariant closed ball), and `Example 2.1(iii)` (convex minimization), plus an infinite-product probability space witness (`WitnessSampleSpace`, `witnessProbMeasure`) jointly verifying all hypotheses of `Theorem 3.1`.
- **`## Formalization Notes`**: Mathematical discrepancies and modeling clarifications identified in `arXiv:2604.06909v1`, backed by formalized counterexamples, RHS-discrepancy checks, and adjusted formulations.

## Source-to-Lean Correspondence

| Paper Location (`arXiv:2604.06909v1`) | Main Lean Declaration(s) |
| --- | --- |
| Section 2, Problem 2.1 & Assumption 2.1 (Eq. (5)) | `expectedMap`, `varianceMap`, `IsNonexpansiveFamily`, `HasBoundedVariance`, `HasBoundedVarianceOn`, `SatisfiesAssumption1` |
| Section 2, Example 2.1(i) — Convex feasibility (Eq. (6)) | `projFamily`, `isNonexpansiveFamily_projFamily`, `fixedPoints_expectedMap_projFamily`, `varianceMap_projFamily_le` |
| Section 2, Example 2.1(ii) — Zero point problem (Eq. (7)) | `cocoerciveStepFamily`, `isNonexpansiveFamily_cocoerciveStepFamily`, `fixedPoints_expectedMap_cocoerciveStepFamily`, `varianceMap_cocoerciveStepFamily_le`, `not_varianceMap_cocoerciveStepFamily_le_paper_bound` |
| Section 2, Example 2.1(iii) — Convex minimization (Eq. (8)) | `gradStepFamily`, `isCocoercive_of_convexOn_of_lipschitzWith_gradient`, `isNonexpansiveFamily_gradStepFamily`, `fixedPoints_expectedMap_gradStepFamily`, `varianceMap_gradStepFamily_le` |
| Section 2.2, Proposition 2.1 (Eqs. (12)–(14)) | `miniBatchMap`, `integral_miniBatchMap`, `integral_norm_miniBatchMap_sub_expectedMap_sq_le`, `integral_norm_miniBatchMap_sub_expectedMap_of_ne_sq_le`, `integral_norm_sub_miniBatchMap_sq_le` |
| Section 3, Algorithm 1 (Eq. (17)) | `miniBatchKMIterate`, `miniBatchKMProcess`, `IsMiniBatchKMFiltration`, `stronglyAdapted_miniBatchKMProcess`, `miniBatchKMProcess_mem_closedBall` |
| Section 3.1, Lemma 3.1 | `condExp_norm_miniBatchKMProcess_sub_fixedPt_sq_le{_on}`, `ae_tendsto_norm_sub_fixedPt_and_summable_weighted_residual_sq{_on}`, `ae_liminf_norm_sub_expectedMap_eq_zero{_on}` |
| Section 3.1, Lemma 3.2 | `condExp_norm_miniBatchKMProcess_sub_expectedMap_le{_on}`, `ae_exists_tendsto_norm_sub_expectedMap{_on}` |
| Section 3.1, Theorem 3.1 & schedules (Eqs. (20)–(26)) | `ae_tendsto_fixedPoints_miniBatchKMProcess{_on}`, `ae_tendsto_fixedPoints_constStepSize_polyBatchNat`, `ae_tendsto_fixedPoints_constStepSize_expBatchNat`, `ae_tendsto_fixedPoints_diminishingStepSize_polyBatchNat`, `ae_tendsto_fixedPoints_diminishingStepSize_expBatchNat` |
| Section 3.2, Theorem 3.2 & Section 3.2.1 (Eq. (27)) | `inf_integral_norm_sub_expectedMap_le{_on}`, `isBigO_inf_integral_norm_sub_expectedMap{_on}`, `inf_integral_norm_sub_expectedMap_constStepSize_le{_on}`, `isBigO_inf_integral_norm_sub_expectedMap_constStepSize{_on}`, `isBigO_inf_integral_norm_sub_expectedMap_diminishing_*` |
| Section 3.3, Applications to Example 2.1(i)–(iii) | `ae_tendsto_convexFeasibility_miniBatchKM`, `inf_integral_norm_convexFeasibility_residual_le`, `isBigO_inf_integral_norm_convexFeasibility_residual`, `ae_tendsto_zeroPoint_miniBatchKM`, `inf_integral_norm_zeroPoint_residual_le`, `isBigO_inf_integral_norm_zeroPoint_residual`, `ae_tendsto_convexMinimization_miniBatchKM`, `inf_integral_norm_convexMinimization_residual_le`, `isBigO_inf_integral_norm_convexMinimization_residual` |

## Scope

- Every mathematical definition, assumption, schedule, lemma, proposition, theorem, application, and counterexample/repair in `arXiv:2604.06909v1` is formalized and proved with zero `sorry`s under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`).
- No new axioms or external theorem postulates are introduced.
