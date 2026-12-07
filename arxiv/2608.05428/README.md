# Formalization of `arXiv:2608.05428` — *Characterizations of independence between order statistics and rank indicators*

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The following discrepancies between compiled statements in `main.tex` (`arXiv:2608.05428`) and mathematical validity under the stated assumptions were identified during formalization and resolved with explicit counterexamples and sharp amended theorems:

1. **Section 3.2, Proposition 3.1 (Characterization by proportional hazards) — Missing non-degeneracy hypothesis $0 < \mathbb{P}(Y \le C) < 1$**:
   - **Source statement**: For independent absolutely continuous nonnegative random variables $Y$ and $C$, $Z = \min\{Y, C\}$ and $\delta = \mathbf{1}_{\{Y \le C\}}$ are independent if and only if there exists $\alpha > 0$ such that $h_C(t) = \alpha h_Y(t)$ for $t \ge 0$.
   - **Note**: In the proof of Proposition 3.1, the constant is defined by $\alpha = \{1 / \mathbb{E}[S_C(Y)]\} - 1$, which requires $0 < \mathbb{E}[S_C(Y)] < 1$ (equivalently $0 < \mathbb{P}(Y \le C) < 1$). When $\mathbb{P}(Y \le C) = 1$ or $\mathbb{P}(Y \le C) = 0$, the censoring indicator $\delta$ is almost surely constant and hence independent of $Z$, even when $h_C$ is not a positive scalar multiple of $h_Y$.
   - **Compiling counterexamples** (`Papers/arxiv_2608_05428/RightCensoring.lean`):
     - `Papers.arxiv_2608_05428.erratum_prop31_indepFun_without_proportional_hazardRate_one` ($Y \sim \mathrm{Unif}(0, 1)$, $C \sim \mathrm{Unif}(2, 3)$, giving $\mathbb{P}(Y \le C) = 1$).
     - `Papers.arxiv_2608_05428.erratum_prop31_indepFun_without_proportional_hazardRate_zero` ($Y \sim \mathrm{Unif}(2, 3)$, $C \sim \mathrm{Unif}(0, 1)$, giving $\mathbb{P}(Y \le C) = 0$).
   - **Amended theorems** (`Papers/arxiv_2608_05428/RightCensoring.lean`):
     - `Papers.arxiv_2608_05428.indepFun_min_indicator_iff_exists_proportional_hazardRate` (equivalence under $0 < \mathbb{P}(Y \le C) < 1$).
     - `Papers.arxiv_2608_05428.indepFun_min_indicator_iff_degenerate_or_proportional_hazardRate` (unconditional trichotomy $\mathbb{P}(Y \le C) = 0 \lor \mathbb{P}(Y \le C) = 1 \lor \exists \alpha > 0,\, h_C = \alpha h_Y$).

2. **Section 3.3 (Measures of departure from independent right-censoring) — Upper bound on the normalized $1$-Wasserstein departure $W_d^*$**:
   - **Source statement**: Both the Kolmogorov departure $K_d$ and the normalized $1$-Wasserstein departure $W_d^*$ satisfy $0 \le K_d, W_d^* \le 1$.
   - **Note**: While $0 \le K_d \le 1$ and $0 \le W_d^*$, the numerator of $W_d^*$ is $\int_0^\infty |S^*(z) - S_Z(z)|\,dz \le \int_0^\infty S^*(z)\,dz + \int_0^\infty S_Z(z)\,dz = \mathbb{E}^*[Y] + \mathbb{E}[Z]$, whereas the denominator is $\max\{\mathbb{E}^*[Y], \mathbb{E}[Z]\}$. Thus the sharp upper bound is $W_d^* \le 2$, and $W_d^*$ can strictly exceed $1$.
   - **Compiling counterexample** (`Papers/arxiv_2608_05428/DepartureMeasures.lean`):
     - `Papers.arxiv_2608_05428.erratum_sec33_rightNormalizedWassersteinDeparture_gt_one` ($n = 1$, $Y \sim \frac{1}{2}\delta_1 + \frac{1}{2}\delta_{10}$, $C_1 \sim \frac{9}{10}\delta_0 + \frac{1}{10}\delta_5$, yielding $W_d^* = 11/10 > 1$).
   - **Amended theorem** (`Papers/arxiv_2608_05428/DepartureMeasures.lean`):
     - `Papers.arxiv_2608_05428.rightNormalizedWassersteinDeparture_le_two` ($W_d^* \le 2$).

3. **Section 4.1, Example 4.1 — Discrete proportional reversed hazards family**:
   - **Source statement**: If $F_0$ is the distribution function of a nonnegative integer-valued random variable and $Y \sim F_{\theta_Y}$, $C_j \sim F_{\theta_j}$ ($\theta_Y, \theta_j > 0$) are independent with $F_\theta(k) = F_0(k)^\theta$, then $F^*(k) = F_0(k)^{\theta_Y + \sum_{j=1}^{m-1} \theta_j}$ under $\mathbb{P}^*$ and $Z = \max\{Y, C_1, \dots, C_{m-1}\}$ is independent of $\delta = \mathbf{1}_{\{Y \ge C_j \;\forall j\}}$.
   - **Note**: In Corollary 4.1, the weight at $Y = j$ is $\prod_{r=1}^{m-1} [1 - S_{C_r}(j)] = \prod_{r=1}^{m-1} F_{C_r}(j) = F_0(j)^{\sum_{r=1}^{m-1} \theta_r}$, while the probability mass of $Y$ at $j$ is $p_{\theta_Y}(j) = F_0(j)^{\theta_Y} - F_0(j-1)^{\theta_Y}$. Consequently,
     $$F^*(k) = \frac{\sum_{j=0}^k \bigl[F_0(j)^{\theta_Y} - F_0(j-1)^{\theta_Y}\bigr] F_0(j)^{\sum_{r=1}^{m-1}\theta_r}}{\sum_{j=0}^\infty \bigl[F_0(j)^{\theta_Y} - F_0(j-1)^{\theta_Y}\bigr] F_0(j)^{\sum_{r=1}^{m-1}\theta_r}},$$
     which equals $F_0(k)^{\theta_Y + \sum_{r=1}^{m-1} \theta_r}$ for all $k$ if and only if $F_0$ is a single Dirac point mass. For any non-degenerate discrete distribution, ties at jump points break independence between $Z$ and $\delta$.
   - **Compiling counterexample** (`Papers/arxiv_2608_05428/LeftCensoring.lean`):
     - `Papers.arxiv_2608_05428.erratum_ex41_discretePowerLaw_not_indepFun` (for $F_0 = \frac{1}{2}\delta_0 + \frac{1}{2}\delta_1$, $m = 2$, and $\theta_Y = \theta_1 = 1$, $F^*(0) = 1/3 \neq 1/4 = F_0(0)^2$, and $Z$ and $\delta$ are not independent).
   - **Amended theorem** (`Papers/arxiv_2608_05428/LeftCensoring.lean`):
     - `Papers.arxiv_2608_05428.indepFun_leftCensored_discretePowerLaw_iff_exists_dirac` (for $m \ge 2$, $Z$ and $\delta$ are independent if and only if $F_0$ is a Dirac point mass on $\mathbb{N}$).

4. **Section 4.2, Proposition 4.1 (Characterization by proportional reversed hazards) and Section 4.3 (Measures of departure from independent left-censoring) — Dual non-degeneracy hypothesis and left-censored $W_d^*$ upper bound**:
   - **Source statements**:
     - (a) Proposition 4.1 characterizes independence of $Z = \max\{Y, C\}$ and $\delta = \mathbf{1}_{\{Y \ge C\}}$ by $r_C(t) = \beta r_Y(t)$ ($\beta > 0$) without assuming $0 < \mathbb{P}(Y \ge C) < 1$ (needed in the proof for $\beta = [1 - \mathbb{P}(\delta = 1)] / \mathbb{P}(\delta = 1) > 0$).
     - (b) Section 4.3 claims $0 \le W_d^* \le 1$ for the left-censored normalized $1$-Wasserstein departure measure (whereas the sharp upper bound is $W_d^* \le 2$; notably, Table 3 in Section 5 of the paper itself reports $W_d^* \in \{1.884, 2.970, 1.642\}$ in the left-censoring scenarios).
   - **Compiling counterexamples** (`Papers/arxiv_2608_05428/ProportionalRevHazards.lean`, `Papers/arxiv_2608_05428/DepartureMeasures.lean`):
     - `Papers.arxiv_2608_05428.erratum_prop41_indepFun_without_proportional_revHazardRate_one` ($Y \sim \mathrm{Unif}(2, 3)$, $C \sim \mathrm{Unif}(0, 1)$, giving $\mathbb{P}(Y \ge C) = 1$).
     - `Papers.arxiv_2608_05428.erratum_prop41_indepFun_without_proportional_revHazardRate_zero` ($Y \sim \mathrm{Unif}(0, 1)$, $C \sim \mathrm{Unif}(2, 3)$, giving $\mathbb{P}(Y \ge C) = 0$).
     - `Papers.arxiv_2608_05428.erratum_sec43_leftNormalizedWassersteinDeparture_gt_one` ($n = 1$, $Y \sim \frac{9}{10}\delta_1 + \frac{1}{10}\delta_{10}$, $C_1 \sim \frac{9}{10}\delta_2 + \frac{1}{10}\delta_{100}$, yielding $W_d^* = 387/313 > 1$).
   - **Amended theorems** (`Papers/arxiv_2608_05428/ProportionalRevHazards.lean`, `Papers/arxiv_2608_05428/DepartureMeasures.lean`):
     - `Papers.arxiv_2608_05428.indepFun_max_indicator_iff_exists_proportional_revHazardRate` and `Papers.arxiv_2608_05428.indepFun_max_indicator_iff_degenerate_or_proportional_revHazardRate`.
     - `Papers.arxiv_2608_05428.leftNormalizedWassersteinDeparture_le_two`.

## Source & Attribution

- **Title**: *Characterizations of independence between order statistics and rank indicators*
- **Author(s)**: Roberto Vila, Frederico Almeida
- **Copyright**: Copyright © 2026 Roberto Vila, Frederico Almeida (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2608.05428 (`arXiv:2608.05428v1`); arXiv math.ST (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

- **Source file**: `main.tex` (`arXiv:2608.05428`)
- **Export module**: `Papers/arxiv_2608_05428.lean` (`Papers.arxiv_2608_05428`)
- **Verification status**: Every compiled theoretical result and proof in Sections 2–5 is formalized with `0` `sorry`s and `0` custom axioms under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`). Section 5's Monte Carlo table and simulated survival curves are numerical illustrations; the exact analytical independence equivalences underlying the simulation scenarios are formalized in `ParametricFamilies.lean`.

## Mathematical Highlights

1. **General Order-Statistic & Rank-Indicator Characterization (`OrderRank.lean`)**:
   - Formalizes the 1-indexed $k$-th order statistic $Z = X_{k:m}$, rank indicator $\delta_i$, conditional rank-attainment weight $W_{k,i}(x) = \mathbb{P}(\delta_i = 1 \mid X_i = x)$, and tilted probability measure $\mathbb{P}_{k,i}^*$ on $\mathbb{R}$.
   - Proves that $\mathbb{P}_{k,i}^*$ coincides with the conditional law of $Z$ given $\delta_i = 1$ (`reweightedMeasure_eq_map_cond`) and establishes Theorem 1 (`survivalFun_reweightedMeasure_eq_iff_indepFun`: $S_{k,i}^*(z) = S_{k:m}(z)$ for all $z \ge 0$ if and only if $Z$ and $\delta_i$ are independent).
   - Proves the general combinatorial formulas with atoms/ties for $W_{k,i}(x)$ and $S_{k:m}(z)$ (Proposition 2.1: `rankWeight_eq_sum_disjoint`, `survivalFun_map_kthOrderStat_eq_sum`) and their product specializations at $k = 1$ and $k = m$ (Proposition 2.2: `rankWeight_one_eq_prod`, `rankWeight_last_eq_prod`, `survivalFun_map_firstOrderStat_eq_prod`, `survivalFun_map_lastOrderStat_eq_one_sub_prod`).
2. **Multiple Right-Censoring, Geometric Censoring & Proportional Hazards (`RightCensoring.lean`)**:
   - Specializes the general theory to $Z = \min\{Y, C_1, \dots, C_n\}$ and $\delta = \mathbf{1}_{\{Y \le C_j \;\forall j\}}$ (Corollary 3.1: `survivalFun_rightReweightedMeasure_eq_iff_indepFun`).
   - Proves closure of independent geometric lifetimes on $\mathbb{N}$ under $\mathbb{P}^*$ and independence of $(Z, \delta)$ (Example 3.1: `rightReweightedMeasure_geometricMeasure`, `indepFun_rightCensored_geometricMeasure`).
   - Proves sufficiency of proportional hazard rates $h_{C_j}(t) = \alpha_j h_Y(t)$ ($\alpha_j > 0$) for multiple right-censoring (Theorem 2: `indepFun_rightCensored_of_proportional_hazardRate`) and the single-censoring ($n = 1$) converse under non-degeneracy $0 < \mathbb{P}(Y \le C) < 1$ (Proposition 3.1: `indepFun_min_indicator_iff_exists_proportional_hazardRate`, `indepFun_min_indicator_iff_degenerate_or_proportional_hazardRate`).
3. **Multiple Left-Censoring & Discrete Power-CDF Laws (`LeftCensoring.lean`)**:
   - Specializes the maximum order statistic ($k = n + 1$) to $Z = \max\{Y, C_1, \dots, C_n\}$ and $\delta = \mathbf{1}_{\{Y \ge C_j \;\forall j\}}$ (Corollary 4.1: `survivalFun_leftReweightedMeasure_eq_iff_indepFun`, `cdf_leftReweightedMeasure_eq_iff_indepFun`).
   - Analyzes the discrete power-CDF family $F_\theta(k) = F_0(k)^\theta$ on $\mathbb{N}$ (Example 4.1), proving that $(Z, \delta)$ are independent for $n \ge 1$ if and only if $F_0$ is a single Dirac point mass (`indepFun_leftCensored_discretePowerLaw_iff_exists_dirac`).
4. **Proportional Reversed Hazards Models (`ProportionalRevHazards.lean`)**:
   - Formalizes reversed hazard rates $r_\mu(t) = f_\mu(t) / F_\mu(t)$ and proportional reversed hazards $F_\mu(t) = F_{\mu_0}(t)^\beta$ ($\beta > 0$).
   - Proves sufficiency of $r_{C_j}(t) = \beta_j r_Y(t)$ for multiple left-censoring (Theorem 3: `indepFun_leftCensored_of_proportional_revHazardRate`) and the single-censoring ($n = 1$) converse under $0 < \mathbb{P}(Y \ge C) < 1$ (Proposition 4.1: `indepFun_max_indicator_iff_exists_proportional_revHazardRate`, `indepFun_max_indicator_iff_degenerate_or_proportional_revHazardRate`).
5. **Parametric Lifetime Families & Weibull–Exponential Comparison (`ParametricFamilies.lean`)**:
   - Verifies proportional hazards and independence of $(Z, \delta)$ across all seven families in Table 1 & Remark 1 (Exponential, Weibull, Rayleigh, Gompertz, Lomax, Burr XII, and general Cox PH models) and proportional reversed hazards across all seven families in Table 2 & Remark 2 (Power, $\mathrm{Beta}(\theta, 1)$, Pareto I, exponentiated exponential, exponentiated Weibull, exponentiated Rayleigh, and general PRH models).
   - Proves the exact analytical characterizations discussed in Section 5 & Subsection 5.1 for Weibull failure time $Y \sim \mathrm{Weibull}(\alpha, \phi)$ under independent exponential censoring $C_j \sim \mathrm{Exp}(\mu_j)$: right-censoring independence holds if and only if $\alpha = 1$ (`indepFun_rightCensored_weibull_exp_iff`), whereas single left-censoring independence holds if and only if $\alpha = 1$ and $\phi^{-1} = \mu$ (`indepFun_leftCensored_weibull_exp_iff`).
6. **Kolmogorov & Normalized Wasserstein Departure Measures (`DepartureMeasures.lean`)**:
   - Formalizes $K_d$ and $W_d^*$ for both multiple right-censoring (Subsection 3.3) and multiple left-censoring (Subsection 4.3), proving $0 \le K_d \le 1$, $0 \le W_d^* \le 2$, $K_d = 0 \implies W_d^* = 0$, and equivalence of $K_d = 0$ and $W_d^* = 0$ with independence of $Z$ and $\delta$.

## Source-to-Lean Correspondence

| Paper Item (`main.tex`) | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Sec. 2, Theorem 1 | `OrderRank.lean` | `kthOrderStat`, `rankIndicator`, `rankWeight`, `reweightedMeasure`, `reweightedMeasure_eq_map_cond`, `survivalFun_reweightedMeasure_eq_iff_indepFun` |
| Sec. 2, Proposition 2.1 | `OrderRank.lean` | `rankWeight_eq_sum_disjoint`, `survivalFun_map_kthOrderStat_eq_sum` |
| Sec. 2, Proposition 2.2 | `OrderRank.lean` | `rankWeight_one_eq_prod`, `rankWeight_last_eq_prod`, `survivalFun_map_firstOrderStat_eq_prod`, `survivalFun_map_lastOrderStat_eq_one_sub_prod` |
| Sec. 3.1, Corollary 3.1 | `RightCensoring.lean` | `rightCensoredTime`, `rightCensoredIndicator`, `rightCensoredWeight`, `rightReweightedMeasure`, `survivalFun_rightReweightedMeasure_eq_iff_indepFun` |
| Sec. 3.1, Example 3.1 (Multiple geometric censoring) | `RightCensoring.lean` | `geometricCensoredParam`, `rightReweightedMeasure_geometricMeasure`, `survivalFun_rightReweightedMeasure_geometricMeasure`, `indepFun_rightCensored_geometricMeasure` |
| Sec. 3.2, Theorem 2 | `RightCensoring.lean` | `hazardRate`, `indepFun_rightCensored_of_hasProportionalHazards`, `indepFun_rightCensored_of_proportional_hazardRate` |
| Sec. 3.2, Table 1 & Remark 1 | `ParametricFamilies.lean` | `hasProportionalHazards_of_coxPH_survivalFun`, `indepFun_rightCensored_expMeasure`, `indepFun_rightCensored_weibullMeasure`, `indepFun_rightCensored_rayleigh`, `indepFun_rightCensored_gompertzMeasure`, `indepFun_rightCensored_lomax`, `indepFun_rightCensored_burrXII` |
| Sec. 3.2, Proposition 3.1 | `RightCensoring.lean` | `indepFun_min_indicator_iff_exists_proportional_hazardRate`, `indepFun_min_indicator_iff_degenerate_or_proportional_hazardRate`, `erratum_prop31_indepFun_without_proportional_hazardRate_one`, `erratum_prop31_indepFun_without_proportional_hazardRate_zero` |
| Sec. 3.3, Measures of departure from independent right-censoring | `DepartureMeasures.lean` | `rightKolmogorovDeparture`, `rightNormalizedWassersteinDeparture`, `rightKolmogorovDeparture_le_one`, `rightNormalizedWassersteinDeparture_le_two`, `rightKolmogorovDeparture_eq_zero_iff_indepFun`, `rightNormalizedWassersteinDeparture_eq_zero_iff_indepFun`, `erratum_sec33_rightNormalizedWassersteinDeparture_gt_one` |
| Sec. 4.1, Corollary 4.1 | `LeftCensoring.lean` | `leftCensoredTime`, `leftCensoredIndicator`, `leftCensoredWeight`, `leftReweightedMeasure`, `survivalFun_leftReweightedMeasure_eq_iff_indepFun`, `cdf_leftReweightedMeasure_eq_iff_indepFun` |
| Sec. 4.1, Example 4.1 (Discrete PRH family) | `LeftCensoring.lean` | `discretePowerLaw`, `cdf_leftReweightedMeasure_discretePowerLaw_minSupport`, `indepFun_leftCensored_discretePowerLaw_iff_exists_dirac`, `erratum_ex41_discretePowerLaw_not_indepFun` |
| Sec. 4.2, Theorem 3 | `ProportionalRevHazards.lean` | `revHazardRate`, `HasProportionalRevHazards`, `indepFun_leftCensored_of_hasProportionalRevHazards`, `indepFun_leftCensored_of_proportional_revHazardRate` |
| Sec. 4.2, Table 2 & Remark 2 | `ParametricFamilies.lean` | `hasProportionalRevHazards_of_prh_cdf`, `indepFun_leftCensored_betaMeasure_one_right`, `indepFun_leftCensored_powerParetoI`, `indepFun_leftCensored_expExponential`, `indepFun_leftCensored_expWeibull`, `indepFun_leftCensored_expRayleigh` |
| Sec. 4.2, Proposition 4.1 | `ProportionalRevHazards.lean` | `indepFun_max_indicator_iff_exists_proportional_revHazardRate`, `indepFun_max_indicator_iff_degenerate_or_proportional_revHazardRate`, `erratum_prop41_indepFun_without_proportional_revHazardRate_one`, `erratum_prop41_indepFun_without_proportional_revHazardRate_zero` |
| Sec. 4.3, Measures of departure from independent left-censoring | `DepartureMeasures.lean` | `leftKolmogorovDeparture`, `leftNormalizedWassersteinDeparture`, `leftKolmogorovDeparture_le_one`, `leftNormalizedWassersteinDeparture_le_two`, `leftKolmogorovDeparture_eq_zero_iff_indepFun`, `leftNormalizedWassersteinDeparture_eq_zero_iff_indepFun`, `erratum_sec43_leftNormalizedWassersteinDeparture_gt_one` |
| Sec. 5 & Subsec. 5.1, Weibull–Exponential equivalence | `ParametricFamilies.lean` | `indepFun_rightCensored_weibull_exp_iff`, `indepFun_leftCensored_weibull_exp_iff` |

## Module Breakdown

| Module | Lines |
|:--- | ---: |
| `Papers/arxiv_2608_05428/OrderRank.lean` | 1,456 |
| `Papers/arxiv_2608_05428/RightCensoring.lean` | 1,204 |
| `Papers/arxiv_2608_05428/LeftCensoring.lean` | 956 |
| `Papers/arxiv_2608_05428/ProportionalRevHazards.lean` | 884 |
| `Papers/arxiv_2608_05428/ParametricFamilies.lean` | 1,154 |
| `Papers/arxiv_2608_05428/DepartureMeasures.lean` | 1,297 |
| `Papers/arxiv_2608_05428.lean` | 127 |
| **Total (`Papers/arxiv_2608_05428*`)** | **7,078** |
