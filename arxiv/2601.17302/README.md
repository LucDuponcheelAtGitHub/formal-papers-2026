# Tighter Confidence Intervals for Quantiles of Heterogeneous Data

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of John H. J. Einmahl and Yi He, *Tighter confidence intervals for
quantiles of heterogeneous data* (`arXiv:2601.17302v1`, `math.ST`, 2026).

All declarations live in `namespace Papers.arxiv_2601_17302` and are exported through the
umbrella module `Papers/arxiv_2601_17302.lean`. Every theorem is proved under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Tighter confidence intervals for quantiles of heterogeneous data*
- **Author(s)**: John H. J. Einmahl, Yi He
- **Copyright**: Copyright © 2026 John H. J. Einmahl, Yi He (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2601.17302 (`arXiv:2601.17302v1`); arXiv math.ST (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Notes

- **Theoretical results (Sections 1, 2, and 4)**: Every compiled definition, assumption,
  variance/rank-invariance identity, lemma, proposition, theorem, and asymptotic confidence
  interval coverage claim in `main_arxiv_v1.tex` is formalized.
  - Proposition 1 is proved directly under the paper's exact
    Assumptions 1 and 2 ($n V_n(\tau) \to \infty$) using the deterministic empirical-CDF Lipschitz
    bound $|\widehat{V}(\tau) - \widetilde{V}(\tau)| \le |\widehat{F}(\widehat{Q}(\tau)) -
    \widehat{F}(\bar{Q}_n(\tau))|$ and Chebyshev's inequality, avoiding the stronger
    $\sqrt{n} V_n(\tau) \to \infty$ condition used in the intermediate step of the paper's proof.
  - Both Lemma 1 and Lemma 2 (, in both the weak
    $\le 2\delta$ and strict $< 2\delta$ forms) are formalized in full.
- **Empirical simulations (Section 3)**: Section 3 reports Monte Carlo simulation boxplots and
  empirical coverage percentages across 10,000 replications (`Figure 1` and `Table 1`); as purely
  empirical numerical experiments, these carry no mathematical theorems to formalize.
- **Joint non-vacuity**: `Papers/arxiv_2601_17302/Witness.lean` constructs a genuinely
  heterogeneous two-group triangular array ($\mathrm{Unif}(0, 2]$ and $\mathrm{Unif}(1, 3]$)
  jointly satisfying all standing and local hypotheses of Proposition 1, Theorem 1, and the
  confidence interval coverage theorem, with strict variance reduction $V_n(1/2) < 1/4$ for all
  $n \ge 4$.

## Module Structure & Result Mapping

| Module | Paper Section / Result | Key Lean 4 Declarations |
| --- | --- | --- |
| `Papers/arxiv_2601_17302/Defs.lean` | §§1–2: setup, $\bar{F}_n$, $\bar{Q}_n$, $\widehat{F}$, $\widehat{Q}$, Assumption 1, $V_n(\tau)$, Cauchy--Schwarz bound, Assumption 2 | `marginalLaw`, `marginalCdf`, `averageMeasure`, `averageCdf`, `averageQuantile`, `sampleEmpiricalCdf`, `sampleEmpiricalQuantile`, `IsPairedHeterogeneousPartition`, `heterogeneousQuantileVar`, `variance_sqrt_mul_sampleEmpiricalCdf_averageQuantile`, `heterogeneousQuantileVar_of_iid`, `heterogeneousQuantileVar_le_iid`, `SatisfiesLindebergVarianceDivergence` |
| `Papers/arxiv_2601_17302/VarianceEstimator.lean` | §§2, 4: pair representation of $V_n(\tau)$, $\widehat{V}(\tau)$, $\widetilde{V}(\tau)$, unbiasedness, rank invariance | `heterogeneousQuantileVar_eq_sum_pairs`, `groupPairStat`, `groupSublevelCount`, `estimatedQuantileVar`, `estimatedQuantileVar_eq_factored`, `oracleQuantileVar`, `oracleQuantileVar_eq_sum_groupSublevelCount`, `oracleQuantileVar_eq_half_sum_abs_sub`, `integral_oracleQuantileVar`, `estimatedQuantileVar_comp_orderIso`, `heterogeneousQuantileVar_comp_orderIso` |
| `Papers/arxiv_2601_17302/BinomialVariance.lean` | §4: Iyer (1958) factorial moments, $E[M_j^k]$ ($k \le 4$), $\mathrm{var}(M_j(m_j - M_j))$, Equation (2) | `integral_fallingFact_groupSublevelCount`, `integral_groupSublevelCount`, `integral_groupSublevelCount_sq`, `integral_groupSublevelCount_cube`, `integral_groupSublevelCount_pow_four`, `variance_groupSublevelCount_mul_sub`, `variance_groupSublevelCount_mul_sub_le`, `variance_oracleQuantileVar_div_le`, `tendsto_prob_abs_oracleQuantileVar_div_sub_one` |
| `Papers/arxiv_2601_17302/EmpiricalRate.lean` | §4: Bretagnolle (1981) KS rate, no-ties $1/n$ jump bound, Lemma 1, Lemma 2 | `integral_sSup_abs_sampleEmpiricalCdf_sub_averageCdf_le`, `isBigOInProbability_sSup_abs_sampleEmpiricalCdf_sub_averageCdf`, `ae_injective_of_continuous_averageCdf`, `ae_sSup_abs_sampleEmpiricalCdf_sampleEmpiricalQuantile_sub_le_inv`, `isBigOInProbability_sSup_abs_sub_averageCdf_sampleEmpiricalQuantile`, `abs_estimatedQuantileVar_sub_oracleQuantileVar_le`, `sSup_abs_oracleQuantileVar_sub_le`, `integral_sSup_abs_oracleQuantileVar_sub_le`, `integral_sSup_abs_oracleQuantileVar_sub_lt` |
| `Papers/arxiv_2601_17302/MainResults.lean` | §§2, 4: Proposition 1, Equation (1), Theorem 1, asymptotic CI coverage | `tendsto_prob_abs_estimatedQuantileVar_sub_oracleQuantileVar_div`, `tendsto_prob_abs_estimatedQuantileVar_div_sub_one`, `tendsto_prob_abs_sqrt_estimatedQuantileVar_div_sub_one`, `isLindebergArray_centeredQuantileIndicator`, `tendstoInDistribution_unstudentized_sampleEmpiricalCdf`, `tendstoInDistribution_studentized_sampleEmpiricalCdf`, `confidenceRadius`, `tendsto_prob_confidenceRadius_zero`, `tendsto_prob_averageQuantile_mem_confidenceInterval` |
| `Papers/arxiv_2601_17302/Witness.lean` | Joint intended-domain non-vacuity witness | `exists_heterogeneous_twoGroup_quantile_inference_witness` |
