# Optimal Sequential Tests Yield Log-Optimal E-Processes

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Ashwin Ram and Aaditya Ramdas, *"Optimal sequential tests yield log-optimal e-processes"* (`arXiv:2605.12720v1`), under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Optimal sequential tests yield log-optimal e-processes*
- **Author(s)**: Ashwin Ram, Aaditya Ramdas
- **Copyright**: Copyright © 2026 Ashwin Ram, Aaditya Ramdas (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2605.12720 (`arXiv:2605.12720v1`); arXiv math.ST (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

Given a family of level-$\alpha_k$ sequential tests $(\tau_k)_{k \ge 1}$ over a composite null hypothesis $\mathcal{P}_0$ and subprobability weights $(w_k)_{k \ge 1}$ satisfying $\sum_{k \ge 1} w_k \alpha_k \le 1$, the **Weighted Aggregate of Indicators of stopping Times (WAIT)** process
$$M_t := \sum_{k=1}^{\infty} w_k \, \mathbf{1}\{\tau_k \le t\}$$
is a composite $e$-process under $\mathcal{P}_0$. When the stopping times achieve the asymptotic inverse rate $\tau_k / \log(1/\alpha_k) \to 1/I$ under an alternative $Q$ and the cumulative weight profile $W(x) := \sum_{k : \log(1/\alpha_k) \le x} w_k$ has asymptotic exponent $\rho := \lim_{x \to \infty} (\log W(x)) / x$, the WAIT aggregate achieves asymptotic logarithmic growth rate $\rho I$ under $Q$.

## Module Map

All declarations live in `namespace Papers.arxiv_2605_12720` and are exported through [`Papers/arxiv_2605_12720.lean`](Papers/arxiv_2605_12720/):

- [`Papers/arxiv_2605_12720/Setup.lean`](Papers/arxiv_2605_12720/Setup.lean) (Section 2): level schedules (`IsLevelSchedule`, `logLevel`), composite sequential test families (`IsSequentialTestFamily`), pathwise almost-sure stopping-time rate (`HasAlmostSureRate`), composite $e$-processes (`IsCompositeEProcess`, `IsCompositeENNRealEProcess`, `posShiftProcess`), WAIT processes (`waitProcess`, `waitRealProcess`), cumulative weight profiles (`weightProfileENNReal`, `weightProfile`, `HasProfileExponent`), null validity (`waitProcess_isCompositeENNRealEProcess`, `waitRealProcess_isCompositeEProcess`), consistency transfer (`tendsto_waitProcess_atTop_ae`), and universal profile upper bounds (`weightProfileENNReal_le_exp`, `weightProfile_le_exp`, `profile_exponent_le_one`).
- [`Papers/arxiv_2605_12720/ScoreProcess.lean`](Papers/arxiv_2605_12720/ScoreProcess.lean) (Appendix F): score first-passage stopping times (`scoreFirstPassage`, `scoreFirstPassage_eq_hittingAfter`), null validity and pathwise stopping-time optimality from score processes (`scoreFirstPassage_isSequentialTestFamily`, `scoreFirstPassage_hasAlmostSureRate`), Ville log-$e$-process tests (`IsCompositeEProcess.scoreFirstPassage_log_isSequentialTestFamily`, `IsCompositeEProcess.scoreFirstPassage_log_hasAlmostSureRate`), and the infinite-horizon i.i.d. Bernoulli SPRT (`bernoulliSPRTFamily`, `isSequentialTestFamily_bernoulliSPRTFamily`, `hasAlmostSureRate_bernoulliSPRTFamily`).
- [`Papers/arxiv_2605_12720/Aggregation.lean`](Papers/arxiv_2605_12720/Aggregation.lean) (Sections 3–4): the main WAIT aggregation theorem (`waitProcess_hasLogGrowthAE`, `waitRealProcess_hasLogGrowthAE`), unweighted counting corollary (`countProcess_hasLogGrowthAE`, `countRealProcess_hasLogGrowthAE`), profile-inversion lemma (`hasProfileExponent_countingProfile_of_tendsto_div_log`, `hasProfileExponent_countingProfile_zero_of_tendsto_div_log_atTop`), rate classification (`countProcess_hasLogGrowthAE_of_tendsto_div_log`, `countProcess_hasLogGrowthAE_zero_of_tendsto_div_log_atTop`, `countProcess_hasLogGrowthAE_full_of_tendsto_div_log`), and general-$h$ full-rate schedules (`generalHLevel`, `shiftedCountProcess_hasLogGrowthAE`).
- [`Papers/arxiv_2605_12720/Schedules.lean`](Papers/arxiv_2605_12720/Schedules.lean) (Section 4.1 & Appendix D): explicit constructions and asymptotic growth rates for unweighted dyadic schedules (`dyadicLevel`, `dyadicCountProcess_hasLogGrowthAE`), power-law schedules (`powerLawLevel`, `powerLawCountProcess_hasLogGrowthAE`), log-power schedules (`logPLevel`, `logPLevel_hasLogGrowthAE`), iterated-logarithm schedules (`iteratedLogLevel`, `iteratedLogLevel_hasLogGrowthAE`), and weighted dyadic improvement (`weightedDyadicWeight`, `weightedDyadicProcess_hasLogGrowthAE`).
- [`Papers/arxiv_2605_12720/Optimality.lean`](Papers/arxiv_2605_12720/Optimality.lean) (Section 5): weaker notions of optimality (`HasInProbRate`, `HasL1Rate`, `HasExpectationRate`), threshold rejection times and log-growth transfer (`thresholdRejectionTime`, `HasThresholdRateAE`, `HasThresholdRateInProb`, `hasThresholdRateAE_of_hasLogGrowthAE`, `hasThresholdRateInProb_of_hasLogGrowthInProb`, `waitRealProcess_hasThresholdRateAE`, `waitRealProcess_hasThresholdRateInProb`), nested families (`IsNestedTestFamily`, `waitProcess_hasLogGrowthInProb_of_nested`), expectation plus concentration (`waitProcess_hasLogGrowthInProb_of_nested_L1`, `waitProcess_hasLogGrowthInProb_of_nested_variance`), and summable deviations (`hasAlmostSureRate_of_summable_deviations`).
- [`Papers/arxiv_2605_12720/Counterexample.lean`](Papers/arxiv_2605_12720/Counterexample.lean) (Appendices A–B): equivalence of tail-uniform optimality in probability and pathwise almost-sure optimality (`HasTailUniformRateInProb`, `hasTailUniformRateInProb_iff_hasAlmostSureRate`), the in-probability WAIT aggregation theorem (`waitProcess_hasLogGrowthInProb_of_tailUniform`, `waitRealProcess_hasLogGrowthInProb_of_tailUniform`), and the explicit counterexample showing that expectation-only optimality fails to yield deterministic asymptotic log-growth (`weakOptTest_hasExpectationRate`, `weakOptTest_not_hasInProbRate`, `weakOptAggregate_ae_logGrowth_random`, `weakOptAggregate_not_hasLogGrowthAE`).

## Scope

All theoretical definitions, propositions, lemmas, theorems, corollaries, and counterexamples in Sections 2–5 and Appendices A, B, D, and F of `arXiv:2605.12720v1` are formalized without `sorry` and depend only on standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). Numerical simulation experiments in Appendix G are outside the mathematical theorem scope.
