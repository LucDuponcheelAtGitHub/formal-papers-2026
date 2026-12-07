# Metric Poissonian Pair Correlation Property Part 1: The Case $n + \log n$

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Bo Tan, Zhen Zhang, and Qing-Long Zhou, *Metric Poissonian Pair Correlation Property Part 1: The Case $n + \log n$* (`arXiv:2610.22836v2`), proved entirely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Metric Poissonian Pair Correlation Property Part 1: The Case $n + \log n$*
- **Author(s)**: Bo Tan, Zhen Zhang, Qing-Long Zhou
- **Copyright**: Copyright © 2026 Bo Tan, Zhen Zhang, Qing-Long Zhou (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2610.22836 (`arXiv:2610.22836v2`); arXiv math.NT (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All nine results proved in `MPPC_n+_logn_.tex` (`arXiv:2610.22836v2`)—Theorems 1.2 and 1.3, Section 2 four-point energy estimates (Lemma 2.1 and Proposition 2.2), and Section 3 localized Mellin reduction and exponential-sum/mean-square bounds (Proposition 3.1 and Lemmas 3.2–3.5), together with their Section 4 completion—are completely formalized without `sorry` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). Theorems 1.1 and 1.4 are cited external background theorems from [AEM] (Theorem 2) and [KW] (Theorem 2.1), respectively, recalled in Section 1 for context and intentionally omitted from the formalization.

The formalization states pair-correlation statistics, smooth test-function statistics, and the metric Poissonian property directly on the shared carriers in `PaperLib.NumberTheory.Equidistribution` (`Real.pairCorrelationCount`, `Real.HasPoissonianPairCorrelation`, `Real.IsMetricPoissonian`, `Real.smoothPairCorrelation`, `Real.exists_abs_smoothPairCorrelation_sub_re_trunc_le`, and `Real.isMetricPoissonian_of_mean_square_rpow`).

## Section-to-Module Mapping

| Paper Section / Result | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Definitions (Sections 2–3; equations (2.1), (2.2), (3.1)) | [`Papers/arxiv_2610_22836/Defs.lean`](Papers/arxiv_2610_22836/Defs.lean) | `seqNAddLog`, `gapNAddLog`, `localEnergySet`, `approxEnergySet`, `dyadicPowers`, `gapBlock`, `fourierReal`, `dyadicBlockSum`, `truncFreqErrorSum`, `freqDirichletSum`, `gapDirichletSum` |
| Lemma 2.1 (and auxiliary unit-scale energy bound $\#\mathcal{E}_N(1) \gg N^3$) | [`Papers/arxiv_2610_22836/LocalEnergy.lean`](Papers/arxiv_2610_22836/LocalEnergy.lean) | `card_localEnergySet_le`, `posEnergySet`, `card_approxEnergySet_eq_sq_add_two_mul`, `exists_cubic_card_approxEnergySet_one` |
| Proposition 2.2 | [`Papers/arxiv_2610_22836/Energy.lean`](Papers/arxiv_2610_22836/Energy.lean) | `exists_card_approxEnergySet_le`, `exists_card_approxEnergySet_two_div_le` |
| Graham–Kolesnik Theorem 2.2 $C^2$ input | [`Papers/arxiv_2610_22836/SecondDerivative.lean`](Papers/arxiv_2610_22836/SecondDerivative.lean) | `norm_sum_stdExp_second_deriv_Ioo_le` |
| Lemma 3.3 & logarithmic partial sum | [`Papers/arxiv_2610_22836/ThirdDerivative.lean`](Papers/arxiv_2610_22836/ThirdDerivative.lean) | `exists_norm_sum_stdExp_third_deriv_le`, `exists_norm_sum_stdExp_third_derivWithin_le`, `exists_norm_sum_Icc_exp_log_le` |
| Lemma 3.4 | [`Papers/arxiv_2610_22836/FrequencySum.lean`](Papers/arxiv_2610_22836/FrequencySum.lean) | `exists_fourierReal_decay_and_deriv_integral_le`, `exists_norm_freqDirichletSum_le`, `exists_sSup_norm_freqDirichletSum_le` |
| Mellin kernel $K_X$, inversion, non-stationary phase bound | [`Papers/arxiv_2610_22836/MellinKernel.lean`](Papers/arxiv_2610_22836/MellinKernel.lean) | `mellinKernel`, `exists_mellin_cutoff`, `integrable_mellinKernel`, `dyadicBlockSum_eq_mellin_integral`, `exists_norm_mellinKernel_le_outside` |
| Lemma 3.2 | [`Papers/arxiv_2610_22836/MellinLocalization.lean`](Papers/arxiv_2610_22836/MellinLocalization.lean) | `dyadicBlockSumLoc`, `exists_setIntegral_norm_sq_dyadicBlockSum_le`, `exists_sqrt_setIntegral_norm_sq_dyadicBlockSum_le` |
| Lemma 3.5 | [`Papers/arxiv_2610_22836/GapMeanSquare.lean`](Papers/arxiv_2610_22836/GapMeanSquare.lean) | `exists_setIntegral_norm_sq_gapDirichletSum_le_gaussian_sum`, `exists_setIntegral_norm_sq_gapDirichletSum_le` |
| Proposition 3.1, Theorem 1.3, Theorem 1.2 (Section 4) | [`Papers/arxiv_2610_22836/MainTheorems.lean`](Papers/arxiv_2610_22836/MainTheorems.lean) | `exists_mean_square_smoothPairCorrelation_le`, `exists_mean_square_seqNAddLog_le`, `isMetricPoissonian_seqNAddLog` |
| Umbrella export | [`Papers/arxiv_2610_22836.lean`](Papers/arxiv_2610_22836/) | Re-exports all 10 modules above |

All declarations in `Papers/arxiv_2610_22836/` live in `namespace Papers.arxiv_2610_22836`.

## Formalization Notes

- **Notation correspondence (`arXiv:2610.22836v2`)**: In `MPPC_n+_logn_.tex`, the dyadic local energy set is denoted $\mathcal{E}_{J,H}(\gamma)$ (formalized as `localEnergySet P H γ`, using parameter name `P` in place of `J`), the truncated nonzero-frequency sum is denoted $R_N^*(g,\alpha)$ (formalized as `truncFreqErrorSum g N α`), and the dyadic block exponential sum is denoted $R_{H,J}^{**}(g;\alpha)$ (formalized as `dyadicBlockSum g N H J α`).
- **Cited background results**: Theorems 1.1 ([AEM], Theorem 2) and 1.4 ([KW], Theorem 2.1) are recalled in Section 1 for comparison and are not used in the proof of Theorems 1.2–1.3; they are accordingly omitted from the formalization.
