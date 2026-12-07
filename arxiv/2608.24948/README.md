# Formalization of *The equality cases $P_t(\mathbb{N})=\tfrac12$ for the deconvolved sum-of-digits measures*

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

1. **Example `ex:LR` (`main2.tex`, lines 870–875, `arXiv:2608.24948`)**:
   For $w = 01$ and the subword $v = 0 \trianglelefteq w$ (which satisfies $\ell_0(v) = 1 = \ell_1(v) + 1$), the source writes "$v1 = 01 \not\trianglelefteq 01$". In fact, inserting the digit $1$ after $v = 0$ (slot $q = 1$) gives $\iota^1_1(0) = 01 \trianglelefteq 01$ (`Papers.arxiv_2608_24948.ex_LR_insertDigit_one_sublist`). The failing insertion of $1$ into $v = 0$ instead occurs at slot $q = 0$ (prepending $1$ to $v$), which yields $\iota^1_0(0) = 10 \not\trianglelefteq 01$ (`Papers.arxiv_2608_24948.ex_LR_insertDigit_zero_not_sublist`), so $F_1(2, 0) = 1$, $\Delta^-_1(01) = 1$, and $P_{01}(\mathbb{N}) = \frac12 + \frac18 = \frac58$ as stated (`Papers.arxiv_2608_24948.ex_LR_summary`).

## Source & Attribution

- **Title**: *The equality cases $P_t(\mathbb{N})=\tfrac12$ for the deconvolved sum-of-digits measures*
- **Author(s)**: Dawid Tarłowski
- **Copyright**: Copyright © 2026 Dawid Tarłowski (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2608.24948 (`arXiv:2608.24948v1`); arXiv math.NT (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This directory contains a complete, `sorry`-free Lean 4 formalization of Dawid Tarłowski's paper *The equality cases $P_t(\mathbb{N})=\tfrac12$ for the deconvolved sum-of-digits measures* (`arXiv:2608.24948`, compiled source `main2.tex`), verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

All definitions, propositions, lemmas, theorems, and corollaries from Sections 1–6 of the paper are formalized directly on canonical types (`List (Fin 2)`, `BinaryTree Unit`, `MeasureTheory.Measure ℤ`, `ProbabilityTheory.fairBernoulliTreeMeasure`, and `ProbabilityTheory.HasAsymptoticDensity`), including:

- **Asymptotic sum-of-digits measures and deconvolution**: exact level-set asymptotic natural densities for $\{n \in \mathbb{N} : s(n + t) - s(n) = d\}$ and $\{n \in \mathbb{N} : s(n) \le s(n + t)\}$, the unit-difference measure $\mu_1$, the deconvolution identity $\mu_t = \mu_1 * P_t$ ($t \ge 1$), recurrences for $\mu_t$ and $P_t$, integrability and mean zero for $\mu_1, P_t, \mu_t$, support bound $P_t([s(t), \infty)) = 0$, and Tarłowski's reduction identities.
- **Trees, stopped random walks, and node languages**: recursively grown binary trees $T_w$, first-exit stopping time $\tau_T$, tree law $P_w = \mathcal{L}(S_{\tau_w})$, killed occupation probabilities $\rho^w_m(x)$, Cheng's node-language theorem $N(T_w) = \mathrm{Sub}(\overleftarrow{w})$, telescoping running-mass formulas, Cheng's defect series $P_w(\mathbb{N}) = \frac12 + \sum_{m \ge 1} 2^{-2m-1} \Delta^-_m(w)$, reversal symmetry, and the explicit leaf representation over $\Lambda(u)$.
- **Marked-ones counting, domination, and cumulative bounds**: complement symmetry $P_{\overline{w}}(\mathbb{N}) = P_w(-\mathbb{N})$, the marked-ones identity $\frac{n + x}{2}|B_n^x(w)| + F_1(n, x) = n|B_{n-1}^{x-1}(w)|$, level domination $\rho^w_n(x) \le \rho^w_{n-1}(x \mp 1)$, median property $P_t(\mathbb{N}) \ge \tfrac12$ and $P_t(-\mathbb{N}) \ge \tfrac12$, insertion criterion for $P_w(\mathbb{N}) = \tfrac12$, exact $F_1$ expansion, and the ceiling lower bound via deficient words $d_m(w)$.
- **Block profiles, saturation, main characterization, Cusick's conjecture, and density zero**: block-profile bijection $w = 1^{a_0} 0 1^{a_1} 0 \cdots 0 1^{a_k}$, the saturation characterization `wordMeasure_real_Ici_zero_eq_half_iff_isSaturated` and `deconvMeasure_real_Ici_zero_eq_half_iff`, binary-expansion form `isSaturated_iff_binaryBlockProfile`, Cheng's lower bound `not_isSaturated_lower_bound` extended to all non-saturated words, unconditional Cusick's conjecture (`half_lt_digitDiffMeasure_real_Ici_zero`, `half_lt_setAsymptoticDensity_binDigitSum_le`), exact binomial enumeration $E(\ell) = \sum_{k \ge 0} \binom{\ell - k(k+1)}{k}$, periodic shortest saturated word $1^k (0 1^k)^k$, Chebyshev tail bound, and zero asymptotic density `hasAsymptoticDensity_deconvMeasure_eq_half` of $\{t \in \mathbb{N} : P_t(\mathbb{N}) = \tfrac12\}$.

## Module Mapping

| Paper Section | Lean Module | Key Declarations |
| --- | --- | --- |
| Preliminaries (`\S 2.1–2.2`, `\S 2.5`) | `Papers/arxiv_2608_24948/WordsAndSubwords.lean` | `binDigitSum`, `oddCode`, `oddCodeEquiv`, `wordBalance`, `wordCompl`, `insertDigit`, `subwords`, `levelSet`, `defect` |
| Measures & Trees (`\S 2.3–2.4`) | `Papers/arxiv_2608_24948/MeasuresAndTrees.lean` | `shiftMeasure`, `phiMeasure`, `deconvMeasure`, `wordMeasure`, `growthTree`, `walk`, `treeStoppingTime`, `treeLaw_growthTree` |
| Stopped Walk & Nodes (`\S 3–4`) | `Papers/arxiv_2608_24948/RunningMassAndNodes.lean` | `stoppedWalk`, `killedOcc`, `nodeLanguage_growthTree`, `wordMeasure_real_Ici_zero_eq_half_add_tsum_defect`, `wordMeasure_reverse_real_Ici_zero`, `wordMeasure_eq_sum_leafLanguage` |
| Block Profiles & Counting (`\S 1, \S 6`) | `Papers/arxiv_2608_24948/BlockProfile.lean` | `blockProfile`, `ofBlockProfile`, `IsSaturated`, `shortestSaturatedWord`, `shortestSaturatedWord_eq_periodic`, `sublist_of_isSaturated`, `exists_deficient_subword_of_not_isSaturated`, `saturatedCount_eq_tsum`, `saturatedCount_mul_le` |
| Sum-of-Digits Measures (`\S 1, \S 2.3`) | `Papers/arxiv_2608_24948/SumOfDigitsMeasures.lean` | `unitDiffMeasure`, `digitDiffMeasure`, `digitDiffMeasure_eq_conv_deconvMeasure`, `integral_coe_digitDiffMeasure`, `hasAsymptoticDensity_binDigitSum_sub`, `hasAsymptoticDensity_binDigitSum_le`, `deconvMeasure_Ici_binDigitSum`, `digitDiffMeasure_oddCode_Ici_zero_eq` |
| Main Results (`\S 1, \S 5–6`) | `Papers/arxiv_2608_24948/MainTheorems.lean` | `wordMeasure_wordCompl_real_Ici_zero`, `marked_count_int`, `killedOcc_le_of_nonneg`, `wordMeasure_real_Ici_zero_eq_half_iff_insertDigit`, `half_add_tsum_ceil_deficientCount_le_wordMeasure`, `not_isSaturated_lower_bound`, `wordMeasure_real_Ici_zero_eq_half_iff_isSaturated`, `deconvMeasure_real_Ici_zero_eq_half_iff`, `half_lt_digitDiffMeasure_real_Ici_zero`, `hasAsymptoticDensity_deconvMeasure_eq_half`, `deconvMeasure_951_real_Ici_zero` |
| Package Umbrella | `Papers/arxiv_2608_24948.lean` | Re-exports all six submodules under `Papers.arxiv_2608_24948` |

## Verification

Build and check the full formalization with:

```bash
lake build
lake exe runLinter --no-build
lake exe axioms --module Papers.arxiv_2608_24948
```
