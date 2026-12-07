# Equivalence of Sofic $p$-Metric Mean Dimensions and a Tame-Metric Variational Formula

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Equivalence of Sofic $p$-Metric Mean Dimensions and a Tame-Metric Variational Formula* by Xianqiang Li and Zhuowei Liu (`arXiv:2607.21376v1`), proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Equivalence of Sofic $p$-Metric Mean Dimensions and a Tame-Metric Variational Formula*
- **Author(s)**: Xianqiang Li, Zhuowei Liu
- **Copyright**: Copyright © 2026 Xianqiang Li, Zhuowei Liu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2607.21376v1 (`arXiv:2607.21376v1`, submitted 2026-07-23); arXiv math.DS (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every definition, lemma, proposition, theorem, corollary, and example in `main.tex`—including the external microstate containment input from Hayes (2017, Lemma 2.14)—is formalized and proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Module Map

- [`Papers/arxiv_2607_21376/Defs.lean`](Papers/arxiv_2607_21376/Defs.lean): extended logarithm of open spanning numbers (`logOpenSpanNumber`), finite-window microstate sets (`soficMicrostateSet`), dynamically generating continuous pseudometrics (`IsDynamicallyGenerating`), scale-dependent sofic $p$-entropy (`soficScaleEntropy`), lower and upper fixed-metric sofic $p$-metric mean dimensions (`lowerSoficMetricMeanDim`, `upperSoficMetricMeanDim`), and invariant sofic $p$-metric mean dimension (`soficMetricMeanDim`).
- [`Papers/arxiv_2607_21376/ScaleChange.lean`](Papers/arxiv_2607_21376/ScaleChange.lean): logarithmic scale-change inequalities for `liminf` and `limsup` under power-law rescaling $r = c t^\alpha$ with additive vanishing error (`liminf_div_log_inv_le_of_eventually_le`, `limsup_div_log_inv_le_of_eventually_le`).
- [`Papers/arxiv_2607_21376/HayesContainment.lean`](Papers/arxiv_2607_21376/HayesContainment.lean): proof of Hayes's microstate containment lemma (`hayes_microstate_containment`), metric independence of the empty-model alternative (`hasEmptySoficModels_iff_of_isDynamicallyGenerating`), global empty-model dichotomy, monotonicity under pointwise pseudometric domination (`lowerSoficMetricMeanDim_le_of_dist_le`, `upperSoficMetricMeanDim_le_of_dist_le`), and compatible-metric infimum equivalence (`soficMetricMeanDim_eq_iInf_compatible_metric`).
- [`Papers/arxiv_2607_21376/Comparison.lean`](Papers/arxiv_2607_21376/Comparison.lean): sparse-coordinate scale-entropy inequality (`soficScaleEntropy_top_le_one_add`), fixed-metric equality across $1 \le p \le \infty$ for compatible tame metrics (`lowerSoficMetricMeanDim_eq_of_hasTameCoveringGrowth`, `upperSoficMetricMeanDim_eq_of_hasTameCoveringGrowth`), quantitative $(1 + \beta(X, \rho))$ endpoint comparison (`lowerSoficMetricMeanDim_quantitative_comparison`, `upperSoficMetricMeanDim_quantitative_comparison`), and prescribed-exponent Cantor-cube realization (`cantor_prescribed_beta_quantitative_comparison`).
- [`Papers/arxiv_2607_21376/Variational.lean`](Papers/arxiv_2607_21376/Variational.lean): tame-metric variational formula (`soficMetricMeanDim_eq_top`, `tameMetric_variational_formula`), resolution of Hayes's question (`answer_hayes_question`), cofinality of Hilbert-cube metrics (`exists_isHilbertCubeMetric_le`), Hilbert-cube variational formula (`hilbertCube_variational_formula`), simultaneous near-minimizers (`exists_simultaneous_near_minimizer_hilbertCube`, `exists_simultaneous_bot_hilbertCube`), the full-shift example (`fullShift_soficMetricMeanDim_eq`), and empty-space sharpness counterexamples (`empty_hilbertCube_not_hasTameCoveringGrowth`, `empty_not_exists_isTameCompatibleMetric`, `empty_soficMetricMeanDim_ne_tameMetric_iInf`).

## Paper-to-Lean Correspondence

| Paper reference (`main.tex`) | Lean declaration(s) |
|:--- |:--- |
| Definitions 2.1–2.5 | `logOpenSpanNumber`, `soficMicrostateSet`, `IsDynamicallyGenerating`, `soficScaleEntropy`, `lowerSoficMetricMeanDim`, `upperSoficMetricMeanDim`, `soficMetricMeanDim` |
| Remark 2.6 (`rem:compatible`) | `soficMetricMeanDim_eq_iInf_compatible_metric` |
| Lemma 2.7 (`lem:hayes-input`) | `hayes_microstate_containment` |
| Lemma 2.8 (`lem:empty-independent`) | `HasEmptySoficModels`, `hasEmptySoficModels_iff_of_isDynamicallyGenerating` |
| Remark 2.9 (`rem:empty-models`) | `soficScaleEntropy_eq_bot_of_hasEmptySoficModels`, `soficMetricMeanDim_eq_bot_of_hasEmptySoficModels`, `zero_le_soficScaleEntropy_of_not_hasEmptySoficModels`, `zero_le_soficMetricMeanDim_of_not_hasEmptySoficModels` |
| Lemma 2.10 (`lem:scale-change`) | `liminf_div_log_inv_le_of_eventually_le`, `limsup_div_log_inv_le_of_eventually_le` |
| Proposition 3.1 (`prop:monotone`) | `lowerSoficMetricMeanDim_le_of_dist_le`, `upperSoficMetricMeanDim_le_of_dist_le` |
| Definition 3.2 & Lemma 3.3 (`lem:tame-minorant`) | `IsTameCompatibleMetric`, `exists_isTameCompatibleMetric_le` |
| Lemma 3.4 (`lem:sparse`) | `Metric.openSpanNumber_lpAvg_top_le_sparse` |
| Proposition 3.5 (`prop:tame-equality`) | `lowerSoficMetricMeanDim_eq_of_hasTameCoveringGrowth`, `upperSoficMetricMeanDim_eq_of_hasTameCoveringGrowth` |
| Definition 3.6 & Lemma 3.7 (`lem:beta-properties`) | `Metric.coveringGrowthExponent`, `Metric.tendsto_rpow_mul_log_openSpanNumber_of_gt_coveringGrowthExponent`, `Metric.coveringGrowthExponent_eq_zero_iff_hasTameCoveringGrowth` |
| Proposition 3.8 (`prop:quantitative-comparison`) | `lowerSoficMetricMeanDim_quantitative_comparison`, `upperSoficMetricMeanDim_quantitative_comparison` |
| Example 3.10 (`ex:prescribed-beta`) | `cantor_prescribed_beta_quantitative_comparison` |
| Theorem 1.1 (`thm:strengthened`) | `soficMetricMeanDim_eq_top`, `tameMetric_variational_formula` |
| Corollary 4.1 (`thm:main`) | `answer_hayes_question` |
| Lemma 5.1 (`lem:hilbert-cofinal`) | `IsHilbertCubeMetric`, `IsHilbertCubeMetric.hasTameCoveringGrowth`, `exists_isHilbertCubeMetric_le` |
| Theorem 5.2 (`thm:hilbert-formula`) | `hilbertCube_variational_formula` |
| Corollary 5.3 (`cor:simultaneous-near-minimizers`) | `exists_simultaneous_near_minimizer_hilbertCube`, `exists_simultaneous_bot_hilbertCube` |
| Example 5.4 (`ex:full-shift`) | `fullShiftHilbertCubeMetricSpace`, `fullShiftHilbertCubeMetricSpace_isHilbertCubeMetric`, `fullShift_soficMetricMeanDim_eq` |

## Formalization Notes

- **Explicit nonemptiness condition (`[Nonempty X]`) for tame-covering statements**: Under the paper's convention $\mathrm{S}_\varepsilon(\varnothing, \rho) = 0$ and $\log 0 = -\infty$ (`main.tex:127`), no metric on $X = \varnothing$ satisfies the tame-growth limit $\lim_{\varepsilon \downarrow 0} \varepsilon^a \log \mathrm{S}_\varepsilon(X, \rho) = 0$ (`main.tex:355-362`), so $\mathcal{T}(\varnothing) = \varnothing$; moreover, the proofs of Lemma 3.3 (`main.tex:381`) and Lemma 5.1 (`main.tex:847`) explicitly select a dense sequence $(x_n)_{n \ge 1}$ in $X$, and on $X = \varnothing$ one has $D_\Sigma(\varnothing, \Gamma) = -\infty$ whereas $\inf_{\rho \in \mathcal{T}(\varnothing)} \underline{\mathrm{mdim}}_{\Sigma, q}(\varnothing, \rho) = +\infty$. Accordingly, `[Nonempty X]` is explicitly required on `IsHilbertCubeMetric.hasTameCoveringGrowth` (Lemma 5.1, first assertion, `main.tex:827-832`), `IsHilbertCubeMetric.isTameCompatibleMetric`, `exists_isTameCompatibleMetric_le` (Lemma 3.3, `main.tex:366-372`), and `tameMetric_variational_formula` (Theorem 1.1, Equation (1.2), `main.tex:92-113`), with sharpness witnessed on `Empty` by `empty_hilbertCube_not_hasTameCoveringGrowth`, `empty_not_exists_isTameCompatibleMetric`, and `empty_soficMetricMeanDim_ne_tameMetric_iInf`. All remaining results—including `soficMetricMeanDim_eq_top` (Theorem 1.1, Equation (1.1)), `answer_hayes_question` (Corollary 4.1), `exists_isHilbertCubeMetric_le` (Lemma 5.1, second assertion), `hilbertCube_variational_formula` (Theorem 5.2), `exists_simultaneous_near_minimizer_hilbertCube` (Corollary 5.3, Part 1), and `exists_simultaneous_bot_hilbertCube` (Corollary 5.3, Part 2)—are proved without `[Nonempty X]`.
- **Self-contained external input**: Hayes's microstate containment lemma (Lemma 2.7 / Hayes 2017, Lemma 2.14) and the compatible-metric infimum reduction (Remark 2.6) are proved from scratch rather than assumed as axioms.
