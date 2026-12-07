# Optimal bounds for the ratio of differences of quadratic, arithmetic, and harmonic means (`arXiv:2607.24123`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The notes below record two minor formula discrepancies identified in the compiled LaTeX source `sn-article.tex` (`arXiv:2607.24123v1`, submitted 27 July 2026) during formalization, together with compiling Lean counterexamples and amended statements in `Papers.arxiv_2607_24123`. Neither discrepancy affects the truth of the main results (Theorem 1.1 and Lemmas 2.1–2.3).

### 1. Value of the Piecewise Auxiliary Function $f$ at $(1/n, \dots, 1/n)$

- **Source location**: `sn-article.tex`, Section 3, lines 306–313 (`arXiv:2607.24123v1`, submitted 27 July 2026).
- **Note**: On the unit simplex $\mathbb{D} = \{(x_1, \dots, x_n) : x_i \ge 0,\ \sum_{i=1}^n x_i = 1\}$, the preprint defines
  $$f(x_1, \dots, x_n) = \begin{cases} \frac{2}{3}, & \text{if } x_i = \frac{1}{n}\ (i = 1, \dots, n), \\ \frac{Q_n - \frac{1}{n}}{H_n - \frac{1}{n}}, & \text{otherwise}, \end{cases}$$
  and states that $f$ is continuous at $(1/n, \dots, 1/n)$ by Eq. (2.1). However, on $\mathbb{D} \setminus \{(1/n, \dots, 1/n)\}$ we have $A_n = 1/n$ and
  $$\frac{A_n - H_n}{Q_n - H_n} = \frac{1}{1 - f(x)},$$
  with $Q_n > 1/n > H_n$ so $f(x) < 0$. Passing to the limit $(x_1, \dots, x_n) \to (1/n, \dots, 1/n)$ where $(A_n - H_n)/(Q_n - H_n) \to 2/3$ gives
  $$\frac{1}{1 - L} = \frac{2}{3} \iff L = -\frac{1}{2},$$
  rather than $2/3$. Setting $f(1/n, \dots, 1/n) = 2/3$ produces a jump discontinuity at the center.
- **Lean counterexample**: `Papers.arxiv_2607_24123.paperAuxF_not_continuousOn_three` (in [`MainTheorem.lean`](Papers/arxiv_2607_24123/MainTheorem.lean)) proves
  `¬ ContinuousOn (paperAuxF (n := 3)) (unitSimplex 3)`
  by approaching $(1/3, 1/3, 1/3)$ along the segment $(1 - t)(1/3, 1/3, 1/3) + t(1, 0, 0) \in \mathbb{D}$ for $t \in (0, 1)$, where `paperAuxF` stays strictly negative while `paperAuxF (fun _ ↦ 1 / 3) = 2 / 3`.
- **Formalized statement**: `Papers.arxiv_2607_24123.repairedAuxF` (in [`SimplexAndBoundary.lean`](Papers/arxiv_2607_24123/SimplexAndBoundary.lean)) assigns `-(1 / 2)` at $(1/n, \dots, 1/n)$, and `Papers.arxiv_2607_24123.continuousOn_repairedAuxF` proves that `repairedAuxF` is continuous and strictly negative on `unitSimplex n` for all $n \ge 2$.

### 2. Displayed Formula for $h''(x)$ in the One-Dimensional Reduction

- **Source location**: `sn-article.tex`, Section 3, line 365 (`arXiv:2607.24123v1`, submitted 27 July 2026).
- **Note**: For $n \ge 3$ and $x \in (0, 1/(n-1))$, differentiating
  $$h(x) = \frac{n x (1 - (n-1)x)}{n - 1 - n(n-2)x}$$
  twice yields
  $$h''(x) = \frac{-2(n-1)\, h(x)}{x (n - 1 - n(n-2)x)^2 (1 - (n-1)x)},$$
  whereas line 365 displays
  $$\frac{-2 h(x)}{x (n - 1 - (n-2)x)^2 (1 - (n-1)x)},$$
  omitting the factor $n - 1$ in the numerator and the factor $n$ before $(n-2)x$ in the denominator. The qualitative conclusions used in the proof—namely $h''(x) < 0$ and strict monotonicity of $q'(x)/h'(x)$ on $(0, 1/(n-1))$—remain valid.
- **Lean counterexample**: `Papers.arxiv_2607_24123.secondDeriv_profileHarm_three_one_third_discrepancy` (in [`MainTheorem.lean`](Papers/arxiv_2607_24123/MainTheorem.lean)) evaluates both expressions at $n = 3$ and $x = 1/3 \in (0, 1/2)$, proving
  `deriv (deriv (profileHarm 3)) (1 / 3) = -12` while `paperHarmSecondDerivExpr 3 (1 / 3) = -54 / 25`.
- **Formalized statement**: `Papers.arxiv_2607_24123.secondDeriv_profileHarm` (in [`MonotoneProfile.lean`](Papers/arxiv_2607_24123/MonotoneProfile.lean)) establishes the exact formula
  $$\frac{d^2}{dx^2} h(x) = \frac{-2(n-1)\, h(x)}{x (n - 1 - n(n-2)x)^2 (1 - (n-1)x)}$$
  for all $n \ge 3$ and $x \in (0, 1/(n-1))$.

## Source & Attribution

- **Title**: *Optimal bounds for the ratio of differences of quadratic, arithmetic, and harmonic means*
- **Author(s)**: Yagub N. Aliyev, Narmin N. Aliyeva, Zamina E. Guliyeva (equal contribution as listed in `sn-article.tex`; listed as Zamina E. Guliyeva, Narmin N. Aliyeva, Yagub N. Aliyev in arXiv metadata)
- **Copyright**: Copyright © 2026 Yagub N. Aliyev, Narmin N. Aliyeva, Zamina E. Guliyeva (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2607.24123 (`arXiv:2607.24123v1`, submitted 27 July 2026); arXiv `math.CA` (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This Lean 4 formalization covers the definitions, lemmas, main theorem, special cases, and remark of `arXiv:2607.24123` (`sn-article.tex`), proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **Sharp bounds and equality characterizations (Theorem 1.1)**: For every integer $n \ge 3$ and real constants $C_1, C_2$, the double inequality
  $$C_1 \le \frac{A_n - H_n}{Q_n - H_n} \le C_2$$
  holds for all non-constant tuples $(x_1, \dots, x_n)$ of nonnegative real numbers if and only if
  $$C_1 \le \frac{1}{\sqrt{n}} \quad \text{and} \quad C_2 \ge \sqrt{\frac{n - 1}{n}},$$
  formalized in quotient form (`optimal_meanDiffRatio_bounds_iff`), cleared-denominator form across all nonnegative tuples including constant tuples (`cleared_meanDiffRatio_bounds_iff`), and continuously extended form across all nonzero nonnegative tuples (`extended_meanDiffRatio_bounds_iff`). Equality on the left holds if and only if $C_1 = 1/\sqrt{n}$ and all $x_i$ vanish except one strictly positive coordinate (`left_eq_optimal_meanDiffRatio_iff`); equality on the right holds if and only if $C_2 = \sqrt{(n-1)/n}$ and all $x_i$ equal a common positive constant except one coordinate equal to zero (`right_eq_optimal_meanDiffRatio_iff`).
- **Mitev's small-$n$ cases**: Specializations to $n = 3, 4, 5$ (`mitev_three_optimal_bounds_iff`, `mitev_four_optimal_bounds_iff`, `mitev_five_optimal_bounds_iff`).
- **Diagonal limit (Lemma 2.1 / Eq. (2.1))**: Convergence $(A_n - H_n)/(Q_n - H_n) \to 2/3$ as $(x_1, \dots, x_n) \to (x, \dots, x)$ ($x > 0$, $n \ge 2$) along non-constant tuples (`tendsto_meanDiffRatio_const`).
- **Three-variable Cauchy–Maclaurin optimization (Lemma 2.2)**: Strict decrease of $x^2 + y^2 + z^2$ in the middle coordinate $y$ along the intersection of $x + y + z = \beta$ and $1/x + 1/y + 1/z = \alpha$, with extrema at $x = y < z$ and $x < y = z$ (`three_var_sum_sq_strictAnti`, `three_var_sum_sq_max_min`).
- **Monotone l'Hôpital profile analysis (Lemma 2.3 & Section 3)**: Strict monotonicity of $(q(x) - 1/n)/(h(x) - 1/n)$ on $[0, 1/(n-1)]$ (`strictMonoOn_profileAuxRatio`).
- **Power-mean candidate constants (Remark 1)**: Evaluation of $(A_n - H_n)/(P_\alpha - H_n)$ for $\alpha > 1$ at the single-nonzero and single-zero boundary configurations (`powerMean_diffRatio_single_nonzero`, `powerMean_diffRatio_single_zero`).

Two minor typographical discrepancies in Section 3 of `sn-article.tex` (the value of the piecewise auxiliary function $f$ at $(1/n, \dots, 1/n)$, and missing factors in the displayed formula for $h''(x)$) are documented with compiling counterexamples and amended statements in `## Formalization Notes`.

## Module Structure

| Module | Paper Section | Key Declarations |
|:--- |:--- |:--- |
| [`Papers/arxiv_2607_24123.lean`](Papers/arxiv_2607_24123/) | Umbrella export | Re-exports all paper modules under `Papers.arxiv_2607_24123` |
| [`MeansAndLimit.lean`](Papers/arxiv_2607_24123/MeansAndLimit.lean) | Section 1, Lemma 2.1, Remark 1 | `harmonicMean`, `arithmeticMean`, `quadraticMean`, `powerMean`, `meanDiffRatio`, `harmonicMean_lt_arithmeticMean_of_ne`, `arithmeticMean_lt_quadraticMean_of_ne`, `tendsto_meanDiffRatio_const` |
| [`ThreeVarOptimization.lean`](Papers/arxiv_2607_24123/ThreeVarOptimization.lean) | Section 2, Lemma 2.2 | `threeVarKappa`, `threeVarKappaStar`, `threeVarProfile`, `strictAntiOn_threeVarProfile`, `three_var_sum_sq_strictAnti`, `three_var_sum_sq_max_min`, `exists_three_var_eq_pair_gt_strict`, `exists_three_var_eq_pair_lt_strict` |
| [`MonotoneProfile.lean`](Papers/arxiv_2607_24123/MonotoneProfile.lean) | Section 2, Lemma 2.3; Section 3 | `tupleProfile`, `profileQuad`, `profileHarm`, `profileAuxRatio`, `deriv_profileQuad`, `deriv_profileHarm`, `secondDeriv_profileHarm`, `strictMonoOn_profileAuxRatio`, `meanDiffRatio_tupleProfile_bounds` |
| [`SimplexAndBoundary.lean`](Papers/arxiv_2607_24123/SimplexAndBoundary.lean) | Section 3 | `unitSimplex`, `isCompact_unitSimplex`, `paperAuxF`, `repairedAuxF`, `continuousOn_repairedAuxF`, `boundary_case_bounds`, `boundary_case_left_eq_iff`, `boundary_case_right_eq_iff`, `exists_twoValue_sandwich` |
| [`MainTheorem.lean`](Papers/arxiv_2607_24123/MainTheorem.lean) | Section 1 (Theorem 1.1), Section 3 | `interior_case_strict_bounds`, `meanDiffRatio_bounds`, `meanDiffRatio_left_eq_iff`, `meanDiffRatio_right_eq_iff`, `optimal_meanDiffRatio_bounds_iff`, `cleared_meanDiffRatio_bounds_iff`, `extended_meanDiffRatio_bounds_iff`, `mitev_three_optimal_bounds_iff`, `mitev_four_optimal_bounds_iff`, `mitev_five_optimal_bounds_iff` |
