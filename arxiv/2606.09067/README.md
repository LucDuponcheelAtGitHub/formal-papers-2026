# On the Constant and Extremal Function for Weighted Hardy Inequality in $L_p$ (`arXiv:2606.09067`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete, `sorry`-free Lean 4 formalization of Ivan Gadjev, *On the Constant and Extremal Function for Weighted Hardy Inequality in $L_p$* (`arXiv:2606.09067`), proved entirely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) inside `namespace Papers.arxiv_2606_09067`.

## Source & Attribution

- **Title**: *On the Constant and Extremal Function for Weighted Hardy Inequality in $L_p$*
- **Author(s)**: Ivan Gadjev
- **Copyright**: Copyright © 2026 Ivan Gadjev (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2606.09067 (`arXiv:2606.09067v1`); arXiv math.CA (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

For $1 < p < \infty$, $\epsilon < p - 1$, and $0 < a < b < \infty$, the paper studies the sharp constant $d(a, b, p, \epsilon)$ in the weighted Hardy inequality on $(a, b)$:

$$\int_a^b \left(\frac{1}{x}\int_a^x f(t)\,dt\right)^p x^\epsilon\,dx \le d(a, b, p, \epsilon) \int_a^b f(x)^p x^\epsilon\,dx, \qquad f(x) \ge 0.$$

Every definition, auxiliary lemma, theorem, remark, and corollary in the compiled LaTeX source (`Weighted-Hardy-Lp-final.tex`) is formalized and proved unconditionally under standard Lean axioms:

- **Theorem 1.1**: For $p = 2$ and $\epsilon = 0$, $d(a, b, 2, 0) = \frac{4}{1 + 4\alpha^2}$ where $\alpha \in \left(\frac{\pi}{2\ln(b/a)}, \frac{\pi}{\ln(b/a)}\right)$ is the unique root of $\tan(\alpha\ln(b/a)) + 2\alpha = 0$, the inequality holds for all $f \in L^2(a, b)$ without sign restriction, and equality is attained by $f_{a,b}(x) = x^{-1/2}(2\alpha\cos(\alpha\ln\frac{x}{a}) + \sin(\alpha\ln\frac{x}{a}))$.
- **Remark 1.1 & Upper Bound**: For all $2 \le p < \infty$, $\epsilon < p - 1$, and **every** $0 < a < b < \infty$,
  $$d(a, b, p, \epsilon) \le \left(\frac{p}{p - 1 - \epsilon}\right)^p \left(1 + \frac{c_2(p, \epsilon)}{\ln^2(b/a)}\right)^{-1}.$$
- **Theorem 1.2 & Remark 1.3**: For $2 \le p < \infty$, $\epsilon < p - 1$, and $0 < a < b < \infty$ with $b/a > b_0 = \exp\left(\frac{\sqrt{2}\pi p(p-1)}{p - 1 - \epsilon}\right)$,
  $$\left(\frac{p}{p - 1 - \epsilon}\right)^p \left(1 + \frac{c_1(p, \epsilon)}{\ln^2(b/a)}\right)^{-1} \le d(a, b, p, \epsilon) \le \left(\frac{p}{p - 1 - \epsilon}\right)^p \left(1 + \frac{c_2(p, \epsilon)}{\ln^2(b/a)}\right)^{-1},$$
  with explicit constants $c_1(p, \epsilon) > 0$ and $c_2(p, \epsilon) > 0$, and the explicit almost-extremal function $f^*(x)$ satisfies the matching lower bound.
- **Corollary 1.4**: Under the same hypotheses,
  $$\left(\frac{p}{p - 1 - \epsilon}\right)^p - \frac{C_1(p, \epsilon)}{\ln^2(b/a)} \le d(a, b, p, \epsilon) \le \left(\frac{p}{p - 1 - \epsilon}\right)^p - \frac{C_2(p, \epsilon)}{\ln^2(b/a)}$$
  with explicit positive constants $C_1(p, \epsilon)$ and $C_2(p, \epsilon)$.

## Module Map

- [`Papers/arxiv_2606_09067.lean`](Papers/arxiv_2606_09067/): Root export module importing all five implementation modules.
- [`Papers/arxiv_2606_09067/Defs.lean`](Papers/arxiv_2606_09067/Defs.lean): Definitions of `hardyAvg`, `hardyLHS`, `hardyRHS`, `IsAdmissibleHardy`, `hardyBestConst`, `betaParam`, `thresholdRatio`, `IsEigenFreq`, `exists_unique_eigenFreq`, `eigenFreq`, `extremalFun`, `extremalFunL2`, `lowerRateConst`, `upperAngle`, `upperRateConst`, `corLowerConst`, `corUpperConst`, `etaParam`, and `upperTestFun`.
- [`Papers/arxiv_2606_09067/IntegralReduction.lean`](Papers/arxiv_2606_09067/IntegralReduction.lean): Change-of-variables scaling identities (`isAdmissibleHardy_scaled_iff`, `hardyLHS_scaled`, `hardyRHS_scaled`, `hardyBestConst_eq_one_div`), upper-bound kernel reduction (`upperKernelStar`, `upperKernel`, `hardyLHS_le_of_upperKernel_bound`, `hardyBestConst_le_of_upperKernel_bound`), Remark 2.1 (`upperKernel_rpow_le_beta_rpow`, `hardyBestConst_nonneg`, `hardyBestConst_le_beta_rpow`, `hardyLHS_le_hardyBestConst`), and lower-bound kernel reduction (`hardyLHS_ge_of_lowerKernel_bound`, `hardyBestConst_ge_of_lowerKernel_bound`).
- [`Papers/arxiv_2606_09067/UpperBound.lean`](Papers/arxiv_2606_09067/UpperBound.lean): Convexity inequalities (`rpow_one_add_lt_div`, `rpow_one_add_le_div`), properties of `upperTestFun` (`upperTestFun_pos`, `upperTestFun_pos_of_two_le`, `upperTestFun_continuousOn`, `integral_upperTestFun_rpow_q`, `integral_upperTestFun_rpow_q_lt`, `hasDerivAt_weighted_upperTestFun`, `hasDerivAt_weighted_upperTestFun_of_two_lt`), `lemma_2_1`, `lemma_2_1_of_two_le`, and `upperKernel_upperTestFun_le`.
- [`Papers/arxiv_2606_09067/LowerBound.lean`](Papers/arxiv_2606_09067/LowerBound.lean): Admissibility and exact formulas for `extremalFun` (`extremalFun_pos`, `extremalFun_right_eq_zero`, `isAdmissibleHardy_extremalFun`, `hardyRHS_extremalFun_pos`, `integral_extremalFun`, `hasDerivAt_weighted_extremalFun`), `lemma_3_2`, and `lowerKernel_extremalFun_ge`.
- [`Papers/arxiv_2606_09067/MainResults.lean`](Papers/arxiv_2606_09067/MainResults.lean): `theorem_1_1_ineq`, `theorem_1_1_eq_extremal`, `theorem_1_1_bestConst`, `theorem_1_1`, `hardyBestConst_le_upperRate`, `extremalFun_almost_extremal`, `hardyBestConst_ge_lowerRate`, `theorem_1_2_explicit`, `theorem_1_2`, `corollary_1_4`, `corollary_1_4_rate`, and `theorem_1_2_nonvacuous_example`.
