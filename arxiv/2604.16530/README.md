# A Nonlinear Deficiency Identity for the Riemann Zeta Function with Optimal Approximation Rates

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Meisam Mohammady, *"A Nonlinear Deficiency Identity for the Riemann Zeta Function with Optimal Approximation Rates"* (`arXiv:2604.16530v3`).

## Formalization Notes

All items below refer to the compiled LaTeX source of Meisam Mohammady, *"A Nonlinear Deficiency Identity for the Riemann Zeta Function with Optimal Approximation Rates"*, `arXiv:2604.16530v3` (`main.tex`).

### 1. Universal Base `p = 2` Convergence Rate on `2 < q < 3`

- **Source location**: `main.tex`, Section 3.2, lines 503–508.
- **Note**: The text states that choosing $p = 2$ yields $B_n^{(2,q)} - \zeta(q) = O(n^{-2})$ for real $q > 2$. Under Theorem 3.4 (`thm:rate`, lines 425–433), the convergence exponent for $p = 2$ and $q > 2$ is $\min(2p - 2, q - 1) = \min(2, q - 1)$. When $2 < q < 3$, we have $1 < q - 1 < 2$, so the direct target truncation tail $t_n^{(q)} = \zeta(q) - T_n^{(q)} \sim \frac{1}{(q - 1)n^{q - 1}}$ decays strictly more slowly than $n^{-2}$, and $B_n^{(2,q)} - \zeta(q) = O(n^{-2})$ does not hold. (For integer targets $q \in \mathbb{Z}$ with $q > 2$, $q \ge 3$ holds automatically.)
- **Counterexample**: `Papers.arxiv_2604_16530.not_universal_base_two_isBigO_five_halves` (at $q = 5/2 \in (2, 3)$) and `Papers.arxiv_2604_16530.not_universal_base_two_isBigO_of_lt_three` (for every $2 < q < 3$) in `Papers/arxiv-2604.16530/Errata.lean`.
- **Formalized statement**: `Papers.arxiv_2604_16530.universal_base_two_isBigO` in `Papers/arxiv-2604.16530/Asymptotics.lean` proves $B_n^{(2,q)} - \zeta(q) = O(n^{-2})$ for all $q \ge 3$ (covering all integer targets $q = 3, 4, 5, \dots$), while `Papers.arxiv_2604_16530.correctedDeficiencyEstimator_isBigO` gives the general rate $O(n^{-\min(2p - 2, q - 1)})$ for all $1 < p < q$.

### 2. Shifted Integral Comparison Limits in Appendix A.1

- **Source location**: `main.tex`, Appendix A.1, proof of Lemma A.1 (`lem:tail`), line 614.
- **Note**: In the proof of `lem:tail`, the integral comparison is written with limits shifted by $1$, namely $\int_n^\infty x^{-p}\,dx \le t_n^{(p)} \le \int_{n-1}^\infty x^{-p}\,dx$, whereas Section 3.2 (lines 382–385) gives the exact limits $\int_{n+1}^\infty x^{-p}\,dx \le t_n^{(p)} \le \int_n^\infty x^{-p}\,dx$. At $n = 1$, $\int_0^\infty x^{-p}\,dx$ diverges for $p > 1$, and for every $n \ge 1$ the unshifted lower bound $\int_n^\infty x^{-p}\,dx = \frac{1}{(p - 1)n^{p - 1}}$ strictly exceeds $t_n^{(p)}$. The statement of `lem:tail` itself remains true.
- **Counterexample**: `Papers.arxiv_2604_16530.not_appendix_tail_lower_bound` in `Papers/arxiv-2604.16530/Errata.lean` establishes integrability of $x \mapsto x^{-2}$ on $(2, \infty)$ and shows $\int_2^\infty x^{-2}\,dx = \frac{1}{2} > \frac{\pi^2}{6} - \frac{5}{4} = t_2^{(2)}$.
- **Formalized statement**: `Papers.arxiv_2604_16530.zetaTail_integral_bounds`, `Papers.arxiv_2604_16530.zetaTail_bounds`, and `Papers.arxiv_2604_16530.zetaTail_asymptotic` in `Papers/arxiv-2604.16530/Asymptotics.lean` establish the exact improper integral comparison bounds and the asymptotic expansion $t_n^{(p)} = \frac{1}{(p - 1)n^{p - 1}} + O(n^{-p})$ for all $p > 1$ and $n \ge 1$.

### 3. Algebraic Equation and `(2, 3)` Range in Appendix C

- **Source location**: `main.tex`, Appendix C, Proposition C.1 (`prop:optimal`), lines 715–732.
- **Note**: Proposition C.1 states for $q > 2$ that $\min(2p - 2, q - 1)$ is maximized at $p = q - 1$, and its proof writes that $2p - 2 = q - 1$ *"yields $p = q - 1$."* Solving $2p - 2 = q - 1$ gives the balancing threshold $p_* = \frac{q + 1}{2}$ (as stated in Theorem 3.5, line 484). At $p = q - 1$, one has $q - 1 \ge \frac{q + 1}{2}$ (equivalently $2(q - 1) - 2 \ge q - 1$) if and only if $q \ge 3$; when $2 < q < 3$, $q - 1 \in (1, q)$ gives $r(q - 1) = 2q - 4 < q - 1 = r(p_*)$.
- **Counterexamples**: `Papers.arxiv_2604_16530.not_appendix_optimal_eq` (at $q = 4$, showing $2(q - 1) - 2 = 4 \neq 3 = q - 1$), `Papers.arxiv_2604_16530.not_appendix_optimal_choice_of_lt_three` (for every $2 < q < 3$), and `Papers.arxiv_2604_16530.not_appendix_optimal_choice_lt_three` (at $q = 5/2 \in (2, 3)$, showing $r(3/2) = 1 < 3/2 = r(7/4)$) in `Papers/arxiv-2604.16530/Errata.lean`.
- **Formalized statement**: `Papers.arxiv_2604_16530.optimal_choice_sub_one` in `Papers/arxiv-2604.16530/OptimalityAndSpectral.lean` proves `prop:optimal` for all $q \ge 3$ directly from $2(q - 1) - 2 \ge q - 1$.

### 4. Domain Conditions in Lemma D.1 (`appendix_convex_increment`)

- **Source location**: `main.tex`, Appendix D, Lemma D.1 (`lem:convex`), lines 736–746.
- **Note**: Lemma D.1 states *"For $q > 2$, the function $f(x) = x^{q/p}$ is convex on $(0, \infty)$"* without restating the standing Section 3 assumption $1 < p < q$. Without $p < q$, convexity of $x^{q/p}$ fails (for example, when $p = 4$ and $q = 3$, giving $q/p = 3/4 < 1$), whereas $1 < p < q$ already guarantees $q/p > 1$ (as used in the proof of Lemma D.1) even when $1 < p < q \le 2$.
- **Formalized statement**: `Papers.arxiv_2604_16530.appendix_convex_increment` in `Papers/arxiv-2604-16530/ExactIdentity.lean` replaces the incomplete condition $q > 2$ with $1 < p$ and $p < q$, matching Section 3's standing assumptions and the proof's requirement $q/p > 1$.

## Source & Attribution

- **Title**: *A Nonlinear Deficiency Identity for the Riemann Zeta Function with Optimal Approximation Rates*
- **Author(s)**: Meisam Mohammady
- **Copyright**: Copyright © 2026 Meisam Mohammady (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2604.16530 (`arXiv:2604.16530v3`); arXiv math.GM (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview and Scope

This formalization covers all mathematical definitions, lemmas, propositions, and theorems in Sections 1–3 and Appendices A–E of `arXiv:2604.16530v3`, proved under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`):

- **Exact deficiency identity (Section 3.1)**: For real exponents $1 < p < q$, comparing the globally transformed partial sum $(S_n^{(p)})^{q/p}$ against the termwise sum $T_n^{(q)} = S_n^{(q)}$ defines the nonnegative, monotone increasing finite deficiency $D_n^{(p,q)} = (S_n^{(p)})^{q/p} - T_n^{(q)}$ with limit $D_\infty^{(p,q)} = \lim_{n \to \infty} D_n^{(p,q)}$ and exact representation
  $$\zeta(q) = \zeta(p)^{q/p} - D_\infty^{(p,q)}.$$
- **Bias-corrected approximation theory (Section 3.2, Appendices A–B)**: Removing the first-order base-tail bias from $A_n^{(p,q)} = \zeta(p)^{q/p} - D_n^{(p,q)}$ yields the estimator
  $$B_n^{(p,q)} = \zeta(p)^{q/p} - D_n^{(p,q)} - \frac{q}{p}\zeta(p)^{q/p - 1}\bigl(\zeta(p) - S_n^{(p)}\bigr),$$
  which satisfies the convergence law
  $$B_n^{(p,q)} - \zeta(q) = O\bigl(n^{-\min(2p - 2,\; q - 1)}\bigr).$$
- **Optimal base region (Section 3.2, Appendix C)**: For fixed $q > 2$, the maximal rate exponent $q - 1$ is attained for all $p \ge (q + 1)/2$, with balancing threshold $p_* = (q + 1)/2$ and explicit even-base choice $p = q - 1 = 2m$ for odd integer targets $q = 2m + 1$.
- **Spectral zeta extensions (Section 3.3, Appendix E)**: The nonlinear deficiency identity, bias-corrected convergence rate $O(n^{-\min(2(\alpha p - 1),\; \alpha q - 1)})$, and balancing threshold $p_* = (\alpha q + 1)/(2\alpha)$ extend to spectral zeta functions $\zeta_L(s) = \sum_{k=1}^\infty \lambda_k^{-s}$ for positive sequences $\lambda_k$ (including $\lambda_k \sim k^\alpha$ with $\alpha > 0$).

Section 4 and Appendix F of the preprint present numerical experiments and MATLAB plotting scripts; the mathematical convergence rates tested in Experiments I–VI are proved formally in `Asymptotics.lean` and `OptimalityAndSpectral.lean`. Three minor statement and proof discrepancies in the compiled text of `arXiv:2604.16530v3` are recorded in `## Formalization Notes` with formal counterexamples in `Errata.lean`.

## Module Structure

| Source Section (`arXiv:2604.16530v3`) | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Sections 1–2 (`background.tex`), Section 3.1–3.2 | `Papers/arxiv-2604.16530/Defs.lean` | `zetaReal`, `ofReal_zetaReal`, `zetaReal_two_mul_nat`, `zetaPartialSum`, `zetaTail`, `finiteDeficiency`, `infDeficiency`, `rawDeficiencyEstimator`, `correctedDeficiencyEstimator`, `deficiencyRateExponent`, `balancingBaseExponent` |
| Section 2.6, Section 3.1 (`thm:exact`), Appendix D (`lem:convex`) | `Papers/arxiv-2604.16530/ExactIdentity.lean` | `convexOn_rpow_Ici`, `rpow_add_ge_add_rpow`, `rpow_add_gt_add_rpow`, `sum_rpow_le_rpow_sum`, `finiteDeficiency_nonneg`, `finiteDeficiency_pos`, `finiteDeficiency_eq_sum_increments`, `monotone_finiteDeficiency`, `tendsto_finiteDeficiency_infDeficiency`, `exact_deficiency_identity`, `appendix_convex_increment` |
| Section 2.3, Section 3.2 (`lem:tail`, `thm:rate`), Appendices A–B (`lem:taylor`, `thm:general`) | `Papers/arxiv-2604.16530/Asymptotics.lean` | `zetaTail_integral_bounds`, `zetaTail_bounds`, `zetaTail_asymptotic`, `rpow_sub_taylor`, `zeta_rpow_sub_taylor`, `zetaReal_rpow_sub_partialSum_rpow_first_order`, `correctedDeficiencyEstimator_sub_zeta_expansion`, `correctedDeficiencyEstimator_isBigO`, `universal_base_two_isBigO`, `zeta_three_rate`, `zeta_five_optimal_rate`, `zeta_seven_optimal_rate` |
| Section 3.2 (`thm:optimal`), Section 3.3, Appendix C (`prop:optimal`), Appendix E (`prop:spectral`) | `Papers/arxiv-2604.16530/OptimalityAndSpectral.lean` | `optimal_base_region`, `optimal_choice_sub_one`, `odd_target_even_base_optimal`, `spectralZeta`, `spectralFiniteDeficiency`, `spectralInfDeficiency`, `spectralCorrectedEstimator`, `spectral_exact_deficiency_identity`, `spectralCorrectedEstimator_isBigO`, `spectralBalancingExponent`, `spectral_balancing_threshold_eq`, `spectral_extension_conditions`, `poly_spectrum_exact_identity`, `poly_spectrum_rate` |
| Discrepancy counterexamples (Section 3.2, Appendices A.1 & C) | `Papers/arxiv-2604.16530/Errata.lean` | `not_universal_base_two_isBigO_of_lt_three`, `not_universal_base_two_isBigO_five_halves`, `not_appendix_tail_lower_bound`, `not_appendix_optimal_eq`, `not_appendix_optimal_choice_of_lt_three`, `not_appendix_optimal_choice_lt_three` |
| Umbrella export | `Papers/arxiv-2604.16530.lean` | Re-exports all modules above |
