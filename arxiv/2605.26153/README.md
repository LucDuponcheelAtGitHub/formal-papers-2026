# Convergence Criteria for Frullani-Type Integrals Involving Differences of Cosines

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of `arXiv:2605.26153v2`.

## Formalization Notes

1. **Lemma 2.4 (`lem.dec`, `main.tex:181`, `arXiv:2605.26153v2`) — Endpoint $\alpha = 1$ positivity and strict monotonicity**

   - **Source statement**: Lemma 2.4 assumes $0 \le \alpha \le 1$ and $p, q \in \mathbb{N}$ with $q > 2p > 0$, and states that $f_{p, q}[\alpha, 1](x) = (\cos(\alpha x) - \cos x)^p / x^q$ is positive and decreasing on $(0, \pi/2]$.
   - **Note**: At the right endpoint $\alpha = 1$, $\cos(1 \cdot x) - \cos x = 0$, so $f_{p, q}[1, 1](x) = 0$ identically on $(0, \pi/2]$ (nonnegative and antitone, as reflected by $g(x) \ge 0$ in the proof at `main.tex:187`, rather than strictly positive or strictly decreasing). Strict positivity and strict antitonicity on $(0, \pi/2]$ hold for $0 \le \alpha < 1$, which is the regime used in the proof of Theorem 3.9.
   - **Formalization & counterexample**:
     - Sharp statements: `cosDiffIntegrand_pos_on` and `cosDiffIntegrand_strictAntiOn` (for $0 \le \alpha < 1$), and `cosDiffIntegrand_nonneg_on` and `cosDiffIntegrand_antitoneOn` (for $0 \le \alpha \le 1$), in [`Papers/arxiv_2605_26153/MonotonicityAndBounds.lean`](Papers/arxiv_2605_26153/MonotonicityAndBounds.lean).
     - Counterexample: `cosDiffIntegrand_alpha_one_eq_zero` proves `cosDiffIntegrand p q 1 1 x = 0` for all $p \ge 1$ and $x \in (0, \pi/2]$ (e.g. `cosDiffIntegrand 1 3 1 1 1 = 0`).

2. **Display equations following Equation (3.3) (`decomJ`, `main.tex:376, 382`, `arXiv:2605.26153v2`) — Prefactor in the boundary single sums of $\mathcal{J}_1$ and $\mathcal{J}_2$**

   - **Source statement**: In the expanded formulas for $\mathcal{J}_1(x)$ and $\mathcal{J}_2(x)$ immediately following Equation (3.3), the second sum of $\mathcal{J}_1$ is written with prefactor $\frac{1}{2^{p-k-1}} \xi_{k, \ell, k/2} \binom{k}{k/2}$ and the second sum of $\mathcal{J}_2$ is written with prefactor $\frac{1}{2^{k-1}} \xi_{k, (p-k)/2, \ell}$, where $\xi_{k, a, b} = \binom{p}{k}\binom{p-k}{a}\binom{k}{b}$.
   - **Note**: Because $\xi_{k, a, b}$ already includes all three binomial factors $\binom{p}{k}\binom{p-k}{a}\binom{k}{b}$, the extra $\binom{k}{k/2}$ in $\mathcal{J}_1$ duplicates a factor already present in $\xi_{k, \ell, k/2}$, and the power of $2$ in the denominator of both single-sum terms is $2^{p-1}$ rather than $2^{p-k-1}$ and $2^{k-1}$.
   - **Formalization & counterexample**:
     - Sharp statements: `j1Sum`, `j2Sum`, and `cosDiff_pow_eq_j1Sum_sub_j2Sum` in [`Papers/arxiv_2605_26153/TrigExpansions.lean`](Papers/arxiv_2605_26153/TrigExpansions.lean).
     - Counterexample: `j1Sum_j2Sum_source_prefactor_counterexample` proves that at $p = 3$, $\alpha = 1$, $\beta = 0$, $x = 0$, $(\cos(1 \cdot 0) - \cos(0 \cdot 0))^3 = 0$ whereas the literal formula from `main.tex:376, 382` evaluates to $6 \ne 0$.

3. **Lemma 3.8 (`l3.8`, `main.tex:423–429`, `arXiv:2605.26153v2`) — Complementary frequency in $\cos(\omega^\pm_{p-k, k, b, a}(\alpha x, \beta x))$**

   - **Source statement**: Under $p \ge 3$ odd, $k \in \{0, \dots, (p-1)/2\}$, $0 \le a \le k/2$, $0 \le b \le (p-k-1)/2$, and $\frac{\alpha}{\beta} = \frac{k - 2a}{p - k - 2b} \in [0, 1)$, Lemma 3.8(a)–(b) literally states that one of $\cos(\omega^-_{k, p-k, a, b}(\beta x, \alpha x))$ and $\cos(\omega^-_{p-k, k, b, a}(\alpha x, \beta x))$ is constant on $\mathbb{R}$ while the other is *not* constant on $\mathbb{R}$.
   - **Note**: Because $\omega^-_{p-k, k, b, a}(\alpha x, \beta x) = -\omega^-_{k, p-k, a, b}(\beta x, \alpha x) = 0$ identically, both $\omega^-$ cosines equal $1$ (constant) on $\mathbb{R}$ for all admissible parameters. As indicated in the proof (`main.tex:439`), the second cosine is $\cos(\omega^+_{p-k, k, b, a}(\alpha x, \beta x)) = \cos(2(k - 2a)\beta x)$, which is non-constant on $\mathbb{R}$ if and only if $k - 2a \ne 0$ (when $k - 2a = 0$, $\alpha = 0$ and $\omega^+_{p-k, k, b, a}(\alpha x, \beta x) = 0$, so its cosine also equals $1$ identically).
   - **Formalization & counterexamples**:
     - Sharp statements: `omegaMinus_eq_zero_of_ratio`, `cos_omegaMinus_eq_one_of_ratio`, `cos_omegaMinus_other_eq_one_of_ratio`, `omegaPlus_other_ne_zero`, `not_const_cos_omegaPlus_other`, and `not_const_cos_omegaPlus` (with `hnum : k - 2 * a ≠ 0`) in [`Papers/arxiv_2605_26153/DivergenceQ1.lean`](Papers/arxiv_2605_26153/DivergenceQ1.lean).
     - Counterexamples: `omegaMinus_other_eq_zero_counterexample` proves both $\cos(\omega^-_{k, p-k, a, b}(\beta x, \alpha x)) = 1$ and $\cos(\omega^-_{p-k, k, b, a}(\alpha x, \beta x)) = 1$ identically for $(p, k, a, b, \alpha, \beta) = (3, 1, 0, 0, 1, 2)$ (odd $k$) and $(5, 2, 0, 0, 2, 3)$ (even $k$); `omegaPlus_other_eq_zero_counterexample` proves $\cos(\omega^+_{3, 0, 0, 0}(0 \cdot x, 1 \cdot x)) = 1$ identically at $(p, k, a, b, \alpha, \beta) = (3, 0, 0, 0, 0, 1)$.

## Source & Attribution

- **Title**: *Convergence criteria for Frullani-type integrals involving differences of cosines*
- **Author(s)**: Atiratch Laoharenoo, Chanatip Sujsuntinukul
- **Copyright**: Copyright © 2026 Atiratch Laoharenoo, Chanatip Sujsuntinukul (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2605.26153 (`arXiv:2605.26153v2`); arXiv math.GM (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This formalization covers all definitions, lemmas, propositions, theorems, corollaries, and worked
evaluations in `arXiv:2605.26153v2` (Sections 1–6) under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`):

- **Improper Frullani-type integrals (`Section 1–2`)**: For $p, q \in \mathbb{N}$ with $p, q \ge 1$
  and $\alpha, \beta \in \mathbb{R}$,
  $$\mathcal{I}_{p, q}(\alpha, \beta) = \int_0^\infty \frac{(\cos(\alpha x) - \cos(\beta x))^p}{x^q}\,dx$$
  and its sine-difference analogue
  $$\mathcal{K}_{p, q}(\alpha, \beta) = \int_0^\infty \frac{(\sin(\alpha x) - \sin(\beta x))^p}{x^q}\,dx,$$
  together with the classical Frullani integral and iterated-derivative reduction (Lemmas 2.1–2.2).
- **Complete convergence classification for $\mathcal{I}_{p, q}(\alpha, \beta)$ (`Section 3`)**:
  - When $q \ge 2p + 1$ and $|\alpha| \ne |\beta|$, $\mathcal{I}_{p, q}(\alpha, \beta)$ diverges
    (Theorem 3.9).
  - When $2 \le q \le 2p$, $\mathcal{I}_{p, q}(\alpha, \beta)$ converges absolutely for all
    $\alpha, \beta \in \mathbb{R}$ (Theorem 3.10).
  - When $q = 1$ and $p \ge 2$ is even, $\mathcal{I}_{p, 1}(\alpha, \beta)$ converges if and only
    if $|\alpha| = |\beta|$ (Theorem 3.1).
  - When $q = 1$, $p \ge 1$ is odd, and $|\alpha| \ne |\beta|$, $\mathcal{I}_{p, 1}(\alpha, \beta)$
    converges if and only if $|\alpha / \beta| \notin \mathcal{F}_p$ and
    $|\beta / \alpha| \notin \mathcal{F}_p$, where $\mathcal{F}_p$ is the finite rational
    resonance set (Theorem 3.5).
- **Closed-form evaluations (`Section 4`)**: Exact finite-sum formulas for $\mathcal{I}_{p, 1}(\alpha, \beta)$
  (Theorem 4.2) and $\mathcal{I}_{p, q}(\alpha, \beta)$ for $2 \le q \le 2p$ (Theorem 4.3), plus
  explicit numerical evaluations $\mathcal{I}_{3, 2}(5, 2) = -3\pi / 4$ and
  $\mathcal{I}_{3, 5}(3, 1) = \frac{1}{32}(2401\log 7 - 4590\log 3)$ (Example 4.5).
- **The $\alpha = 0$ special case (`Section 5`)**: Vandermonde determinant and Fourier integral
  formulas for the coefficients $a_0 = \frac{1}{2^p}\binom{2p}{p}$ and
  $a_k = \frac{(-1)^k}{2^{p-1}}\binom{2p}{p-k}$ ($1 \le k \le p$) together with Equations (5.1)–(5.4)
  and their combinatorial identities (Lemma 5.1, Theorem 5.2, Remark 5.3, Corollary 5.4).
- **Sine-difference integrals (`Section 6`)**: Complete convergence characterization for
  $\mathcal{K}_{p, q}(\alpha, \beta)$ across both $q = 1$ (Theorem 6.2) and $q \ge 2$
  (Theorem 6.4).

Minor boundary/typographical discrepancies in Lemma 2.4, Equation (3.3), and Lemma 3.8 of
`arXiv:2605.26153v2` are documented with counterexamples and sharp statements in
`## Formalization Notes`.

## Module Map

| Source Section | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Sections 1–2 | [`Papers/arxiv_2605_26153/Basic.lean`](Papers/arxiv_2605_26153/Basic.lean) | `HasImproperIntegralIoi`, `cosDiffIntegrand`, `HasCosDiffIntegral`, `sinDiffIntegrand`, `HasSinDiffIntegral`, `hasImproperIntegralIoi_cos_sub_cos_div`, `hasImproperIntegralIoi_div_pow_eq_iteratedDeriv` |
| Sections 2, 3.3, 6.2 | [`Papers/arxiv_2605_26153/MonotonicityAndBounds.lean`](Papers/arxiv_2605_26153/MonotonicityAndBounds.lean) | `mul_cos_le_sin`, `mul_sin_add_two_cos_le`, `cosDiffIntegrand_pos_on`, `cosDiffIntegrand_strictAntiOn`, `not_cosDiffConverges_of_ge_two_mul_add_one`, `cosDiffConverges_of_two_le`, `sinDiffConverges_iff_le_of_two_le` |
| Sections 3.2, 4.1, 6.1 | [`Papers/arxiv_2605_26153/TrigExpansions.lean`](Papers/arxiv_2605_26153/TrigExpansions.lean) | `cos_pow_eq_sum_odd`, `cos_pow_eq_sum_even`, `cosDiff_pow_eq_j1Sum_sub_j2Sum`, `omegaSet`, `lambdaCoeff`, `chiFreq`, `cosDiff_pow_eq_sum_omega`, `exists_cos_poly_sinDiff_pow_even`, `exists_sin_poly_sinDiff_pow_odd` |
| Section 5 | [`Papers/arxiv_2605_26153/AlphaZeroCombinatorics.lean`](Papers/arxiv_2605_26153/AlphaZeroCombinatorics.lean) | `alphaZeroCoeff`, `sum_alphaZeroCoeff_eq_zero`, `sum_pow_mul_alphaZeroCoeff_eq_zero`, `alphaZeroCoeff_eq_prod`, `alphaZeroCoeff_eq_integral`, `sum_double_eq_alphaZeroCoeff`, `cosDiffIntegral_zero_left_even`, `cosDiffIntegral_zero_left_odd` |
| Sections 3.1, 6.1 | [`Papers/arxiv_2605_26153/AbelAndParityQ1.lean`](Papers/arxiv_2605_26153/AbelAndParityQ1.lean) | `abelPartialSum`, `improperIntegrableIoi_cosPoly_div_iff`, `not_cosDiffConverges_of_even_one`, `sinDiffConverges_one_iff` |
| Section 3.2 | [`Papers/arxiv_2605_26153/DivergenceQ1.lean`](Papers/arxiv_2605_26153/DivergenceQ1.lean) | `fSet`, `fSetAB_inter_nonempty_iff`, `max_fSet`, `aSet_eq_fSet`, `cos_omegaMinus_eq_one_of_ratio`, `not_const_cos_omegaPlus_other`, `exists_chiFreq_eq_zero_iff`, `cosDiffConverges_one_iff_of_odd` |
| Section 4 | [`Papers/arxiv_2605_26153/ExactEvaluations.lean`](Papers/arxiv_2605_26153/ExactEvaluations.lean) | `xiPartialSum`, `hasCosDiffIntegral_one_of_not_mem_fSet`, `cosDiffIntegral_one_eq_sum`, `cosDiffIntegral_eq_sum_of_even`, `cosDiffIntegral_eq_sum_of_odd`, `cosDiffIntegral_three_two_five_two`, `cosDiffIntegral_three_five_three_one` |
| Umbrella | [`Papers/arxiv_2605_26153.lean`](Papers/arxiv_2605_26153/) | Re-exports all seven modules above |
