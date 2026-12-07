# The Irrationality of $e$ and $\pi$ (`arXiv:2607.19418v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

All notes below refer to the compiled LaTeX source `Irrationality_of_e_Math_Mag.tex` of L. Lerner, *"The Irrationality of $e$ and $\pi$"* (`arXiv:2607.19418v1`).

### 1. Block-3 Indexing Shift for Continued-Fraction Convergents (Section 2)

- **Source location**: `Irrationality_of_e_Math_Mag.tex` (`arXiv:2607.19418v1`), Section 2, lines 75–88.
- **Note**: The preprint defines the period-3 subsequences of the convergents $p_n / q_n$ of $e = [2; 1, 2, 1, 1, 4, 1, 1, 6, \ldots]$ by
  $$(p_{3i-1}, p_{3i}, p_{3i+1}) \equiv (B_i, C_i, A_i), \qquad (q_{3i-1}, q_{3i}, q_{3i+1}) \equiv (B_i', C_i', A_i'),$$
  and subsequently writes the linear system $B_i = 2i A_i + C_{i-1}$, $A_i = C_{i-1} + B_{i-1}$, $C_i = A_i + B_i$, the eliminated recurrence $A_{n+1} = 2(2n + 1) A_n + A_{n-1}$ with $(A_0, A_1) = (1, 3)$ and $(A_0', A_1') = (1, 1)$, and the identification $(A_1, A_2) = (p_1, p_4)$.
  Under $A_i = p_{3i+1}$, one has $(A_0, A_1, A_2) = (p_1, p_4, p_7) = (3, 19, 193)$ and $(B_0, C_0, B_1) = (p_{-1}, p_0, p_2) = (1, 2, 8)$, which disagrees with both the initial values $(1, 3)$ and all three recurrences:
  $$A_1 = 19 \ne C_0 + B_0 = 3, \qquad B_1 = 8 \ne 2 \cdot 1 \cdot A_1 + C_0 = 40, \qquad A_2 = 193 \ne 6 A_1 + A_0 = 117,$$
  and analogously for $q_n$, where $(A_0', A_1', A_2') = (q_1, q_4, q_7) = (1, 7, 71)$ and $(B_0', C_0', B_1') = (q_{-1}, q_0, q_2) = (0, 1, 3)$ give $A_1' = 7 \ne 1$, $B_1' = 3 \ne 15$, and $A_2' = 71 \ne 43$.
- **Compiling counterexamples**: `Papers.arxiv_2607_19418.errata_unshifted_indexing_counterexample` and `Papers.arxiv_2607_19418.errata_unshifted_indexing_counterexample_den` in [ContinuedFractionRecurrence.lean](Papers/arxiv_2607_19418/ContinuedFractionRecurrence.lean).
- **Formalized statement**: Indexing the blocks as $(A_i, B_i, C_i) = (p_{3i-2}, p_{3i-1}, p_{3i})$ and $(A_i', B_i', C_i') = (q_{3i-2}, q_{3i-1}, q_{3i})$ for $i \ge 1$ with $A_0 = A_0' = 1$ (so $A_{n+1} = p_{3n+1}$ and $A_{n+1}' = q_{3n+1}$ for all $n \ge 0$, and $(A_1, A_2) = (p_1, p_4)$) satisfies all three linear relations (`seqB_eq`, `seqA_eq`, `seqC_eq`, `seqB'_eq`, `seqA'_eq`, `seqC'_eq`), initial values (`seqA_init`, `seqA'_init`), and eliminated second-order recurrences (`seqA_rec`, `seqA'_rec`).

### 2. Exponent Shift in the Integral Representations for $p_{3n+1}$, $q_{3n+1}$, and $r_n$ (Section 2)

- **Source location**: `Irrationality_of_e_Math_Mag.tex` (`arXiv:2607.19418v1`), Section 2, lines 110–124 and 139–148.
- **Note**: Propagating $A_n = p_{3n+1}$ into the identities $A_n = 2^{-1} e^{1/2} S_n$ and $S_n' = e A_n'$ leads to displays for $p_{3n+1}$, $q_{3n+1}$, $p_{3n+1}/q_{3n+1}$, and $r_n = |p_{3n+1}/q_{3n+1} - e|/e$ with exponent $n$ rather than $n + 1$ in $(u^2 - 1)^n$, $4^n$, and $n!$. At $n = 0$ for $p_{3n+1}$, the right-hand side equals $1 \ne 3 = p_1$; at $n = 1$ for $q_{3n+1}$, the right-hand side equals $1 \ne 7 = q_4$. In addition, the justification of $r_n < e^{1/2} / (4^n (2n)! - e^{1/2})$ cites the upper bound $\int_1^\infty (u^2 - 1)^n e^{-u/2}\,du < 2^{2n+1}(2n)!$, whereas bounding the fraction from above requires a lower bound on the improper integral in the denominator (such as $\int_{-1}^\infty (u^2 - 1)^n e^{-u/2}\,du = 2^{2n+1} e^{1/2} n!\, A_n' \ge e^{1/2} 4^n (2n)!$). With that denominator lower bound, the inequality $r_n < e^{1/2} / (4^n (2n)! - e^{1/2})$ holds for all $n \ge 1$.
- **Compiling counterexample**: `Papers.arxiv_2607_19418.errata_unshifted_integral_counterexample` in [EulerIntegrals.lean](Papers/arxiv_2607_19418/EulerIntegrals.lean).
- **Amended statements**: Exponent $n$ corresponds to $A_n = p_{3n-2}$ and $A_n' = q_{3n-2}$ for $n \ge 1$ (`pSeq_three_mul_sub_two_eq_integral`, `qSeq_three_mul_sub_two_eq_integral`, `relErrorSeqA_lt`), while $p_{3n+1}$ and $q_{3n+1}$ ($n \ge 0$) take exponent $n + 1$ (`pSeq_three_mul_add_one_eq_integral`, `qSeq_three_mul_add_one_eq_integral`, `convergent_three_mul_add_one_eq_ratio`, `relError_eq_integral_ratio`, `relError_lt`).

### 3. Parenthesization of $((2m)!)^{-1}$ in Footnote 2 (Section 2)

- **Source location**: `Irrationality_of_e_Math_Mag.tex` (`arXiv:2607.19418v1`), Section 2, Footnote 2, lines 130–133.
- **Note**: Footnote 2 writes the Beta-function series expansion of $\int_{-1}^1 (1 - u^2)^n e^{-u/2}\,du$ as $\sum_{m=0}^\infty 4^{-m} (2m!)^{-1} B(n + 1, m + 1/2)$ without parentheses around $2m$. Read literally as $(2 \cdot m!)^{-1}$ instead of $((2m)!)^{-1}$, the series at $n = 0$ is $\sum_{m=0}^\infty \frac{1}{4^m m! (2m + 1)} \le \frac{4}{3} < 2 < 2(e^{1/2} - e^{-1/2}) = \int_{-1}^1 e^{-u/2}\,du$.
- **Compiling counterexample**: `Papers.arxiv_2607_19418.errata_footnote_series_counterexample` in [IrrationalityOfE.lean](Papers/arxiv_2607_19418/IrrationalityOfE.lean).
- **Formalized statement**: With $((2m)!)^{-1}$, the series equals $\int_{-1}^1 (1 - u^2)^n e^{-u/2}\,du$ for all $n \in \mathbb{N}$ (`remainderIntegral_eq_tsum_beta`).

## Source & Attribution

- **Title**: *The Irrationality of $e$ and $π$*
- **Author(s)**: L. Lerner
- **Copyright**: Copyright © 2026 L. Lerner (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2607.19418 (`arXiv:2607.19418v1`); arXiv math.HO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This directory formalizes L. Lerner, *"The Irrationality of $e$ and $\pi$"* (`arXiv:2607.19418v1`) in Lean 4. All definitions, intermediate recurrences, integral identities, asymptotic bounds, continued-fraction evaluations, and both headline irrationality theorems (`irrational_e` and `irrational_pi`) are formalized and proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), without unproven axioms, conjectures, or placeholders.

### Mathematical Summary

1. **The Irrationality of $e$ (Section 2)**:
   - Establishes the two-term recurrences $p_n = p_{n-2} + a_n p_{n-1}$ and $q_n = q_{n-2} + a_n q_{n-1}$ for simple continued-fraction convergents, together with the replacement identity in Footnote 1 (`convergent_replacement_identity`).
   - Decomposes the convergents of $[2; 1, 2, 1, 1, 4, 1, 1, 6, \ldots]$ into period-3 blocks $(A_i, B_i, C_i)$ satisfying $A_{n+1} = 2(2n + 1) A_n + A_{n-1}$ with $(A_0, A_1) = (1, 3)$ and $(A_0', A_1') = (1, 1)$ (fixing the one-block indexing shift present in the preprint; see `## Formalization Notes`).
   - Derives the second-order integration-by-parts recurrence for $\int_c^\infty (1 - u^2)^n e^{-u/a}\,du$ ($c \in \{-1, 1\}$), matching the warmup Gamma integral $\int_0^\infty u^n e^{-u}\,du = n!$, and obtains closed-form improper integral representations for $p_{3n+1}$, $q_{3n+1}$, $p_{3n-2}$, $q_{3n-2}$, and $p_{3n+1}/q_{3n+1}$.
   - Bounds the remainder integral $\int_{-1}^1 (1 - u^2)^n e^{-u/2}\,du < 2 e^{1/2}$, proves its Beta-function series expansion $\sum_{m=0}^\infty 4^{-m} ((2m)!)^{-1} \operatorname{Re} B(n + 1, m + 1/2)$ and asymptotic $\sqrt{\pi / (n + 1)}$ (Footnote 2), establishes convergence of $p_{3n+1}/q_{3n+1}$, $B_i/B_i'$, $C_i/C_i'$, and $p_n/q_n$ to $e$, identifies the simple continued fraction of $e$, proves the relative error bound $r_n < e^{1/2} / (4^n (2n)! - e^{1/2})$ for $n \ge 1$, and concludes `Irrational (Real.exp 1)`.

2. **The Irrationality of $\pi$ (Section 3)**:
   - Defines $R_n(x) = \int_{-1}^1 (1 - u^2)^n \cos(xu)\,du = \operatorname{Re} \int_{-1}^1 (1 - u^2)^n e^{ixu}\,du$, proves its base cases and second-order recurrence $x^2 R_{n+1}(x) = 2(n + 1)(2n + 1) R_n(x) - 4n(n + 1) R_{n-1}(x)$, and normalizes via $R_n(x) = 2^{n+1} x^{-(2n+1)} n!\, Q_n(x)$.
   - Constructs integer polynomials $P_n \in \mathbb{Z}[X]$ of degree $\le n$ satisfying $P_n(\pi/2) = Q_n(\pi/2)$.
   - Under $\pi/2 = a/b$ ($a, b \in \mathbb{Z}$), shows that $b^{2n+1} Q_n(\pi/2)$ is a positive integer bounded above by $a^{2n+1} / (2^n n!) \to 0$, yielding `Irrational Real.pi`.

## Section-to-Module Mapping

| Paper Section (`arXiv:2607.19418v1`) | Lean File | Key Declarations |
|:--- |:--- |:--- |
| Umbrella export | [Papers/arxiv_2607_19418.lean](Papers/arxiv_2607_19418/) | Re-exports all four modules under `Papers.arxiv_2607_19418` |
| Section 2 (part 1): CF pattern, Footnote 1, block-3 recurrences, factorial bounds | [ContinuedFractionRecurrence.lean](Papers/arxiv_2607_19418/ContinuedFractionRecurrence.lean) | `eCFSeq`, `eCFSeq_triple`, `pSeq_rec`, `qSeq_rec`, `finEval_eCFSeq_eq_div`, `convergent_replacement_identity`, `seqA_rec`, `seqA'_rec`, `factorial_bound_seqA`, `factorial_bound_seqA'`, `errata_unshifted_indexing_counterexample` |
| Section 2 (part 2): Gamma warmup, Euler improper integrals, convergent formulas | [EulerIntegrals.lean](Papers/arxiv_2607_19418/EulerIntegrals.lean) | `gammaFactorialIntegral_eq_factorial`, `upperEulerIntegral_rec`, `fullEulerIntegral_rec`, `seqS_rec`, `seqS'_rec`, `pSeq_three_mul_add_one_eq_integral`, `qSeq_three_mul_add_one_eq_integral`, `convergent_three_mul_add_one_eq_ratio`, `errata_unshifted_integral_counterexample` |
| Section 2 (part 3): Remainder integral, Footnote 2 Beta series, convergence to $e$, error bound, $\mathrm{Irrational}(e)$ | [IrrationalityOfE.lean](Papers/arxiv_2607_19418/IrrationalityOfE.lean) | `remainderIntegral_lt`, `remainderIntegral_eq_tsum_beta`, `tendsto_remainderIntegral_mul_sqrt_div_pi`, `tendsto_convergent_e`, `infEval_eCFSeq_eq_exp_one`, `of_h_exp_one`, `of_partDens_exp_one`, `relError_lt`, `relErrorSeqA_lt`, `irrational_e`, `errata_footnote_series_counterexample` |
| Section 3: Trigonometric integrals $R_n(x)$, polynomials $P_n$, $\mathrm{Irrational}(\pi)$ | [IrrationalityOfPi.lean](Papers/arxiv_2607_19418/IrrationalityOfPi.lean) | `piIntegral`, `piIntegral_eq_re_complex_integral`, `piIntegral_recurrence`, `piNormalizedSeq`, `piPoly`, `piPoly_natDegree_le`, `int_pow_mul_piNormalizedSeq_pi_div_two`, `piIntegral_pi_div_two_pos`, `piIntegral_pi_div_two_le`, `irrational_pi` |
| Source discrepancy notes | `## Formalization Notes` | Notes and links to compiling counterexamples |
