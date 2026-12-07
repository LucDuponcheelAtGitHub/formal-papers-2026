# A Root Finding Method with Arbitrary Order of Convergence (`arXiv:2601.22187v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Alois Schiessl, *"A root finding method with arbitrary order of
convergence"* (`arXiv:2601.22187v2`).

## Source & Attribution

- **Title**: *A root finding method with arbitrary order of convergence*
- **Author(s)**: Alois Schiessl
- **Copyright**: Copyright © 2026 Alois Schiessl (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2601.22187 (`arXiv:2601.22187v2`); arXiv math.GM (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This formalization covers all definitions, intermediate lemmas, main Theorem statements (parts (a),
(b), and (c)), explicit low-order polynomial instantiations, monomial degree and term-count
calculations, index-shifted iteration, stopping criterion, and worked numerical examples of
`arXiv:2601.22187v2` (both the English text in Sections 1–3 and its parallel German translation)
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). Figures 1–2 and the
39-digit floating-point tables in Section 3.3 were produced externally in Maple 2025.2; the exact
polynomial identities, Step-1 rational values, contraction basins, exact convergence order, and
9-iteration one-million-digit accuracy bounds for Example 2 are formally proved in Lean 4.

For $a > 0$, $M \ge 1$, and $P \ge 1$, the method defines the polynomial fixed-point map
$$F(x) = \prod_{\ell=1}^{P}\left(1 + \frac{1}{\ell M}\right) \int_0^x \left(1 - \frac{t^M}{a}\right)^P \, \mathrm{d}t = \sum_{k=0}^{P} c_k x^{kM+1}$$
of degree $PM + 1$ with $P + 1$ nonzero terms, proves that $r = a^{1/M}$ is a fixed point of $F$
with $F^{(k)}(r) = 0$ for $1 \le k \le P$ and
$F^{(P+1)}(r) = \frac{(-1)^P}{(a^P)^{1/M}} \prod_{\ell=1}^P (1 + \ell M) \ne 0$,
establishes local convergence of $x_{n+1} = F(x_n)$ to $r$ via the Banach contraction principle
with exact convergence order $P + 1$, and verifies convergence on explicit contraction basins for
Example 1 ($a = 10, M = 3, P = 1, x_0 = 2$) and Example 2 ($a = 2, M = 2, P = 3$, both the
English starting value $x_0 = 1.414213562373$ and the German starting value
$x_0 = 1.414213562373095$, including formal 9-iteration $< 10^{-1000000}$ error bounds).

## Module Structure

| Module | Paper Section | Key Declarations |
| :--- | :--- | :--- |
| [`Papers/arxiv_2601_22187.lean`](Papers/arxiv_2601_22187/) | Root export | Re-exports all formalized modules |
| [`Defs.lean`](Papers/arxiv_2601_22187/Defs.lean) | Abstract, §1, §2.4, §3.2 | `baseFun`, `normFactor`, `fixedPointFun`, `fixedPointSeq`, `polyCoeff`, `fixedPointPoly`, `asymptoticErrorConst`, `contDiff_fixedPointFun` |
| [`FixedPoint.lean`](Papers/arxiv_2601_22187/FixedPoint.lean) | Abstract, §1 Theorem (a), §2.1 | `baseFun_eq_zero_iff`, `baseFun_eq_zero_iff_of_nonneg`, `integral_baseFun_pow_eq_beta`, `integral_rpow_mul_one_sub_pow_eq_gamma`, `gamma_nat_add_one_add_inv`, `fixedPointFun_root` |
| [`Derivatives.lean`](Papers/arxiv_2601_22187/Derivatives.lean) | §1 Theorem (b), §2.2, §2.4 | `hasDerivAt_fixedPointFun`, `deriv_fixedPointFun_root`, `hasDerivAt_baseFun_root`, `factorPoly`, `iteratedDeriv_baseFun_pow_root`, `normFactor_eq_prod_div_factorial_mul_pow`, `iteratedDeriv_fixedPointFun_root`, `iteratedDeriv_fixedPointFun_sec24_counterexample`, `iteratedDeriv_fixedPointFun_zero_ne_zero` |
| [`Convergence.lean`](Papers/arxiv_2601_22187/Convergence.lean) | §1 Theorem (a)–(c), §2.3–2.4 | `banach_fixedPoint_closed_convex`, `banach_fixedPoint_closed_interval`, `banach_closed_subset_counterexample`, `exists_contraction_interval`, `fixedPointFun_sub_root_eq_taylor`, `hasAsymptoticErrorConst_fixedPointFun`, `hasConvergenceOrderAt_fixedPointFun`, `not_hasConvergenceOrderAt_fixedPointFun_succ`, `tendsto_order_of_convergence`, `exists_basin_tendsto_order_of_convergence`, `main_theorem` |
| [`PolynomialForm.lean`](Papers/arxiv_2601_22187/PolynomialForm.lean) | Abstract, §3.1–3.3 | `baseFun_pow_eq_sum`, `fixedPointFun_eq_eval_fixedPointPoly`, `natDegree_fixedPointPoly`, `support_fixedPointPoly`, `card_support_fixedPointPoly`, `shiftedFixedPointSeq`, `exists_step_diff_lt`, `exists_first_step_diff_lt`, `fixedPointFun_one`..`fixedPointFun_four`, `fixedPointFun_one_source_counterexample`, `fixedPointFun_abstract_sum_counterexample`, `example1_converges`, `example2_converges`, `example2_german_converges`, `example2_million_digits`, `example2_german_million_digits`, `example2_english_step_one_diff_gt` |

## Formalization Notes

During formalization of `arXiv:2601.22187v2` (`fp_rootfinding_by_integral.tex`),
six localized slips in auxiliary display formulas, hypotheses, and one copied numerical table were
identified and verified against the integral definition and fixed-point theorems (note that `v2`
repaired the `v1` repeated-subscript recurrence lines in Example 1, and all main Theorem parts
(a)–(c) are unaffected):

1. **Denominator in the closed-form $P = 1$ fixed-point polynomial (`fp_rootfinding_by_integral.tex:511,1232`, `arXiv:2601.22187v2`)**:
   In the Section 3.1 overview of low-order polynomials ($P = 1$), the source displays
   $$F(x) = \left(1 + \frac{1}{M}\right)\left(x - \frac{x^{M+1}}{a \cdot M}\right)$$
   with denominator $a \cdot M$ in the second term. Integrating $\int_0^x (1 - t^M/a)\,\mathrm{d}t$
   yields $(M + 1)a$ in the denominator (matching Section 3.2 and Example 1 at line 644, where
   $M = 3, a = 10$ gives $(1 + \frac{1}{3})(x - \frac{1}{40}x^4)$).
   - **Counterexample (`Papers.arxiv_2601_22187.fixedPointFun_one_source_counterexample`)**: for
     $a = 10 > 0$, $M = 3 \ge 1$, and $x = 2$, $F(2) = \frac{32}{15} \neq \frac{88}{45} = (1 + \frac{1}{3})(2 - \frac{2^4}{10 \cdot 3})$.
   - **Repaired theorem (`Papers.arxiv_2601_22187.fixedPointFun_one`)**: establishes
     $F_{a,M,1}(x) = (1 + \frac{1}{M})(x - \frac{x^{M+1}}{(M+1)a})$ for all $a \neq 0$, $M \ge 1$,
     and $x \in \mathbb{R}$.

2. **Normalization prefactor in the Abstract polynomial sum (`fp_rootfinding_by_integral.tex:38,47,782`, `arXiv:2601.22187v2`)**:
   The Abstract writes
   $$F(x) = \sum_{k=0}^{P} \frac{(-1)^k}{a^k} \cdot \binom{P}{k} \cdot \frac{x^{kM+1}}{kM+1},$$
   omitting the normalization product $\prod_{\ell=1}^{P} (1 + \frac{1}{\ell M})$ that appears
   before the integral and in Section 3.2 (`fp_rootfinding_by_integral.tex:584,1299`).
   - **Counterexample (`Papers.arxiv_2601_22187.fixedPointFun_abstract_sum_counterexample`)**:
     for $a = 10 > 0$, $M = 3 \ge 1$, $P = 1 \ge 1$, and $x = 2$,
     $F(2) = \frac{32}{15} \neq \frac{8}{5} = \sum_{k=0}^{1} \frac{(-1)^k}{10^k}\binom{1}{k}\frac{2^{3k+1}}{3k+1}$.
   - **Repaired theorem (`Papers.arxiv_2601_22187.fixedPointFun_eq_sum`)**: proves the exact
     polynomial expansion including the prefactor $\prod_{\ell=1}^{P}(1 + \frac{1}{\ell M})$.

3. **Missing `+ 1` inside the Section 2.4 English reminder product (`fp_rootfinding_by_integral.tex:433`, `arXiv:2601.22187v2`)**:
   In the Section 2.4 English reminder of Theorem (b), the display writes
   $F(\sqrt[M]{a})^{(P+1)} = \frac{(-1)^P}{\sqrt[M]{a^P}}\prod_{k=1}^{P}(k \cdot M)$ instead of
   $\prod_{\ell=1}^{P}(1 + \ell \cdot M)$ (which appears correctly in Theorem (b) at line 97,
   Section 2.2 at line 377, Section 2.4 at line 489, and the German reminder at line 1155).
   - **Counterexample (`Papers.arxiv_2601_22187.iteratedDeriv_fixedPointFun_sec24_counterexample`)**:
     for $a = 10 > 0$, $M = 3 \ge 1$, and $P = 1 \ge 1$,
     $F^{(2)}(10^{1/3}) = -\frac{4}{10^{1/3}} \neq -\frac{3}{10^{1/3}}$.
   - **Repaired theorem (`Papers.arxiv_2601_22187.iteratedDeriv_fixedPointFun_root_succ`)**:
     proves $F^{(P+1)}(a^{1/M}) = \frac{(-1)^P}{(a^P)^{1/M}} \prod_{\ell=1}^{P}(1 + \ell M)$ for
     all $a > 0$, $M \ge 1$, and $P \in \mathbb{N}$.

4. **Derivative index range in the German Section 2.4 reminder (`fp_rootfinding_by_integral.tex:1152`, `arXiv:2601.22187v2`)**:
   In the German Section 2.4 (*Konvergenzordnung*) reminder of Theorem (b), the vanishing range is
   displayed as $0 \le k \le P$ instead of $1 \le k \le P$ (as in Theorem (b) at lines 94 and 824
   and the English reminder at line 430), whereas $F^{(0)}(\sqrt[M]{a}) = \sqrt[M]{a} \neq 0$.
   - **Refutation (`Papers.arxiv_2601_22187.iteratedDeriv_fixedPointFun_zero_ne_zero`)**:
     for every $a > 0$, $M \ge 1$, and $P \in \mathbb{N}$,
     $\operatorname{iteratedDeriv} 0\, F_{a,M,P}(a^{1/M}) \neq 0$.
   - **Repaired theorem (`Papers.arxiv_2601_22187.iteratedDeriv_fixedPointFun_root`)**:
     proves the vanishing identity for $1 \le k \le P$.

5. **Nonemptiness and convexity hypotheses in the Section 2.3 Banach fixed-point box (`fp_rootfinding_by_integral.tex:391-406,1112-1128`, `arXiv:2601.22187v2`)**:
   The stated 1D Banach fixed-point theorem assumes only that $U \subseteq \mathbb{R}$ is closed,
   omitting nonemptiness and convexity (both of which hold on the symmetric closed intervals
   $U_\delta = [\sqrt[M]{a} - \delta, \sqrt[M]{a} + \delta]$ used in the proof).
   - **Counterexample (`Papers.arxiv_2601_22187.banach_closed_subset_counterexample`)**:
     constructs a globally $C^1(\mathbb{R})$ cubic Hermite bridge on the nonempty disconnected
     closed set $U = [0, 1] \cup [2, 3]$ with $F(U) \subseteq U$ and $|F'(x)| = 0 \le \frac{1}{2}$
     on $U$, yet $F$ has no fixed point in $U$.
   - **Repaired theorems (`Papers.arxiv_2601_22187.banach_fixedPoint_closed_convex`, `Papers.arxiv_2601_22187.banach_fixedPoint_closed_interval`)**:
     prove uniqueness and convergence on every nonempty closed convex subset $U \subseteq \mathbb{R}$
     and every closed nonempty interval $[c, d] \subseteq \mathbb{R}$.

6. **English Example 2 starting value vs. step-difference table (`fp_rootfinding_by_integral.tex:690,704,708-740`, `arXiv:2601.22187v2`)**:
   In Section 3.3 Example 2, the English text uses $x_0 = 1.414213562373$ (omitting the final
   three digits `095` of the German 16-digit starting value $x_0 = 1.414213562373095$ at lines
   1395 and 1408) while displaying the German run's step differences
   ($|x_1 - x_0| \approx 4.88 \times 10^{-17}$).
   - **Verified comparison (`Papers.arxiv_2601_22187.example2_english_step_one_diff_gt`)**:
     shows that for $x_0 = 1.414213562373$, $|x_1 - x_0| > 10^{-14}$ (rather than
     $\approx 4.88 \times 10^{-17}$), while both starting values converge with order $4$ and reach
     error $< 10^{-1000000}$ within 9 iterations (`Papers.arxiv_2601_22187.example2_million_digits`
     and `Papers.arxiv_2601_22187.example2_german_million_digits`, with stopping difference
     $|x_9 - x_8| < 10^{-1000000}$ for the German starting value and $|x_{10} - x_9| < 10^{-1000000}$
     for the English starting value).
