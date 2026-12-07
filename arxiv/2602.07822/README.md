# Generating Functions for Reciprocal Binomial Coefficients (`arXiv:2602.07822`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete Lean 4 formalization of Dmitry Kruchinin and Vladimir Kruchinin, *"A Family of Generating Functions for Reciprocal Binomial Coefficients and Its Applications"* (`arXiv:2602.07822v1`, staged from `ReciprecalBinomial_26_AAM_v3_engl.tex`).

## Formalization Notes

Formal discrepancies observed against the compiled source `ReciprecalBinomial_26_AAM_v3_engl.tex` (`arXiv:2602.07822v1`), together with formal Lean counterexamples and amended statements in `namespace Papers.arxiv_2602_07822`.

1. **Section 3.1, Proof of Theorem 3.1 (Equation (5), lines 183 and 285): Sign and argument-order discrepancies in the Riordan composition**
   - **Compiled claim**: Line 183 states the Riordan array $\bigl(\frac{1}{y-1}, \frac{y}{y-1}\bigr)$ (`negInvPascalRiordan`), and line 285 writes $A(x,y) = \frac{1}{xy-1}\bigl(1 + F(x, \frac{xy}{xy-1})\bigr)$.
   - **Note**: `negInvPascalRiordan.entry 0 0 = -1 ≠ 1` (`erratum_negInvPascal_entry_zero_zero` in `MainGeneratingFunction.lean`), producing $(-1)^{k+1}\binom{n}{k}$ instead of $(-1)^k\binom{n}{k}$. Consequently line 285 has constant term $-1 \ne 1$ (`erratum_printed_riordan_comp_ne`), and even after changing $(xy-1)^{-1}$ to $(1-xy)^{-1}$, the swapped argument order `auxF(x, -xy/(1-xy))` yields $[x^2 y^1] = -1/2 \ne 1/2$ (`erratum_printed_riordan_comp_swapped_ne`).
   - **Formalization**: Use the signed Pascal array `(1/(1-y), -y/(1-y))` (`signedPascalRiordan`) and the composition $(1 - xy)^{-1}(1 + F_{\mathrm{aux}}(-xy/(1-xy), x))$ (`genFunA_eq_riordan_comp`).

2. **Sections 3.2 and 4, Odd-parity extractions (lines 318–325, 346–353, 430–433, 461–464, 494–497): Missing outer factor $x$ or $y$**
   - **Compiled claim**: Defines $G_3(x, y) = \frac{G(\sqrt{x}, y) - G(-\sqrt{x}, y)}{2\sqrt{x}}$ and $G_4(x, y) = \frac{G(x, \sqrt{y}) - G(x, -\sqrt{y})}{2\sqrt{y}}$ for $G \in \{A, I, J, K\}$, while asserting 1-based odd-row/column coefficients such as $[x^n y^m] A_3 = \binom{2n-1}{m}^{-1}$ and $[x^n y^m] A_4 = \binom{n}{2m-1}^{-1}$.
   - **Note**: Dividing by $2\sqrt{x}$ (resp. $2\sqrt{y}$) places index $2n + 1$ (resp. $2m + 1$) at $x^n$ (resp. $y^m$), starting from index $0$. Counterexamples: `erratum_printed_A3_coeff_one_one`, `erratum_printed_A4_coeff_two_one` (`ParityFamily.lean`); `erratum_printed_I3_coeff`, `erratum_printed_I4_coeff`, `erratum_printed_J3_coeff`, `erratum_printed_J4_coeff`, `erratum_printed_K3_coeff`, `erratum_printed_K4_coeff` (`IntegralFamily.lean`).
   - **Formalization**: Multiply the quotients by $x$ (resp. $y$), i.e. $\sqrt{x}\frac{G(\sqrt{x}, y) - G(-\sqrt{x}, y)}{2}$ (`oddRowExtract`) and $\sqrt{y}\frac{G(x, \sqrt{y}) - G(x, -\sqrt{y})}{2}$ (`oddColExtract`), formalized in `genFunA₃_subst_sq`, `genFunA₄_subst_sq`, and `genFunI₁..genFunK₄`.

3. **Section 3.2.3, Explicit expression for $A_1(x, y)$ (line 365): Sign discrepancy on first logarithmic term**
   - **Compiled claim**: Line 365 prints $+\frac{y \log((1-\sqrt{x})(1-\sqrt{x}y))}{(-1-y+\sqrt{x}y)^2}$ with `+` rather than `-`.
   - **Note**: Substituting $(x^2, y)$ into the printed expression produces $[x^2 y^1] = 0 \ne 1/2 = [x^1 y^1] A_1(x, y)$ (`erratum_printed_A1_sign_coeff_one_one` in `ParityFamily.lean`).
   - **Formalization**: Restore the `-` sign on the first logarithmic term (`genFunA₁_explicit_sq`).

4. **Section 5.1, Convergence analysis (lines 558, 565, 580): Inverted $\rho(\alpha)$ and omitted $|x| < 1$ condition at $x = 1$**
   - **Compiled claim**: Lines 558 and 565 write $\binom{n}{\alpha n}^{-1} \sim \frac{\sqrt{2\pi n \alpha(1-\alpha)}}{\alpha^{\alpha n}(1-\alpha)^{(1-\alpha)n}}$ and $|x|\max_{0 \le \alpha \le 1}(|y|^\alpha/\rho(\alpha)) < 1$; line 580 lists `"x = 1: |y| < 1"` as convergent under $|1 + y - xy| > 0$.
   - **Note**: By Stirling's formula, $\binom{n}{\alpha n}^{-1} \sim \sqrt{2\pi n \alpha(1-\alpha)}\,\rho(\alpha)^n$ with $\rho(\alpha)$ in the numerator, so the printed criterion at $(x, y) = (3/4, 1), \alpha = 1/2$ gives $|x|(|y|^{1/2}/\rho(1/2)) = 3/2 \ge 1$ even though the series for $A(3/4, 1)$ converges absolutely (`erratum_conv_asympt_inverted` in `AnalyticConvergence.lean`). At $x = 1, y = 0$, both $|y| < 1$ and $|1 + y - xy| = 1 > 0$ hold, yet every row sum equals $1$, so the series diverges (`erratum_conv_x_one_diverges`).
   - **Formalization**: Replace $|y|^\alpha/\rho(\alpha)$ by $|y|^\alpha\rho(\alpha)$ in the asymptotic bound, and maintain $|x| < 1$ for absolute convergence (`genFunA_real_hasSum`).

5. **Section 6.1.2, Weighted row sum $A_{\mathrm{row}}(x)$ (lines 687–690): Missing factor $a$ in numerator and denominator**
   - **Compiled claim**: Lines 687–690 write $A_{\mathrm{row}}(x) = -\frac{b\log((1-ax)(1-bx))}{(1 - abx + b)^2} + \frac{b^2 x}{(1-bx)(1 - abx + b)} + \frac{1}{1-ax}$.
   - **Note**: Under $(x, y) \mapsto (ax, b/a)$, the factor $1 + y - xy$ equals $(a + b - abx)/a$, not $1 - abx + b$, and the logarithmic prefactor becomes $-ab/(a + b - abx)^2$. At $a = 2, b = 1$, the printed formula differs from `rowSumWeightedSeries 2 1` already at $[x^1]$ (`13/4 ≠ 3`, `erratum_printed_A_row_ne` in `SumsGeneratingFunctions.lean`).
   - **Formalization**: For $a + b \ne 0$, $A_{\mathrm{row}}(x) = -\frac{ab\log((1-ax)(1-bx))}{(a+b-abx)^2} + \frac{b^2 x}{(1-bx)(a+b-abx)} + \frac{1}{1-ax}$ (`rowSumWeightedSeries_eq`; cleared polynomial relation `rowSumWeightedSeries_cleared_eq` holds for all $a, b$).

6. **Section 6.1.3, Diagonal sum $A_{\mathrm{diag}}(x)$ (line 708): Sign discrepancy in denominator $(1 - x - x^2)^2$**
   - **Compiled claim**: Line 708 prints $-\frac{x\log((1-x)^2(1+x))}{(1 - x - x^2)^2}$.
   - **Note**: The denominator should be $(1 + x - x^2)^2$; the printed formula differs from `diagSumSeries` at $[x^3]$ (`erratum_printed_A_diag_ne` in `SumsGeneratingFunctions.lean`).
   - **Formalization**: Replace $(1 - x - x^2)^2$ with $(1 + x - x^2)^2$ (`diagSumSeries_eq`).

7. **Section 6.1.4, Parity row sum $S_7(x)$ (lines 780–785): Missing overall factor $1/2$**
   - **Compiled claim**: Lines 780–785 express $S_7(x) = A_4(x, 1)$ without an overall prefactor $1/2$.
   - **Note**: The printed right-hand side has $[x^1] = 2 \ne 1 = [x^1] S_7$ (`erratum_printed_S7_ne` in `ParityAndIntegralSums.lean`).
   - **Formalization**: Multiply the right-hand side by $1/2$ (`sumS₇_eq`).

8. **Section 6.1.5, Integral row sum $S_9(x)$ (lines 802, 806): Missing minus sign**
   - **Compiled claim**: Line 806 prints $S_9(x) = I(x, 1) = \frac{2\log(1-x)}{2-x}$.
   - **Note**: Because $I(x, y)$ starts with positive coefficients ($[x^1 y^0] I = 1$), the printed formula has $[x^1] = -1 \ne 1 = [x^1] S_9$ (`erratum_printed_S9_ne` in `ParityAndIntegralSums.lean`). In line 802, the top term $m = n$ also has $\binom{n-1}{n} = 0$ (`coeff_sumS₉_range_succ`).
   - **Formalization**: $S_9(x) = -\frac{2\log(1-x)}{2-x}$ (`sumS₉_eq`).

9. **Section 6.2.2, Proof of Theorem 6.2 (Equation (14), line 929): Sign discrepancy in intermediate step**
   - **Compiled claim**: Line 929 prints $I(x, x) = \frac{2\log(1-x)}{1+x-x^2} - \frac{\log(1+x)}{1+x-x^2}$.
   - **Note**: The first logarithmic term has `+` instead of `-`, yielding $[x^1] = -3 \ne 1 = [x^1] S_{10}$ (`erratum_iden6_proof_sign_ne` in `Identities.lean`). Theorem 6.2 itself holds as stated (`iden6`).
   - **Formalization**: $-\frac{2\log(1-x)}{1+x-x^2} - \frac{\log(1+x)}{1+x-x^2}$ (`sumS₁₀_eq_factored` and proof of `iden6`).

10. **Section 6.2.3, Statement and proof of Theorem 6.3 (Equation (15), lines 948–972): Missing outer $x$ factor and shifted upper sum bound**
    - **Compiled claim**: Line 957 writes $I(x,y) = \frac{\log(1+u(x,y))}{u(x,y)}$ (omitting the outer factor $x$), and line 952 states $\frac{1}{n\binom{n-1}{m}} = \sum_{k=0}^n (-1)^{n-k}\binom{k}{m}\binom{m}{n-k}\frac{1}{k+1}$.
    - **Note**: The printed sum fails at $(n, m) = (1, 0)$ ($1 \ne 1/2$) and $(n, m) = (2, 1)$ ($1/2 \ne 1/6$) (`erratum_iden5_printed_ne` in `Identities.lean`).
    - **Formalization**: Restore $I(x,y) = x\frac{\log(1+u(x,y))}{u(x,y)}$ (`genFunI_eq_X_zero_mul_subst`), yielding $\sum_{k=0}^{n-1} (-1)^{n-1-k}\binom{k}{m}\binom{m}{n-1-k}\frac{1}{k+1}$ for $n \ge 1$ (`iden5`).

11. **Section 6.3.1, Example 6.8 (line 1081): Incorrect evaluation of $J(1/2, 1/2)$**
    - **Compiled claim**: Line 1081 states $J(1/2, 1/2) = (\log 2)^2 + \mathrm{Li}_2(5/4) - \pi^2/6$.
    - **Note**: Omitting $(1 - 1/2)^{-1} = 2$ and doubling the dilogarithm argument from $5/8$ to $5/4$ renders the printed right-hand side false in all three standard interpretations (`erratum_example2_rhs_ne` in `AnalyticExamples.lean`): the complex principal value has nonzero imaginary part $-\pi\log(5/4)$, the real dilogarithm power series diverges at $5/4$, and the real part is strictly larger than `genFunJReal (1 / 2) (1 / 2)`.
    - **Formalization**: $J(1/2, 1/2) = 2\mathrm{Li}_2(5/8) + (\log 2)^2 - \pi^2/6$ (`example2_genFunJ_half_half_eq`, `example2_diag_sum_half_half`).

12. **Section 6.3.1, Example 6.9 (line 1089) and Section 6.3.2, Theorem 6.11 (Equation (20), line 1127): Shifted summation limits causing zero binomial denominators**
    - **Compiled claim (Example 6.9, line 1089)**: $\sum_{n \ge 1} 2^{-n} \sum_{m=1}^{n+1} \frac{1}{m\binom{n-m+1}{m-1}} = K(1/2, 1/2)$.
    - **Note**: For $\lfloor (n+2)/2 \rfloor < m \le n+1$ (starting at $n = 1, m = 2$), $\binom{n+1-m}{m-1} = 0$, and with `recipBinom` the printed series sums to $2 K(1/2, 1/2) - 1 > K(1/2, 1/2)$ (`erratum_example3_printed_lhs_ne` in `AnalyticExamples.lean`).
    - **Repair (Example 6.9)**: The diagonal expansion of $K(1/2, 1/2)$ is $\sum_{n \ge 1} 2^{-n} \sum_{m=1}^{\lfloor (n+1)/2 \rfloor} \frac{1}{m\binom{n-m}{m-1}}$ (`example3_repaired_diag_sum_half_half`), matching $S_{14}(1/2)$.
    - **Compiled claim (Theorem 6.11, Equation (20), line 1127)**: $\sum_{n=m}^{\infty} \frac{1}{n\binom{n-1}{m}} = \frac{1}{m}$ for $m \ge 2$.
    - **Discrepancy & Repair**: At the printed lower index $n = m$, $\binom{m-1}{m} = 0$ (`erratum_inf_col_I_lower_index` in `InfiniteColumnLimits.lean`); the positive-denominator sum begins at $n = m + 1$ (`inf_col_I_hasSum`).

## Source & Attribution

- **Title**: *A Family of Generating Functions for Reciprocal Binomial Coefficients and Its Applications*
- **Author(s)**: Dmitry Kruchinin, Vladimir Kruchinin
- **Copyright**: Copyright © 2026 Dmitry Kruchinin, Vladimir Kruchinin (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2602.07822 (`arXiv:2602.07822v1`); arXiv math.CO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every theorem, proposition, lemma, and numerical or asymptotic example across Sections 1–6 of the compiled TeX source—together with formal counterexamples and repairs for the formalization notes listed in `## Formalization Notes`—is formalized without `sorry` under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), building on the canonical Riordan array library in `PaperLib.Combinatorics.Riordan.Basic`.

All paper-specific declarations are scoped inside `namespace Papers.arxiv_2602_07822`.

## Module Overview

| Module | Paper Section(s) | Key Contents |
|:--- |:--- |:--- |
| `Papers/arxiv_2602_07822.lean` | Umbrella | Public re-export of all 13 paper modules |
| [`Basic.lean`](Papers/arxiv_2602_07822/Basic.lean) | Sections 1, 2.1–2.3 | `recipBinom`, `expRecipTriangle`, `bivCoeff`, `mkBiv`, bivariate derivatives/primitives, `dilogSeries`, `harmonicSeries`, `fibonacciSeries`, `altShiftedFibonacciSeries` |
| [`BivariateCalculus.lean`](Papers/arxiv_2602_07822/BivariateCalculus.lean) | Sections 2.4, 3.2, 4 | Bivariate composition (`bivCoeff_subst_powerSeries`), `diagSubst`, `polyYToMv` / `PowerSeries.evalY` lifting, `evenRowExtract`, `evenColExtract`, `oddRowExtract`, `oddColExtract` |
| [`MainGeneratingFunction.lean`](Papers/arxiv_2602_07822/MainGeneratingFunction.lean) | Section 3.1 | `prudnikov_identity`, `auxF`, `signedPascalRiordan`, `genFunA` (Theorem 3.1, Equation (5)), `genFunA_eq_riordan_comp`, `bivCoeff_genFunA`, Note 1 disproofs |
| [`ParityFamily.lean`](Papers/arxiv_2602_07822/ParityFamily.lean) | Section 3.2 | `genFunA₁`–`genFunA₄`, `*_subst_sq`, `*_explicit_sq`, row/column parity decomposition, Formalization notes 2–3 disproofs |
| [`IntegralFamily.lean`](Papers/arxiv_2602_07822/IntegralFamily.lean) | Section 4 | `divX`, `genFunI`, `genFunJ`, `genFunK`, parity variants `I₁..K₄`, `table1_coefficients`, Note 2 disproofs for `I₃..K₄` |
| [`SumsGeneratingFunctions.lean`](Papers/arxiv_2602_07822/SumsGeneratingFunctions.lean) | Sections 6.1.1–6.1.3 | `psDivX`, `mkPolyY`, `rowSumWeightedSeries` (Section 6.1.2), `rowSumFullSeries_eq`, `diagSumSeries` (`A_diag`), Formalization notes 5–6 disproofs |
| [`ParityAndIntegralSums.lean`](Papers/arxiv_2602_07822/ParityAndIntegralSums.lean) | Sections 6.1.4–6.1.5 | Parity sums `sumS₁`–`sumS₈` (`S₁(x²), S₃, S₅(x²), S₇`), integral sums `sumS₉`–`sumS₁₄`, Formalization notes 7–8 disproofs |
| [`Identities.lean`](Papers/arxiv_2602_07822/Identities.lean) | Section 6.2 | Combinatorial identities `iden7`, `iden6`, `iden5` (repaired), `iden_diff`, `idenPascal`, `idenLi`, and Formalization notes 9–10 disproofs |
| [`AnalyticConvergence.lean`](Papers/arxiv_2602_07822/AnalyticConvergence.lean) | Sections 3.1, 5.1, 5.5 | Integral evaluation of `auxF`, `genFunAReal`, `genFunAComplex`, `genFunA_complex_hasSum`, `genFunA_real_hasSum`, domain checks, Note 4 disproofs |
| [`AnalyticIntegral.lean`](Papers/arxiv_2602_07822/AnalyticIntegral.lean) | Section 5.2 | Analytic `genFunIReal`, `genFunIComplex`, `genFunJReal`, `genFunKReal`, and `HasSum` theorems |
| [`AnalyticParity.lean`](Papers/arxiv_2602_07822/AnalyticParity.lean) | Section 5.3 | Analytic `genFunA₁Real`–`genFunA₄Real`, `parity_domain_row_equiv`, `HasSum` for `A₁..A₄`, summability of `I₁..K₄` |
| [`AnalyticExamples.lean`](Papers/arxiv_2602_07822/AnalyticExamples.lean) | Section 6.3.1 | Examples 6.7–6.9 (`example1_row_sum_half`, `example2_diag_sum_half_half`, `example3_row_sum_half_half`, `example3_repaired_diag_sum_half_half`), Formalization notes 11–12 disproofs |
| [`InfiniteColumnLimits.lean`](Papers/arxiv_2602_07822/InfiniteColumnLimits.lean) | Sections 5.4, 6.3.2–6.3.3 | Column decay bounds, Abel/uniform limits as `x → 1⁻`, `inf_col_A_hasSum`, `inf_col_I_hasSum`, `evenRowColConst`, `alternating_col_hasSum`, `inf_col_A1_hasSum`, Note 12 disproof |
