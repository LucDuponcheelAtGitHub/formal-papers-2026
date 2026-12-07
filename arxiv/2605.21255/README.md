# Generating Function of OEIS A348410 via Diagonalization and Bala's Harmonic Identity (`arXiv:2605.21255`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

- **Paper**: Helmut Prodinger, *The generating function of A348410 in OEIS using the diagonal method and another sequence (A001008) from OEIS*, `arXiv:2605.21255` (`A348410.tex`).

### 1. Index Range $m \ge 1$ on the Holonomic Recurrence for $a_m$ (`A348410.tex`, Section 2, lines 176–180)

In Section 2 (`A348410.tex`, lines 176–180), the order-4 holonomic recurrence for the coefficients $a_m = [x^m](1 - x)^{-m}(1 - x^2)^{-m}$ of $g(z) = \sum_{n \ge 0} a_n z^n$ obtained via `Gfun` is displayed without an explicit lower bound on the index $m$:
\[
\begin{aligned}
&2680(4m+1)(2m+1)(4m+3)a_m \\
&\quad + (2909610 + 5084335m + 2915850m^2 + 552965m^3)a_{m+1} \\
&\quad + (-2005464 - 927852m + 180504m^2 + 90732m^3)a_{m+2} \\
&\quad - 64(m+3)(1759m^2 + 8778m + 12080)a_{m+3} \\
&\quad + 7168(m+4)(m+3)(2m+7)a_{m+4} = 0.
\end{aligned}
\]

#### Mathematical explanation

The underlying third-order polynomial linear differential operator $\mathcal{L}$ derived from the quartic algebraic equation (`A348410.tex`, line 174) satisfies the inhomogeneous differential identity
\[
\mathcal{L}(g)(z) = -38400 + 47040 z + 2010 z^2,
\]
whose coefficient of $z^{m+2}$ equals the left-hand side of the displayed recurrence. Because $[z^2]\mathcal{L}(g)(z) = 2010 \ne 0$ while $[z^{m+2}]\mathcal{L}(g)(z) = 0$ for every $m \ge 1$, the homogeneous recurrence holds for all $m \ge 1$, whereas at $m = 0$ (using $a_0 = 1$, $a_1 = 1$, $a_2 = 5$, $a_3 = 19$, $a_4 = 85$) the left-hand side evaluates to
\[
8040\cdot 1 + 2909610\cdot 1 - 2005464\cdot 5 - 2319360\cdot 19 + 602112\cdot 85 = 2010 \ne 0.
\]
(In Maple's `gfun[diffeqtorec]`, this corresponds to supplying five initial values $a_0, \dots, a_4$ for an order-4 recurrence.)

#### Lean 4 formalization (under standard Lean axioms)

In `Papers/arxiv_2605_21255/AlgebraicRecurrence.lean`:
- **Exact inhomogeneous differential identity**: `Papers.arxiv_2605_21255.a348410DiffOp_a348410Series` and `Papers.arxiv_2605_21255.coeff_add_two_a348410DiffOp_a348410Series`.
- **Boundary evaluation at $m = 0$ (counterexample to $m = 0$ homogeneity)**: `Papers.arxiv_2605_21255.a348410RecurrenceLhs_zero` (`a348410RecurrenceLhs 0 = 2010`) and `Papers.arxiv_2605_21255.a348410RecurrenceLhs_zero_ne_zero` (`a348410RecurrenceLhs 0 ≠ 0`).
- **Complete characterization and sharp recurrence for $m \ge 1$**: `Papers.arxiv_2605_21255.a348410RecurrenceLhs_eq_ite` (`a348410RecurrenceLhs m = if m = 0 then 2010 else 0`), `Papers.arxiv_2605_21255.a348410RecurrenceLhs_succ`, and `Papers.arxiv_2605_21255.a348410_holonomic_recurrence` (proving the displayed homogeneous recurrence for all $m \ge 1$).

## Source & Attribution

- **Title**: *The generating function of A348410 in OEIS using the diagonal method and another sequence (A001008) from OEIS*
- **Author(s)**: Helmut Prodinger
- **Copyright**: Copyright © 2026 Helmut Prodinger (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2605.21255 (`arXiv:2605.21255v2`); arXiv math.CO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This directory formalizes the results and derivations of Helmut Prodinger's note (`A348410.tex`, `arXiv:2605.21255`) in Lean 4 inside `namespace Papers.arxiv_2605_21255`. All definitions and proofs are verified under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and no additional axioms.

1. **OEIS A348410 via the Hautus–Klarner diagonal method (Sections 1–2)**:
   - Defines $a_n = [x^n](1 - x)^{-n}(1 - x^2)^{-n}$, its generating series $g(z) = \sum_{n \ge 0} a_n z^n$, and the bivariate generating series $F(x, y) = \sum_{n \ge 0} y^n (1 - x)^{-n}(1 - x^2)^{-n} = \frac{(1 + x)(1 - x)^2}{1 - x - x^2 + x^3 - y}$, together with initial values $a_0, \dots, a_7$ (`1, 1, 5, 19, 85, 376, 1715, 7890`).
   - Constructs the unique bounded formal root series $s_4(z) = 1 + z + 3z^2 + 9z^3 + 32z^4 + 119z^5 + 466z^6 + 1881z^7 + \cdots$ of the quartic kernel denominator $-1 + t - z t^2 - z^2 t^3 + z^3 t^4 = 0$, the formal Laurent expansion of $s_1(z)$, and the formal Puiseux expansions of $s_2(z), s_3(z)$ in $\sqrt{z}$.
   - Proves both the algebraic diagonal formula over arbitrary commutative rings and the complex-analytic contour integral and Cauchy residue derivation $g(z) = \frac{1 - s_4(z)^2 z^2}{1 - z s_4(z) - 4 z^2 s_4(z)^2}$ for $|z| < 1/32$, with root separation $|s_4(z)| < 2 < |s_1|, |s_2|, |s_3|$.
   - Derives the degree-$3$ polynomial reduction of $g(z)$ in $s_4(z)$, the quartic algebraic equation
     $$(256z^2 + 107z - 32)g^4 + (-256z^2 - 107z + 32)g^3 + 12z(8z + 3)g^2 - 4z(4z + 1)g + z^2 = 0$$
     together with formal power series uniqueness under $g(0) = 1$, the inhomogeneous order-$3$ linear differential equation $\mathcal{L}(g)(z) = -38400 + 47040 z + 2010 z^2$, and the order-$4$ holonomic recurrence for $a_m$ ($m \ge 1$).
2. **Bala's $m$-representation of the harmonic numbers / OEIS A001008 (Section 3)**:
   - Formalizes Prodinger's generating-function proof of
     $$H_n = \frac{1}{m}\sum_{k=1}^n \frac{(-1)^{k+1}}{k}\binom{mk}{k}\binom{n + (m - 1)k}{n - k} \qquad (m \ge 1,\; n \ge 0)$$
     by reindexing the right-hand side generating series $\mathcal{S}(z)$, passing to $u = -z(1 - z)^{-m} = w(1 + w)^{-m}$, identifying the Raney generalized binomial series $\mathcal{B}_m(u) = 1 + w$, applying Graham–Knuth–Patashnik equation (5.61), integrating the differentiated form to $\frac{1}{m}\sum_{k \ge 1} \frac{1}{k}\binom{mk}{k} u^k = \log(1 + w)$, and concluding $\mathcal{S}(z) = -(1 - z)^{-1}\log(1 - z) = \sum_{n \ge 1} H_n z^n$, along with the initial OEIS A001008 numerator evaluations.

## Module Map

- `Papers/arxiv_2605_21255.lean`: entry module re-exporting all four submodules.
- `Papers/arxiv_2605_21255/Defs.lean`: `a348410`, `a348410Series`, `bivariateCoeff`, `bivariateSeries`, `kernelNumerPoly`, `kernelDenomPoly`, `derivative_kernelDenomPoly`, and `smallRootSeries` ($s_4(z)$) with uniqueness and initial coefficients.
- `Papers/arxiv_2605_21255/DiagonalResidue.lean`: bivariate diagonal extraction, formal algebraic rational identity, formal Laurent/Puiseux expansions (`largeRootOne`, `puiseuxRootTwo`, `puiseuxRootThree`), complex-analytic contour integral (`complexGeneratingG_eq_circleIntegral`), root separation (`exists_largeRoots_kernelDenomPoly`), and Cauchy residue evaluation (`complexGeneratingG_eq_residue`, `complexGeneratingG_eq_div_complexSmallRoot`).
- `Papers/arxiv_2605_21255/AlgebraicRecurrence.lean`: degree-$3$ polynomial reduction in $s_4(z)$ (`algebraicDenom_mul_a348410Series`, `a348410Series_eq_poly_smallRootSeries_div`), quartic algebraic equation and uniqueness (`a348410Series_quartic_eq`, `existsUnique_a348410Series_quartic`), inhomogeneous order-$3$ ODE (`a348410DiffOp_a348410Series`), exact recurrence evaluation (`a348410RecurrenceLhs_eq_ite`), $m = 0$ boundary evaluation (`a348410RecurrenceLhs_zero`), and the order-$4$ holonomic recurrence for $m \ge 1$ (`a348410_holonomic_recurrence`).
- `Papers/arxiv_2605_21255/HarmonicIdentity.lean`: `balaHarmonicSum`, `balaGeneratingSeries`, substitution series `balaSubstZ`/`balaSubstW`, generalized binomial evaluation steps, logarithmic identity, `balaGeneratingSeries_eq_harmonicSeries`, `harmonic_eq_one_div_mul_sum_choose`, `mul_harmonic_eq_sum_choose`, and OEIS A001008 initial numerators.

Reusable background on bivariate diagonals (`PaperLib.Combinatorics.Analytic.BivariateDiagonal`) and generalized binomial / harmonic generating series (`PaperLib.Combinatorics.Analytic.GeneralizedBinomial`) is developed in `PaperLib/Combinatorics/Analytic/` under standard Lean axioms.
