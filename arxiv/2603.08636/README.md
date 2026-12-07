# Convolved Numbers of $k$-Sections of the Fibonacci Sequence (`arXiv:2603.08636v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The notes below record mathematical inaccuracies identified in the compiled LaTeX source
`Sequences__1_.tex` (`arXiv:2603.08636v2`) during Lean 4
formalization. Each discrepancy is accompanied by a compiling counterexample on canonical carriers
in `Papers/arxiv_2603_08636/FurtherIdentities.lean` and the corrected mathematical statement.

1. **Sign discrepancy in Binet's formula for Lucas numbers (`Sequences__1_.tex:231`, Eq. (7))**
   - **Printed statement**: $L_n = \varphi^n - (-\varphi)^{-n}$.
   - **Note**: The minus sign between the two terms yields $\varphi^n + (-1)^{n-1}\varphi^{-n}$,
     which equals $\sqrt{5} F_n$ rather than $L_n$. At $n = 1$, $L_1 = 1$, whereas
     $\varphi^1 - (-\varphi)^{-1} = \varphi + \varphi^{-1} = \sqrt{5} \neq 1$.
   - **Formalization**: Disproved at $n = 1$ in `erratum_eq7_counterexample`; the corrected identity
     $(L_n : \mathbb{R}) = \varphi^n + (-\varphi)^{-n}$ is proved in `coe_lucas_eq_inv_goldenRatio`
     (`Defs.lean`).

2. **Index shift in generating functions of $k$-sections (`Sequences__1_.tex:246`)**
   - **Printed statement**: $\hat{f}_0(z) = f(z),\; \hat{f}_1(z) = \hat{f}(z)$.
   - **Note**: In the paper's notation (`Sequences__1_.tex:149, 236–245`), $f(z) = \frac{z}{1 - z - z^2}$ is the generating function of $F_n = \Phi_{n,1}$ ($k = 1$) and $\hat{f}(z) = \frac{z}{1 - 3z + z^2}$ is the generating function of $F_{2n} = \Phi_{n,2}$ ($k = 2$). At $k = 0$, the index falls outside the domain $k \ge 1$ ($F_0 = 0$) and the rational denominator $1 - L_0 z + (-1)^0 z^2 = 1 - 2z + z^2 \neq 1 - z - z^2$; meanwhile at $k = 1$, $\hat{f}_1(z) = f(z) \neq \hat{f}(z)$ (their $z^2$-coefficients are $\Phi_{2,1} = 1 \neq 3 = F_4 = \Phi_{2,2}$).
   - **Formalization**: Both discrepancies are proved in `erratum_section_index_shift_counterexample` (`FurtherIdentities.lean`); the corrected identifications $\hat{f}_1(z) = f(z)$ and $\hat{f}_2(z) = \hat{f}(z)$ are proved in `fibSectionPowerSeries_one` and `fibSectionPowerSeries_two` (`GeneratingFunctions.lean`).

3. **Lower summation limit in explicit expansion of $U_n(t)$ (`Sequences__1_.tex:256`)**
   - **Printed statement**: $U_n(t) = \sum_{j=1}^{\lfloor n/2 \rfloor} (-1)^j \binom{n-j}{j} 2^{n-2j} t^{n-2j}$.
   - **Note**: Starting the sum at $j = 1$ omits the leading $j = 0$ term $(2t)^n$, making
     the sum empty ($0$) for $n = 0$ and $n = 1$. At $n = 1, t = 1$, $U_1(1) = 2 \neq 0$.
   - **Formalization**: Disproved at $n = 1, t = 1$ in `erratum_chebyshev_lower_limit_counterexample`;
     the corrected sum from $j = 0$ to $\lfloor n/2 \rfloor$ is proved in `chebyshevU_eval_eq_sum`
     (`ChebyshevDerivatives.lean`).

4. **Odd-$k$ imaginary prefactor and convolution parameter in Eq. (12) (`Sequences__1_.tex:289`)**
   - **Printed statement**:
     $F_{2n}^{(s)} = \frac{(-i)^{n-1}}{2^s s!} U_{n+s-1}^{(s)}\!\left(\frac{3}{2}\right)$.
   - **Note**: Because $k = 2$ is even, Eq. (20) carries no $(-i)^{n-1}$ prefactor, and
     evaluating at $z = \frac{1}{2} L_2 = \frac{3}{2}$ yields $\Phi_{n,2}^{(s)}$ rather than
     $F_{2n}^{(s)}$ (these agree only at $s = 0$, where $\Phi_{n,2}^{(0)} = F_{2n}$). At $n = 2,
     s = 0$, the printed expression equals $(-i)^1 U_1(3/2) = -3i \neq 3 = F_4$.
   - **Formalization**: Disproved at $n = 2, s = 0$ in `erratum_eq12_counterexample`; the corrected
     identities for $\Phi_{n,2}^{(s)}$ and $F_{2n}$ are proved in
     `coe_convolvedFibSection_two_eq_chebyshevU` and `coe_fib_two_mul_eq_chebyshevU`
     (`GeneratingFunctions.lean`).

5. **Exponent typo in Binet prefactor reduction (`Sequences__1_.tex:327`)**
   - **Printed statement**:
     $\frac{\varphi^{-n+1}}{(1 + \varphi^2)^{2s+1}} = \frac{\varphi^{-n}\varphi^{-s}}{(\varphi + \varphi^{-1})^{2s}(\varphi + \varphi^{-1})}$.
   - **Note**: Since $1 + \varphi^2 = \varphi(\varphi + \varphi^{-1})$, the numerator factor
     after cancelling $\varphi^{2s+1}$ against $\varphi^{-n+1}$ is $\varphi^{-n}\varphi^{-2s}$, not
     $\varphi^{-n}\varphi^{-s}$. At $n = 1, s = 1$, the printed equation fails since
     $\varphi^{-1}\varphi^{-1} \neq \varphi^{-1}\varphi^{-2}$.
   - **Formalization**: The printed equation at $n = 1, s = 1$ has a counterexample formalized in
     `erratum_binet_prefactor_counterexample`; the corrected identity is proved in
     `goldenRatio_binet_prefactor_eq` (`BinetExplicit.lean`).

6. **Denominator sign for even $k$ in Binet formula for $\Phi_{n,k}^{(s)}$ (`Sequences__1_.tex:28, 396, 475`)**
   - **Printed statement**:
     $\Phi_{n,k}^{(s)} = \frac{\varphi^{-k(n + 2s)}}{(\varphi^k + \varphi^{-k})^{2s + 1}} \sum_{j=0}^s (-1)^{(k-1)j} \binom{n+2s}{j}\binom{n+s-1-j}{n-1}\left(-(-1)^{kn}\varphi^{2kj} + \varphi^{2k(n+2s-j)}\right)$.
   - **Note**: For odd $k$, $\varphi^k - (-\varphi)^{-k} = \varphi^k + \varphi^{-k}$, whereas for
     even $k$, $\varphi^k - (-\varphi)^{-k} = \varphi^k - \varphi^{-k} = \sqrt{5} F_k$. Using
     $(\varphi^k + \varphi^{-k})^{2s+1} = (L_k)^{2s+1}$ for even $k = 2$ at $n = 1, s = 0$ yields
     $\frac{\sqrt{5}}{3} \neq 1 = \Phi_{1,2}^{(0)}$.
   - **Formalization**: Disproved at $n = 1, k = 2, s = 0$ in
     `erratum_even_k_binet_denom_counterexample`; the unified formula with denominator
     $(\varphi^k - (-\varphi)^{-k})^{2s+1}$ is proved in `coe_convolvedFibSection_eq_binet_alt`
     (`BinetExplicit.lean`).

7. **Transcription typo in inline sequence for $\Phi_{n,3}^{(1)}$ (`Sequences__1_.tex:421`)**
   - **Printed statement**: $\{\Phi_{n,3}^{(1)}\}_{n=1}^\infty = \{1, 8, 50, 280, 1476, 7472, 36836, \ldots\}$.
   - **Note**: The fifth term ($n = 5$) is $\Phi_{5,3}^{(1)} = 1475$, as correctly listed in
     Table 3 (`Sequences__1_.tex:443`), rather than $1476$.
   - **Formalization**: Disproved in `erratum_phi_five_three_one_counterexample`; the full row of
     Table 3 is verified in `convolvedFibSection_table3_s1` (`Defs.lean`).

8. **Leading coefficient in closed form for $\Phi_{4,k}^{(s)}$ (`Sequences__1_.tex:552`)**
   - **Printed statement**:
     $\Phi_{4,k}^{(s)} = \frac{1}{2}(s+1)(s+2)(s+3)(L_k)^3 - (s+1)(s+2)(-1)^k L_k$.
   - **Note**: Evaluating Eq. (20) with $\frac{1}{2^s s!} U_{3+s}^{(s)}(z) =
     \frac{4}{3}(s+1)(s+2)(s+3)z^3 - 2(s+1)(s+2)z$ at $z = \frac{1}{2} L_k$ (or $\frac{i}{2} L_k$)
     gives leading coefficient $\frac{4}{3} \cdot \frac{1}{8} = \frac{1}{6}$, matching Eq. (26)
     (`Sequences__1_.tex:581`). At $k = 1, s = 0$, the printed formula gives $5 \neq 3 = \Phi_{4,1}^{(0)}$.
   - **Formalization**: Disproved at $k = 1, s = 0$ in `erratum_phi_four_k_coeff_counterexample`;
     the corrected formula with leading coefficient $\frac{1}{6}$ is proved in
     `coe_convolvedFibSection_four_eq` (`FurtherIdentities.lean`).

## Source & Attribution

- **Title**: *Convolved Numbers of $k$-sections of the Fibonacci Sequence: Properties, Consequences*
- **Author(s)**: Vitaly M. Khamitov, Dmitriy Dmytryshyn, Alexander Stokolos, Daniel Gray
- **Copyright**: Copyright © 2026 Vitaly M. Khamitov, Dmitriy Dmytryshyn, Alexander Stokolos, Daniel Gray (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2603.08636 (`arXiv:2603.08636v2`); arXiv math.CA (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This directory contains a formalization in Lean 4 of Vitaly M. Khamitov, Dmitriy Dmytryshyn,
Alexander Stokolos, and Daniel Gray, *"Convolved Numbers of $k$-sections of the Fibonacci
Sequence: Properties, Consequences"*, `arXiv:2603.08636v2`
(`Sequences__1_.tex`).

All definitions, recurrences, generating-function identities, Chebyshev derivative expansions,
Binet-type formulas, differential recurrences, numerical tables, and Section 6 corollaries from
the paper are formalized on canonical `Mathlib` and `PaperLib` carriers (`Nat.fib`, `Nat.lucas`,
`Real.goldenRatio`, `Polynomial.Chebyshev.U`, and `PowerSeries`) and proved under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`) inside `namespace Papers.arxiv_2603_08636`.
Non-mathematical remarks regarding OEIS lookup coverage (`Sequences__1_.tex:336, 419–423`) are
informal commentary rather than mathematical assertions; the accompanying mathematical identities
and table entries are formalized in full.

## Module Structure

- [`Papers/arxiv_2603_08636.lean`](Papers/arxiv_2603_08636/): Root entrypoint re-exporting all six
  modules of the formalization.
- [`Defs.lean`](Papers/arxiv_2603_08636/Defs.lean): Definitions of $k$-sections `fibSection` ($\Phi_{n,k} = F_{nk}/F_k$),
  $s$-fold convolved Fibonacci numbers `convolvedFib` ($F_n^{(s)}$), and $s$-fold convolved
  $k$-sections `convolvedFibSection` ($\Phi_{n,k}^{(s)}$), together with Binet's formula for
  `Nat.lucas`, basic recurrences ((1)–(5)), and numerical Tables 1–3.
- [`GeneratingFunctions.lean`](Papers/arxiv_2603_08636/GeneratingFunctions.lean): Formal power series generating functions
  for $F_n$, $\Phi_{n,k}$, $F_n^{(s)}$, and $\Phi_{n,k}^{(s)}$, the linear recurrence form
  $\Lambda(x_{n+2s+2}, \ldots, x_n) = 0$ (Section 5), and representations via $s$-th derivatives
  of Chebyshev polynomials of the second kind ((11), (20)).
- [`ChebyshevDerivatives.lean`](Papers/arxiv_2603_08636/ChebyshevDerivatives.lean): Explicit polynomial expansion of
  $U_n^{(s)}(z)$, linearization (16) of $2^s (1 - z^2)^s U_{n+s-1}^{(s)}(z)$ into
  undifferentiated Chebyshev polynomials, and rational Binet-type expansions
  (14)–(15) at $z = \frac{1}{2}(w + w^{-1})$.
- [`BinetExplicit.lean`](Papers/arxiv_2603_08636/BinetExplicit.lean): Binet-type formulas (17) for $F_n^{(s)}$
  and $\Phi_{n,k}^{(s)}$, explicit Fibonacci expansions (18) and (21), Lucas
  polynomial expansion (3), and the combinatorial identity (22).
- [`DifferentialRecurrence.lean`](Papers/arxiv_2603_08636/DifferentialRecurrence.lean): Differentiated Chebyshev identity,
  differential recurrence (19) in the convolution order $s$, closed-form evaluations of
  $\frac{1}{2^s s!} U_{2+s}^{(s)}(z)$ and $\frac{1}{2^s s!} U_{3+s}^{(s)}(z)$, and the Section 6
  convolution and binomial-Fibonacci sum identities.
- [`FurtherIdentities.lean`](Papers/arxiv_2603_08636/FurtherIdentities.lean): Low-order ($s = 1, 2$) specializations,
  combined recurrence, closed-form polynomial expressions in $s$ and $L_k$ for small $n$,
  identities (23)–(26), all small-$s$ corollaries of Section 6, and formal
  counterexamples for formalization notes.
- `## Formalization Notes`: Documentation of mathematical typos and inaccuracies in
  `arXiv:2603.08636v2` together with their formal counterexamples and corrected statements.
