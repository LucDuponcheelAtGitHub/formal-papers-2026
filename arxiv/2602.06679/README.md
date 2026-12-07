# Formalization of *A supercongruence fantasy on Fibonacci and Lucas (after Guillera)* (`arxiv-2602.06679`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of:

> Wadim Zudilin, *A supercongruence fantasy on Fibonacci and Lucas (after Guillera)*, preprint dated
> 5 February 2026 (`arXiv:2602.06679v1`).

---

## Source & Attribution

- **Title**: *A supercongruence fantasy on Fibonacci and Lucas (after Guillera)*
- **Author**: Wadim Zudilin (Department of Mathematics, IMAPP, Radboud University, Nijmegen,
  Netherlands)
- **Copyright**: Copyright © 2026 Wadim Zudilin, retained under the source license below.
- **Source**: https://arxiv.org/abs/2602.06679 (formalized version: `arXiv:2602.06679v1`,
  `2026-02-05_fibolucas.tex`).
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`),
  https://creativecommons.org/licenses/by/4.0/ (full legal code:
  https://creativecommons.org/licenses/by/4.0/legalcode).
- **Disclaimer of Warranties**: The original paper is provided under `CC BY 4.0` without warranties
  of any kind, as set forth in Section 5 of the Creative Commons Attribution 4.0 International
  Public License (https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: The Lean 4 modules in `Papers/arxiv_2602_06679.lean` and
  `Papers/arxiv_2602_06679/*.lean` together with `README.md` are an AI-generated formalization
  adapted from `arXiv:2602.06679v1`, translating and formalizing its mathematical definitions,
  series identities, arithmetic reductions, and open supercongruence conjectures in Lean 4
  (distributed under Apache-2.0). No endorsement by or affiliation with the original author is
  implied.

---

## Conditional Hypotheses

- **Explicit conjecture/preprint hypotheses (not kernel axioms):**
  - `NumberTheory.AlmkvistGuilleraPiSqConjecture` (`PaperLib.NumberTheory.AperyNumbers.Basic`,
    eq. `\eqref{eq8}` marked $\overset{?}{=}$) is assumed explicitly only on conditional theorem
    `Papers.arxiv_2602_06679.tendsto_s3_s4_of_almkvistGuilleraPiSqConjecture`.
  - The twelve open supercongruence conjectures in `Papers.arxiv_2602_06679`
    (`GuilleraFibLucasS1PrimeConjecture`, `GuilleraFibLucasS2PrimeConjecture`,
    `ZudilinS1PrimePowConjecture`..`ZudilinS6PrimePowConjecture`,
    `ZudilinS1HalfPrimePowConjecture`..`ZudilinS4HalfPrimePowConjecture`, eqs.
    `\eqref{eq5}`–`\eqref{eq7}` and `\eqref{eq9}`–`\eqref{eq11}` marked $\overset{?}{\equiv}$)
    are defined as `Prop` predicates and assumed only as explicit hypotheses on conditional
    specializations (`toPrimeConjecture`, `toHalf_one`).

---

## Mathematical Scope

Zudilin's preprint `arXiv:2602.06679v1` shows how rationalizing irrational Ramanujan- and
Ramanujan–Sato-type series for $1/\pi$ and $1/\pi^2$ produces hypergeometric and Apéry-type sums
weighted by Fibonacci numbers $F_n$ (canonical `Nat.fib`), Lucas numbers $L_n$ (canonical
`Nat.lucas` from `PaperLib.Data.Nat.Zeckendorf`), Apéry numbers $A_n$ (canonical
`Nat.aperyNumber` from `PaperLib.NumberTheory.AperyNumbers.Basic`), and Pell–Lucas numbers
$U_n, V_n$, and formulates twelve open supercongruence families (`\eqref{eq5}`–`\eqref{eq7}` and
`\eqref{eq9}`–`\eqref{eq11}`, marked $\overset{?}{\equiv}$ in the paper) alongside Almkvist and
Guillera's open $1/\pi^2$ conjecture (`\eqref{eq8}`, marked $\overset{?}{=}$).

- **Unconditional theorems under standard Lean axioms (`propext`, `Classical.choice`,
  `Quot.sound`; `0` `sorry`s and `0` custom or `megatheorem` axioms)**:
  - All sequence definitions, Binet decompositions, quadratic minimal polynomials, formal ordinary
    generating functions in `PowerSeries ℚ`, analytic ordinary generating functions in `ℝ`, and
    order-$1$ versus higher-order linear recurrence comparisons (including explicit `1 < E.order`
    instantiations) for $F_n$, $L_n$, $F_{8n}$, $L_{8n}$, $F_{15n}$, $L_{15n}$, $U_n$, $V_n$, the
    hypergeometric inputs $\binom{2n}{n}^3 / 2^{12n}$ and
    $(-1)^n \binom{2n}{n}^4 \binom{3n}{n} / 2^{6n}$, and the Apéry numbers $A_n$.
  - Unconditional proofs (using shared first-principles elliptic-integral, singular-modulus, and
    Apéry-number modular-series theorems in `PaperLib`) of Ramanujan's golden-ratio $1/\pi$
    series and Guillera's conjugate companion (with $42\sqrt{5}$ in place of the printed
    $45\sqrt{5}$; see `## Formalization Notes`), Guillera's two rational Fibonacci–Lucas $1/\pi$
    series (`\eqref{eq3}` and `\eqref{eq4}`), and Chan and Zudilin's Ramanujan–Sato Apéry $1/\pi$
    series.
  - Exact termwise and partial-sum rationalizations relating Ramanujan–Guillera's $1/\pi$ pair to
    $S_1(N), S_2(N)$, Almkvist–Guillera's conjectural $1/\pi^2$ series and its diverging formal
    conjugate companion to $S_3(N), S_4(N)$, and Chan–Zudilin's Apéry $1/\pi$ series and its
    diverging formal conjugate companion to $S_5(N), S_6(N)$, including proofs that the individual
    infinite series underlying $S_3, S_4, S_5, S_6$ diverge in `ℝ`.
  - Unconditional $M$-adic integrality of $S_1(N), \dots, S_6(N)$, $s = 1$ equivalence of
    `\eqref{eq6}` and `\eqref{eq7}` to `\eqref{eq5}` via upper-half $p$-adic vanishing modulo
    $p^3$, upper-half modulo-$p^4$ reduction from `\eqref{eq9}` at $s = 1$ to `\eqref{eq10}` at
    $s = 1$, concrete sharpness of the weaker $p^{4s}$ modulus on half-truncations ($p = 7$ for
    $S_4$ and $p = 11$ for $S_3, S_4$, where $p^4$ holds and $p^5$ fails), refutation of the sole
    exceptional case $S_6(3^1)$ modulo $3^3$ alongside its validity modulo $3^2$ and recovery at
    $(3, 2)$ and $(5, 1)$, and verified prime and prime-power instances across all families.

---

## Formalization Notes

One minor repairable typographical discrepancy in the quoted golden-ratio $1/\pi$ series
`\eqref{eq1}` and its algebraic-conjugate companion `\eqref{eq2}` in `arXiv:2602.06679v1`
(`2026-02-05_fibolucas.tex`, lines 50 and 57) is documented below
alongside compiling Lean 4 counterexamples to the literally printed identities and unconditional
proofs of the repaired formulas under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`):

1. **Typographical coefficient $45\sqrt{5}$ instead of $42\sqrt{5}$ in `\eqref{eq1}` and `\eqref{eq2}` (`2026-02-05_fibolucas.tex:50` and `2026-02-05_fibolucas.tex:57`, `arXiv:2602.06679v1`)**:
   - **Compiled source equations**:
     $$\sum_{n=0}^\infty {\binom{2n}{n}}^3 \bigl((30 + 45\sqrt{5})n + (-1 + 5\sqrt{5})\bigr)
       \frac{(-1/\varphi)^{8n}}{2^{12n}} = \frac{32}{\pi},$$
     $$\sum_{n=0}^\infty {\binom{2n}{n}}^3 \bigl((30 - 45\sqrt{5})n + (-1 - 5\sqrt{5})\bigr)
       \frac{\varphi^{8n}}{2^{12n}} = -\frac{96}{\pi}.$$
   - **Mathematical explanation**: In Ramanujan's 1914 paper (*Quart. J. Math.* **45** (1914),
     350–372, §14, eq. (43)) and Guillera's 2020 note (*Amer. Math. Monthly* **127** (2020),
     no. 2, 159), the linear factor is
     $(30 + 42\sqrt{5})n + (-1 + 5\sqrt{5}) = 6(5 + 7\sqrt{5})n + (-1 + 5\sqrt{5})$ in
     `\eqref{eq1}` and its $\mathbb{Q}(\sqrt{5})$-conjugate $(30 - 42\sqrt{5})n + (-1 - 5\sqrt{5})$
     in `\eqref{eq2}`, with $42\sqrt{5}$ rather than $45\sqrt{5}$. Substituting the Binet
     decompositions $(-1/\varphi)^{8n} = (L_{8n} - \sqrt{5}\, F_{8n})/2$ and
     $\varphi^{8n} = (L_{8n} + \sqrt{5}\, F_{8n})/2$ into $(30 \pm C\sqrt{5})n + (-1 \pm 5\sqrt{5})$
     yields the rationalized coefficients $(-30 F_{8n} + C L_{8n})n$ and
     $(5 C F_{8n} - 30 L_{8n})n$, which match the coefficients $(-30 F_{8n} + 42 L_{8n})n$ and
     $(210 F_{8n} - 30 L_{8n})n$ printed immediately afterwards in `\eqref{eq3}` and
     `\eqref{eq4}` (`2026-02-05_fibolucas.tex:63` and `2026-02-05_fibolucas.tex:67`) precisely
     when $C = 42$ ($5 \cdot 42 = 210$). Consequently, `\eqref{eq3}` and `\eqref{eq4}` and all
     subsequent truncated sums $S_1(N), \dots, S_6(N)$ in `arXiv:2602.06679v1` hold verbatim.
   - **Compiling Lean 4 counterexamples to the literally printed equations**:
     In `Papers/arxiv_2602_06679/RamanujanGoldenSeries.lean` (under standard Lean axioms):
     - `Papers.arxiv_2602_06679.summable_ramanujanGoldenPiLiteralTerm`,
       `Papers.arxiv_2602_06679.lt_tsum_ramanujanGoldenPiLiteralTerm`,
       `Papers.arxiv_2602_06679.tsum_ramanujanGoldenPiLiteralTerm_ne`, and
       `Papers.arxiv_2602_06679.not_hasSum_ramanujanGoldenPiLiteralTerm` prove that the literally
       printed `\eqref{eq1}` series (`Papers.arxiv_2602_06679.ramanujanGoldenPiLiteralTerm`)
       converges unconditionally in `ℝ` to a sum strictly greater than $32/\pi$ (differing by
       $+3\sqrt{5} \sum_{n=0}^\infty \binom{2n}{n}^3 n (-1/\varphi)^{8n} / 2^{12n} > 0$), so its
       sum is not equal to $32/\pi$.
     - `Papers.arxiv_2602_06679.summable_guilleraGoldenConjPiLiteralTerm`,
       `Papers.arxiv_2602_06679.tsum_guilleraGoldenConjPiLiteralTerm_lt`,
       `Papers.arxiv_2602_06679.tsum_guilleraGoldenConjPiLiteralTerm_ne`, and
       `Papers.arxiv_2602_06679.not_hasSum_guilleraGoldenConjPiLiteralTerm` prove that the
       literally printed `\eqref{eq2}` series
       (`Papers.arxiv_2602_06679.guilleraGoldenConjPiLiteralTerm`) converges unconditionally in
       `ℝ` to a sum strictly less than $-96/\pi$ (differing by
       $-3\sqrt{5} \sum_{n=0}^\infty \binom{2n}{n}^3 n \varphi^{8n} / 2^{12n} < 0$), so its sum
       is not equal to $-96/\pi$.
   - **Repaired statements and downstream proofs in Lean 4**:
     In `Papers/arxiv_2602_06679/RamanujanGoldenSeries.lean`:
     - `Papers.arxiv_2602_06679.hasSum_ramanujanGoldenPiTerm`,
       `Papers.arxiv_2602_06679.tsum_ramanujanGoldenPiTerm`, and
       `Papers.arxiv_2602_06679.tsum_ramanujan_golden_pi_repaired` prove unconditionally that the
       $42\sqrt{5}$ series (`Papers.arxiv_2602_06679.ramanujanGoldenPiTerm`) sums to $32/\pi$.
     - `Papers.arxiv_2602_06679.hasSum_guilleraGoldenConjPiTerm`,
       `Papers.arxiv_2602_06679.tsum_guilleraGoldenConjPiTerm`, and
       `Papers.arxiv_2602_06679.tsum_guillera_golden_conj_pi_repaired` prove unconditionally that
       the $-42\sqrt{5}$ series (`Papers.arxiv_2602_06679.guilleraGoldenConjPiTerm`) sums to
       $-96/\pi$, yielding `Papers.arxiv_2602_06679.tsum_guillera_fib_lucas_pi_sqrt_five`
       (`\eqref{eq3}`) and `Papers.arxiv_2602_06679.tsum_guillera_fib_lucas_pi` (`\eqref{eq4}`).

---

## Module Architecture

All declarations in `Papers/arxiv_2602_06679/*.lean` live strictly inside
`namespace Papers.arxiv_2602_06679`.

| Module | Mathematical Content |
| :--- | :--- |
| `Papers/arxiv_2602_06679.lean` | Top-level paper umbrella re-exporting all modules for `arXiv:2602.06679v1` |
| `Papers/arxiv_2602_06679/Defs.lean` | Core paper definitions (`zudilinRho`, `zudilinU`, `zudilinV`, `hypergeomInputCube`, `hypergeomInputQuint`, `zudilinS1Term`..`zudilinS6Term`, `zudilinS1`..`zudilinS6`, Ramanujan/Guillera/Chan–Zudilin series summands) on canonical `Nat.fib`, `Nat.lucas`, `Nat.aperyNumber` |
| `Papers/arxiv_2602_06679/SequencesAndRecurrences.lean` | Golden-ratio exact powers, `Nat.lucas` Binet decompositions, Pell–Lucas identities, all eight second-order recurrences, order-$1$ vs higher-order constant-coefficient comparisons (`1 < E.order`), hypergeometric order-$1$ recurrences, and Apéry order-$2$ vs eventual polynomial/rational order-$1$ non-recurrence |
| `Papers/arxiv_2602_06679/GeneratingFunctions.lean` | All eight formal (`PowerSeries ℚ`) and analytic (`ℝ`) ordinary generating functions for $F_n, L_n, F_{8n}, L_{8n}, F_{15n}, L_{15n}, U_n, V_n$ |
| `Papers/arxiv_2602_06679/SupercongruenceConjectures.lean` | All twelve open supercongruence conjecture predicates (`\eqref{eq5}`–`\eqref{eq7}`, `\eqref{eq9}`–`\eqref{eq11}`), $M$-adic integrality, $s = 1$ equivalences, and upper-half $p$-adic vanishing reductions |
| `Papers/arxiv_2602_06679/SupercongruenceInstances.lean` | Sharpness of $p^{4s}$ vs $p^{5s}$ on half-truncations ($p = 7, 11$), refutation of sole exception $S_6(3^1)$ modulo $3^3$ with validity modulo $3^2$ and recovery at $(3, 2)$ and $(5, 1)$, and verified prime/prime-power instances across $S_1$–$S_6$ |
| `Papers/arxiv_2602_06679/RamanujanGoldenSeries.lean` | Ramanujan's golden-ratio $1/\pi$ series and Guillera's conjugate companion ($42\sqrt{5}$ proofs, $45\sqrt{5}$ disproofs, rate and termwise convergence comparisons), and Guillera's rational Fibonacci–Lucas $1/\pi$ series (`\eqref{eq3}`–`\eqref{eq4}`) |
| `Papers/arxiv_2602_06679/AperyAndPiSqRationalizations.lean` | Rationalization of Almkvist–Guillera's $1/\pi^2$ series into $S_3(N), S_4(N)$ (`\eqref{eq8}`) and Chan–Zudilin's Apéry $1/\pi$ series into $S_5(N), S_6(N)$, plus summability of `almkvistGuilleraTerm` and divergence of both conjugate companions and individual $S_3$–$S_6$ series |

Upstream shared foundations used (all proved under standard Lean axioms, zero `megatheorem`s):
`PaperLib.Data.Nat.Zeckendorf`, `PaperLib.Algebra.LinearRecurrence.{Lucas,GeneratingFunction}`,
`PaperLib.Analysis.EllipticIntegral.{Clausen,SingularModuliValues}`,
`PaperLib.NumberTheory.AperyNumbers.{Basic,ModularSeries}`, and
`PaperLib.NumberTheory.Supercongruence.PadicCongruence`.

---

## Source Correspondence (`2026-02-05_fibolucas.tex`)

All paper declarations below are in `namespace Papers.arxiv_2602_06679` unless prefixed with
`Nat.` or `NumberTheory.`.

| Source Location | Mathematical Content | Key Lean Declarations | Module |
| :--- | :--- | :--- | :--- |
| Eq. `\eqref{eq1}` (lines 48–54) | Ramanujan's golden-ratio $1/\pi$ series ($42\sqrt{5}$ evaluation & $45\sqrt{5}$ disproof) and $-1/\varphi = (1-\sqrt{5})/2$ | `neg_one_div_goldenRatio_eq_goldenConj`, `hasSum_ramanujanGoldenPiTerm`, `tsum_ramanujan_golden_pi_repaired`, `tsum_ramanujanGoldenPiLiteralTerm_ne`, `not_hasSum_ramanujanGoldenPiLiteralTerm` | `SequencesAndRecurrences.lean`, `RamanujanGoldenSeries.lean` |
| Eq. `\eqref{eq2}` (lines 55–61) | Guillera's conjugate-companion $1/\pi$ series ($-42\sqrt{5}$ evaluation, $-45\sqrt{5}$ disproof, and slower convergence) | `goldenRatio_pow_eight_div_sixty_four_bounds`, `abs_ramanujanGoldenPiTerm_lt_abs_guilleraGoldenConjPiTerm`, `hasSum_guilleraGoldenConjPiTerm`, `tsum_guillera_golden_conj_pi_repaired`, `tsum_guilleraGoldenConjPiLiteralTerm_ne`, `not_hasSum_guilleraGoldenConjPiLiteralTerm` | `RamanujanGoldenSeries.lean` |
| Eqs. `\eqref{eq3}`–`\eqref{eq4}` (lines 61–70) | Guillera's rational Fibonacci–Lucas series for $128 / (\pi\sqrt{5})$ and $64 / \pi$ | `hasSum_guillera_fib_lucas_pi_sqrt_five`, `tsum_guillera_fib_lucas_pi_sqrt_five`, `tendsto_zudilinS1`, `hasSum_guillera_fib_lucas_pi`, `tsum_guillera_fib_lucas_pi`, `tendsto_zudilinS2` | `RamanujanGoldenSeries.lean` |
| Lines 71–76 | Fibonacci and Lucas numbers $F_n, L_n$ and ordinary generating functions | `Nat.fib`, `Nat.lucas`, `powerSeries_fib`, `powerSeries_lucas`, `tsum_fib_mul_pow`, `tsum_lucas_mul_pow` | `GeneratingFunctions.lean` |
| Eqs. `\eqref{eq5}`–`\eqref{eq7}` (lines 77–111) | Truncated sums $S_1(N), S_2(N)$, prime and prime-power supercongruence conjectures, and $s = 1$ equivalences | `zudilinS1`, `zudilinS2`, `GuilleraFibLucasS1PrimeConjecture`, `GuilleraFibLucasS2PrimeConjecture`, `ZudilinS1PrimePowConjecture`, `ZudilinS2PrimePowConjecture`, `ZudilinS1HalfPrimePowConjecture`, `ZudilinS2HalfPrimePowConjecture`, `zudilinS1HalfPrimePowAt_one_iff`, `zudilinS2HalfPrimePowAt_one_iff` | `Defs.lean`, `SupercongruenceConjectures.lean` |
| Eq. `\eqref{eq8}` & lines 113–126 | Almkvist–Guillera $1/\pi^2$ conjecture, divergence of conjugate companion, and rationalization into $S_3(N), S_4(N)$ | `NumberTheory.AlmkvistGuilleraPiSqConjecture`, `almkvistGuilleraTerm_summable`, `almkvistGuilleraConjTerm_not_summable`, `almkvistGuilleraTerm_eq_s3_s4`, `not_summable_zudilinS3Term`, `not_summable_zudilinS4Term`, `almkvistGuilleraPiSqConjecture_iff_tendsto_s3_s4`, `tendsto_s3_s4_of_almkvistGuilleraPiSqConjecture` | `AperyAndPiSqRationalizations.lean` |
| Eqs. `\eqref{eq9}`–`\eqref{eq10}` (lines 127–143) | Supercongruence conjectures for $S_3, S_4$ mod $p^{5s}$ and half-truncations mod $p^{4s}$, plus sharpness at $p = 7, 11$ | `ZudilinS3PrimePowConjecture`, `ZudilinS4PrimePowConjecture`, `ZudilinS3HalfPrimePowConjecture`, `ZudilinS4HalfPrimePowConjecture`, `ZudilinS3PrimePowAt.toHalf_one`, `ZudilinS4PrimePowAt.toHalf_one`, `not_zudilinS4_half_modEq_pow_five_seven`, `not_zudilinS3_half_modEq_pow_five_eleven`, `not_zudilinS4_half_modEq_pow_five_eleven` | `SupercongruenceConjectures.lean`, `SupercongruenceInstances.lean` |
| Lines 145–166 | Rarefied generating functions for $F_{8n}, L_{8n}, F_{15n}, L_{15n}$, recursion orders of pure powers vs Lucas sequences, order-$1$ hypergeometric recursions, and order-$2$ non-hypergeometricity of $A_n$ | `powerSeries_fib_eight_mul`..`powerSeries_lucas_fifteen_mul`, `tsum_fib_eight_mul_pow`..`tsum_lucas_fifteen_mul_pow`, `pow_succ_eq_mul_of_ne_zero`, `not_exists_orderOne_fib`..`not_exists_orderOne_zudilinV`, `order_gt_one_fib`..`order_gt_one_zudilinV`, `hypergeomInputCube_succ_div`, `hypergeomInputQuint_succ_div`, `aperyNumber_poly_recurrence_order_two_and_not_order_one`, `not_exists_eventually_poly_orderOne_aperyNumber`, `not_exists_eventually_rat_orderOne_aperyNumber` | `SequencesAndRecurrences.lean`, `GeneratingFunctions.lean` |
| Lines 167–192 | Chan–Zudilin Ramanujan–Sato $1/\pi$ series, $\rho = (\sqrt{3}-\sqrt{2})^2 = 5 - 2\sqrt{6}$, Apéry numbers $A_n$, Pell–Lucas sequences $U_n, V_n$ and generating functions, and rationalization into $S_5(N), S_6(N)$ | `Nat.aperyNumber`, `zudilinRho_eq`, `zudilinRho_poly_eq_zero`, `coe_zudilinU_eq`, `coe_zudilinV_eq`, `powerSeries_zudilinU`, `powerSeries_zudilinV`, `tsum_apery_zudilinRho_pi`, `chanZudilinAperyTerm_eq_s5_s6`, `tendsto_s6_sub_sqrt_six_mul_s5` | `Defs.lean`, `SequencesAndRecurrences.lean`, `GeneratingFunctions.lean`, `AperyAndPiSqRationalizations.lean` |
| Eq. `\eqref{eq11}` (lines 193–200) | Apéry–Pell supercongruence conjectures for $S_5(p^s), S_6(p^s)$ mod $p^{3s}$ and sole exception $S_6(3^1)$ | `ZudilinS5PrimePowConjecture`, `ZudilinS6PrimePowConjecture`, `zudilinS6_three_one_modEq_sq_and_not_cube`, `not_zudilinS6PrimePowAt_three_one`, `zudilinS6PrimePowAt_three_two`, `zudilinS6PrimePowAt_five_one` | `SupercongruenceConjectures.lean`, `SupercongruenceInstances.lean` |
