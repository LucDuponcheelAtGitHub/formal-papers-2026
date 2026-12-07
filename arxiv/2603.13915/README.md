# Parity of Parts and Excludant Statistics in Partitions (`arXiv:2603.13915v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Gargi Mukherjee, *Parity of parts and excludant statistics in partitions*
(`arXiv:2603.13915v1`, source file `MexNew6.tex`).

## Scope

This formalization covers all definitions, preliminary lemmas, propositions, and main theorems in
Sections 1–6 of `arXiv:2603.13915v1`, proved completely under **standard Lean axioms** (`propext`,
`Classical.choice`, `Quot.sound`) with zero external axiomatized theorems and zero `sorry`s. Where
compiled statements in `arXiv:2603.13915v1` contain mathematical inaccuracies (for example, strict
monotonicity thresholds, index shifts, product simplifications, the second asymptotic exponent in
Theorem 1.3, and the maximal-excludant generating functions in Section 5), both explicit
counterexamples to the literal printed statements and proofs of the sharp amended statements are
formalized; see `## Formalization Notes`. Section 7 (*Concluding remarks*) poses six
open problems (Problems 7.1–7.6), which are research questions rather than
claimed theorems and are not formalized.

## Module Map

All declarations live in `namespace Papers.arxiv_2603_13915` across the modules in
`Papers/arxiv_2603_13915/`:

- `Papers/arxiv_2603_13915/Defs.lean`: partition families $\mathcal{P}_{od}(n)$ (`oddDistinct`)
  and $\mathcal{P}_{ed}(n)$ (`evenDistinct`), minimal excludant statistics (`Nat.Partition.mex`,
  `moex`, `meex`), maximal excludant statistics (`maxEx`, `moax`, `meax`, `moaxOdd`, `meaxEven`),
  counting/summatory functions, and special $q$-series (`andrewsV2`, `cohenSigmaStar`,
  `ramanujanNu`, `ramanujanSigma`).
- `Papers/arxiv_2603_13915/EulerProducts.lean`: infinite $q$-Pochhammer product identities and
  analytic generating functions for $p_{od}(n)$, $p_{od}(n, m)$, and $p_{ed}(n)$.
- `Papers/arxiv_2603_13915/Prelims.lean`: Section 2 preliminary results — Cauchy's $q$-binomial
  theorem (Lemma 2.1), Gauss's theta identities (Lemma 2.2, Equations (2.1) and (2.2)), Heine's
  first transformation (Lemma 2.3), Ingham's Tauberian theorem (Proposition 2.5),
  and Rademacher/Dedekind-eta Stolz-sector asymptotics (Equations (2.3) and (3.10)).
- `Papers/arxiv_2603_13915/PartialTheta.lean`: Andrews' partial theta transformation (Theorem 2.4).
- `Papers/arxiv_2603_13915/MockTheta.lean`: the $A \to 0$ limit of Andrews' partial theta identity
  and the Section 5 transformation producing Ramanujan's third-order mock theta function $\nu(-q)$.
- `Papers/arxiv_2603_13915/GenFunOddHelpers.lean`: power-series coefficient uniqueness, double-sum
  interchange helpers, and mandatory-parts partition-slice bijections.
- `Papers/arxiv_2603_13915/GenFunOdd.lean`: analytic generating functions for $a^o_{od}(n)$,
  $a^e_{od}(n)$, $\sigma_{od}\mathrm{moex}(n)$, and $\sigma_{od}\mathrm{meex}(n)$, and the
  identity $\sigma_{od}\mathrm{meex}(n) = 2 p_{ed}(n)$ (Theorems 1.1, 1.4, and 1.5).
- `Papers/arxiv_2603_13915/MeexFourEven.lean`: bivariate generating functions and the identity
  $p_{od,e}(n, j) = p_{4,e}(n, j)$ (Theorem 1.8), with counterexample `pOdEAll_ne_pFourE`.
- `Papers/arxiv_2603_13915/Bijection.lean`: combinatorial proofs of Theorem 1.4
  and Theorem 1.5 via the Ballantine–Merca staircase-profile bijection between
  $\bigsqcup_{k \ge 0} \mathcal{P}_{od}(n - k(k+1))$ and two-colored even-distinct partitions
  $D^e_2(n)$ (including the worked $n = 16$ example).
- `Papers/arxiv_2603_13915/Monotonicity.lean`: combinatorial monotonicity proofs for $p_{od}(n)$,
  $a^o_{od}(n)$, $a^e_{od}(n)$, and $\sigma_{od}\mathrm{moex}(n)$ (Theorems 1.2 and
  1.6), together with the sharp strictness threshold counterexamples.
- `Papers/arxiv_2603_13915/AsymptoticsHelpers.lean` and `Papers/arxiv_2603_13915/Asymptotics.lean`:
  Tauberian asymptotics for $p_{od}(n)$, $a^o_{od}(n)$, $a^e_{od}(n)$, and
  $\sigma_{od}\mathrm{moex}(n)$ (Theorems 1.3 and 1.7), plus the disproof of the
  printed $a^e_{od}(n)$ formula.
- `Papers/arxiv_2603_13915/MaxExcludantHelpers.lean`, `Papers/arxiv_2603_13915/MaxExcludant.lean`,
  `Papers/arxiv_2603_13915/MaxExcludantSumBasic.lean`, and
  `Papers/arxiv_2603_13915/MaxExcludantSum.lean`: Section 5 maximal excludant generating functions
  for $\overline{a}^o_{od}(n)$, $\overline{a}^e_{od}(n)$, $\sigma_{od}\mathrm{moax}_{odd}(n)$, and
  $\sigma_{od}\mathrm{meax}_{even}(n)$ (Theorems 1.9 and 1.10), the Cauchy
  $q$-binomial transformations, and counterexamples to the printed statements.
- `Papers/arxiv_2603_13915/EvenDistinct.lean`: Section 6 minimal excludant generating functions on
  $\mathcal{P}_{ed}(n)$ (Theorems 1.11 and 1.12) and disproofs of the `n = 0` index
  and mis-simplified product.

## Formalization Notes

This document records mathematical inaccuracies observed in compiled statements of Gargi Mukherjee,
*Parity of parts and excludant statistics in partitions* (`arXiv:2603.13915v1`,
`MexNew6.tex`), together with the corresponding compiling
counterexamples and amended theorems in `namespace Papers.arxiv_2603_13915`.

1. **Lemma 2.1 (`MexNew6.tex`, line 469)**
   - *Printed statement*: $\sum_{n=0}^{\infty} \frac{(aq; q)_n t^n}{(q; q)_n} = \frac{(at; q)_\infty}{(t; q)_\infty}$.
   - *Discrepancy*: The numerator on the left-hand side should be $(a; q)_n$ rather than $(aq; q)_n$. At $a = 1$, $q = 1/2$, $t = 1/2$, the printed left-hand side equals $2$ while the right-hand side equals $1$.
   - *Formalization*: Disproved in `cauchy_literal_false` (`Prelims.lean`); corrected identity proved in `cauchy_qBinomial`.

2. **Proposition 2.5 (`MexNew6.tex`, lines 509–517)**
   - *Printed statement*: States Ingham's Tauberian theorem assuming only the real-axis asymptotic $A(e^{-t}) \sim \alpha t^\beta e^{C/t}$ as $t \to 0^+$.
   - *Discrepancy*: Without uniformity of the asymptotic on Stolz sectors $\{z \in \mathbb{C} : \mathrm{Re}(z) > 0,\; |\mathrm{Im}(z)| \le \Delta\,\mathrm{Re}(z)\}$, the conclusion fails for weakly increasing non-negative sequences (see `Asymptotics.inghamCounterexample`).
   - *Formalization*: Stated and proved with the standard Stolz-sector hypothesis in `ingham_tauberian` (`Prelims.lean`).

3. **Theorem 1.2 (`MexNew6.tex`, lines 184–193, equations (1.4) and (1.5))**
   - *Printed statement*: Claims strict inequalities $a^o_{od}(n+1) > a^o_{od}(n)$ for all $n \ge 1$ and $a^e_{od}(n+1) > a^e_{od}(n)$ for all $n \ge 7$.
   - *Discrepancy*: Strict inequality fails at $n = 3$ ($a^o_{od}(3) = a^o_{od}(4) = 2$) and $n = 5$ ($a^o_{od}(5) = a^o_{od}(6) = 3$) for $a^o_{od}$, and at $n = 8$ ($a^e_{od}(8) = a^e_{od}(9) = 3$) and $n = 10$ ($a^e_{od}(10) = a^e_{od}(11) = 4$) for $a^e_{od}$.
   - *Formalization*: Counterexamples proved in `aOddOd_three_eq_four`, `aOddOd_five_eq_six`, `aEvenOd_eight_eq_nine`, and `aEvenOd_ten_eq_eleven`; sharp weak monotonicity (`n ≥ 1`, `n ≥ 7`) and strict monotonicity (`n ≥ 6`, `n ≥ 11`) proved in `aOddOd_le_succ`, `aOddOd_lt_succ`, `aEvenOd_le_succ`, and `aEvenOd_lt_succ` (`Monotonicity.lean`).

4. **Theorem 1.3, second claim (`MexNew6.tex`, lines 198 and 681–683)**
   - *Printed statement*: $a^e_{od}(n) \sim \frac{e^{\frac{\pi}{2}\sqrt{n}}}{\sqrt{2}\,n}$ as $n \to \infty$.
   - *Discrepancy*: In the proof (line 681), substituting the derived parameters $\alpha = 4/\sqrt{\pi}$, $\beta = 3/2$, and $C = \pi^2/8$ into Ingham's formula yields $2\sqrt{Cn} = \pi\sqrt{n/2}$ (not $\frac{\pi}{2}\sqrt{n}$), exponent $\frac{2\beta+3}{4} = \frac{3}{2}$ (not $1$), and leading constant $\frac{\alpha}{2\sqrt{\pi}} C^{(2\beta+1)/4} = \frac{\pi}{4}$. Consequently $a^e_{od}(n)$ grows exponentially faster than the printed expression.
   - *Formalization*: True asymptotic $a^e_{od}(n) \sim \frac{\pi e^{\pi\sqrt{n/2}}}{4 n^{3/2}}$ proved in `aEvenOd_asymp` and printed formula disproved in `aEvenOd_stated_asymp_false` (`Asymptotics.lean`).

5. **Theorem 1.8 (`MexNew6.tex`, lines 265–268)**
   - *Printed statement*: Defines $p_{od,e}(n, j)$ as counting partitions of $n$ into distinct odd parts having "exactly $j$ parts greater than their meex" (omitting "even").
   - *Discrepancy*: Counting both odd and even parts greater than $\mathrm{meex}(\lambda)$ fails at $(n, j) = (3, 1)$: the partition $\lambda = (3) \in \mathcal{P}_{od}(3)$ has $\mathrm{meex}((3)) = 2 < 3$, giving $p_{od,e}^{\mathrm{all}}(3, 1) \ge 1$, whereas $p_{4,e}(3, 1) = 0$. The proof (lines 1010–1014) counts only *even* parts strictly greater than $\mathrm{meex}(\lambda)$.
   - *Formalization*: Literal reading disproved in `pOdEAll_ne_pFourE`; intended identity $p_{od,e}(n, j) = p_{4,e}(n, j)$ proved in `pOdE_eq_pFourE` (`MeexFourEven.lean`).

6. **Theorem 1.9 (`MexNew6.tex`, lines 384–395 and 1037–1079, equations (1.12) and (1.13))**
   - *Printed statement*: Expresses the generating functions of $\overline{a}^o_{od}(n)$ and $\overline{a}^e_{od}(n)$ via the double sums (5.1) and (1.13), and simplifies (1.12) using $\nu(-q)$.
   - *Discrepancy*: Two steps in the proof do not hold as written. First, the conjugation argument (line 1037) characterizes the tail by distinct parts below $a(\mu)$ in the conjugate, which permits repeated odd parts after conjugating back (producing extraneous partitions such as $(3, 3, 2) \vdash 8$ in (5.1) and $(1, 1) \vdash 2$ in (1.13)). Second, line 1042 replaces the finite product $(-q; q)_{m-1}$ by $1/(q; q^2)_{m-1}$, an identity that holds only in the infinite limit $m \to \infty$. Thus (1.12) disagrees with $\sum \overline{a}^o_{od}(n) q^n$ at $q^6$ ($3 \ne 4$), and (1.13) disagrees with $\sum \overline{a}^e_{od}(n) q^n$ at $q^2$ ($0 \ne 1$).
   - *Formalization*: Both printed formulas have counterexamples formalized in `aBarOddOd_thm_abarod1_false` and `aBarEvenOd_thm_abarod2_false`; the valid $q$-series transformations are proved in `eqn2_cauchy_identity`, `abarod2_cauchy_identity`, and `section4_mock_theta_identity` (`MockTheta.lean`, `MaxExcludant.lean`); and the exact generating functions for $\overline{a}^o_{od}(n)$ and $\overline{a}^e_{od}(n)$ are proved in `hasSum_aBarOddOd` and `hasSum_aBarEvenOd` (`MaxExcludant.lean`).

7. **Theorem 1.10 (`MexNew6.tex`, lines 421–429 and 1084–1115, equations (1.15) and (1.16))**
   - *Printed statement*: Gives generating functions for $\sigma_{od}\mathrm{moax}(n)$ and $\sigma_{od}\mathrm{meax}(n)$ (defined in (1.14), line 396, relative to the overall largest part $a(\lambda)$).
   - *Discrepancy (a — component vs. overall largest part)*: The proofs (lines 1084 and 1089) define the excludants relative to the largest *odd* part $a(\lambda_{od})$ (`moaxOdd`) and largest *even* part $a(\lambda_{er})$ (`meaxEven`), respectively. Under the literal Definition (1.14), (1.15) fails at $n = 2$ ($\lambda = (2)$ yields $\sigma_{od}\mathrm{moax}(2) = 1 \ne 0$) and (1.16) fails at $n = 3$ ($\sigma_{od}\mathrm{meax}(3) = 2 \ne 0$).
   - *Discrepancy (b — index shift in (1.16))*: On line 1103, $-\log(z^2 q^{2m}; q^2)_\infty = -\sum_{n=0}^{\infty} \log(1 - z^2 q^{2n+2m})$ is written starting at $n = 1$ instead of $n = 0$, shifting the final series from $\frac{q^{2n}}{1 - q^{2n}}(1 - (q^4; q^4)_n)$ to $\frac{q^{2(n+1)}}{1 - q^{2(n+1)}}(1 - (q^4; q^4)_n)$. This shifted formula disagrees even with `sigmaOdMeaxEven` at $q^6$ ($4 \ne 2$).
   - *Formalization*: Disproved in `sigmaOdMoax_thm_sigmabar1_false` (`MaxExcludantSumBasic.lean`), `sigmaOdMeax_thm_sigmabar2_false`, and `sigmaOdMeaxEven_thm_sigmabar2_false` (`MaxExcludantSum.lean`). Exact generating functions for `sigmaOdMoaxOdd` and `sigmaOdMeaxEven` (including (5.2) and the corrected $n \ge 1$ closed form with $q^{2n}/(1 - q^{2n})$) are proved in `hasSum_sigmaOdMoaxOdd`, `hasSum_sigmaOdMeaxEven_basic`, and `hasSum_sigmaOdMeaxEven`.

8. **Theorem 1.11, second claim (`MexNew6.tex`, lines 441 and 1128)**
   - *Printed statement*: $\sum_{n=0}^{\infty} a^e_{ed}(n) q^n = \frac{(-q^2; q^2)_\infty}{(q; q^2)_\infty} \sum_{n=0}^{\infty} \frac{q^{2n^2 - n}}{(-q^2; q^2)_n}$.
   - *Discrepancy*: Including the $n = 0$ term on the right-hand side gives value $1$ at $q = 0$, whereas $a^e_{ed}(0) = 0$ because the empty partition has $\mathrm{mex}(\emptyset) = 1$ (odd). The sum should start at $n = 1$.
   - *Formalization*: Disproved at $q = 0$ in `aEvenEd_stated_zero_index_false` and proved with $n \ge 1$ in `hasSum_aEvenEd` (`EvenDistinct.lean`).

9. **Theorem 1.12, first claim (`MexNew6.tex`, line 453)**
   - *Printed statement*: $\sum_{n=0}^{\infty} \sigma_{ed}\mathrm{moex}(n) q^n = \frac{(q^2; q^2)_\infty^2 (q; q)_\infty^3}{(q^4; q^4)_\infty}$.
   - *Discrepancy*: The proof (line 1137) correctly arrives at $\frac{(-q^2; q^2)_\infty (q^2; q^2)_\infty (-q; q^2)_\infty^2}{(q; q^2)_\infty}$, which simplifies via Euler identities to $\frac{(q^2; q^2)_\infty^5}{(q^4; q^4)_\infty (q; q)_\infty^3}$, not $\frac{(q^2; q^2)_\infty^2 (q; q)_\infty^3}{(q^4; q^4)_\infty}$.
   - *Formalization*: Printed simplification disproved at $q = 1/2$ in `sigmaEdMoex_stated_simplification_false`; both the line-1137 product and the corrected simplified product are proved in `hasSum_sigmaEdMoex_product` and `hasSum_sigmaEdMoex` (`EvenDistinct.lean`).

## Source & Attribution

- **Title**: *Parity of parts and excludant statistics in partitions*
- **Author(s)**: Gargi Mukherjee
- **Copyright**: Copyright © 2026 Gargi Mukherjee (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2603.13915 (`arXiv:2603.13915v1`); arXiv math.NT (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
