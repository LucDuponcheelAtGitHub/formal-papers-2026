# Formalization of `arXiv:2608.12927`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete Lean 4 formalization under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`) of Taekyun Kim and Dae san Kim, *A study of degenerate Bernoulli and Euler numbers
via operators* (`arXiv:2608.12927`).

## Formalization Notes

Source: Taekyun Kim and Dae san Kim, *A study of degenerate Bernoulli and Euler numbers via
operators* (`arXiv:2608.12927`, compiled TeX `AStudyDegBerEulViaOp__1_.tex`).

All ten numbered theorems and corollaries (Theorems 2.1–2.7, Corollary 2.8, and Theorems
2.9–2.10) hold verbatim under standard Lean axioms. One intermediate display step in the proof
leading to Theorem 2.10 contains a sign discrepancy in a summation index:

### 1. Cauchy-product index in Eq. (38) (Section 2, line 374)

- **Source location**: `AStudyDegBerEulViaOp__1_.tex`, Section 2, Eq. (38)
  (line 374, third display line).
- **Printed expression**: The product of the two exponential generating series
  $\sum_{l=0}^{\infty} (n\lambda)_{l,\lambda} \frac{x^l}{l!}$ and
  $\sum_{k=0}^{\infty} E_{k+n,\lambda} \frac{x^k}{k!}$ is printed as
  $$\sum_{m=0}^{\infty} \sum_{k=0}^{m} \binom{m}{k} E_{k+n,\lambda} (n\lambda)_{m+k,\lambda} \frac{x^m}{m!}.$$
- **Note**: Taking the Cauchy product pairs the index $k$ with $l = m - k$, so the
  falling-factorial order should be $m - k$ rather than $m + k$. At $m = 0$ (which is the only
  term used in Eq. (39) and Theorem 2.10), $k = 0$ forces $m + k = m - k = 0$, so Eq. (39)
  and Theorem 2.10 are unaffected. For $m \ge 1$, the printed index $m + k$ yields a different
  coefficient.
- **Counterexample (under all standing assumptions, including $\lambda \neq 0$)**:
  In `Papers.arxiv_2608_12927.eq_34_printed_typo_counterexample`
  (`Papers/arxiv-2608.12927/TypeTwoEuler.lean`), at $\lambda = 1$, $n = 1$, and $m = 1$, we have
  $E_{1,1} = 0$ and $E_{2,1} = -1$. The actual coefficient of $x^1 / 1!$ in
  $e_1^1(x) \frac{d}{dx} \mathrm{sech}_1(x)$ is
  $$\binom{1}{0} E_{1,1} (1)_{1,1} + \binom{1}{1} E_{2,1} (1)_{0,1} = 0 \cdot 1 + (-1) \cdot 1 = -1,$$
  whereas the printed sum with index $1 + k$ evaluates to
  $$\binom{1}{0} E_{1,1} (1)_{1,1} + \binom{1}{1} E_{2,1} (1)_{2,1} = 0 \cdot 1 + (-1) \cdot (1 \cdot 0) = 0 \neq -1.$$
- **Formalization**: Replacing $(n\lambda)_{m+k,\lambda}$ by $(n\lambda)_{m-k,\lambda}$ gives
  the exact identity
  $$e_\lambda^{n\lambda}(x) \frac{d^n}{dx^n} \mathrm{sech}_\lambda(x) =
  \sum_{m=0}^{\infty} \sum_{k=0}^{m} \binom{m}{k} E_{k+n,\lambda} (n\lambda)_{m-k,\lambda} \frac{x^m}{m!},$$
  proved for all commutative $\mathbb{Q}$-algebras in
  `Papers.arxiv_2608_12927.coeff_degExp_mul_iterate_derivative_degSech`
  (`Papers/arxiv-2608.12927/TypeTwoEuler.lean`).

## Source & Attribution

- **Title**: *A study of degenerate Bernoulli and Euler numbers via operators*
- **Author(s)**: Taekyun Kim, Dae san Kim
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2608.12927 (`arXiv:2608.12927v1`); arXiv math.NT (2026)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Carriers**: All definitions and theorems are stated on canonical `Mathlib` and `PaperLib`
  carriers, including `degenerateDescFactorial`, `PowerSeries.degExp`, and `Real.degenerateExp`
  (`PaperLib.Combinatorics.Enumerative.DegenerateStirling`), `Polynomial.euler` and
  `eulerNumber` (`PaperLib.NumberTheory.BernoulliPolynomial.EulerPolynomial`),
  `PowerSeries.eulerPoly` (`PaperLib.NumberTheory.BernoulliPolynomial.EulerGenerating`),
  `PowerSeries.cosh`, `PowerSeries.sinh`, and `PowerSeries.euler`
  (`PaperLib.NumberTheory.BernoulliPolynomial.HyperbolicGenerating`), together with
  `PowerSeries`, `Polynomial`, `Nat.stirlingSecond`, `_root_.bernoulli`, `bernoulliPowerSeries`,
  `deriv`, `iteratedDeriv`, `HasSum`, and `Filter.Tendsto`.
- **Coverage**: All ten numbered results in Section 2 (Theorems 2.1–2.7, Corollary 2.8, and
  Theorems 2.9–2.10), together with all Section 1–2 definitions, generating functions, classical
  $\lambda \to 0$ limits, and both real-variable differential operator and formal power series
  formulations, are formalized inside `namespace Papers.arxiv_2608_12927`.
- **Formalization notes**: One intermediate display index discrepancy in Eq. (38) (line 374) is
  documented with a compiling counterexample and adjusted formulation in
  `## Formalization Notes`; all ten numbered theorems and corollaries hold verbatim.

## Module Map

| Module | Contents |
|:--- |:--- |
| `Papers/arxiv-2608.12927.lean` | Public umbrella re-exporting all five paper modules. |
| `Papers/arxiv-2608.12927/Basic.lean` | Degenerate Stirling numbers of the second kind (Eqs. (4), (5)), `PowerSeries.degExp` derivative and rescaling (Eq. (27)), degenerate hyperbolic series (Eq. (13)), and `Real.degenerateExp` derivatives. |
| `Papers/arxiv-2608.12927/Operators.lean` | Real differential operators `degDiffOp` and `degEulerFallingOp`, formal power series operators `thetaOp` and `degThetaFalling`, Theorems 2.1 and 2.2, and the change-of-variables law `iteratedDeriv_comp_degenerateExp`. |
| `Papers/arxiv-2608.12927/BellFubini.lean` | Degenerate Bell polynomials (Eq. (14)), Theorem 2.3 (formal and real `HasSum`), degenerate Fubini polynomials (Eqs. (7)–(9)), shifted polynomials $S_{n,\lambda}(x; a, b)$ (Eq. (21)), and Theorem 2.4 (Eqs. (20), (22)). |
| `Papers/arxiv-2608.12927/BernoulliEuler.lean` | Degenerate Bernoulli and Euler numbers (Eqs. (10), (11)), classical $\lambda \to 0$ limits, Theorems 2.5, 2.6, and 2.7 (Eqs. (23)–(31)), and Corollary 2.8. |
| `Papers/arxiv-2608.12927/TypeTwoEuler.lean` | Type 2 degenerate Euler numbers (Eq. (12)), coefficients $a(n, k \mid \lambda)$ with binomial inversion (Eqs. (36)–(37)), Theorems 2.9 and 2.10 (Eqs. (32)–(41)), the Eq. (38) counterexample and repair, and non-vacuity checks. |

## Verification

```bash
lake build
lake exe runLinter --no-build
lake exe module-system 'Papers.arxiv_2608_12927'
lake exe axioms --module 'Papers.arxiv_2608_12927'
```
