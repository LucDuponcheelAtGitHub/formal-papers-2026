# Ramaswami Type Translation Formulae for the Polylogarithm Functions

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of all definitions, constructions, lemmas, propositions, theorems, corollaries, and proofs in Pawan Singh Mehta and Biswajyoti Saha, *Ramaswami Type translation formulae for the polylogarithm functions* (`arXiv:2601.02921`).

## Formalization Notes

Formalization notes recording compiled statements in `Ramaswami-type-submission.tex` (`arXiv:2601.02921`) that do not hold literally as printed, paired with Lean-verified counterexamples on canonical carriers and their sharp mathematical repairs proved under standard Lean axioms.

### 1. Exponent in the $k = 6$ Ramaswami Translation Identity (Introduction, `\eqref{Ramaswami-6}`, lines 108–110)

- **Compiled statement (`Ramaswami-type-submission.tex`, lines 108–110)**:
  $$\zeta(s)\left(1 - 2^{1-s} - 3^{1-s} - 6^{1-s}\right) = 1 + 2 \sum_{n \ge 1} \frac{P_{2n}(s)\zeta(s+2n)}{6^{s+2n}} \qquad (\mathrm{Re}(s) > 1).$$
- **Note**: In the left-hand factor, the exponents are printed as $1 - s$ instead of $-s$. (By contrast, taking $k = 6$ in Apostol's identity `\eqref{TA-formula}` at lines 126–130 produces $\sum_{d \mid 6} \mu(d)d^{-s} - 2 \cdot 6^{-s} = 1 - 2^{-s} - 3^{-s} - 6^{-s}$; cf. also Ramaswami 1934.)
- **Counterexample (`MobiusTranslations.lean`)**:
  - `riemannZeta_six_literal_at_two_ne` and `riemannZeta_six_literal_eq_false` prove at $s = 2$ ($\mathrm{Re}(2) = 2 > 1$) that the printed left-hand factor vanishes ($1 - 2^{-1} - 3^{-1} - 6^{-1} = 0$), whereas the right-hand side equals $\frac{11}{18}\zeta(2) = \frac{11\pi^2}{108} \ne 0$.
- **Amended theorem (`MobiusTranslations.lean`)**:
  - `hasSum_riemannZeta_six_eq` and `riemannZeta_six_eq` prove the sharp identity for all $s \in \mathbb{C}$ with $\mathrm{Re}(s) > 1$:
    $$\zeta(s)\left(1 - 2^{-s} - 3^{-s} - 6^{-s}\right) = 1 + 2\sum_{n \ge 1} \frac{P_{2n}(s)\zeta(s+2n)}{6^{s+2n}}.$$

### 2. Uniform vs. Locally Uniform Convergence of the Lerch Taylor Series (Lemma 1, , lines 338–341)

- **Compiled statement (`Ramaswami-type-submission.tex`, lines 338–341)**:
  For fixed $s, z \in \mathbb{C}$ with $\mathrm{Re}(s) > 1$ and $|z| = 1$, the Taylor series `\eqref{pseries}`, $\frac{1}{z}\sum_{m \ge 0} (-a)^m P_m(s)\mathrm{Li}_z(s+m)$, has radius of convergence $1$ and converges *uniformly* to $\phi(s, a+1, z)$ for $a \in (-1, 1)$. (Line 370–371 also appeals to uniform convergence on $(-1, 1)$ when differentiating termwise.)
- **Note**: For every $s, z \in \mathbb{C}$ with $\mathrm{Re}(s) > 1$ and $|z| = 1$, each finite partial sum of the power series is bounded on $(-1, 1)$, whereas the limit function $\phi(s, a+1, z) = (a+1)^{-s} + \sum_{n \ge 1} z^n (n + a + 1)^{-s}$ satisfies $|\phi(s, a+1, z)| \to \infty$ as $a \to -1^+$. Consequently, convergence is *locally uniform* on $(-1, 1)$ (and uniform on every compact subinterval $[-r, r]$ with $r < 1$), not globally uniform on the open interval $(-1, 1)$. All downstream applications in the manuscript evaluate `\eqref{power-series}` at finitely many fixed points $a = \pm h / k \in (-1, 1)$, where pointwise and locally uniform convergence suffice.
- **Counterexample (`LerchSeries.lean`)**:
  - `not_tendstoUniformlyOn_taylor_lerchPhi_Ioo` proves for all $s, z \in \mathbb{C}$ with $\mathrm{Re}(s) > 1$ and $\|z\| = 1$ that the Taylor partial sums do not satisfy `TendstoUniformlyOn ... atTop (Set.Ioo (-1) 1)`.
- **Amended theorems (`LerchSeries.lean`)**:
  - `radius_taylor_lerchPhi` establishes radius of convergence $1$ via the exact convergence/divergence threshold at $|a| < 1$ and $|a| > 1$.
  - `hasSum_taylor_lerchPhi_add_one` proves pointwise convergence to $\phi(s, a+1, z)$ on $(-1, 1)$.
  - `tendstoUniformlyOn_taylor_lerchPhi_Icc` proves uniform convergence on every compact interval $[-r, r]$ with $r < 1$.
  - `tendstoLocallyUniformlyOn_taylor_lerchPhi_Ioo` proves locally uniform convergence on $(-1, 1)$.

## Source & Attribution

- **Title**: *Ramaswami Type translation formulae for the polylogarithm functions*
- **Author(s)**: Pawan Singh Mehta, Biswajyoti Saha
- **Copyright**: Copyright © 2026 Pawan Singh Mehta, Biswajyoti Saha (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2601.02921 (`arXiv:2601.02921v1`); DOI: https://doi.org/10.1007/s11139-026-01436-z; The Ramanujan Journal (Rank #211)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Formalization source**: `Ramaswami-type-submission.tex` (`arXiv:2601.02921`). Compiled mathematics strictly precedes `\end{document}`, excluding `%`-commented-out remarks and draft subsections.
- **Canonical carriers**: Built on canonical `Mathlib` and `PaperLib` objects, including `riemannZeta`, `HurwitzZeta.hurwitzZeta`, `bernoulli`, `Polynomial.bernoulli`, `ArithmeticFunction.moebius`, `ascPochhammer`, `IsPrimitiveRoot`, `Complex.polylog`, `lerchZeta`, `dirichletEta`, `LSeries.entireExtension`, `Polynomial.euler`, and `PowerSeries.rescaledBernoulli`.
- **Source discrepancies**: Two compiled statements in the source manuscript require sharp mathematical repairs—the exponent sign in the $k = 6$ Ramaswami identity in the Introduction and uniform vs. locally uniform convergence on $(-1, 1)$ in Lemma 1. Both have verified counterexamples and proved repairs documented in `## Formalization Notes`.

## Module Map

| Module | Contents |
|:--- |:--- |
| [Papers/arxiv_2601_02921.lean](Papers/arxiv_2601_02921/) | Top-level entry module re-exporting the entire formalization |
| [Defs.lean](Papers/arxiv_2601_02921/Defs.lean) | Rising factorial coefficients $P_n(s)$, $\delta_q = \lfloor 1/q \rfloor$, generalized Euler polynomials $E_{q,n}$, Lerch series $\phi(s,a,z)$, meromorphic polylogarithm $\mathrm{Li}_z(s)$, alternating power sums $T(s,k)$, $\zeta$-series predicates, and tangent numbers $T_n$ |
| [GeneralizedEuler.lean](Papers/arxiv_2601_02921/GeneralizedEuler.lean) | Evaluations at $q = 1, 2$, difference-sum identity, exponential generating series, Faulhaber–Bernoulli formula, and closed formulas for root-of-unity twisted power sums |
| [LerchSeries.lean](Papers/arxiv_2601_02921/LerchSeries.lean) | Convergence, shift and multiplication identities, iterated parameter derivatives, Taylor series on $(-1, 1)$, locally uniform convergence, and counterexample to global uniform convergence on $(-1, 1)$ |
| [TangentNumbers.lean](Papers/arxiv_2601_02921/TangentNumbers.lean) | Formal Riccati ODE for rescaled Bernoulli series, tangent-number convolution recurrence, integrality, positivity, $\tan x$ Taylor expansion, and entire analytic continuation of $\mathrm{Li}_z(s)$ at roots of unity |
| [PolylogTranslations.lean](Papers/arxiv_2601_02921/PolylogTranslations.lean) | Primary, generalized Euler, alternating, sum, and difference translation formulae for $\mathrm{Li}_z(s)$ on $\mathrm{Re}(s) > 1$ and across $\mathbb{C}$ ($q \ge 2$), plus Apostol and Ramaswami $k = 2$ $\zeta(s)$ specializations |
| [MobiusTranslations.lean](Papers/arxiv_2601_02921/MobiusTranslations.lean) | Möbius-inverted, half-range coprime Apostol-type, and unfiltered half-range translation formulae, entire analytic continuation, classical $k = 3$ and repaired $k = 6$ $\zeta(s)$ identities, and $k = 6$ counterexample |
| [Applications.lean](Papers/arxiv_2601_02921/Applications.lean) | Alternating $z = -1$ translations, odd-$\zeta$ series for $-3/16$, rational odd-$\zeta$-series representations, even-indexed Bernoulli recurrences (general odd $k \ge 3$, $k = 3$, and $k = 5$), and congruences for $T_n$ modulo $2$, $3$, $5$, and $10$ |

## Verification

- `lake build`
- `lake exe runLinter --no-build`
- `lake exe module-system 'Papers.arxiv_2601_02921'`
- `lake exe axioms --module 'Papers.arxiv_2601_02921'`
