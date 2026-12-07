# A Face-Isolation Proof of the Two-Variable Gaussian Moments Conjecture (`arXiv:2607.23887`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete, `sorry`-free Lean 4 formalization of Michael Wilson, *A face-isolation proof of the two-variable Gaussian Moments Conjecture* (`arXiv:2607.23887`), proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Scope

- All definitions, intermediate lemmas, theorems, corollaries, and remarks in `main.tex` are formalized faithfully and proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero custom axioms.
- The two external one-variable theorems invoked in the paper — the Duistermaat–van der Kallen constant-term theorem (1998) and the one-variable Factorial Conjecture of van den Essen, Wright, and Zhao (2011) — are proved from first principles in `PaperLib` under standard Lean axioms.

## Module Map

### Paper Formalization (`Papers.arxiv_2607_23887`)

- `Papers.arxiv_2607_23887` (`Papers/arxiv_2607_23887.lean`): root module re-exporting the entire formalization.
- `Papers.arxiv_2607_23887.CoordsAndMoments` (`Papers/arxiv_2607_23887/CoordsAndMoments.lean`): Section 2 — complex linear coordinates $Z = (X + iY)/\sqrt{2}$ and $W = (X - iY)/\sqrt{2}$, Gaussian moment evaluation $\mathbb{E}[Z^a W^b] = \delta_{ab} a!$, and the one-sided weight lemma (`lem:weights`).
- `Papers.arxiv_2607_23887.AlgebraicSpecialization` (`Papers/arxiv_2607_23887/AlgebraicSpecialization.lean`): Section 3 — multinomial expansion of diagonal moments and algebraic specialization via Hilbert's Nullstellensatz (`lem:spec`, `rem:supportonly`).
- `Papers.arxiv_2607_23887.MixedEdge` (`Papers/arxiv_2607_23887/MixedEdge.lean`): Section 5 — existence of an exposed face with $\lambda / (c + d) \ge 0$ carrying non-strict-sign weights (`lem:edge`).
- `Papers.arxiv_2607_23887.PrimeIsolation` (`Papers/arxiv_2607_23887/PrimeIsolation.lean`): Section 4 — weight injectivity on exposed faces (`rem:injective`), $p$-adic prime isolation (`\eqref{eq:CTvanish}`), and sign-definiteness of face weights via Duistermaat–van der Kallen (`lem:isolation`).
- `Papers.arxiv_2607_23887.MainTheorem` (`Papers/arxiv_2607_23887/MainTheorem.lean`): Sections 6 and 7 — Theorem `\ref{thm:main}` (`GMC(2)` with explicit threshold $m > \deg Q$), Corollary `\ref{cor:quadratic}`, Corollary `\ref{cor:contraction}`, and Remark `\ref{rem:scope}`.

### Reusable `PaperLib` Prerequisites

- `PaperLib.Algebra.Polynomial.LaurentConstantTerm` (`PaperLib/Algebra/Polynomial/LaurentConstantTerm.lean`): positive-characteristic prime-power constant-term annihilation and the one-variable Duistermaat–van der Kallen theorem over characteristic-zero fields.
- `PaperLib.Probability.Distributions.FactorialMoment` (`PaperLib/Probability/Distributions/FactorialMoment.lean`): factorial moment linear functional, standard exponential distribution moments, and the one-variable Factorial Conjecture over $\mathbb{C}[X]$.

## Source & Attribution

- **Title**: *A face-isolation proof of the two-variable Gaussian Moments Conjecture*
- **Author / Creator**: Michael Wilson
- **Copyright**: Copyright © 2026 Michael Wilson
- **Source**: https://arxiv.org/abs/2607.23887 (`arXiv:2607.23887v1`)
- **License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`) — https://creativecommons.org/licenses/by/4.0/ (legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Warranty Disclaimer**: The original work and this adaptation are provided as-is without warranties of any kind (see CC BY 4.0 Section 5, https://creativecommons.org/licenses/by/4.0/legalcode).
- **Adaptation / Modification Notice**: This directory contains an AI-generated Lean 4 formalization and accompanying documentation adapted from the original LaTeX preprint by translating its mathematical definitions, theorem statements, and proofs into machine-checked Lean 4 code.
- **Non-Endorsement**: No endorsement of this adaptation by the original author(s) is implied.
