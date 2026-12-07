# Poisson Approximation by Coupling (`arXiv:2605.01894`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Rinaldo B. Schinazi, *Poisson approximation by coupling*
(`arXiv:2605.01894`), proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Formalization Notes

Formalization notes for Rinaldo B. Schinazi, *Poisson approximation by coupling*
(`arXiv:2605.01894`).

### Formalization notes

No mathematical discrepancies were identified in `arXiv:2605.01894`. Every lemma, inequality, and proof
step in Sections 1–4 formalizes directly as stated.

### Minor Formalization Notes

1. **Boundary points in the quantile construction (Section 2)**: In `arXiv:2605.01894`, the
   coupled variables $B$ and $L$ are defined via strict inequalities on $(0, 1)$
   ($U < 1 - p$ vs. $U > 1 - p$, and $s_{k-1} < U < s_k$), leaving the countable set of boundary
   points $\{1 - p\} \cup \{s_k : k \ge 0\}$ unspecified. Because the uniform distribution on
   $(0, 1)$ is atomless, this countable boundary set has probability $0$; assigning right-closed
   intervals $(0, 1 - p]$ and $(s_{k-1}, s_k]$ yields everywhere-defined measurable functions that
   agree with the paper's formulas off a countable null set.
2. **Domain of the event set $D$ (Theorem 1 & Section 4)**: Theorem 1 in `arXiv:2605.01894` is
   stated for a set $D$ of positive integers, while the coupling proof in Section 4 holds verbatim
   for arbitrary subsets of $\mathbb{N}$ or $\mathbb{Z}$ (including $0$). The main theorems
   `poisson_approximation_binomial` and `poisson_approximation_binomial_int` are proved for
   general `D : Set ℕ` and `D : Set ℤ`, which directly specialize to sets of positive integers.

## Source & Attribution

- **Title**: *Poisson approximation by coupling*
- **Author(s)**: Rinaldo B. Schinazi
- **Copyright**: Copyright © 2026 Rinaldo B. Schinazi (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2605.01894 (`arXiv:2605.01894v2`); arXiv math.PR (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Mathematical Scope

The formalization establishes the non-asymptotic total-variation bound between the binomial
distribution $\mathrm{Binomial}(n, p)$ and the Poisson distribution $\mathrm{Poisson}(np)$ via
quantile coupling on $(0, 1)^n$, unconditionally under standard Lean axioms:

$$\lvert \mathbb{P}(L \in D) - \mathbb{P}(B \in D) \rvert \le n p^2$$

for all integers $n \ge 1$, parameters $p \in (0, 1)$, and subsets $D$ of $\mathbb{N}$ (and
$\mathbb{Z}$).

## Module Structure

- `Papers/arxiv_2605_01894.lean`: Top-level umbrella module re-exporting all formalization files.
- `Papers/arxiv_2605_01894/BernoulliPoissonCoupling.lean` (Section 2): Constructs the single-trial
  quantile coupling $(L, B)$ of $\mathrm{Poisson}(p)$ and $\mathrm{Bernoulli}(p)$ from a uniform
  random variable $U$ on $(0, 1)$, verifies the marginal distributions, proves the exact identity
  $\mathbb{E}\lvert L - B \rvert = 2(e^{-p} - (1 - p))$, and deduces Equation (1),
  $\mathbb{E}\lvert L - B \rvert \le p^2$.
- `Papers/arxiv_2605_01894/BinomialPoissonCoupling.lean` (Section 3): Constructs $n$ i.i.d.
  coupled pairs $(L_i, B_i)_{i < n}$ on the product uniform space $((0, 1)^n, \mu^{\otimes n})$,
  proves that $B = \sum_{i < n} B_i$ has law $\mathrm{Binomial}(n, p)$ and
  $L = \sum_{i < n} L_i$ has law $\mathrm{Poisson}(np)$, and proves
  $\mathbb{E}\lvert L - B \rvert \le n p^2$.
- `Papers/arxiv_2605_01894/PoissonApproximation.lean` (Section 4 & Theorem 1): Proves the
  coupling inequality $\lvert \mathbb{P}(L \in D) - \mathbb{P}(B \in D) \rvert \le \mathbb{P}(L \ne B)$,
  bounds $\mathbb{P}(L \ne B) \le \mathbb{E}\lvert L - B \rvert$, and establishes Theorem 1 for
  arbitrary $\mathrm{Binomial}(n, p)$ and $\mathrm{Poisson}(np)$ random variables on any
  probability spaces.
