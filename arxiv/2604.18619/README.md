# The Apple–Pear Basket Problem: A Combinatorial Exploration (`arXiv:2604.18619v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *The Apple Pear Basket Problem: A Combinatorial Exploration*
- **Author(s)**: Rethna Pulikkoonattu
- **Copyright**: Copyright © 2026 Rethna Pulikkoonattu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2604.18619 (`arXiv:2604.18619v1`); arXiv math.GM (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Overview & Scope

This formalization covers the mathematical definitions, lemmas, theorems, propositions, asymptotic bounds, surplus partition bijection, and numerical tabulations of Rethna Pulikkoonattu, *The Apple Pear Basket Problem: A Combinatorial Exploration* (`arXiv:2604.18619v1`), verified entirely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **Problem Formulation & Minimum-Sum Lemma (Sections 1–2, Lemma 1)**: Given $N$ apples and $N$ pears distributed across $n \ge 1$ baskets so that each basket holds the same number $k$ of apples ($nk = N$) and pairwise distinct non-negative numbers of pears summing to $N$, any $n$ distinct non-negative integers have sum at least $n(n - 1)/2$, achieved uniquely by $\{0, 1, \dots, n - 1\}$. Equivalently, $n(n - 1)/2 \le N$ if and only if $n \le (1 + \sqrt{1 + 8N}) / 2$.
- **General Solution & Canonical Surplus Distribution (Section 3, Theorem 2)**: For every $N \ge 1$, the maximum number of baskets $n_{\max}(N)$ is the largest positive divisor of $N$ not exceeding $(1 + \sqrt{1 + 8N}) / 2$, realized explicitly by placing $N / n_{\max}(N)$ apples in each basket and $\{0, 1, \dots, n_{\max}(N) - 2, n_{\max}(N) - 1 + S\}$ pears where $S = N - n_{\max}(N)(n_{\max}(N) - 1)/2$.
- **Classification of $N$ (Section 4, Definition 3)**:
  - *Perfect values*: $N \ge 1$ with $N = n(n - 1)/2$ and $n \mid N$ are precisely the positive even-indexed triangular numbers $N = m(2m + 1)$ ($n = 2m + 1$ odd, $m \ge 1$), where $n_{\max}(N) = n$, efficiency $\mathrm{Eff}(N) = n_{\max}(N) / ((1 + \sqrt{1 + 8N})/2) = 1$, and the pear distribution is uniquely $\{0, 1, \dots, n - 1\}$.
  - *Prime barrier*: Every prime $p \ge 5$ strictly exceeds $(1 + \sqrt{1 + 8p})/2$ and therefore satisfies $n_{\max}(p) = 1$, whereas $n_{\max}(2) = 2$ and $n_{\max}(3) = 3$.
  - *Efficiency bounds*: $0 < \mathrm{Eff}(N) \le 1$ for all $N \ge 1$, with $\mathrm{Eff}(N) = 1$ if and only if $N$ is perfect.
- **Asymptotic Behaviour (Section 5)**: The pear bound satisfies $(1 + \sqrt{1 + 8N}) / (2\sqrt{2N}) \to 1$ as $N \to \infty$ and $n_{\max}(N) = O(\sqrt{N})$, attained asymptotically along perfect values $N_m = m(2m + 1)$, while the prime floor persists with $\liminf_{N \to \infty} n_{\max}(N) = 1$ and $\liminf_{N \to \infty} \mathrm{Eff}(N) = 0$. (The classical Prime Number Theorem cited in prose as motivation for the thinning of the prime floor is not restated as a separate theorem.)
- **Surplus Distribution Bijection (Section 7, Proposition 4)**: For $1 \le n$ and $n(n - 1)/2 \le N$, valid $n$-element pear sets summing to $N$ are in explicit bijection (`Equiv`) with integer partitions of the surplus $S = N - n(n - 1)/2$ into at most $n$ parts. Consequently, the count of valid pear distributions is at least $1$, is monotone non-decreasing in $S$, strictly increases whenever $S$ increases by $2$ for $n \ge 2$, and grows without bound as $S \to \infty$ for $n \ge 2$.
- **Benchmark Instances & Complete Tabulation (Sections 1, 3, 4.3, 6, 8, Table 1)**: Formal verification of the original puzzle $N = 60$ ($n_{\max} = 10$, $k = 6$, pear distribution $[0, 1, 2, 3, 4, 5, 6, 7, 8, 24]$), the highly composite near-perfect case $N = 120$ ($n_{\max} = 15$, $\mathrm{Eff}(120) = 15/16 > 0.9$), the exact count of $706$ perfect values in $[1, 1{,}000{,}000]$, and all $100$ rows of Table 1 for $N = 1$ to $100$.

## Module Structure

- [`Papers/arxiv_2604_18619.lean`](Papers/arxiv_2604_18619/): Top-level module re-exporting all formalization components.
- [`Papers/arxiv_2604_18619/Basic.lean`](Papers/arxiv_2604_18619/Basic.lean): Core structures and definitions (`ValidBasketAllocation`, `IsValidBasketCount`, `pearBound`, `nMax`, `basketEfficiency`, `surplus`, `canonicalPears`, `canonicalPearSet`, `canonicalPearList`, `IsPerfectBasketNumber`, `IsNearPerfectBasketNumber`), Minimum-Sum Lemma (`lem:minsum`), quadratic bound equivalence, and valid basket count characterizations.
- [`Papers/arxiv_2604_18619/GeneralSolution.lean`](Papers/arxiv_2604_18619/GeneralSolution.lean): Theorem 2 (`thm:general`), characterization of perfect values (`sec:perfect`, Definition 3), efficiency bounds, and the Prime Barrier (`sec:primes`) for primes $p \ge 5$.
- [`Papers/arxiv_2604_18619/AsymptoticsAndSurplus.lean`](Papers/arxiv_2604_18619/AsymptoticsAndSurplus.lean): Section 5 asymptotic growth and prime-floor `liminf` theorems, and Section 7 (`sec:surplus`, Proposition 4) bijection with bounded integer partitions of the surplus $S$.
- [`Papers/arxiv_2604_18619/ExamplesAndTable.lean`](Papers/arxiv_2604_18619/ExamplesAndTable.lean): Concrete instances $N = 60$ and $N = 120$, exact count of $706$ perfect values in $[1, 1{,}000{,}000]$, and machine-checked verification of all $100$ rows of Table 1 (`tab:full`, $N = 1$ to $100$).
