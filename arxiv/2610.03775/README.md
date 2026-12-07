# Multi-Index Recovery for Total-Degree Multivariate Vandermonde Matrices

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Multi-Index Recovery for Total-Degree Multivariate Vandermonde Matrices*
- **Author(s)**: Samuel Santos-Pérez
- **Copyright**: Copyright © 2026 Samuel Santos-Pérez (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2610.03775 (`arXiv:2610.03775v1`); arXiv math.GM (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This directory contains a complete Lean 4 formalization of `arXiv:2610.03775v1` (`vandermonde_article.tex`) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). All declarations live inside `namespace Papers.arxiv_2610_03775` and are built on canonical multi-index, colexicographical ranking, Vandermonde matrix, multivariate polynomial, and Chebyshev polynomial definitions.

## Module Structure

- [`Papers/arxiv_2610_03775.lean`](Papers/arxiv_2610_03775/): Top-level export importing all five modules below.
- [`Papers/arxiv_2610_03775/Defs.lean`](Papers/arxiv_2610_03775/Defs.lean): Total-degree exponent simplex $\mathcal{M}_{n, d}$, exact-degree slices, polynomial subspace `totalDegreeSubmodule`, hockey-stick and stars-and-bars slice summation, direct vs. inverse lexicographic orderings and tuple-reversal equivalence (`Fin.revPerm`), $1$-based column-to-multi-index map `invLexMultiIndex`, level-$i$ blocks, concrete ordering examples, univariate and multivariate Vandermonde matrices, and the block-counting function $f(N, s, q) = \binom{N + s}{s} - \binom{N + s - q}{s}$.
- [`Papers/arxiv_2610_03775/BlockCounting.lean`](Papers/arxiv_2610_03775/BlockCounting.lean): Existence and uniqueness of the block index $q \in \{0, \dots, N\}$ satisfying $f(N, s, q) < j \le f(N, s, q + 1)$, computable lookup `findBlock`, local index bounds $1 \le j' \le \binom{N - q + s - 1}{s - 1}$, and colexicographical block decomposition across dimensions $d$ and $d + 1$.
- [`Papers/arxiv_2610_03775/Bivariate.lean`](Papers/arxiv_2610_03775/Bivariate.lean): Closed-form bivariate block count identities, bivariate index maps $q(j)$, $m(j)$, and $\ell(j)$, bounds $1 \le m(j), \ell(j) \le n + 1$, monomial identification $x^{m(j) - 1} y^{\ell(j) - 1}$, entrywise bivariate Vandermonde factorization $(V^{(2)})_{i, j} = (V_x)_{i, m(j)} (V_y)_{i, \ell(j)}$, and the complete $n = 3$ table for $1 \le j \le 10$.
- [`Papers/arxiv_2610_03775/Multivariate.lean`](Papers/arxiv_2610_03775/Multivariate.lean): Arbitrary-dimension recursive map $\Phi_s(N, j)$, inductive proof of correctness $\Phi_s(N, j) = \boldsymbol{a}_{s, N}(j)$ and $d$-dimensional Vandermonde factorization $(V^{(d)})_{i, j} = \prod_{k=1}^d (V_{x_k})_{i, m_k(j)}$, iterative top-down recovery algorithm `recoverMultiIndexIter` with equivalence to $\Phi_d$, and worked examples for $(d, n, j) \in \{(2, 2, 4), (3, 2, 8), (4, 3, 25)\}$.
- [`Papers/arxiv_2610_03775/AnalysisAndExtensions.lean`](Papers/arxiv_2610_03775/AnalysisAndExtensions.lean): Combinatorial number system bracket equivalence, verified binary search `findBlockBinarySearch` with probe bound $\le \lceil \log_2(N + 1) \rceil$, column-count inequalities $n + 1 \le \binom{n + d}{d} \le (n + 1)^d$, kernel lower bounds and matrix rank upper/exact bounds for vanishing polynomials and hyperplanes, and basis-independent factorization for general univariate polynomial sequences and Chebyshev polynomials of the first kind $T_s$.

## Scope

- Every formalizable definition, proposition, corollary, theorem, iterative algorithm, complexity bound, rank bound, basis-independent Chebyshev extension, and worked example in `arXiv:2610.03775v1` is formalized and proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
- Prose narrative comparisons of asymptotic floating-point memory/runtime regimes (Section 6) and physical applications (Section 9) are outside formal theorem scope.
