# The Andersen–Hoffman Theorem for Equitable Rectangles (`arXiv:2606.28634v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *The Andersen-Hoffman Theorem for Equitable Rectangles* by Amin Bahmanian
and Anna Johnsen-Yu (`arXiv:2606.28634v1`).

## Formalization Notes

Source paper: Amin Bahmanian and Anna Johnsen-Yu, *The Andersen-Hoffman Theorem for Equitable
Rectangles*, `arXiv:2606.28634v1` (https://arxiv.org/abs/2606.28634).

### 1. Remark 3.1 (lines 517–526 of `arXiv:2606.28634v1`)

- **Source location**: Section 3, Remark 3.1
  (`arXiv_The_Andersen_Hoffman_Theorem_for_Equitable_Rectangles.tex`, lines 517–526, `arXiv:2606.28634v1`).
- **Statement discrepancy / scope note**: Remark 3.1 states that, by the bipartite $(g, f)$-factor
  criterion of Heinrich, Hell, Kirkpatrick, and Liu (Theorem 2.2,
  citing [Heinrich–Hell–Kirkpatrick–Liu 1990, Theorem 1]), the displayed inequality quantified over
  all $I \subseteq [r]$ and $K \subseteq [k]$ is equivalent to the final two necessary conditions
  (Eq. (5) and Eq. (6)) of Theorem 1.3.
  Within the context of Theorem 1.3 — where $M$ is assumed to be equitably
  $(\boldsymbol{\rho}, \boldsymbol{d})$-admissible — this equivalence holds unconditionally
  (`Papers.arxiv_2606_28634.isEquitablyAdmissible_and_nCond4_and_nCond5_iff_heinrichEquivCond`,
  yielding `Papers.arxiv_2606_28634.exists_equitableRhoLatinSquare_extends_iff_heinrich`).
  Read as a standalone equivalence on general externally symmetric (or symmetric) equitable
  $\boldsymbol{\rho}$-Latin rectangles without assuming equitable
  $(\boldsymbol{\rho}, \boldsymbol{d})$-admissibility, however, the forward implication from
  Eq. (5) and Eq. (6) to the Remark 3.1 inequality requires the upper bound
  $$\rho_\ell - |M_\ell| \le 2(n - r)\left\lceil \frac{\rho_\ell}{n} \right\rceil - d_\ell \qquad (\ell \in [k])$$
  from Eq. (2). Specifically, this upper bound is needed both (a) on free symbols
  ($n \nmid \rho_\ell$) to ensure $g(\ell) \le f(\ell)$ before applying Theorem 2.2, and (b) on
  forced symbols ($n \mid \rho_\ell$) to ensure that the summand
  $\max\{\dots, r\lceil \rho_\ell / n \rceil - \lfloor (\rho_\ell + |M_\ell| - d_\ell)/2 \rfloor - \eta_I(\ell), 0\}$
  vanishes when $K$ ranges over arbitrary subsets of $[k]$ rather than subsets of
  $Y = \{\ell \in [k] : n \nmid \rho_\ell\}$.
- **Counterexample under standing assumptions**: In `Papers/arxiv_2606_28634/HeinrichCriterion.lean`,
  `Papers.arxiv_2606_28634.heinrichCounterexampleRect` (`heinrichCounterexampleRect_props`,
  `exists_nCond4_and_nCond5_not_heinrichEquivCond`) exhibits the symmetric $2 \times 2$
  Latin rectangle
  $$M = \begin{pmatrix} 1 & 2 \\ 2 & 1 \end{pmatrix}$$
  (shifted to `Fin 3` indices in Lean) with $n = 3$, $r = 2$, $k = 3$,
  $\boldsymbol{\rho} = (3, 3, 3)$, and $\boldsymbol{d} = (1, 0, 0)$. Every standing assumption of
  Section 1 holds ($n, k \ge 1$, $0 \le r \le n$, $1 \le k \le n^2$, $1 \le \rho_\ell \le n^2$,
  $\sum_\ell \rho_\ell = 9 = n^2$, $d_\ell \ge 0$, $\sum_\ell d_\ell = 1 \le n - r$), and $M$ is a
  symmetric equitable $\boldsymbol{\rho}$-Latin rectangle satisfying both Eq. (5) and
  Eq. (6) (since $Y = \varnothing$ and $\sum_\ell \lceil \rho_\ell / 3 \rceil - 3 = 0$).
  Yet at $I = \varnothing$ and $K = \{1\}$ (index `0` in `Fin 3`, where $|M_1| = 0$ and $d_1 = 1$),
  the left-hand side of Remark 3.1 equals $0$ while the right-hand side equals
  $$\max\left\{0,\; 2 \cdot 1 - \left\lfloor \frac{3 + 0 - 1}{2} \right\rfloor,\; 0\right\} = 1 > 0.$$
- **Amended statements**:
  - `Papers.arxiv_2606_28634.heinrichEquivCond_iff_nCond4_and_nCond5` proves the standalone equivalence
    between `HeinrichEquivCond` and `NCond4 ∧ NCond5` under the upper bound of `NCond1`.
  - `Papers.arxiv_2606_28634.isEquitablyAdmissible_and_nCond4_and_nCond5_iff_heinrichEquivCond` and
    `Papers.arxiv_2606_28634.exists_equitableRhoLatinSquare_extends_iff_heinrich` prove the
    unconditional equivalence whenever $M$ is equitably $(\boldsymbol{\rho}, \boldsymbol{d})$-admissible.

## Source & Attribution

- **Title**: *The Andersen-Hoffman Theorem for Equitable Rectangles*
- **Authors**: Amin Bahmanian and Anna Johnsen-Yu
- **Source**: [arXiv:2606.28634](https://arxiv.org/abs/2606.28634), version `arXiv:2606.28634v1`
  (`math.CO`, June 26, 2026)
- **Copyright**: Copyright © 2026 Amin Bahmanian, Anna Johnsen-Yu (retained under the Creative
  Commons Attribution 4.0 International license)
- **Source License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`) —
  [https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/) and
  legal code
  [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: The original work is provided without warranties of any kind as set
  forth in Section 5 of the Creative Commons Attribution 4.0 International Public License.
- **Adaptation Notice**: The Lean 4 modules in `Papers/arxiv_2606_28634/`, the umbrella file
  `Papers/arxiv_2606_28634.lean`, and the accompanying `README.md` files constitute
  an AI-generated formalization adapted from the source preprint `arXiv:2606.28634v1`.
- **Non-Endorsement**: Nothing in this adaptation implies endorsement by, or affiliation with, the
  original authors.

## Mathematical Scope

This directory provides a complete, `sorry`-free formalization under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`) of all definitions, lemmas, theorems, corollaries,
remarks, and concrete examples in `arXiv:2606.28634v1`, with all paper declarations isolated inside
`namespace Papers.arxiv_2606_28634`:

- **Zero megatheorems and zero open-conjecture assumptions**: every foundational prerequisite used
  in Section 2 of the paper — the asymmetric floor–ceiling near-equality relation $a \approx b$ and
  network-circulation integer rounding of rational matrices
  (`PaperLib.Combinatorics.Network.MatrixRounding`), the bipartite $(g, f)$-factor theorems of
  Heinrich–Hell–Kirkpatrick–Liu (Theorem 2.2) and Cymer–Kano (Theorem 2.3)
  (`PaperLib.Combinatorics.GraphFactor.BipartiteFactor` and
  `PaperLib.Combinatorics.GraphFactor.SimpleBipartite`), and Bahmanian's fair colored
  multigraph detachment lemma for multigraphs with $1$-loops and $2$-loops (Lemma 2.1)
  (`PaperLib.Combinatorics.EdgeColoring.Detachment`) — is proved from scratch under standard
  Lean axioms.
- **Main theorem (Theorem 1.3)**: given $1 \le n$, $0 \le r \le n$, a symbol budget
  $\boldsymbol{\rho} = (\rho_1, \dots, \rho_k)$ with $\rho_\ell \ge 1$ and
  $\sum_{\ell=1}^k \rho_\ell = n^2$, and a diagonal tail $\boldsymbol{d} = (d_1, \dots, d_k)$ with
  $\sum_{\ell=1}^k d_\ell \le n - r$, an $r \times r$ externally symmetric equitable
  $\boldsymbol{\rho}$-Latin rectangle $M$ extends in the top-left corner to an $n \times n$
  equitable $\boldsymbol{\rho}$-Latin square $N$ symmetric off $M$ with prescribed diagonal tail
  $\boldsymbol{d}$ if and only if $M$ is equitably $(\boldsymbol{\rho}, \boldsymbol{d})$-admissible
  and satisfies the bipartite cut conditions Eq. (5) and Eq. (6)
  (`Papers.arxiv_2606_28634.exists_equitableRhoLatinSquare_extends_iff`), or equivalently the
  Heinrich-type deleted subgraph criterion of Remark 3.1
  (`Papers.arxiv_2606_28634.exists_equitableRhoLatinSquare_extends_iff_heinrich`).
- **Classical and equitable corollaries**: construction from $r = 0$ with prescribed diagonal
  (Corollary 4.1), Andersen's theorem (Theorem 1.2 / Corollary 4.2), Hoffman's theorem
  (Theorem 1.1), Cruse's theorem, completely prescribed diagonal tails, unprescribed diagonal tails
  (Corollary 4.3), forced symbol budgets $n \mid \rho_\ell$ (Corollary 4.4), Bahmanian–Hilton's
  symmetric $\boldsymbol{\rho}$-Latin rectangle theorem, and the Baranyai-type characterization of
  extending partial colorings of $\mathbb{K}_r$ to almost-regular colorings of $\mathbb{K}_n$.
- **Concluding Sudoku & symmetry results**: non-existence of symmetric classical Sudoku squares of
  side $m^2$ for $m \ge 2$ (`Papers.arxiv_2606_28634.not_exists_isSymm_isEquitableSudokuSquare_const`,
  `Papers.arxiv_2606_28634.not_exists_isSymm_classicalSudoku_nine`), verification of the $9 \times 9$ symmetric
  equitable $(9, 18, 18, 36)$-Sudoku square in Table 1
  (`Papers.arxiv_2606_28634.isSymm_and_isEquitableSudokuSquare_sudokuTableOne`), and equitably externally symmetric
  arrays (`Papers.arxiv_2606_28634.IsEquitablyExternallySymmetric`). Section 5's Problem 1 and Problem 2 ask open
  research questions ("Find conditions..." / "Under what conditions..."); their underlying carriers
  and properties (`Papers.arxiv_2606_28634.IsEquitablyExternallySymmetric`,
  `Papers.arxiv_2606_28634.IsEquitableSudokuSquare`) are formalized directly.

## Module Overview

| Module | Paper Sections | Highlights |
|:--- |:--- |:--- |
| `Defs.lean` | Sections 1, 3, 5 | Symbol occurrence counts, `IsSymbolBudget`, `IsDiagonalTail`, `IsEquitableRhoLatinRect`, `IsEquitableRhoLatinSquare`, external symmetry, `ExtendsTopLeft`, `IsSymmetricOff`, diagonal-tail permutation invariance, `NCond0`–`NCond5`, `IsEquitablyAdmissible`, `HeinrichEquivCond`, `IsEquitableSudokuSquare`, and Table 1 (`sudokuTableOne`) |
| `LoopColoring.lean` | Sections 1–3, 5 | Looped complete graph $\mathbb{K}_n$ (`completeLoopedFin`), bijections between symmetric matrices/Latin squares/equitable squares and edge-colorings/$1$-factorizations/almost-regular colorings of $\mathbb{K}_n$, `IsEquitablyExternallySymmetric`, and non-existence of symmetric classical Sudoku squares |
| `DetachmentBridge.lean` | Sections 1, 3 | Necessity of `IsEquitablyAdmissible`, equivalence with colorings of $F = \mathbb{K}_n \setminus \mathbb{K}_r$, Claim 1 amalgamation/detachment equivalence via `LoopedMultigraph.exists_detachment_approxEq`, and Claim 2 multiplicity-matrix equivalence |
| `BipartiteClaims.lean` | Section 3 | Slack-capacity bipartite multigraph $\Gamma[X, [k]]$ (`slackCapGraph`), Claim 3 complement reduction (`IsTildeThetaMatrix`), Cymer–Kano `(g, f)`-factor equivalence with `NCond4 ∧ NCond5`, and the `r = n` boundary equivalence |
| `HeinrichCriterion.lean` | Section 3 (Remark 3.1) | Equivalence between `HeinrichEquivCond` and `NCond4 ∧ NCond5` (`heinrichEquivCond_iff_nCond4_and_nCond5`, `isEquitablyAdmissible_and_nCond4_and_nCond5_iff_heinrichEquivCond`) and standalone sharpness counterexample (`heinrichCounterexampleRect`) |
| `MainTheorem.lean` | Sections 1, 3 | Main extension theorem (`exists_equitableRhoLatinSquare_extends_iff`), Heinrich variant, symmetric and $\mathbb{K}_r \to \mathbb{K}_n$ coloring extension theorems, and non-symmetric cyclic benchmark witness (`benchmarkCyclicThree`) |
| `Corollaries.lean` | Sections 1, 4 | Corollaries 4.1–4.4, Hoffman's Theorem 1.1, Andersen's Theorem 1.2, Cruse's theorem, full-tail parity simplification, and Bahmanian–Hilton specialization |
