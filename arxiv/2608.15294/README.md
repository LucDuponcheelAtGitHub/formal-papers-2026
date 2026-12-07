# Why Is Nicomachus' Identity Special? (`arXiv:2608.15294v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Why Is Nicomachus' Identity Special?*
- **Author(s)**: Guglielmo Vesco
- **Copyright**: Copyright © 2026 Guglielmo Vesco (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2608.15294 (`arXiv:2608.15294v2`); arXiv math.GM (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Summary & Scope

This formalization covers all definitions, constructions, identities, and proofs in Guglielmo Vesco, *"Why Is Nicomachus' Identity Special?"* (`arXiv:2608.15294v2`), proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Nicomachus' Odd-Number Pattern and Triangular Numbers (Section 2)**:
   - Partition of the positive odd integers into consecutive blocks of lengths $1, 2, \dots, n$ summing to $1^3, 2^3, \dots, n^3$.
   - Derivation of $\sum_{k=1}^n k^3 = \sum_{j=1}^{T_n} (2j - 1) = T_n^2 = \left(\sum_{k=1}^n k\right)^2 = \left(\frac{n(n+1)}{2}\right)^2$, where $T_n = n(n+1)/2$ is the $n$-th triangular number.
   - The telescoping proof via $T_k^2 - T_{k-1}^2 = k^3$.

2. **Difference-of-Squares Representations and the Special Role of Cubes (Section 3)**:
   - Equivalence between difference-of-squares representations $n^p = b^2 - a^2$ ($0 \le a < b$) and same-parity factorizations $n^p = \ell m$ ($\ell = b - a$, $m = b + a$).
   - Existence and uniqueness of the representation of $n^p$ ($n \ge 1$, $1 \le r \le \lfloor p/2 \rfloor$) as a sum of $n^r$ consecutive positive odd integers using $a = (n^{p-r} - n^r)/2$ and $b = (n^{p-r} + n^r)/2$, illustrated by $3^5 = 79 + 81 + 83$ ($r = 1$) and $3^5 = 19 + 21 + \cdots + 35$ ($r = 2$).
   - Specialization $r = 1$: every power $n^p$ ($p \ge 2$) is a sum of $n$ consecutive odd integers, while for $n > 1$ the square roots $(a, b)$ coincide with consecutive triangular numbers $(T_{n-1}, T_n)$ if and only if $p = 3$, which explains why consecutive cubic odd blocks concatenate without gaps or repetitions.

3. **Faulhaber Polynomials and Global Uniqueness (Section 4)**:
   - Explicit Faulhaber polynomials $F_s \in \mathbb{Q}[X]$ satisfying $F_s(N) = S_s(N) = \sum_{k=1}^N k^s$ for all $N \in \mathbb{N}$, with $\deg(F_s) = s + 1$ and leading coefficient $1/(s+1)$.
   - Global uniqueness: for positive integers $s, r \ge 1$, the power-sum identity $S_s(N) = S_1(N)^r$ holds for all $N \ge 1$ if and only if $(s, r) = (1, 1)$ or $(s, r) = (3, 2)$.

## Module Map

All declarations live in `namespace Papers.arxiv_2608_15294` and are re-exported by `Papers/arxiv-2608.15294.lean`:

- `Papers/arxiv-2608.15294/OddTriangular.lean`: triangular numbers (`triangular`), consecutive odd-integer block sums (`oddBlockSum`, `nicomachusOddBlock`), Nicomachus' block-partition proof (`sum_cubes_eq_triangular_sq`, `nicomachus_identity`, `nicomachus_identity_closed_form`), and the telescoping triangular-squares proof (`triangular_sq_sub_pred_sq`, `sum_cubes_telescoping`).
- `Papers/arxiv-2608.15294/DifferenceOfSquares.lean`: difference-of-squares vs. same-parity factorization correspondence (`diffSq_to_sameParity_factor`, `sameParity_factor_to_diffSq`), general $n^r$-term consecutive-odd representations (`powerOddLower`, `powerOddUpper`, `power_eq_diff_sq_general`, `power_eq_oddBlockSum_general`, `power_diff_sq_unique_general`), $r = 1$ specialization (`power_eq_diff_sq`, `power_eq_oddBlockSum`), characterization of cubes (`cube_iff_consecutive_triangular`), and block contiguity (`nicomachus_blocks_contiguous`).
- `Papers/arxiv-2608.15294/FaulhaberUniqueness.lean`: power sums (`powerSum`, `powerSum_one_formula`, `powerSum_two_formula`), Faulhaber polynomials (`faulhaberPoly`, `faulhaberPoly_eval_nat`, `faulhaberPoly_natDegree`, `faulhaberPoly_leadingCoeff`), polynomial power $S_1(N)^r$ (`triangularPolyPow`), and global uniqueness (`faulhaber_powerSum_uniqueness`).
- `## Formalization Notes`: source discrepancy notes (`None.`).
