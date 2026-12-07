# Path Averaged Polynomial Contractions (`arXiv:2607.14092v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of all definitions, remarks, propositions, theorems, and examples in
*Path Averaged Polynomial Contractions: A New Generalization of Polynomial Contractions,
Path-Averaged Contractions, and Banach Contractions* by Clement Boateng Ampadu and Nicola Fabiano
(`arXiv:2607.14092v1`), proved unconditionally under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Formalization Notes

The main fixed-point theorem of Clement Boateng Ampadu and Nicola Fabiano, *Path Averaged
Polynomial Contractions: A New Generalization of Polynomial Contractions, Path-Averaged
Contractions, and Banach Contractions* (`arXiv:2607.14092v1`, `PApc.tex`),
holds as stated (with the standard nonemptiness hypothesis on the complete metric space), and is
proved unconditionally under standard Lean axioms in `Papers.arxiv_2607_14092.theorem_2_3`.
Two intermediate proof steps in Section 2 require modified arguments in the formalization.

### 1. Pre-Horizon Range of the Partial-Sum Recurrence (Section 2, Proof of Theorem 2.3)

- **Source statement (`PApc.tex`, lines 176–183)**:
  From the path-averaged polynomial contraction inequality $\sum_{k=0}^{n-1} P_{k+1} \le \alpha \sum_{k=0}^{n-1} P_k$, which is assumed only for $n \ge N$, the text writes
  $S_{n+1} \le \alpha S_n + P_0$ and unrolls the recurrence for all $n \ge 1$ as
  \[
    S_n \le \alpha^{n-1} S_1 + P_0 \sum_{m=0}^{n-2} \alpha^m \le \alpha^{n-1} S_1 + \frac{P_0}{1 - \alpha}.
  \]
- **Note**: Because the contraction inequality holds only for $n \ge N$, the step $S_{n+1} \le \alpha S_n + P_0$ is guaranteed only when $n \ge N$, so unrolling down to $S_1$ can fail when $1 \le n - 1 < N$. On the paper's three-point discrete example (`exampleMap` with $\alpha = 1/2$, $N = 2$, $r = 2$, $a_0 \equiv 0$, $a_1 \equiv a_2 \equiv 1$, and $z_0 = 0$), we have $P_0 = 2$ and $P_1 = 2$, so at $n = 2$ (where $n - 1 = 1 < N = 2$) the unrolled right-hand side evaluates to $(1/2)^1 \cdot 2 + 2 \cdot 1 = 3$, whereas $S_2 = P_0 + P_1 = 4$.
- **Lean witness and repair (`Papers/arxiv_2607_14092/MainTheorems.lean`)**:
  - Counterexample: `Papers.arxiv_2607_14092.proof_step_eq5_counterexample` proves the strict inequality $(1/2)^{2-1} S_1 + P_0 \sum_{m=0}^{0} (1/2)^m < S_2$ on `exampleMap`.
  - Repair: `Papers.arxiv_2607_14092.proof_step_eq5_repaired` (via `IsPAPolynomialContractionWith.sum_range_energy_le`) unrolls the recurrence only for indices $\ge M := \max(N, 1)$, obtaining the uniform bound $S_n \le S_{\max(N, 1)} + P_0 / (1 - \alpha)$ for every $n \in \mathbb{N}$.

### 2. Deducing $\sum_{k=0}^\infty d(z_k, z_{k+1}) < \infty$ from $\sum_{k=0}^\infty d(z_k, z_{k+1})^j < \infty$ for $j > 1$ (Section 2, Proof of Theorem 2.3)

- **Source statement (`PApc.tex`, lines 191–194)**:
  From $\sum_{k=0}^\infty P_k < \infty$ and $P_k \ge A_j d(z_k, z_{k+1})^j$, the proof deduces $\sum_{k=0}^\infty d(z_k, z_{k+1})^j < \infty$ and remarks that assuming $j = 1$ allows convergence for $j > 1$ ("Assuming $j=1$ allows the convergence for any $j>1$, but not viceversa"), before concluding convergence of $\sum_{k=0}^\infty d(z_k, z_{k+1})$ for general $j \in \{1, \dots, r\}$.
- **Note**: For $j > 1$, convergence of $\sum_{k=0}^\infty d(z_k, z_{k+1})^j$ alone does not imply convergence of $\sum_{k=0}^\infty d(z_k, z_{k+1})$ or existence of a fixed point (the implication goes from $j = 1$ to $j > 1$, not conversely). On the complete metric space `HarmonicNat` ($\mathbb{N}$ equipped with the metric $d(m, n) = |H_m - H_n|$ induced by harmonic partial sums $H_n = \sum_{k=0}^{n-1} \frac{1}{k+1}$), the continuous unit shift $T(n) = n + 1$ has $d(z_k, z_{k+1}) = \frac{1}{k+1}$, so $\sum_{k=0}^\infty d(z_k, z_{k+1})^2 < \infty$ while $\sum_{k=0}^\infty d(z_k, z_{k+1}) = \infty$ and $T$ has no fixed point.
- **Lean witness and repair (`Papers/arxiv_2607_14092/MainTheorems.lean`)**:
  - Counterexample: `Papers.arxiv_2607_14092.proof_step_j_pow_summable_counterexample` constructs `HarmonicNat` and `harmonicShift` and proves simultaneously that $\sum_{k=0}^\infty d(z_k, z_{k+1})^2$ is summable, $\sum_{k=0}^\infty d(z_k, z_{k+1})$ is not summable, and `harmonicShift` has no fixed point.
  - Repair: `Papers.arxiv_2607_14092.proof_step_j_pow_repaired` (via `IsPAPolynomialContractionWith.tsum_shift_le`, `energy_iterate_le`, and `dist_iterate_le_of_lowerBound`) exploits the contraction on shifted infinite tails $T_m := \sum_{k=0}^\infty P_{m+k} \le \alpha^m T_0$, yielding $d(z_k, z_{k+1}) \le (T_0 / A_j)^{1/j} (\alpha^{1/j})^k$ with $\alpha^{1/j} \in (0, 1)$, so $\sum_{k=0}^\infty d(z_k, z_{k+1})$ converges by geometric comparison for every $j \ge 1$.

## Source & Attribution

- **Title**: *Path Averaged Polynomial Contractions: A New Generalization of Polynomial Contractions, Path-Averaged Contractions, and Banach Contractions*
- **Author(s)**: Clement Boateng Ampadu, Nicola Fabiano
- **Copyright**: Copyright © 2026 Clement Boateng Ampadu, Nicola Fabiano (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2607.14092 (`arXiv:2607.14092v1`); arXiv math.GM (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- Every compiled definition, remark, proposition, theorem, and example in
  `PApc.tex` (`arXiv:2607.14092v1`) is formalized in full under
  standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
- All declarations for this paper live inside `namespace Papers.arxiv_2607_14092` and are
  re-exported by `Papers/arxiv_2607_14092.lean`.
- Reusable fixed-point definitions and general theorems for polynomial contractions,
  path-averaged contractions, and path-averaged polynomial contractions are provided in
  `PaperLib.Topology.FixedPoint.PolynomialContraction`.

## Module Map

- `Papers/arxiv_2607_14092.lean`: top-level import module re-exporting all paper declarations.
- `Papers/arxiv_2607_14092/Preliminaries.lean`:
  - `picardSeq` and basic recursion/iteration lemmas (`picardSeq_zero`, `picardSeq_succ`,
    `picardSeq_eq_iterate`).
  - Section 1 classical fixed-point theorems: Banach contraction principle (`theorem_1_1`),
    Jleli–Păcurar–Samet polynomial contraction theorem (`theorem_1_3`,
    `theorem_1_3_existsUnique`), and Fabiano path-averaged contraction theorem (`theorem_1_5`,
    `theorem_1_5_existsUnique`).
- `Papers/arxiv_2607_14092/MainTheorems.lean`:
  - Section 2 specialization remarks: horizon-$1$ reduction to polynomial contractions
    (`remark_2_2_i`), $(N, r) = (1, 1)$ reduction to Banach contractions (`remark_2_2_ii`), and
    $r = 1$ reduction to path-averaged contractions (`remark_2_2_iii`).
  - Section 2 main fixed-point and global Picard convergence theorem (`theorem_2_3`,
    `theorem_2_3_existsUnique`).
  - Section 3 inclusion of polynomial contractions (`proposition_3_1`, `proposition_3_1_with`) and
    the three-point discrete separating witness (`exampleMap`, `exampleCoeffs`,
    `example_3_2_dist_T0_T1`, `example_3_2_dist_T0_T2`, `example_3_2_not_banach`,
    `example_3_2_not_contractingWith`, `example_3_2_pair_0_1`, `example_3_2_pair_0_2`,
    `example_3_2_pair_1_2`, `example_3_2_pa_polynomial`, `example_3_2_isPAPolynomialContraction`,
    `example_3_2_fixed_point`).
  - Counterexamples and amended bounds for two intermediate proof steps in Section 2
    (`proof_step_eq5_counterexample`, `proof_step_eq5_repaired`,
    `proof_step_j_pow_summable_counterexample`, `proof_step_j_pow_repaired`; see `## Formalization Notes`).
- `## Formalization Notes`: statement discrepancies and formalization notes on two
  proof steps in Section 2 of `arXiv:2607.14092v1`.
