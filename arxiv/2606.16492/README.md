# On the Lyapunov Equation with the State Matrix in Companion Form (`arXiv:2606.16492v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The notes below record statement discrepancies identified while formalizing Augusto Ferrante, *"On the Lyapunov equation with the state matrix in companion form"* (`arXiv:2606.16492v1`, compiled source `Companion-Lyapunov.tex`).

### 1. Section 5 ($3 \times 3$ Counterexample): Negative $2 \times 2$ Minor Location

- **Source location**: `arXiv:2606.16492v1`, `Companion-Lyapunov.tex`, Section 5 (*Totally positive solutions*), lines 433–452.
- **Note**: For the $3 \times 3$ companion matrix
  $$
  A = \begin{bmatrix}
  0 & 1 & 0 \\
  0 & 0 & 1 \\
  -0.03 & -0.4 & -1.3
  \end{bmatrix}
  $$
  and rank-one right-hand side $Q = q q^\top$ with $q = [4, 36, 29]^\top$, the paper states (line 452):
  > *"and it is easy to check that the determinant of the $2 \times 2$ upper-left corner of $X$ is negative."*

  In fact, since $Q \succeq 0$ and $(A, q)$ is controllable, the unique solution $X$ of $X A + A^\top X = -Q$ is strictly positive definite ($X \succ 0$), so every leading principal minor of $X$ is strictly positive. In exact rational arithmetic,
  $$
  X = \begin{bmatrix}
  \frac{981187}{29400} & \frac{216649}{735} & \frac{800}{3} \\[4pt]
  \frac{216649}{735} & \frac{7667197}{2940} & \frac{692929}{294} \\[4pt]
  \frac{800}{3} & \frac{692929}{294} & \frac{314060}{147}
  \end{bmatrix}
  \approx \begin{bmatrix}
  33.3737 & 294.7605 & 266.6667 \\
  294.7605 & 2607.8901 & 2356.9014 \\
  266.6667 & 2356.9014 & 2136.4626
  \end{bmatrix},
  $$
  and its $2 \times 2$ upper-left principal minor (rows $\{1, 2\}$, columns $\{1, 2\}$ in 1-based indexing) is strictly **positive**:
  $$
  \det X[\{1, 2\} \mid \{1, 2\}] = \frac{4355916893}{28812000} \approx +151.1841 > 0
  $$
  (even for the rounded display in Section 5, lines 447–450, $33.4 \times 2607.9 - 294.8^2 = +196.82 > 0$). The negative $2 \times 2$ minor of $X$ is instead the **$2 \times 2$ upper-right minor** (rows $\{1, 2\}$, columns $\{2, 3\}$, and symmetrically the $2 \times 2$ lower-left minor):
  $$
  \det X[\{1, 2\} \mid \{2, 3\}] = X_{12} X_{23} - X_{13} X_{22} = -\frac{51562093}{72030} \approx -715.8419 < 0.
  $$
  The paper's conclusion—that $X$ has a negative $2 \times 2$ minor and therefore fails to be totally nonnegative—remains completely valid.
- **Lean verification and refinement (`Papers/arxiv_2606_16492/TotalPositivity.lean`)**:
  - `counterexampleX_lyapunov` and `lyapunovSolution_counterexampleA_counterexampleQ` verify the exact rational solution $X$ of $X A + A^\top X = -Q$.
  - `counterexampleX_upperLeft_minor_eq` and `counterexampleX_upperLeft_minor_pos` prove $\det X[\{0, 1\} \mid \{0, 1\}] = \frac{4355916893}{28812000} > 0$.
  - `counterexampleX_upperRight_minor_eq` and `counterexampleX_upperRight_minor_neg` prove $\det X[\{0, 1\} \mid \{1, 2\}] = -\frac{51562093}{72030} < 0$.
  - `not_isTotallyNonneg_counterexampleX` and `exists_hurwitz_real_companion_not_isTotallyNonneg` establish that $X$ is not totally nonnegative.

## Source & Attribution

- **Title**: *On the Lyapunov equation with the state matrix in companion form*
- **Author(s)**: Augusto Ferrante
- **Copyright**: Copyright © 2026 Augusto Ferrante (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2606.16492 (`arXiv:2606.16492v1`); arXiv eess.SY (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This directory contains a complete, `sorry`-free Lean 4 formalization of Augusto Ferrante, *"On the Lyapunov equation with the state matrix in companion form"* (`arXiv:2606.16492v1`, compiled source `Companion-Lyapunov.tex`), proven under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) and no additional axioms or unproved external hypotheses.

All declarations specific to this paper live inside `namespace Papers.arxiv_2606_16492` and are exported through the umbrella module `Papers.arxiv_2606_16492` (`Papers/arxiv_2606_16492.lean`). Reusable mathematical foundations developed for this formalization—specifically Jacobi's complementary-minor identity, Pinkus's alternating-sign inverse theorem for totally positive matrices, total positivity of Vandermonde and Cauchy kernels, Cauchy-like elementary symmetric matrices, and algebraic Lyapunov equation solvers—live in `PaperLib.Analysis.TotalPositivity.JacobiInverse` and `Papers.arxiv_2606_16492.Prerequisites.Analysis.Matrix.CompanionLyapunov`.

### Mathematical Summary

Consider a monic real Hurwitz polynomial $a(s) = s^n + a_{n-1}s^{n-1} + \dots + a_1 s + a_0$ with companion matrix
$$
A = \begin{bmatrix}
0 & 1 & 0 & \dots & 0 \\
0 & 0 & 1 & \ddots & 0 \\
\vdots & \ddots & \ddots & \ddots & \ddots \\
0 & 0 & 0 & \dots & 1 \\
-a_0 & -a_1 & -a_2 & \dots & -a_{n-1}
\end{bmatrix} \in \mathbb{R}^{n \times n}
$$
and a symmetric positive semidefinite matrix $Q = Q^\top \succeq 0$. Since $A$ is Hurwitz stable, the continuous-time Lyapunov equation
$$
X A + A^\top X = -Q
$$
has a unique solution $X = X^\top \succeq 0$.

1. **Conjecture & Reductions (Sections 1–2)**: Fortuna's conjecture posits that $X$ is always entrywise nonnegative ($X_{ij} \ge 0$ for all $i,j$). Using Cholesky rank-1 decomposition $Q = \sum_k q_k q_k^\top$, continuity of the Lyapunov solution at Hurwitz matrices, and root perturbation $(s + \lambda_i)^{\nu_i} \mapsto \prod_{l=0}^{\nu_i-1} (s + \lambda_i + l\varepsilon)$, entrywise nonnegativity reduces to the case where $Q = q q^\top$ has rank $1$ and $A$ has $n$ distinct negative real eigenvalues $-\lambda_0 > \dots > -\lambda_{n-1}$ ($0 < \lambda_0 < \dots < \lambda_{n-1}$).
2. **Vandermonde Inverse & Eigenbasis of $A^\top$ (Section 3)**: With $V_{ij} = (-\lambda_i)^j$, $V A^\top V^{-1} = \mathrm{diag}(-\lambda_0, \dots, -\lambda_{n-1})$ and $[V^{-1}]_{ij} = \sigma_{n-1-i}^{(j)} / \prod_{k \neq j} (\lambda_k - \lambda_j)$, where $\sigma_m^{(j)}$ denotes the $m$-th elementary symmetric polynomial in $\{\lambda_0, \dots, \lambda_{n-1}\} \setminus \{\lambda_j\}$. Rescaling columns yields the explicit eigenbasis $v_j = (\sigma_{n-1}^{(j)}, \dots, \sigma_0^{(j)})^\top$ of $A^\top$.
3. **Cauchy-Like Quadratic Form & Main Theorem (Section 4)**: Expanding $q = \sum_j \alpha_j v_j$ in the eigenbasis of $A^\top$ and evaluating $X = \int_0^\infty e^{A^\top t} q q^\top e^{A t}\,dt$ expresses each entry $X_{kl}$ as $\frac{1}{2} \alpha^\top M \alpha$, where $M = \Delta C \Delta$, $\Delta = \mathrm{diag}(\sigma_{n-1-l}^{(0)}, \dots, \sigma_{n-1-l}^{(n-1)}) \succ 0$, and $C_{ij} = \frac{r_i(k,l) + r_j(k,l)}{\lambda_i + \lambda_j}$ with $r_i(k,l) = \sigma_{n-1-k}^{(i)} / \sigma_{n-1-l}^{(i)}$. Proving $C \succeq 0$ via Schur complements establishes $X_{kl} \ge 0$ for all $k,l$, proving Fortuna's conjecture whenever $A$ has only real eigenvalues.
4. **Total Positivity Counterexample & Sufficient Condition (Section 5)**: Even when $A$ has only real eigenvalues, $X$ need not be totally nonnegative, as demonstrated by an explicit $3 \times 3$ companion matrix with $q = [4, 36, 29]^\top$. However, when $q = \sum_j \alpha_j v_j$ has nonnegative eigenbasis coordinates $\alpha_j \ge 0$, the solution factors as $X = P_+ D_0 C_0 D_0 P_+^\top$ into totally positive factors ($P_+ = D_\pm V_+^{-1} D_\pm$, $C_0 = ((\lambda_i + \lambda_j)^{-1})$, and $D_0 \ge 0$), proving that $X$ is totally nonnegative (and strictly totally positive when $\alpha_j > 0$ for all $j$).

## Section-to-Module Mapping

| Paper Section / Item | Lean Module | Key Declarations (`Papers.arxiv_2606_16492.*`) |
|:--- |:--- |:--- |
| **Section 1**: Hurwitz polynomial Eq. (1.1), companion matrix Eq. (1.2), Lyapunov equation Eq. (1.3) | `Papers/arxiv_2606_16492/Setup.lean` | `companionTop`, `charpoly_companionTop`, `IsHurwitzPoly`, `isHurwitzStable_companionTop_iff`, `HasOnlyRealEigenvalues`, `HasOnlyRealRoots`, `lyapunovSolution`, `coeff_pos_of_monic_hurwitz`, `isSymm_lyapunovSolution`, `posSemidef_lyapunovSolution` |
| **Section 1**: Conjecture 1.1 & Section 1 Remark | `Papers/arxiv_2606_16492/Setup.lean` | `IsEntrywiseNonneg`, `conjecture_one_one_iff`, `diag_nonneg_of_lyapunov`, `corner_eq_and_nonneg_of_companion_lyapunov` |
| **Section 2**: Rank-1 reduction Eq. (2.4) & distinct-root perturbation | `Papers/arxiv_2606_16492/Setup.lean` | `posSemidef_eq_sum_vecMulVec`, `entrywiseNonneg_of_rankOne`, `continuousAt_lyapunovSolution`, `exists_strictMono_roots_tendsto`, `entrywiseNonneg_of_distinct_pos_roots_rankOne` |
| **Section 3**: Definition 3.1 (elementary symmetric polynomials), Vandermonde inverse Eq. (3.5), Lemma 3.1 & Eq. (3.6) | `Papers/arxiv_2606_16492/VandermondeEigen.lean` | `elemSymm`, `elemSymmOmit`, `negNodeVandermonde`, `nodeDiffProd`, `vandermondeInvFormula`, `inv_negNodeVandermonde`, `companionEigenvector`, `companion_mulVec_companionEigenvector`, `negNodeVandermonde_mul_companion_mul_inv`, `linearIndependent_companionEigenvector`, `eq_sum_smul_companionEigenvector` |
| **Section 4**: Rank-1 Lyapunov equation Eq. (4.7), Cauchy-like matrix Eq. (4.10), Theorem 1 | `Papers/arxiv_2606_16492/MainTheorem.lean` | `colVec`, `lyapunovSolution_rankOne_eq_gramian`, `lyapunovSolution_rankOne_eq_sum_eigenvectors`, `cauchyLikeNumMat`, `cauchyLikeMat`, `ratioElem`, `lyapunovSolution_rankOne_entry_eq_quadForm`, `posSemidef_cauchyLikeMat`, `theorem_one`, `theorem_one_lyapunovSolution`, `theorem_one_of_real_roots`, `theorem_one_finTwo_witness` |
| **Section 5**: Definition 5.1, $3 \times 3$ counterexample, integral factorization Eqs. (5.11)–(5.12), Theorem 2 | `Papers/arxiv_2606_16492/TotalPositivity.lean` | `IsPinkusTotallyPositive`, `IsPinkusStrictlyTotallyPositive`, `counterexampleA`, `counterexampleQ`, `counterexampleX`, `counterexampleX_upperLeft_minor_pos`, `counterexampleX_upperRight_minor_neg`, `not_isTotallyNonneg_counterexampleX`, `posInvFactor`, `lyapunovSolution_rankOne_factorization`, `theorem_two`, `theorem_two_strict`, `theorem_two_finTwo_witness` |
