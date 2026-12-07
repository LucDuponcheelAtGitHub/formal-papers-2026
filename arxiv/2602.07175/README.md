# Factorizations of Matrices With Recursive Entries and Related Topics

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Xiao You Chen, Ali Reza Moghaddamfar, and Kambiz Moghaddamfar**,
*Factorizations of Matrices With Recursive Entries and Related Topics* (`arXiv:2602.07175v1`).

## Formalization Notes

Statement discrepancies noted while formalizing **Xiao You Chen, Ali Reza Moghaddamfar, and Kambiz
Moghaddamfar**, *Factorizations of Matrices With Recursive Entries and Related Topics*
(`arXiv:2602.07175v1`, `Factorizations_of_Matrices.tex`):

1. **Finite-order versus infinite-matrix scope in Proposition 3
   (`Factorizations_of_Matrices.tex`, lines 395–409, `arXiv:2602.07175v1`)**:
   - **Source statement**: Following Corollary 1 and Eq. (12),
     Proposition 3 states that for $P_{\alpha, \beta}^{[x, y, z]} \in \mathrm{WRM}(n)$, the
     associated Toeplitz matrix $P_{\widetilde{\alpha}, \widetilde{\beta}}^{[0, 1, 0]}$ is diagonal
     if and only if the infinite sequences $\alpha = (\alpha_i)_{i \ge 0}$ and
     $\beta = (\beta_j)_{j \ge 0}$ have the geometric form $\alpha_i = c z^i$ and $\beta_j = c x^j$
     for some $c \in \mathbb{C}$ (leaving the condition $y + x z \neq 0$ needed to divide by
     $(y + x z)^i$ in Eq. (11) implicit from the preceding display, and writing
     $i, j > 1$ in place of $i, j \ge 1$ on line 399 of the proof).
   - **Discrepancy at fixed finite order $n$**: Because $\mathrm{WRM}(n)$ consists of $n \times n$
     principal submatrices (line 120), the $n \times n$ Toeplitz matrix
     $P_{\widetilde{\alpha}, \widetilde{\beta}}^{[0, 1, 0]}(n)$ depends only on
     $\widetilde{\alpha}_0, \ldots, \widetilde{\alpha}_{n-1}$ and
     $\widetilde{\beta}_0, \ldots, \widetilde{\beta}_{n-1}$ and therefore cannot constrain
     $\alpha_i$ or $\beta_j$ for indices $i, j \ge n$. For example, at $n = 3$ with $x = y = z = 1$
     ($y + x z = 2 \neq 0$) and $\alpha = \beta = (1, 1, 1, 0, 0, \ldots)$, all standing assumptions
     hold and $P_{\widetilde{\alpha}, \widetilde{\beta}}^{[0, 1, 0]}(3) = I_3$ is diagonal, whereas
     $\alpha_3 = 0 \neq c \cdot 1^3$ for $c = \alpha_0 = 1$
     (`Papers.arxiv_2602_07175.weightedRecMatrix_tilde_fin_three_isDiag_not_geom` in
     `Papers/arxiv_2602_07175/Determinants.lean`).
   - **Amended statements**: Both natural interpretations are formalized under $\alpha_0 = \beta_0$
     and $y + x z \neq 0$ in `Papers/arxiv_2602_07175/Determinants.lean`:
     - *Fixed finite order $n$* (`Papers.arxiv_2602_07175.isDiag_weightedRecMatrix_tilde_iff`):
       $P_{\widetilde{\alpha}, \widetilde{\beta}}^{[0, 1, 0]}(n)$ is diagonal if and only if there
       exists $c$ such that $\alpha_i = c z^i$ for all $i < n$ and $\beta_j = c x^j$ for all
       $j < n$.
     - *Infinite matrix / all principal orders*
       (`Papers.arxiv_2602_07175.isDiag_weightedRecInfinite_tilde_iff`,
       `Papers.arxiv_2602_07175.forall_isDiag_weightedRecMatrix_tilde_iff`): the infinite Toeplitz
       matrix $P_{\widetilde{\alpha}, \widetilde{\beta}}^{[0, 1, 0]}$ (equivalently,
       $P_{\widetilde{\alpha}, \widetilde{\beta}}^{[0, 1, 0]}(n)$ for every $n \in \mathbb{N}$) is
       diagonal if and only if there exists $c$ such that $\alpha_i = c z^i$ and $\beta_j = c x^j$
       for all $i, j \ge 0$.

2. **Typographical superscript in the third bullet after Corollary 2
   (`Factorizations_of_Matrices.tex`, line 422, `arXiv:2602.07175v1`)**:
   - **Source text**: Line 422 reads "If $c = x = z = 1$, then
     $\det P_{\alpha, \beta}^{[1, 1, 1]} = (y + 1)^{\binom{n}{2}}$ (see also [3, Theorem 1])."
   - **Discrepancy and repair**: With $y$ free on the right-hand side, the intended weight triple on
     the left-hand side is $[1, y, 1]$ rather than $[1, 1, 1]$; for instance, at $n = 2$ and
     $y = 2$, $\det P_{\lambda_1, \lambda_1}^{[1, 1, 1]}(2) = 2 \neq 3 = (2 + 1)^{\binom{2}{2}}$
     (`Papers.arxiv_2602_07175.det_weightedRecMatrix_one_one_one_ne_add_one_pow` in
     `Papers/arxiv_2602_07175/Determinants.lean`). The intended specialization
     $\det P_{\lambda_1, \lambda_1}^{[1, y, 1]}(n) = (y + 1)^{\binom{n}{2}}$ is proved in
     `Papers.arxiv_2602_07175.det_weightedRecMatrix_one_y_one_ones`
     (`Papers/arxiv_2602_07175/Determinants.lean`).

## Source & Attribution

- **Title**: *Factorizations of Matrices With Recursive Entries and Related Topics*
- **Authors**: Xiao You Chen, Ali Reza Moghaddamfar, and Kambiz Moghaddamfar
- **Source**: https://arxiv.org/abs/2602.07175 (`arXiv:2602.07175v1`, submitted February 6, 2026;
  updated February 10, 2026)
- **Copyright**: Copyright © 2026 Xiao You Chen, Ali Reza Moghaddamfar, and Kambiz Moghaddamfar
  (retained under CC BY 4.0)
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`,
  https://creativecommons.org/licenses/by/4.0/, legal code:
  https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided without warranties of any kind (see Section 5 of CC BY 4.0)
- **Modifications & Non-Endorsement**: These Lean 4 modules, and `README.md` are an
  AI-generated formalization adapted from the source preprint; no endorsement by or affiliation
  with the original authors or copyright holders is implied.

## Mathematical Scope

This directory provides a complete, `sorry`-free formalization under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`) of Sections 1–4 of `arXiv:2602.07175v1`. No external
custom axioms or conditional hypotheses are used.

The paper studies infinite matrices $P_{\alpha, \beta}^{[x, y, z]} = [P_{i, j}]_{i, j \ge 0}$ and
their $n \times n$ principal submatrices in $\mathrm{WRM}(n)$ governed by the two-dimensional linear
recurrence

$$P_{i, j} = x P_{i, j-1} + y P_{i-1, j-1} + z P_{i-1, j} \qquad (i, j \ge 1)$$

with boundary conditions $P_{i, 0} = \alpha_i$ and $P_{0, j} = \beta_j$ ($\alpha_0 = \beta_0$).
Using left and right multiplication actions of the group $\mathsf{F}$ of invertible lower-triangular
weighted $7_{\lambda_w, \mu}$-matrices $P_{\lambda_w, \mu}^{[0, v, w]}$ ($v \neq 0$) and its
transpose group $\mathsf{F}^t$, the authors derive a seven-parameter unifying matrix factorization,
specialize it to recover factorizations of Moghaddamfar–Pooya, Edelman–Strong, and Tan Mingshu,
obtain a factorization with an unweighted central Toeplitz matrix when $y + x z \neq 0$, and compute
closed-form determinants for geometric and arithmetic boundary families.

All core algebraic constructions and theorems are developed in `namespace Papers.arxiv_2602_07175`
over arbitrary commutative rings or fields and specialize directly to `ℂ`.

## Module Structure

| Module | Source Section | Mathematical Contents |
|:--- |:--- |:--- |
| `Papers/arxiv_2602_07175/Basic.lean` | Section 1 (`lines 47–98`), line 120, line 389 | Boundary sequences $\lambda_z$ (`geomSeq`) and $\mu$ (`unitSeq`); infinite (`weightedRecInfinite`) and principal $n \times n$ (`weightedRecMatrix`) weighted recurrence matrices; $\mathrm{WRM}(n)$ (`wrmSet`) and intrinsic recurrence characterization; transpose duality; Pascal, Toeplitz, weighted Toeplitz, and weighted $7_{\lambda_z, \mu}$-matrices together with $\det P_{\lambda_a, \mu}^{[0, b, a]} = b^{\binom{n}{2}}$ |
| `Papers/arxiv_2602_07175/Transforms.lean` | Sections 2–4 (`lines 129–130, 224–285, 303–308, 398–457`) | Forward binomial transform (`binomTransform`), recursive inverse sequence (`transformedSeq`), alternating binomial transform $\hat{\alpha}$ (`binomialHat`), and unweighted-Toeplitz transforms $\widetilde{\alpha}, \widetilde{\beta}$ (`tildeAlpha`, `tildeBeta`), with inversion identities, closed forms, and geometric/arithmetic evaluations |
| `Papers/arxiv_2602_07175/GroupActions.lean` | Section 2 (`lines 102–214`) | Semigroup/group law and explicit inverse for $P_{\lambda_w, \mu}^{[0, v, w]}$ (Eq. (1)); Lemma 1 matrix groups $\mathsf{F}$ (`sevenGroupSet`) and $\mathsf{F}^t$ (`sevenTransposeGroupSet`) plus `GL` subgroups; left and right product identities (Eqs. (2) and (8)); Propositions 1 and 2 actions on $\mathrm{WRM}(n)$ |
| `Papers/arxiv_2602_07175/Toeplitz.lean` | Section 1 (`lines 67–76`), Section 4 (`lines 394–460`) | Bridges to canonical `Matrix.IsToeplitz` and `Matrix.toeplitz`; diagonality criteria for finite and infinite unweighted Toeplitz matrices; degenerate $y + x z = 0$ rank-at-most-one determinant; geometric Toeplitz determinant $(1 - u v)^{n - 1}$; even-order sub/superdiagonal Toeplitz determinant $(-c d)^n$ |
| `Papers/arxiv_2602_07175/Factorization.lean` | Section 3 (`lines 215–375`) | Theorem 1 (`weightedRecMatrix_unifying_factorization`); Moghaddamfar–Pooya, Edelman–Strong, $[1, y, 1]$, and Tan Mingshu specializations; Corollary 1 (`weightedRecMatrix_simple_toeplitz_factorization`); worked Examples 1 and 2 (general $n$ and explicit $3 \times 3$ matrices) |
| `Papers/arxiv_2602_07175/Determinants.lean` | Section 4 (`lines 378–460`) | Toeplitz-reduced determinant formula (Eq. (12)); Proposition 3 finite-order, infinite-matrix, and all-orders diagonality characterizations plus $n = 3$ counterexample; Corollaries 2, 3, and 4 (including unipotent lower-triangularity of $P_{\lambda_1, \lambda_0}^{[0, 1, 1]}$); non-degenerate $4 \times 4$ complex witness (`complex_nondegenerate_witness`) |

See `## Formalization Notes` for formalization notes on Proposition 3 and line 422.
