# Accelerating Preconditioned Jacobi Methods via Perturbation-Inspired Pivoting

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of **Nian Shao and Yuji Nakatsukasa**, *Accelerating preconditioned Jacobi methods via perturbation-inspired pivoting* (`arXiv:2607.23187v1`, 2026-07-25), verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s, zero megatheorems, and zero open-conjecture assumptions.

## Formalization Notes

All theorem statements in **Nian Shao and Yuji Nakatsukasa**, *Accelerating preconditioned Jacobi methods via perturbation-inspired pivoting* (`arXiv:2607.23187v1`, 2026-07-25), hold as stated—in particular, the main convergence bound Theorem 1 (`main.tex` lines 274–283) holds without modification. During formalization of `arXiv:2607.23187v1`, two localized algebraic/numerical discrepancies were noted in an intermediate proof display and an expository remark, documented below with counterexamples and sharp amended statements in Lean 4.

---

### 1. Typographical Omissions in an Intermediate Case Split in the Proof of Theorem 1

- **Source location**: `main.tex`, Subsection 3.1, proof of Theorem 1, lines 295–303 (`arXiv:2607.23187v1`).
- **Note**: Starting from the valid inequality
  $$2|a_{ij}|^2 - \varepsilon |a_{ii} - a_{jj}| \le \varepsilon \sqrt{|a_{ii} - a_{jj}|^2 + 4|a_{ij}|^2}$$
  on line 293, lines 295–302 print the case split:
  > implying that $|a_{ij}|^2 \le \varepsilon |a_{ii} - a_{jj}|$ or
  > $$0 < 2|a_{ij}|^2 - |a_{ii} - a_{jj}| \le \varepsilon \sqrt{|a_{ii} - a_{jj}|^2 + 4|a_{ij}|^2} \Longleftrightarrow \dots \Longleftrightarrow |a_{ij}|^2 \le \varepsilon |a_{ii} - a_{jj}| + \varepsilon^2.$$
  Line 295 omits the coefficient $2$ on the left-hand side (it should read $2|a_{ij}|^2 \le \varepsilon |a_{ii} - a_{jj}|$), and line 298 omits the factor $\varepsilon$ before $|a_{ii} - a_{jj}|$ (it should read $0 < 2|a_{ij}|^2 - \varepsilon |a_{ii} - a_{jj}| \le \dots$). As printed, a symmetric matrix $A$ with ordered diagonal entries satisfying $L_{ij}(A) \le \varepsilon$ for all $i \neq j$ can violate both $|a_{ij}|^2 \le \varepsilon |a_{ii} - a_{jj}|$ and $0 < 2|a_{ij}|^2 - |a_{ii} - a_{jj}|$ simultaneously, while satisfying $|a_{ij}|^2 \le \varepsilon |a_{ii} - a_{jj}| + \varepsilon^2$. Note that the target quadratic bound $|a_{ij}|^2 \le \varepsilon |a_{ii} - a_{jj}| + \varepsilon^2$ on line 302 and Theorem 1 itself remain completely valid.
- **Lean counterexample**: `Papers.arxiv_2607_23187.erratum_proof_step_counterexample` in `Papers/arxiv_2607_23187/ConvergenceTheorem.lean` instantiates the real symmetric $2 \times 2$ matrix
  $$A = \begin{bmatrix} 10 & 1 \\ 1 & 0 \end{bmatrix}, \qquad \varepsilon = \frac{995}{10000} = 0.0995 > 0,$$
  which satisfies $A = A^\top$, $a_{11} = 10 \ge 0 = a_{22}$, and $L_{ij}(A) \le \varepsilon$ for all $i \neq j$ (since $1 \le 10 \cdot 0.0995 + 0.0995^2 = 1.00490025$), yet violates both $|a_{12}|^2 = 1 \le 0.995 = \varepsilon |a_{11} - a_{22}|$ and $0 < 2|a_{12}|^2 - |a_{11} - a_{22}| = -8$.
- **Formalized statement**: `Papers.arxiv_2607_23187.abs_sq_le_of_liLiPivotWeight_le` (`Papers/arxiv_2607_23187/PivotingStrategy.lean`), `Matrix.liLiBound_le_iff` (`PaperLib/Analysis/Matrix/BlockPerturbation.lean`), and `Papers.arxiv_2607_23187.repaired_liLiPivotWeight_le_iff_cases` (`Papers/arxiv_2607_23187/ConvergenceTheorem.lean`) prove that for $\varepsilon \ge 0$, $L_{ij}(A) \le \varepsilon$ is equivalent to $2|a_{ij}|^2 \le \varepsilon |a_{ii} - a_{jj}|$ or $0 < 2|a_{ij}|^2 - \varepsilon |a_{ii} - a_{jj}| \le \varepsilon \sqrt{|a_{ii} - a_{jj}|^2 + 4|a_{ij}|^2}$, and unconditionally equivalent to $|a_{ij}|^2 \le \varepsilon |a_{ii} - a_{jj}| + \varepsilon^2$.

---

### 2. Diagonal Entry Ratio of the $n \times n$ Hilbert Matrix $H_n$

- **Source location**: `main.tex`, Subsection 4.2, line 440 (`arXiv:2607.23187v1`).
- **Note**: For the $n \times n$ Hilbert matrix $H_n = (h_{ij}) \in \mathbb{R}^{n \times n}$ with $h_{ij} = 1 / (i + j - 1)$ ($1 \le i, j \le n$), line 440 remarks *"because the diagonal entries of $H_n$ differ by at most a factor of $n$"*. However, the first and last diagonal entries of $H_n$ are $h_{11} = 1$ and $h_{nn} = 1 / (2n - 1)$, so their ratio is
  $$\frac{h_{11}}{h_{nn}} = 2n - 1,$$
  which strictly exceeds $n$ for every $n \ge 2$ (for example, $3 > 2$ at $n = 2$ and $199 > 100$ for the $100 \times 100$ Hilbert matrix $H_{100}$ studied in Subsection 4.2). This factor of $2n - 1 = \mathcal{O}(n)$ (still polynomial rather than exponential in $n$) leaves the qualitative numerical point of Subsection 4.2 unchanged.
- **Lean counterexamples**: `Papers.arxiv_2607_23187.erratum_hilbert_diag_ratio_gt`, `Papers.arxiv_2607_23187.erratum_hilbert_diag_ratio_fin_two`, and `Papers.arxiv_2607_23187.erratum_hilbert_diag_ratio_100` in `Papers/arxiv_2607_23187/NumericalExamples.lean` (building on `Matrix.hilbertMatrix_fin_two_witness` in `PaperLib/Analysis/Matrix/HilbertCholesky.lean`) verify that $(H_n)_{0,0} / (H_n)_{n-1,n-1} > n$ for all $n \ge 2$, with $(H_2)_{0,0}/(H_2)_{1,1} = 3 > 2$ and $(H_{100})_{0,0}/(H_{100})_{99,99} = 199 > 100$.
- **Formalized statement**: `Matrix.hilbertMatrix_diag_ratio` (`PaperLib/Analysis/Matrix/HilbertCholesky.lean`) and `Papers.arxiv_2607_23187.hilbertMatrix_diag_div_diag_le` (`Papers/arxiv_2607_23187/NumericalExamples.lean`) prove that $(H_n)_{i,i} / (H_n)_{j,j} \le 2n - 1$ for all $i, j \in \mathrm{Fin}\, n$, with equality $(H_n)_{0,0} / (H_n)_{n-1,n-1} = 2n - 1$ for every $n \ge 1$.

## Source & Attribution

- **Title**: *Accelerating preconditioned Jacobi methods via perturbation-inspired pivoting*
- **Authors / Creators**: Nian Shao (EPF Lausanne) and Yuji Nakatsukasa (University of Oxford)
- **Source**: `arXiv:2607.23187v1` (`arXiv:2607.23187`, 2026-07-25), https://arxiv.org/abs/2607.23187
- **Copyright**: Copyright © 2026 Nian Shao and Yuji Nakatsukasa (retained under CC BY 4.0)
- **License**: Creative Commons Attribution 4.0 International (CC BY 4.0), https://creativecommons.org/licenses/by/4.0/ (legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: The source work and this adaptation are provided "as-is", without representations or warranties of any kind, per Section 5 of CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/legalcode#s5).
- **Modifications / Adaptation Notice**: The Lean 4 modules in `Papers/arxiv_2607_23187/`, the umbrella module `Papers/arxiv_2607_23187.lean`, and the accompanying documentation (`README.md`) constitute an AI-generated formal mathematical adaptation derived from the source preprint `arXiv:2607.23187v1`.
- **Non-Endorsement**: Nothing in this repository implies that Nian Shao, Yuji Nakatsukasa, or any licensor endorses this formalization, its creators, or any use of the adapted material.

## Mathematical Scope

This formalization covers all analytical definitions, algorithms, cited external theorems, main convergence results, complexity bounds, and structured matrix properties across Sections 1–4 of `arXiv:2607.23187v1` in exact real arithmetic:

1. **External prerequisites proved under standard Lean axioms** (no external axioms or megatheorems):
   - **Li–Li (2005, Theorem 2)** block Hermitian eigenvalue perturbation inequality (`PaperLib/Analysis/Matrix/BlockPerturbation.lean`) for $2 \times 2$ block Hermitian matrices over $\mathbb{R}$ and $\mathbb{C}$, together with single-row/column bordering and $2 \times 2$ / $3 \times 3$ sharpness witnesses.
   - **Mathias (1995) / Higham (2002) closed-form Hilbert Cholesky factorization** (`PaperLib/Analysis/Matrix/HilbertCholesky.lean`) proving $C_n C_n^\top = H_n$ for every $n \in \mathbb{N}$ via an elementary telescoping factorial sum, positive definiteness of $H_n$, identification with the canonical minimal Cholesky factor, and exact diagonal ratio $(H_n)_{0,0}/(H_n)_{n-1,n-1} = 2n - 1$.
2. **Jacobi algorithms and mixed-precision preconditioning** (`JacobiMethod.lean`): planar Givens rotations $G(c,s,i,j)$, constructive $2 \times 2$ diagonalization, exact off-diagonal Frobenius energy drop $\|A' - \mathrm{diag}(A')\|_F^2 = \|A - \mathrm{diag}(A)\|_F^2 - 2 a_{ij}^2$, Algorithm 1 (symmetric EVP Jacobi) and Algorithm 2 (one-sided SVD Jacobi) with eigenvalue/singular-value preservation and column-norm singular-value extraction, and deterministic spectral/Frobenius error bounds for Householder QR reorthogonalization of approximate eigenvector and right-singular-vector factors.
3. **Perturbation-inspired pivoting and relative complexity** (`PivotingStrategy.lean`): the Li–Li pivot weight $L_{ij}(A)$ and greedy selector $\arg\max_{i \neq j} L_{ij}(A)$ (Section 1, eq. (1)), exact $2 \times 2$ eigenvalue perturbation equality, the motivating $4 \times 4$ block-diagonal separation against classical greedy pivoting, and proof that each Jacobi rotation affects at most $4(n-1)$ (and for $p \neq q$, exactly $4n - 6$) off-diagonal weights $L_{rs}(A)$.
4. **Global eigenvalue accuracy and finite-step termination** (`ConvergenceTheorem.lean`): Theorem 1 establishing $|\lambda_k(A) - a_{kk}| \le 2n(n-1)\varepsilon$ whenever $a_{11} \ge \dots \ge a_{nn}$ and $L_{ij}(A) \le \varepsilon$ for all $i \neq j$, its unordered-diagonal permutation corollary, the tolerance stopping rule $\varepsilon = \tau / (2n(n-1))$, finite-step termination and accuracy of Algorithm 1 under `liLiPivot`, and explicit witnesses showing that $L_{ij}(A) \le \varepsilon$ permits arbitrarily large off-diagonal entries $|a_{ij}|$ when $|a_{ii} - a_{jj}|$ is large.
5. **Clustered-spectrum and Hilbert SPD analyses** (`NumericalExamples.lean`): total relative eigenvalue error, the $1000 \times 1000$ clustered-spectrum family $A = V \mathrm{blkdiag}(\Lambda_1, \Lambda_2) V^\top$ with spectral gap $\ge 1 - e^{-\alpha}$, the $\le |\varepsilon| \|D\|_2$ off-diagonal compression bound on tight clusters $V_1^\top(\lambda I + \varepsilon D)V_1$, a $4 \times 4$ preconditioned cluster contrast where classical greedy pivoting avoids the tight cluster while `liLiPivot` targets it first, the $100 \times 100$ Hilbert Cholesky singular-value identity $\sigma_k(C_n)^2 = \lambda_k(H_n)$, the modified SPD weight $\widehat{L}_{ij}(A) = (a_{ii}^{-1} + a_{jj}^{-1}) L_{ij}(A)$, a proof that $\widehat{L}_{ij}(A) \le \varepsilon$ guarantees relative eigenvalue accuracy $|\lambda_k(A) - a_{kk}| \le \sqrt{n(n-1)(\varepsilon + \varepsilon^2/4)}\, a_{kk}$ on symmetric positive definite matrices, and a $4 \times 4$ SPD separation witness between `liLiPivot` and `relLiLiPivot`.

*Scope boundary*: Empirical floating-point MATLAB benchmark plots (`single`/`double` precision iteration histories and heatmaps in Figures 1–3 of Section 4) are numerical experiments rather than formal theorems; their underlying mathematical matrix families, perturbation bounds, and pivot-selection mechanisms are formalized in `JacobiMethod.lean` and `NumericalExamples.lean`.

## Section-to-Module Mapping

| Source section (`arXiv:2607.23187v1`) | Module | Key Lean declarations |
|:--- |:--- |:--- |
| §1 Introduction (eq. (1), motivating $4 \times 4$ example, lines 136–158) | `Papers/arxiv_2607_23187/PivotingStrategy.lean` | `Papers.arxiv_2607_23187.liLiPivotWeight`, `Papers.arxiv_2607_23187.liLiPivot`, `Papers.arxiv_2607_23187.classicalGreedyPivot`, `Papers.arxiv_2607_23187.introMotivatingMatrix`, `Papers.arxiv_2607_23187.introMotivatingMatrix_classical_vs_perturbation` |
| §2 Jacobi's method (Algorithms 1–2, lines 160–215) | `Papers/arxiv_2607_23187/JacobiMethod.lean` | `Papers.arxiv_2607_23187.jacobiGivens`, `Papers.arxiv_2607_23187.jacobiRotationParams`, `Papers.arxiv_2607_23187.offDiagFrobSq_jacobiGivens_eq_sub`, `Papers.arxiv_2607_23187.jacobiEvpStep`, `Papers.arxiv_2607_23187.jacobiEvpIter`, `Papers.arxiv_2607_23187.eigenvalues₀_jacobiEvpIter`, `Papers.arxiv_2607_23187.jacobiSvdStep`, `Papers.arxiv_2607_23187.jacobiSvdIter`, `Papers.arxiv_2607_23187.singularValue_jacobiSvdIter`, `Papers.arxiv_2607_23187.singularValue_eq_col_norm_of_gram_diag` |
| §2.1 Mixed-precision preconditioning (lines 217–232) | `Papers/arxiv_2607_23187/JacobiMethod.lean` | `Papers.arxiv_2607_23187.qrReorthogonalize`, `Papers.arxiv_2607_23187.qrReorthogonalizeFactor`, `Papers.arxiv_2607_23187.qrReorthogonalize_eq_self_of_orthogonal`, `Papers.arxiv_2607_23187.spectralNorm_qrReorthogonalize_conj_sub_diagonal_le`, `Papers.arxiv_2607_23187.offDiagFrobSq_qrReorthogonalize_conj_le`, `Papers.arxiv_2607_23187.spectralNorm_gram_mul_qrReorthogonalize_sub_diagonal_sq_le`, `Papers.arxiv_2607_23187.offDiagFrobSq_gram_mul_qrReorthogonalize_le` |
| §3 Perturbation bound (Li–Li bound, lines 233–263) | `PaperLib/Analysis/Matrix/BlockPerturbation.lean`, `Papers/arxiv_2607_23187/PivotingStrategy.lean` | `Matrix.IsHermitian.blockEigenGap`, `Matrix.liLiBound`, `Matrix.IsHermitian.eigenvalues₀_fromBlocks_sub_le_liLiBound`, `Matrix.IsHermitian.eigenvalues₀_border_sub_le_liLiBound`, `Papers.arxiv_2607_23187.liLiPivotWeight_eq_liLiBound`, `Papers.arxiv_2607_23187.liLiPivotWeight_eq_finTwo_eig_diff` |
| §3.1 Convergence analysis (Theorem 1, lines 266–362) | `Papers/arxiv_2607_23187/ConvergenceTheorem.lean` | `Papers.arxiv_2607_23187.offDiagFrobSq_le_of_liLiPivotWeight_le`, `Papers.arxiv_2607_23187.eigenvalues₀_sub_diag_le_of_liLiPivotWeight_le`, `Papers.arxiv_2607_23187.eigenvalues₀_sub_diag_sortDesc_le_of_liLiPivotWeight_le`, `Papers.arxiv_2607_23187.eigenvalues₀_sub_diag_le_of_liLiPivotWeight_le_tol`, `Papers.arxiv_2607_23187.exists_jacobiEvpIter_liLiPivot_converges`, `Papers.arxiv_2607_23187.exists_small_liLiPivotWeight_large_offDiag`, `Papers.arxiv_2607_23187.erratum_proof_step_counterexample`, `Papers.arxiv_2607_23187.repaired_liLiPivotWeight_le_iff_cases` |
| §3.2 Relative complexity (lines 365–366) | `Papers/arxiv_2607_23187/PivotingStrategy.lean` | `Papers.arxiv_2607_23187.affectedPivotPairs`, `Papers.arxiv_2607_23187.liLiPivotWeight_jacobiGivens_conj_eq_of_notMem`, `Papers.arxiv_2607_23187.liLiPivotWeight_jacobiEvpStep_eq_of_notMem`, `Papers.arxiv_2607_23187.card_affectedPivotPairs_le`, `Papers.arxiv_2607_23187.card_affectedPivotPairs_eq`, `Papers.arxiv_2607_23187.card_offDiagPairs` |
| §4.1 Clustered eigenvalues (lines 375–435) | `Papers/arxiv_2607_23187/NumericalExamples.lean` | `Papers.arxiv_2607_23187.totalRelEigError`, `Papers.arxiv_2607_23187.clusterLambda1`, `Papers.arxiv_2607_23187.clusterLambda2`, `Papers.arxiv_2607_23187.clusterBlockDiag`, `Papers.arxiv_2607_23187.clusterMatrix`, `Papers.arxiv_2607_23187.clusterBlockDiag_eigen_gap`, `Papers.arxiv_2607_23187.eigenvalues₀_clusterMatrix_eq`, `Papers.arxiv_2607_23187.abs_apply_transpose_mul_smul_one_add_smul_mul_le_of_spectralNorm_le_one`, `Papers.arxiv_2607_23187.clusterContrastMatrix_classical_vs_perturbation` |
| §4.2 Hilbert matrices & SPD weight $\widehat{L}_{ij}$ (lines 438–466) | `PaperLib/Analysis/Matrix/HilbertCholesky.lean`, `Papers/arxiv_2607_23187/NumericalExamples.lean` | `Matrix.hilbertCholeskyFactor`, `Matrix.hilbertCholeskyFactor_mul_transpose`, `Matrix.posDef_hilbertMatrix`, `Matrix.hilbertMatrix_diag_ratio`, `Papers.arxiv_2607_23187.hilbertCholesky_100_props`, `Papers.arxiv_2607_23187.hilbertCholeskyFactor_singularValue_sq_eq_eigenvalues₀`, `Papers.arxiv_2607_23187.erratum_hilbert_diag_ratio_gt`, `Papers.arxiv_2607_23187.hilbertMatrix_diag_div_diag_le`, `Papers.arxiv_2607_23187.relLiLiPivotWeight`, `Papers.arxiv_2607_23187.relLiLiPivot`, `Papers.arxiv_2607_23187.posDef_eigenvalues₀_rel_sub_diag_le_of_relLiLiPivotWeight_le`, `Papers.arxiv_2607_23187.spdRelativeContrastMatrix_pivot_separation` |

## Verification

From the repository root:

```bash
lake build
lake exe runLinter --no-build
lake exe axioms --module 'Papers.arxiv_2607_23187'
```
