# A Variational Equation and Lower Bound for the Linear Least-Squares Backward Error (`arXiv:2605.09211v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

All items below concern the compiled text of Eric Hallman, *A Variational Equation and Lower Bound for the Linear Least-Squares Backward Error*, `arXiv:2605.09211v1` (`main.tex`).

### 1. Singular Matrix Inverse in Fixed-Point Equation (Corollary 1, `main.tex` lines 394–399)

- **Source statement (`arXiv:2605.09211v1`)**: Corollary 1 states that $\mu(A, r)$ is the smallest nonnegative solution to
  $$ \mu^2 = r^{\top} A \bigl(A^{\top} A + (\|r\|_2^2 - \mu^2) I_n\bigr)^{-1} A^{\top} r. $$
- **Issue**: When $A$ does not have full column rank and $\mu(A, r) = \|r\|_2 > 0$, the shift $\|r\|_2^2 - \mu^2$ vanishes, so $A^{\top} A + (\|r\|_2^2 - \mu^2) I_n = A^{\top} A$ is singular and its ordinary inverse does not exist. Under totalized matrix inverse (`0⁻¹ = 0`), the right-hand side evaluates to $0 \neq \mu^2$ at $\mu = \|r\|_2$, and the least nonnegative solution to the `.inv` equation is $\sqrt{2} \neq 1$ on $A = \mathrm{diag}(\sqrt{2}, 0)$, $r = (1, 0)^{\top}$.
- **Formalization resolution**:
  - Unconditional characterization proved using the Moore–Penrose pseudoinverse `(...)†` (`isLeast_fixedPoint_pinv_lsBinaryBackwardError` in [`IndefiniteVariational.lean`](Papers/arxiv_2605_09211/IndefiniteVariational.lean)).
  - Original ordinary-inverse `.inv` statement proved under either strict backward-error bound $\mu(A, [r]) < \|r\|_2$ (`isLeast_fixedPoint_inv_lsBinaryBackwardError_of_lt`) or full column rank `Function.Injective A.mulVec` (`isLeast_fixedPoint_inv_lsBinaryBackwardError_of_injective`).
  - Concrete `Fin 2` counterexample and `.pinv` repair formally verified in `exists_cor_backward_error_fixed_point_counterexample` ([`ErrataCounterexamples.lean`](Papers/arxiv_2605_09211/ErrataCounterexamples.lean)).

### 2. Singular Matrix Inverse in Single-RHS Optimal Direction (Theorem 4, `main.tex` lines 467–473)

- **Source statement (`arXiv:2605.09211v1`)**: Theorem 4 states that for $\mu(A, r) > 0$, the supremum over $\|p\|_2 = 1$ is attained by normalizing
  $$ \hat{p} = \bigl(A^{\top} A + (\|r\|_2^2 - \mu^2) I_n\bigr)^{-1} A^{\top} r. $$
- **Issue**: As in Item 1, when $A$ is rank-deficient and $\mu(A, r) = \|r\|_2 > 0$, $A^{\top} A + (\|r\|_2^2 - \mu^2) I_n = A^{\top} A$ is singular. Under totalized `.inv`, $\hat{p}_{\text{inv}} = 0$ on $A = \mathrm{diag}(\sqrt{2}, 0)$, $r = (1, 0)^{\top}$, so normalization yields the zero vector (norm $0 \neq 1$, objective $0 \neq 1$).
- **Formalization resolution**:
  - Unconditional attainment proved using the Moore–Penrose pseudoinverse `(...)†` (`lsBinaryBackwardError_single_rhs_eq_max_pinv` in [`MainDecomposition.lean`](Papers/arxiv_2605_09211/MainDecomposition.lean)).
  - Original ordinary-inverse `.inv` attainment proved under either $\mu(A, [r]) < \|r\|_2$ (`lsBinaryBackwardError_single_rhs_attainment_inv_of_lt`) or `Function.Injective A.mulVec` (`lsBinaryBackwardError_single_rhs_attainment_inv_of_injective`).
  - Concrete `Fin 2` counterexample and `.pinv` repair formally verified in `exists_thm_main_single_rhs_counterexample` ([`ErrataCounterexamples.lean`](Papers/arxiv_2605_09211/ErrataCounterexamples.lean)).

## Source & Attribution

- **Title**: *A Variational Equation and Lower Bound for the Linear Least-Squares Backward Error*
- **Author(s)**: Eric Hallman
- **Copyright**: Copyright © 2026 Eric Hallman (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2605.09211 (`arXiv:2605.09211v1`, `math.NA`, 2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

Complete, `sorry`-free Lean 4 (`v4.36.0`, `module` system) formalization of Eric Hallman's paper on the Frobenius-norm backward error $\mu(A, R)$ for linear least-squares problems $\min_X \|AX - B\|_F$ over $\mathbb{R}$, proved strictly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero external megatheorems.

## Module Architecture & Formalization Map

### Shared `PaperLib/` Library Modules

- [`PaperLib/NumericalAnalysis/LinearAlgebra/IndefinitePencil/Basic.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/NumericalAnalysis/LinearAlgebra/IndefinitePencil/Basic.lean)
  - Indefinite signature matrix $J_{n,d} = \mathrm{diag}(I_n, -I_d)$, simultaneous congruence diagonalization (`Matrix.PosDef.exists_simultaneous_congruence_diag_of_isUnit`), normalized $J_{n,d}$-congruence diagonalization with signed eigenvalues (`Matrix.PosDef.exists_indefiniteSignature_congruence_diag`), ordered indefinite pencil eigenvalues (`Matrix.indefinitePencilEigenvalues₀`), and Kovač-Striko–Veselić variational trace minimization (`Matrix.trace_transpose_mul_mul_ge_of_posSemidef`, `Matrix.PosDef.exists_eigenvectors_indefinitePencil`).
- [`PaperLib/NumericalAnalysis/LinearAlgebra/IndefinitePencil/HyperbolicCS.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/NumericalAnalysis/LinearAlgebra/IndefinitePencil/HyperbolicCS.lean)
  - Hyperbolic cosine–sine (CS) decomposition for $J_{n,d}$-isometric matrices (`Matrix.exists_hyperbolicCS`, `Matrix.hyperbolicCS_converse`, `Matrix.hyperbolicCS_iff`), the Kantorovich inequality for symmetric positive-definite matrices (`Matrix.PosDef.dotProduct_mulVec_mul_dotProduct_inv_mulVec_le`), and concrete `Fin 2` non-vacuity and sharpness witnesses.
- [`PaperLib/NumericalAnalysis/LinearAlgebra/LeastSquaresBackwardError/Basic.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/NumericalAnalysis/LinearAlgebra/LeastSquaresBackwardError/Basic.lean)
  - Consistent minimum-Frobenius-norm perturbation `Matrix.lsConsistentR`, Frobenius-norm backward error `Matrix.lsBackwardError` ($\theta < \infty$) and `Matrix.lsBackwardErrorInfty` ($\theta = \infty$), Sun's binary backward error `Matrix.lsBinaryBackwardError`, orthogonal projector and rectangular infimum reformulations, symmetry $\mu(A, R) = \mu(R, A)$, and Sun's variational equivalence theorem (`Matrix.lsBackwardErrorSq_eq_lsBinaryBackwardError_sq`).
- [`PaperLib/NumericalAnalysis/LinearAlgebra/LeastSquaresBackwardError/Spectral.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/NumericalAnalysis/LinearAlgebra/LeastSquaresBackwardError/Spectral.lean)
  - Spectral trace-negative formula $\mu(A, R)^2 = \|R\|_F^2 + \sum_{\lambda_i < 0} \lambda_i(A A^{\top} - R R^{\top})$, negative-eigenspace projector attainment (`Matrix.negEigProjector`), classical upper bounds, and continuity under full-column-rank augmentation (`Matrix.tendsto_lsBinaryBackwardError_fromCols_fromRows`).
- [`PaperLib/NumericalAnalysis/LinearAlgebra/LeastSquaresBackwardError/KarlsonWalden.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/NumericalAnalysis/LinearAlgebra/LeastSquaresBackwardError/KarlsonWalden.lean)
  - Single- and multiple-right-hand-side Karlson–Waldén estimators `Matrix.karlsonWaldenVec` and `Matrix.karlsonWalden`, closed-form `CFC.sqrt` formula, variational characterization, symmetry, right-orthonormal invariance, and sharp two-sided equivalence $\nu(A, R) \le \mu(A, R) \le \sqrt{2}\,\nu(A, R)$.
- [`PaperLib/NumericalAnalysis/LinearAlgebra/LeastSquaresBackwardError/SketchedKarlsonWalden.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/NumericalAnalysis/LinearAlgebra/LeastSquaresBackwardError/SketchedKarlsonWalden.lean)
  - Sketched single-RHS Karlson–Waldén estimator `Matrix.sketchedKarlsonWaldenVec`, variational Rayleigh-quotient equivalence, and $(1 \pm \eta)^{-1}$ bounds under $\eta$-subspace embeddings.
- [`PaperLib/NumericalAnalysis/LinearAlgebra/LeastSquaresBackwardError/Witnesses.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/NumericalAnalysis/LinearAlgebra/LeastSquaresBackwardError/Witnesses.lean)
  - Concrete `Fin 2` non-vacuity and sharpness witnesses for `Matrix.lsConsistentR`, the $\theta = \infty$ range condition, the spectral trace-negative formula, and the $\sqrt{2}$ Karlson–Waldén bound.

### Paper Formalization (`Papers.arxiv_2605_09211`)

- [`Papers/arxiv_2605_09211/Preliminaries.lean`](Papers/arxiv_2605_09211/Preliminaries.lean) — **Sections 1 and 2**:
  - Backward-error definitions (Eq. (1)), range condition (Condition 1), binary backward error (Eq. (2)), right-orthonormal invariance (Remark 1), full-column-rank reduction, spectral formula (Eq. (4)), Section 2 upper bounds, continuity (Lemma 1), Karlson–Waldén and sketched Karlson–Waldén estimators including symmetry and right-orthonormal invariance (Eqs. (5) and (6)), and indefinite linear algebra tools (Lemmas 2, 3, and 4).
- [`Papers/arxiv_2605_09211/IndefiniteVariational.lean`](Papers/arxiv_2605_09211/IndefiniteVariational.lean) — **Section 3**:
  - Indefinite variational supremum (Lemma 5, Eq. (7)), unattained supremum counterexample (Example 1, following Lemma 5), block indefinite generalized eigenvalue problem over $\mathbb{R}$ and $\mathbb{C}$ showing $\xi^2 = \lambda$ so eigenvalues $\xi$ are real or purely imaginary (Remark 2), Waldén–Karlson–Sun singular-value formula, generalized eigenvalue characterization (Theorem 2), secular determinant, and fixed-point characterization (Corollary 1) together with its evaluation at zero (`karlsonWaldenVec`) and monotonicity and convexity in $\mu^2$.
- [`Papers/arxiv_2605_09211/MainDecomposition.lean`](Papers/arxiv_2605_09211/MainDecomposition.lean) — **Section 4**:
  - Main Stiefel decomposition theorem (Theorem 1, Eq. (3)) proved via hyperbolic CS decomposition and compactness of the Stiefel manifold (`isGreatest_mainDecomposition`, `lsBinaryBackwardError_eq_sSup_mainDecomposition`), rank-two closed-form formula (Theorem 3), and single-right-hand-side maximization (Theorem 4, Eq. (11)).
- [`Papers/arxiv_2605_09211/ErrorBounds.lean`](Papers/arxiv_2605_09211/ErrorBounds.lean) — **Section 5 and Appendix A**:
  - Sketched approximate direction $\widetilde{p}$ (Eq. (12), `sketchedTestVec`, `sketchedTestVecPinv`), subspace-embedding accuracy bound (Theorem 5, `lowerBoundAccuracy`) proved unconditionally via the Kantorovich inequality on the whitened Gram operator $N = G_A^{-1/2} G_S G_A^{-1/2}$, iterative refinement (Eq. (13), `sketchedTestVecRefine`), estimate recycling (Section 5.1.2, `recycled_lower_bound_le`), rank-one residual upper bound (`lsBinaryBackwardError_le_rankOne_residual`), orthogonal subspace upper bound (Eq. (14), `lsBinaryBackwardError_le_orth_proj`, `exists_orth_basis_span_two_vectors`), and a concrete `Fin 2` joint non-vacuity witness (`exists_joint_nonvacuity_witness`).
- [`Papers/arxiv_2605_09211/ErrataCounterexamples.lean`](Papers/arxiv_2605_09211/ErrataCounterexamples.lean) — **Formalization Notes Witnesses**:
  - Concrete `Fin 2` rank-deficient counterexamples and Moore–Penrose pseudoinverse repairs for Corollary 1 and Theorem 4. See `## Formalization Notes`.
