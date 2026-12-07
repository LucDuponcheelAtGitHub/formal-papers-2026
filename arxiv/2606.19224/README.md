# A Conjugate Gradient Formulation of the EnKF Algorithm (`arXiv:2606.19224`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the Ensemble Kalman Filter (EnKF), Serial EnKF (sEnKF), Conjugate
Gradient EnKF (CGD-EnKF), EnKF-Reduced, and CGD-EnKF-Reduced algorithms, their matrix
equivalences, conjugate-gradient convergence theory, and covariance models.

## Formalization Notes

The notes below record the mathematical statement discrepancies encountered in the compiled LaTeX source
`Paper_revision_1.tex`
(`arXiv:2606.19224`) together with compiling Lean counterexamples on genuine EnKF matrices and the
amended theorems proved in Lean.

### 1. Left-Hand Side of the CGD Error Bounds (Section 4, Propositions 1 and 3)

- **Source location**: `Paper_revision_1.tex` (`arXiv:2606.19224`), Section 4
  (`sec:errorAnalysis`), Proposition 1 (`prop:1`, Eq. `eqn:prop1`, lines 615–624), Proposition 3
  (`prop:3`, lines 659–668), and proof line 692 (`(\Psi_z^{-1})_r = \Sigma_r D_r^{-1} \Sigma_r^T`).
- **Note**: Both Proposition 1 and Proposition 3 state an inequality whose left-hand side is
  the rank-$r$ spectral truncation error $\|\Psi_z^{-1} - \Sigma_r D_r^{-1} \Sigma_r^T\|_{\Psi_z}$
  (where $\Sigma_r D_r^{-1} \Sigma_r^T$ uses the leading $r$ eigenpairs of $\Psi_z$), while the
  right-hand side contains $\|\mathbf{e}_0\|_{\Psi_z}$, where $\mathbf{e}_0 = K^T - (K^T)_0$ is
  the initial CGD gain error depending on $X^f$, $\Psi_x$, and the initial guess $(K^T)_0$. For any
  $r < p$, choosing $(K^T)_0 = K^T$ (or $X^f = 0$, giving $\Psi_x = 0$ and $(K^T)_0 = 0$) forces
  $\mathbf{e}_0 = 0$ and makes the right-hand side equal to $0$, whereas $\Psi_z^{-1}$ has rank $p$
  and $\Sigma_r D_r^{-1} \Sigma_r^T$ has rank at most $r < p$, so
  $\|\Psi_z^{-1} - \Sigma_r D_r^{-1} \Sigma_r^T\|_{\Psi_z} > 0$. Indeed, the proof of Proposition 2
  (line 639) applies Proposition 1 with $\|\mathbf{e}_r\|_{\Psi_z}$ on the left-hand side rather than
  $\|\Psi_z^{-1} - \Sigma_r D_r^{-1} \Sigma_r^T\|_{\Psi_z}$.
- **Lean counterexamples**:
  - `Papers.arxiv_2606_19224.EnKF.erratum_prop1_prop3_spectral_truncation_identity_false` (in
    [`ConvergenceAndBounds.lean`](Papers/arxiv_2606_19224/ConvergenceAndBounds.lean)): for $m = p = N = 2$, $H = I_2$,
    $R = I_2$, $X^f = 0$, $K_0 = 0$, we have $\Psi_z = I_2$ positive definite and $\mathbf{e}_0 = 0$,
    while $\|\Psi_z^{-1} - V_1 D_1^{-1} V_1^T\|_{\Psi_z} > 0$.
  - `Papers.arxiv_2606_19224.EnKF.erratum_prop1_prop3_spectral_truncation_false` (in
    [`ConvergenceAndBounds.lean`](Papers/arxiv_2606_19224/ConvergenceAndBounds.lean)): with $X^f = I_2$, $H = I_2$,
    $R = \mathrm{diag}(2, 1)$, and $K_0 = K$, $\Psi_z$ is positive definite with strictly separated
    eigenvalues and $\mathbf{e}_0 = 0$, yet every rank-$1$ matrix $V_1 D_1^{-1} V_1^T$ satisfies
    $\|\Psi_z^{-1} - V_1 D_1^{-1} V_1^T\|_{\Psi_z} > 0$.
- **Amended theorems**:
  - `Papers.arxiv_2606_19224.EnKF.cgdEnkf_error_chebyshev` (and columnwise `Papers.arxiv_2606_19224.EnKF.cgdEnkf_col_error_chebyshev`) proves the
    Chebyshev bound with left-hand side $\|\mathbf{e}_r\|_{\Psi_z}$.
  - `Papers.arxiv_2606_19224.EnKF.cgdEnkf_error_clustered` (and `Papers.arxiv_2606_19224.EnKF.cgdEnkf_error_clustered_of_subset`) proves the
    outlier-deflated clustered-eigenvalue bound with left-hand side $\|\mathbf{e}_r\|_{\Psi_z}$.

### 2. Covariance Scaling in the Section 5.1 Cholesky Factorization

- **Source location**: `Paper_revision_1.tex` (`arXiv:2606.19224`), Section 5.1,
  line 836 (`Let R = L L^T where L \in \mathbb{R}^{p \times p} is lower triangular`), compared with
  Algorithm 2 (`enkf-reduced`, line 878), line 892, line 926, and line 967 (`R_N = L L^T`).
- **Note**: Replacing $\widehat{Z}\widehat{Z}^T + R_N$ in Algorithm 1 (`enkf-0`) by
  $L(I + L^{-1}\widehat{Z}\widehat{Z}^T L^{-T})L^T$ requires $L L^T = R_N = (N - 1) R$, as stated in
  Algorithm 2 (line 878). If instead one factors $R = L L^T$ (line 836), then for any $N \ne 2$ and
  nonzero $R$ one obtains $L(I + L^{-1}\widehat{Z}\widehat{Z}^T L^{-T})L^T = \widehat{Z}\widehat{Z}^T + R
  \ne \widehat{Z}\widehat{Z}^T + (N - 1)R$, so Eq. (5.3) (`LL-0`) and Algorithm 2 do not match exact
  EnKF.
- **Lean counterexample**:
  - `Papers.arxiv_2606_19224.EnKF.erratum_reduced_factor_R_vs_RN_false` (in
    [`ConvergenceAndBounds.lean`](Papers/arxiv_2606_19224/ConvergenceAndBounds.lean)): for $m = p = 2$, $N = 3$, $H = I_2$,
    $R = I_2$, $X^f = \begin{bmatrix} 1 & 0 & -1 \\ 0 & 1 & -1 \end{bmatrix}$, and
    $\mathbf{y} = (1, 0)^T$, choosing $L = I_2$ satisfies $R = L L^T$ yet yields
    `(enkfReducedWithFactor X_f H L y) 0 1 = 1 / 2 ≠ 1 / 3 = (enkfExact X_f H R y) 0 1`, whereas
    choosing $L_N = \sqrt{2}\,I_2$ satisfies $R_N = L_N L_N^T$ and yields exact equality.
- **Amended theorems**:
  - `Papers.arxiv_2606_19224.EnKF.enkfExact_eq_enkfReducedWithFactor` and `Papers.arxiv_2606_19224.EnKF.enkfAnalysis_eq_enkfReducedWithFactor` in
    [`MatrixFormulations.lean`](Papers/arxiv_2606_19224/MatrixFormulations.lean) establish exact equivalence under
    $R_N = L L^T$.

## Source & Attribution

- **Title**: *A Conjugate Gradient Formulation of the EnKF Algorithm*
- **Authors**: Sanghyun Lee, Zhengqi Liu, Jonathan Valyou, Ludmil Zikatanov
- **Copyright**: Copyright © 2026 the authors (retained under the source license; no separate
  copyright line appears in the staged LaTeX source)
- **Source**: [https://arxiv.org/abs/2606.19224](https://arxiv.org/abs/2606.19224) (`arXiv:2606.19224v2`,
  `math.NA`, 2026-09-22)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) —
  [https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/)
  (legal code:
  [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Disclaimer of Warranties**: The original preprint and this formalization are provided without
  warranties of any kind (see Section 5 of CC BY 4.0 at
  [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Modifications / Adaptation Notice**: This Lean 4 formalization (`Papers/arxiv_2606_19224.lean`,
  `Papers/arxiv_2606_19224/*.lean`, and `README.md`) is an AI-generated adaptation
  translated from the source preprint, including repaired formulations for the two statement
  discrepancies documented in `## Formalization Notes`.
- **Non-Endorsement**: No endorsement by or affiliation with the original authors or copyright
  holders is implied.

## Mathematical Scope

All formalized theorems are proved in **standard Lean axioms** (`propext`, `Classical.choice`,
`Quot.sound`) using `Mathlib`, `TauCeti`, and the general Krylov theory in
`PaperLib.NumericalAnalysis.LinearAlgebra.Krylov.ClusteredCG`.

- **Covered**: All mathematical definitions, matrix formulations, algebraic equivalences, Joseph
  covariance symmetry/semidefiniteness, lower-triangular Cholesky factorization and
  Sherman–Morrison–Woodbury push-through identities, columnwise CGD-EnKF equations, repaired
  Chebyshev and clustered-eigenvalue CGD energy-norm bounds, asymptotic convergence, reduced-space
  $(N + 1)$-step CGD termination, Appendix A sEnKF matrix equivalence, positive-definiteness of the
  rank-one perturbed and tridiagonal Toeplitz covariance families, and concrete intended-domain
  witnesses (Sections 2–5, Appendix A, and analytical covariance/ODE/PDE models in Section 6).
- **Out of scope**: Empirical Python, C/MPI parallel runtime/accuracy benchmarks and FEniCSx $\mathbb{P}_1$
  finite-element Darcy simulations in Section 6 are numerical experiments rather than mathematical
  theorems and are not executed in Lean.

## Module Structure

| Module | Paper Sections | Contents |
|:--- |:--- |:--- |
| [`Papers.arxiv_2606_19224.Defs`](Papers/arxiv_2606_19224/Defs.lean) | §§2.2–2.4, 3.1, 4, 5, 6, App. A | KF, EnKF, sEnKF, CGD-EnKF, EnKF-Reduced, and benchmark definitions with `_def`/`_apply` APIs |
| [`MatrixFormulations.lean`](Papers/arxiv_2606_19224/MatrixFormulations.lean) | §§2.2–2.4, 3.1, 3.3, 5.1, 6, App. A | Joseph form, $Q_{\mathbbm{1}}$ identities, Cholesky & Woodbury push-through, `enkfAnalysis = enkfExact = enkfReducedWithFactor`, `senkfAnalysis = senkfMatrixAnalysis`, benchmark SPD proofs |
| [`ConvergenceAndBounds.lean`](Papers/arxiv_2606_19224/ConvergenceAndBounds.lean) | §§4, 5.2, 6.1–6.2 | Amended Propositions 1 & 3, Proposition 2 convergence, Lemma 1 (`N + 1` steps), Example 1b clustering, compiling formalization notes counterexamples, and non-diagonal tridiagonal Toeplitz separation witness |
