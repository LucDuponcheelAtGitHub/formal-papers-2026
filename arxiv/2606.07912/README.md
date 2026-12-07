# On Improved Statistical Accuracy of Low-Order Polynomial Chaos Approximations

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical definitions, moment characterizations, constrained
optimization problems, and theorems of `arXiv:2606.07912v1`, verified under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

> **Note on compiled source statements:** Two theorem statements in `arXiv:2606.07912v1`
> (`acc2026_v2.tex`) do not hold in full generality as written:
> - **Theorem 2** (`acc2026_v2.tex:236`) projects $\boldsymbol{L}^{-1}\boldsymbol{R}\boldsymbol{W}_1^{-1/2}$
>   instead of $\boldsymbol{L}^T\boldsymbol{R}\boldsymbol{W}_1^{-1/2}$ onto the Stiefel manifold
>   (counterexamples in `Papers.arxiv_2606_07912.weightedProcrustes_suboptimal_counterexample` and
>   `Papers.arxiv_2606_07912.paperConstrainedL2Coeff_suboptimal_counterexample`).
> - **Theorem 3** (`acc2026_v2.tex:402`) omits the dimension condition $n \le N$ and uses
>   $\boldsymbol{L}^{-1}\boldsymbol{E}_1^T\boldsymbol{E}_2^{-1}\boldsymbol{W}_1^{1/2}$ without
>   proportional empirical Gram design $\boldsymbol{E}_2 = c\boldsymbol{W}_1$
>   (counterexamples in `Papers.arxiv_2606_07912.collocation_missing_dim_bound_counterexample`,
>   `Papers.arxiv_2606_07912.collocation_nonproportional_gram_counterexample`,
>   `Papers.arxiv_2606_07912.paperConstrainedLittleL2Coeff_suboptimal_counterexample`,
>   `Papers.arxiv_2606_07912.quadrature_nonproportional_gram_counterexample`, and
>   `Papers.arxiv_2606_07912.paperConstrainedLittleL2Coeff_quadrature_suboptimal_counterexample`).
>
> Both the exact regimes where the literal formulas hold (column-isotropic $\boldsymbol{L}^T\boldsymbol{L} = c_L\boldsymbol{I}_n$,
> including every scalar $n = 1$ case, and proportional $\boldsymbol{E}_2 = c\boldsymbol{W}_1$) and
> the sharply repaired general theorems (`constrainedL2Coeff_optimal` and
> `constrainedLittleL2Coeff_optimal_of_proportional`) are proved in full; see
> [Formalization Notes](#formalization-notes) below.

## Source & Attribution

- **Title**: *On Improved Statistical Accuracy of Low-Order Polynomial Chaos Approximations*
- **Author(s)**: Vedang M. Deshpande, Raktim Bhattacharya
- **Copyright**: Copyright © 2026 Vedang M. Deshpande, Raktim Bhattacharya (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2606.07912 (`arXiv:2606.07912v1`); arXiv eess.SY (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` file are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

All compiled mathematical sections of `acc2026_v2.tex`
(`arXiv:2606.07912v1`) are formalized inside `namespace Papers.arxiv_2606_07912` on canonical
`Mathlib`, `TauCeti`, and `PaperLib` probability, measure-theoretic, polynomial, and
matrix-factorization carriers under standard Lean axioms (Figures 1–3 are empirical numerical error
benchmark plots and Section 4 is prose conclusions):

1. **Rectangular Stiefel Orthogonal Procrustes (`StiefelProcrustes.lean`)**:
   - Canonical bridges to `PaperLib.Analysis.Matrix.MetricProjection`
     (`Matrix.stiefelMatrixSet`, `NormedSpace.metricProjSet`), row-orthonormality dimension
     necessity $n \le N$ (`le_of_mul_transpose_eq_one`), global Frobenius and trace optimality
     (`stiefelTruncMatrix`, `procrustesMaxTrace`, `trace_mul_transpose_le_procrustesMaxTrace`,
     `frobenius_norm_sq_mul_sub_le_procrustesMaxTrace`,
     `procrustesMaxTrace_transpose_mem_metricProjSet`), and full-row-rank SVD factor uniqueness
     (`fullSVD_stiefel_eq_of_pos`, `procrustesMaxTrace_eq_of_isFullSVD_pos`).

2. **Section 2 — Constrained $\mathcal{L}_2$-Optimal Polynomial Chaos Approximation (`Basic.lean`, `ConstrainedL2.lean`)**:
   - Multivariate total-degree polynomial chaos basis count $(d + \kappa)! / (d! \kappa!)$ bridged
     to `Finsupp.totalDegFinset` (`pceBasisCount_mul_factorial`,
     `pceBasisCount_eq_card_totalDegFinset`), truncated polynomial chaos evaluation (`pcEval`),
     orthogonal basis Gram matrices (`basisGramMatrix`, `reducedGramMatrix`), mean and covariance
     identities (`expectVec_pcEval`, `secondMomentMatrix_pcEval`, `covMatrix_eq_secondMoment_sub`,
     bridged to `ProbabilityTheory.covariance` and `TauCeti.covMatrix`), and covariance positive
     semidefiniteness and Cholesky factorization (`posSemidef_covMatrix`,
     `exists_cholesky_covMatrix`).
   - Standard unconstrained Galerkin projection (`galerkinCoeff`), full-Gram analytical formula
     $\boldsymbol{F}_{\mathrm{GP}} = \mathbb{E}[\boldsymbol{f}\boldsymbol{\Phi}^T]\boldsymbol{W}^{-1}$
     (`galerkinCoeff_eq_mul_basisGramMatrix_inv`), residual orthogonality and normal-equation
     uniqueness (`integral_error_mul_basis_galerkinCoeff`, `galerkin_normal_eq_iff`), global
     unconstrained $\mathcal{L}_2$ optimality (`l2ErrorSq_galerkinCoeff_le`), and uniqueness of
     the $\mathcal{L}_2$ minimizer (`galerkinCoeff_unique_of_orth`).
   - **Theorem 1**: both sufficiency (`secondMomentExact_of_stiefel`, plus the
     minimal square specialization `secondMomentExact_minimal` for $N = n, \boldsymbol{U} = \boldsymbol{I}_n$)
     and full necessity (`exists_stiefel_of_secondMomentExact` for $n \le N$, without requiring
     invertibility of the Cholesky factor $\boldsymbol{L}$) of the rectangular Stiefel
     parameterization $\boldsymbol{F} = \begin{bmatrix} \mathbb{E}[\boldsymbol{f}] & \boldsymbol{L}\boldsymbol{U}\boldsymbol{W}_1^{-1/2} \end{bmatrix}$
     with $\boldsymbol{U}\boldsymbol{U}^T = \boldsymbol{I}_n$.
   - **Residual Quadratic Form & Theorem 2**: exact $\mathcal{L}_2$ trace
     and Frobenius excess identities (`l2ErrorSq_eq_trace_errorCovMatrix`,
     `errorCovMatrix_pcCoeffMatrix_mean_eq`, `l2ErrorSq_galerkinCoeff_eq`, `l2ErrorSq_stiefel_eq`,
     `l2ErrorSq_stiefel_sub_galerkinCoeff_eq`, `l2ErrorSq_galerkinCoeff_le_stiefel`), the globally
     optimal weighted Stiefel Procrustes solver (`constrainedL2Coeff`,
     `constrainedL2Coeff_momentExact`, `constrainedL2Coeff_optimal`), and moment exactness (under
     nonsingular $\boldsymbol{L}$) and optimality of the source $\boldsymbol{L}^{-1}$ formula
     (`paperConstrainedL2Coeff_optimal_of_iso` under $\boldsymbol{L}^T\boldsymbol{L} = c \boldsymbol{I}_n$
     and `paperConstrainedL2Coeff_optimal_scalar` for $n = 1, \boldsymbol{L} \neq 0$; see
     [Formalization Notes §1](#1-theorem-2-weighted-vs-unweighted-stiefel-procrustes-target)).

3. **Section 3 — Stochastic Collocation & Constrained $l_2$-Optimal PCE (`Collocation.lean`, `ConstrainedLittleL2.lean`)**:
   - Multivariate stochastic collocation Lagrange basis, PCE representation, and nodal
     interpolation (`scLagrangeBasis`, `scEval`, `scEval_eq_pcEval`, `scLagrangeBasis_node`,
     `scEval_node`), together with the univariate bridge to `Lagrange.basis` / `Lagrange.interpolate`
     and uniqueness of the degree-$\le N_{\mathrm{SC}}$ interpolant
     (`scLagrangeBasis_dim_one_eq_eval_lagrangeBasis`, `sc_interpolant_unique_dim_one`).
   - Finite weighted Dirac quadrature reference measures (`quadratureMeasure`,
     `isProbabilityMeasure_quadratureMeasure`, `expectVec_quadratureMeasure`,
     `secondMomentMatrix_quadratureMeasure`, `basisGramDiag_quadratureMeasure`).
   - Standard unconstrained least-squares regression (`lsCoeff`), rank-based sample-count necessity
     $N + 1 \le N_p$ (`rank_lsGramMatrix_le`, `sample_count_le_of_isUnit_lsGramMatrix`),
     normal-equation uniqueness (`lsCoeff_normal_eq_iff`), and global unconstrained $l_2$ optimality
     and uniqueness (`empiricalL2ErrorSq_lsCoeff_excess`, `empiricalL2ErrorSq_lsCoeff_le`,
     `empiricalL2ErrorSq_eq_lsCoeff_iff`).
   - **Theorem 3**: centered empirical residual matrices (`empiricalE0`,
     `empiricalE1`, `empiricalE2`), trace cost decomposition
     (`empiricalL2ErrorSq_pcCoeffMatrix_eq_trace`), unconstrained higher-order minimizer
     (`unconstrainedF1`, `empiricalL2ErrorSq_unconstrainedF1_le`), moment exactness on arbitrary
     grids for $n \le N$ (`constrainedLittleL2Coeff_momentExact` unconditionally, and
     `paperConstrainedLittleL2Coeff_momentExact` under nonsingular $\boldsymbol{L}$ and
     $\boldsymbol{E}_2$), global constrained $l_2$ optimality under proportional empirical Gram
     design $\boldsymbol{E}_2 = c \boldsymbol{W}_1$
     (`constrainedLittleL2Coeff_optimal_of_proportional`,
     `paperConstrainedLittleL2Coeff_optimal_of_proportional_iso`,
     `paperConstrainedLittleL2Coeff_optimal_scalar_of_proportional`), and explicit discrete
     quadrature specializations on separate quadrature and regression grids
     (`constrainedLittleL2Coeff_momentExact_quadrature`,
     `constrainedLittleL2Coeff_optimal_of_proportional_quadrature`; see
     [Formalization Notes §2](#2-theorem-3-dimension-bound-and-proportional-empirical-gram-structure)).

4. **Benchmarks, Intended-Domain Non-Vacuity & Counterexamples (`LegendreBenchmarks.lean`, `Counterexamples.lean`)**:
   - Canonical uniform probability space $([-1, 1], \mu_{\mathrm{unif}})$ via
     `TauCeti.Probability.uniformMeasure (-1) 1` and orthonormal Legendre polynomial bases via
     `Polynomial.probLegendreFun (-1) 1` (`probLegendreBasis`).
   - Analytical verification of the octic benchmark $f(\Delta) = \Delta^8$
     (`octicBenchmark_galerkin_vs_constrained`: standard Galerkin projection matches the mean $1/9$
     with exact second-moment deficit $256 / 18513 > 0$ at quadratic order, whereas constrained PCE
     matches both moments with zero error), together with full $n = 2, N = 2$ intended-domain joint
     non-vacuity for both continuous $\mathcal{L}_2$ (`intendedDomain_joint_nonvacuity`) and
     proportional-design $l_2$ collocation (`proportionalDesignGrid_joint_nonvacuity`).
   - Complete probability-space counterexamples (`weightedProcrustes_suboptimal_counterexample`,
     `paperConstrainedL2Coeff_suboptimal_counterexample`,
     `collocation_missing_dim_bound_counterexample`,
     `collocation_nonproportional_gram_counterexample`,
     `paperConstrainedLittleL2Coeff_suboptimal_counterexample`,
     `quadrature_nonproportional_gram_counterexample`,
     `paperConstrainedLittleL2Coeff_quadrature_suboptimal_counterexample`) documented below under
     `## Formalization Notes`.

## Formalization Notes

During formalization of the compiled source `acc2026_v2.tex`
(`arXiv:2606.07912v1`), two statement discrepancies were identified in Theorems 2 and 3. In each
case we formalized a genuine probability-space counterexample under all standing hypotheses of the
source paper, proved the exact regimes in which the literal source formulas hold, and proved the
sharply repaired general theorems under standard Lean axioms inside
`namespace Papers.arxiv_2606_07912`.

### 1. Theorem 2: Weighted vs. Unweighted Stiefel Procrustes Target

#### Compiled source statement
In Section 2, Theorem 2 (`acc2026_v2.tex:236–247`, `arXiv:2606.07912v1`) states that for $N \ge n$,
the polynomial chaos coefficient matrix solving the first- and second-moment-constrained
$\mathcal{L}_2$ optimization problem (Equations (15) and (17), lines 207 and 228) is
$$
\boldsymbol{F} = \begin{bmatrix} \mathbb{E}[\boldsymbol{f}(\boldsymbol{\Delta})] & \boldsymbol{L}\boldsymbol{U}^\ast\boldsymbol{W}_1^{-1/2} \end{bmatrix},
\qquad \boldsymbol{U}^\ast = \boldsymbol{M}_1 \boldsymbol{T} \boldsymbol{M}_2^T,
$$
where $\boldsymbol{M}_1 \boldsymbol{D} \boldsymbol{M}_2^T = \boldsymbol{L}^{-1}\boldsymbol{R}\boldsymbol{W}_1^{-1/2}$
is the singular value decomposition of $\boldsymbol{U}_{\mathrm{GP}} := \boldsymbol{L}^{-1}\boldsymbol{R}\boldsymbol{W}_1^{-1/2}$
and $\boldsymbol{T} = \begin{bmatrix} \boldsymbol{I}_n & \boldsymbol{0}_{n \times (N - n)} \end{bmatrix}$.

#### Mathematical analysis
In Equation (20) (`acc2026_v2.tex:264`), the proof derives the exact excess $\mathcal{L}_2$
cost over standard Galerkin projection:
$$
J_{\boldsymbol{U}} - J_{\mathrm{GP}}
= \operatorname{tr}\!\left((\boldsymbol{L}\boldsymbol{U} - \boldsymbol{R}\boldsymbol{W}_1^{-1/2})
  (\boldsymbol{L}\boldsymbol{U} - \boldsymbol{R}\boldsymbol{W}_1^{-1/2})^T\right)
= \|\boldsymbol{L}\boldsymbol{U} - \boldsymbol{R}\boldsymbol{W}_1^{-1/2}\|_F^2.
$$
Expanding the Frobenius norm for row-orthonormal $\boldsymbol{U}$ ($\boldsymbol{U}\boldsymbol{U}^T = \boldsymbol{I}_n$) gives
$$
\|\boldsymbol{L}\boldsymbol{U} - \boldsymbol{R}\boldsymbol{W}_1^{-1/2}\|_F^2
= \|\boldsymbol{L}\|_F^2 + \|\boldsymbol{R}\boldsymbol{W}_1^{-1/2}\|_F^2
  - 2 \operatorname{tr}\!\left((\boldsymbol{L}^T \boldsymbol{R}\boldsymbol{W}_1^{-1/2})\boldsymbol{U}^T\right).
$$
Minimizing $J_{\boldsymbol{U}}$ subject to $\boldsymbol{U}\boldsymbol{U}^T = \boldsymbol{I}_n$ is
therefore equivalent to maximizing $\operatorname{tr}((\boldsymbol{L}^T \boldsymbol{R}\boldsymbol{W}_1^{-1/2})\boldsymbol{U}^T)$,
whose Stiefel SVD factor comes from the SVD of $\boldsymbol{L}^T \boldsymbol{R}\boldsymbol{W}_1^{-1/2}$
rather than $\boldsymbol{L}^{-1}\boldsymbol{R}\boldsymbol{W}_1^{-1/2}$. When $\boldsymbol{L}^T \boldsymbol{L} = c \boldsymbol{I}_n$
with $c > 0$ (which holds automatically in every scalar-output problem $n = 1$ with nonzero
variance, including all scalar numerical examples in Section 2), $\boldsymbol{L}^{-1} = c^{-1}\boldsymbol{L}^T$
differs from $\boldsymbol{L}^T$ by a positive scalar factor, so the two SVD projections coincide.
For $n \ge 2$ with a non-isotropic lower-triangular Cholesky factor $\boldsymbol{L}$, however,
left-multiplying by $\boldsymbol{L}$ distorts singular directions, and projecting
$\boldsymbol{L}^{-1}\boldsymbol{R}\boldsymbol{W}_1^{-1/2}$ in the unweighted metric can be strictly
suboptimal; moreover, the $\boldsymbol{L}^T$ formulation requires no invertibility hypothesis on
$\boldsymbol{L}$ when $\operatorname{Cov}(\boldsymbol{f})$ is positive semidefinite.

#### Repaired Lean theorems & probability-space counterexample
- **Repaired general theorem**: `Papers.arxiv_2606_07912.constrainedL2Coeff_optimal` (and
  `Papers.arxiv_2606_07912.constrainedL2Coeff_momentExact`) in `Papers/arxiv_2606_07912/ConstrainedL2.lean`,
  proving global $\mathcal{L}_2$ optimality of `constrainedL2Coeff` (using $\boldsymbol{L}^T \boldsymbol{R}\boldsymbol{W}_1^{-1/2}$)
  for arbitrary $n \le N$ and arbitrary $\boldsymbol{L}$ satisfying $\boldsymbol{L}\boldsymbol{L}^T = \operatorname{Cov}(\boldsymbol{f})$.
- **Exactness of the source formula under column isotropy / $n = 1$**:
  `Papers.arxiv_2606_07912.paperConstrainedL2Coeff_optimal_of_iso` ($\boldsymbol{L}^T\boldsymbol{L} = c \boldsymbol{I}_n$,
  $c > 0$) and `Papers.arxiv_2606_07912.paperConstrainedL2Coeff_optimal_scalar` ($n = 1$, $\boldsymbol{L} \neq 0$)
  in `Papers/arxiv_2606_07912/ConstrainedL2.lean`, together with moment exactness
  `Papers.arxiv_2606_07912.paperConstrainedL2Coeff_momentExact` (for nonsingular $\boldsymbol{L}$).
- **Genuine-carrier counterexample**:
  `Papers.arxiv_2606_07912.weightedProcrustes_suboptimal_counterexample` and
  `Papers.arxiv_2606_07912.paperConstrainedL2Coeff_suboptimal_counterexample` in
  `Papers/arxiv_2606_07912/Counterexamples.lean` construct a continuous probability-space instance
  on `TauCeti.Probability.uniformMeasure (-1) 1` with the degree-2 orthonormal Legendre polynomial
  basis `probLegendreBasis 2` (`Polynomial.probLegendreFun (-1) 1`, $n = N = 2$), polynomial target
  `procrustesSuboptTarget`, and lower-triangular positive-diagonal Cholesky factor
  $\boldsymbol{L} = \begin{bmatrix} 5 & 0 \\ 5 & 5 \end{bmatrix}$ ($\det \boldsymbol{L} = 25 > 0$).
  Here $\boldsymbol{L}^{-1}\boldsymbol{R}\boldsymbol{W}_1^{-1/2} = \operatorname{diag}(4/5, 3/5)$ has
  distinct positive singular values, so every full SVD induces $\boldsymbol{U}_{\mathrm{svd}} = \boldsymbol{I}_2$
  with $\mathcal{L}_2$ error $40 = 1160/29$, whereas the row-orthonormal rotation
  $\boldsymbol{U}_{\mathrm{alt}} = \frac{1}{145}\begin{bmatrix} 144 & -17 \\ 17 & 144 \end{bmatrix}$
  reproduces the exact first and second moments of $\boldsymbol{f}$ with strictly smaller
  $\mathcal{L}_2$ error $1148/29 < 40$.

### 2. Theorem 3: Dimension Bound and Proportional Empirical Gram Structure

#### Compiled source statement
In Section 3, Theorem 3 (`acc2026_v2.tex:402–409`, `arXiv:2606.07912v1`) states that for $N_p \ge N + 1$,
the coefficients solving the moment-constrained least-squares problem (24) (lines 393–398)
are given by
$$
\boldsymbol{F} = \begin{bmatrix} \mathbb{E}[\boldsymbol{f}(\boldsymbol{\Delta})] & \boldsymbol{L}\boldsymbol{U}^\ast\boldsymbol{W}_1^{-1/2} \end{bmatrix},
\qquad \boldsymbol{U}^\ast = \boldsymbol{M}_1 \boldsymbol{T} \boldsymbol{M}_2^T,
$$
where $\boldsymbol{M}_1 \boldsymbol{D} \boldsymbol{M}_2^T = \hat{\boldsymbol{U}} := \boldsymbol{L}^{-1}\boldsymbol{E}_1^T \boldsymbol{E}_2^{-1}\boldsymbol{W}_1^{1/2}$
(Equations (28) and (29), lines 442 and 447) and
$\boldsymbol{T} = \begin{bmatrix} \boldsymbol{I}_n & \boldsymbol{0}_{n \times (N - n)} \end{bmatrix}$.

#### Mathematical analysis
Two distinct issues arise in Theorem 3 and its proof (`acc2026_v2.tex:410–452`):

1. **Omitted dimension inequality $n \le N$**: Forming $\boldsymbol{T} = \begin{bmatrix} \boldsymbol{I}_n & \boldsymbol{0}_{n \times (N - n)} \end{bmatrix}$
   and concluding $\boldsymbol{U}^\ast \boldsymbol{U}^{\ast T} = \boldsymbol{I}_n$ (line 451, as in
   Theorems 1 and 2) requires $N \ge n$, which is omitted in the statement of Theorem 3 (only
   $N_p \ge N + 1$ is listed). When $n > N$ and $\operatorname{rank}(\operatorname{Cov}(\boldsymbol{f})) > N$,
   the feasible set of Equation (24) is empty because $\operatorname{rank}(\boldsymbol{F}_1 \boldsymbol{W}_1 \boldsymbol{F}_1^T) \le N$.
   Conversely, whenever $n \le N$, `constrainedLittleL2Coeff` satisfies exact first- and
   second-moment matching on arbitrary grids (and `paperConstrainedLittleL2Coeff` satisfies exact
   first- and second-moment matching whenever $\boldsymbol{L}$ and $\boldsymbol{E}_2$ are nonsingular).
2. **Quadratic empirical Gram coupling and $\boldsymbol{L}^T$ vs. $\boldsymbol{L}^{-1}$**: In lines
   431–448, the proof computes the unconstrained minimizer $\boldsymbol{F}_1 = \boldsymbol{E}_1^T \boldsymbol{E}_2^{-1}$
   (Equation (26)), equates it with $\boldsymbol{L}\boldsymbol{U}\boldsymbol{W}_1^{-1/2}$ to define
   $\hat{\boldsymbol{U}} = \boldsymbol{L}^{-1}\boldsymbol{E}_1^T \boldsymbol{E}_2^{-1}\boldsymbol{W}_1^{1/2}$,
   and projects $\hat{\boldsymbol{U}}$ onto $\boldsymbol{U}\boldsymbol{U}^T = \boldsymbol{I}_n$ via
   its unweighted SVD. Substituting $\boldsymbol{F}_1 = \boldsymbol{L}\boldsymbol{U}\boldsymbol{W}_1^{-1/2}$
   directly into the empirical objective (line 419),
   $$
   J(\boldsymbol{F}_1)
   = \operatorname{tr}\!\left(\boldsymbol{E}_0 - \boldsymbol{E}_1^T \boldsymbol{F}_1^T
     - \boldsymbol{F}_1 \boldsymbol{E}_1 + \boldsymbol{F}_1 \boldsymbol{E}_2 \boldsymbol{F}_1^T\right),
   $$
   produces the quadratic term
   $\operatorname{tr}(\boldsymbol{L}\boldsymbol{U}\boldsymbol{W}_1^{-1/2}\boldsymbol{E}_2 \boldsymbol{W}_1^{-1/2}\boldsymbol{U}^T \boldsymbol{L}^T)$.
   When the empirical reduced Gram matrix $\boldsymbol{E}_2$ is not proportional to the theoretical
   reduced Gram matrix $\boldsymbol{W}_1$, this quadratic term varies with $\boldsymbol{U}$ on the
   Stiefel manifold, so even for scalar outputs ($n = 1 < N$) on distinct collocation nodes with
   $N_p = 2(N + 1)$ samples, normalizing $\hat{\boldsymbol{U}}$ need not minimize $J(\boldsymbol{F}_1)$.
   Under a proportional empirical Gram design $\boldsymbol{E}_2 = c \boldsymbol{W}_1$ ($c > 0$, as
   satisfied by symmetric unweighted collocation grids and in the large-sample expectation limit),
   the quadratic term becomes $c \operatorname{tr}(\boldsymbol{L}\boldsymbol{L}^T)$ independent of
   $\boldsymbol{U}$, reducing $J(\boldsymbol{F}_1)$ to maximizing
   $\operatorname{tr}((\boldsymbol{L}^T \boldsymbol{E}_1^T \boldsymbol{W}_1^{-1/2})\boldsymbol{U}^T)$;
   if additionally $\boldsymbol{L}^T \boldsymbol{L} = c_L \boldsymbol{I}_n$ ($c_L > 0$, including
   every scalar case $n = 1$ with $\boldsymbol{L} \neq 0$), $\hat{\boldsymbol{U}}$ is a positive
   scalar multiple of $\boldsymbol{L}^T \boldsymbol{E}_1^T \boldsymbol{W}_1^{-1/2}$ and the source
   formula is globally $l_2$-optimal.

#### Repaired Lean theorems, non-vacuity witness & probability-space counterexamples
- **Moment exactness for $n \le N$**:
  `Papers.arxiv_2606_07912.constrainedLittleL2Coeff_momentExact` (unconditionally),
  `Papers.arxiv_2606_07912.constrainedLittleL2Coeff_momentExact_quadrature` (discrete weighted
  quadrature moments on a separate quadrature grid), and
  `Papers.arxiv_2606_07912.paperConstrainedLittleL2Coeff_momentExact` (under nonsingular
  $\boldsymbol{L}$ and $\boldsymbol{E}_2$) in `Papers/arxiv_2606_07912/ConstrainedLittleL2.lean`.
- **Repaired optimality under proportional empirical Gram design & intended-domain witness**:
  `Papers.arxiv_2606_07912.constrainedLittleL2Coeff_optimal_of_proportional` (general $n \le N$
  and general $\boldsymbol{L}$ under $\boldsymbol{E}_2 = c \boldsymbol{W}_1$),
  `Papers.arxiv_2606_07912.constrainedLittleL2Coeff_optimal_of_proportional_quadrature` (separate
  quadrature and regression grids),
  `Papers.arxiv_2606_07912.paperConstrainedLittleL2Coeff_optimal_of_proportional_iso`
  (additionally $\boldsymbol{L}^T\boldsymbol{L} = c_L \boldsymbol{I}_n$, $c, c_L > 0$), and
  `Papers.arxiv_2606_07912.paperConstrainedLittleL2Coeff_optimal_scalar_of_proportional`
  ($n = 1$, $0 < N$, $\boldsymbol{L} \neq 0$, $c > 0$) in
  `Papers/arxiv_2606_07912/ConstrainedLittleL2.lean`, instantiated jointly for $n = N = 2$,
  $N_p = 4 \ge N + 1$ on an injective 4-node grid in $[-1, 1]$ with $\boldsymbol{E}_2 = (28/5)\boldsymbol{W}_1$
  in `Papers.arxiv_2606_07912.proportionalDesignGrid_joint_nonvacuity`
  (`Papers/arxiv_2606_07912/LegendreBenchmarks.lean`).
- **Genuine-carrier counterexample for omitted $n \le N$**:
  `Papers.arxiv_2606_07912.collocation_missing_dim_bound_counterexample` in
  `Papers/arxiv_2606_07912/Counterexamples.lean` ($n = 2 > N = 1$, $N_p = 3 \ge N + 1$ on
  `TauCeti.Probability.uniformMeasure (-1) 1` with injective grid `![-1, 0, 1]`, nonsingular full
  and reduced empirical Gram matrices $\det \boldsymbol{H}_2 = 18 > 0$,
  $\det \boldsymbol{E}_2 = 6 > 0$, and $\operatorname{Cov}(\boldsymbol{f}) = \boldsymbol{I}_2$),
  proving both $(\boldsymbol{M}_1 \boldsymbol{T} \boldsymbol{M}_2^T)(\boldsymbol{M}_1 \boldsymbol{T} \boldsymbol{M}_2^T)^T \neq \boldsymbol{I}_2$
  for all orthogonal $(\boldsymbol{M}_1, \boldsymbol{M}_2)$ and nonexistence of any moment-exact
  $2 \times 2$ coefficient matrix $\boldsymbol{F}$.
- **Genuine-carrier counterexamples for non-proportional $\boldsymbol{E}_2$ (continuous & discrete quadrature)**:
  `Papers.arxiv_2606_07912.collocation_nonproportional_gram_counterexample`,
  `Papers.arxiv_2606_07912.paperConstrainedLittleL2Coeff_suboptimal_counterexample`,
  `Papers.arxiv_2606_07912.quadrature_nonproportional_gram_counterexample`, and
  `Papers.arxiv_2606_07912.paperConstrainedLittleL2Coeff_quadrature_suboptimal_counterexample` in
  `Papers/arxiv_2606_07912/Counterexamples.lean` construct both continuous-measure
  (`uniformMeasure (-1) 1`) and 3-point Gauss–Legendre discrete-quadrature
  (`quadratureMeasure gaussLegendreThreeNodes gaussLegendreThreeWeights`) scalar-output instances
  ($n = 1 \le N = 2$, $N_p = 6 = 2(N + 1) \ge N + 1$) with orthonormal Legendre basis
  `probLegendreBasis 2` (`Polynomial.probLegendreFun (-1) 1`), smooth degree-4 polynomial target
  `collocationSuboptTarget`, and strictly increasing 6-point regression grid
  `![-1, -3/5, -1/5, 1/5, 3/5, 1]` in $[-1, 1]$ with nonsingular full least-squares Gram matrix
  ($\det \boldsymbol{H}_2 = 338688/625 > 0$) and nonsingular
  $\boldsymbol{E}_2 = \operatorname{diag}(42/5, 1494/125)$ ($\det \boldsymbol{E}_2 = 62748/625 > 0$).
  In the continuous case ($\boldsymbol{L} = [6]$), $\hat{\boldsymbol{U}} = \begin{bmatrix} 0 & 53/747 \end{bmatrix}$
  has strictly positive singular value, so every full SVD yields $\boldsymbol{U}_{\mathrm{svd}} = \begin{bmatrix} 0 & 1 \end{bmatrix}$
  with empirical $l_2$ error $1801824/3125$, whereas $\boldsymbol{U}_{\mathrm{alt}} = \begin{bmatrix} 1 & 0 \end{bmatrix}$
  achieves $1593024/3125 < 1801824/3125$; in the discrete Gauss–Legendre quadrature case
  ($\boldsymbol{L}_{\mathrm{quad}} = [17/2]$), $\hat{\boldsymbol{U}} = \begin{bmatrix} 0 & 212/4233 \end{bmatrix}$
  similarly yields empirical $l_2$ error $6152523/6250$ vs. $5089173/6250 < 6152523/6250$.

## File Layout

| File | Description |
| :--- | :--- |
| `Papers/arxiv_2606_07912.lean` | Root umbrella re-exporting all modules of the formalization |
| `Papers/arxiv_2606_07912/StiefelProcrustes.lean` | Rectangular Stiefel orthogonal Procrustes theory, metric-projection bridge, and SVD factor uniqueness |
| `Papers/arxiv_2606_07912/Basic.lean` | Measure-theoretic moments, Cholesky factorization, Galerkin projection, and Theorem 1 |
| `Papers/arxiv_2606_07912/ConstrainedL2.lean` | Canonical bridges, $\mathcal{L}_2$ excess cost over Galerkin projection, and Theorem 2 |
| `Papers/arxiv_2606_07912/Collocation.lean` | Multivariate stochastic collocation Lagrange basis, univariate uniqueness, and finite quadrature measures |
| `Papers/arxiv_2606_07912/ConstrainedLittleL2.lean` | Standard least-squares PCE, constrained $l_2$-optimal solvers, discrete quadrature specializations, and Theorem 3 |
| `Papers/arxiv_2606_07912/LegendreBenchmarks.lean` | Canonical uniform $[-1, 1]$ Legendre space, analytical octic benchmark, and joint intended-domain non-vacuity |
| `Papers/arxiv_2606_07912/Counterexamples.lean` | Probability-space counterexamples on genuine PCE carriers for Theorems 2 and 3 |
