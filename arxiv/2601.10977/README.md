# A Non-compact Positivity-Preserving Scheme for Parabolic PDE via Conditional Expectation

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Haoran Xu, Jie Ren, and Xingye Yue, *"A Non-compact Positivity-Preserving Scheme for Parabolic PDE via Conditional Expectation"* (`arXiv:2601.10977v1`).

## Source & Attribution

- **Title**: *A Non-compact Positivity-Preserving Scheme for Parabolic PDE via Conditional Expectation*
- **Author(s)**: Haoran Xu, Jie Ren, Xingye Yue
- **Copyright**: Copyright © 2026 Haoran Xu, Jie Ren, Xingye Yue (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2601.10977 (`arXiv:2601.10977v1`); arXiv math.NA (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Verification

All declarations live inside `namespace Papers.arxiv_2601_10977` and are verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

- **Included**: Every mathematical definition, discrete scheme (Algorithms 1–4), positivity and discrete maximum-principle $L^\infty$ stability estimate, nonsingular $M$-matrix / Varah inverse bound, local quadrature consistency bound (including Lemma 1 at $\mathcal{O}(\Delta t^{3/2})$), global $L^\infty$ convergence theorem ($\mathcal{O}(\Delta t^{1/2})$ in Theorems 1 and 3 and $\mathcal{O}(\Delta t)$ in Theorems 2 and 4 under $\Delta t = h_1 = h_2$), analytical remarks on the naive equal-weight ($1/4$) scheme under a boundary-clipped branch (Remark 1) and the $\mathcal{O}(\Delta t^{1/2} + (h_1^2 + h_2^2)/\Delta t)$ global error bound on a uniform rectangular grid with general step sizes $(h_1, h_2, \Delta t)$ without assuming $\Delta t = h_1 = h_2$ (Remark 2), comparison with the explicit Linear Interpolation Semi-Lagrangian (LISL) CFL restriction (Section 3), and exact analytical PDE and boundary/periodicity verifications for the three anisotropic mixed-derivative benchmarks (Section 4).
- **Boundary of formalization**: Numerical $L^\infty$ and $L^2$ error and empirical convergence-rate tables (`Tables 1–6`) reported in Section 4 are numerical experiments rather than mathematical theorems and are not formalized; the underlying exact PDE operators, boundary/periodicity conditions, and closed-form solutions for those test problems are formalized and proved.

## Module Map

- [`Papers/arxiv_2601_10977.lean`](Papers/arxiv_2601_10977/): Root umbrella importing all modules below.
- [`PDEAndGrid.lean`](Papers/arxiv_2601_10977/PDEAndGrid.lean): Two-dimensional backward non-divergence parabolic PDE operator, square-root diffusion factorization $A A^\top = \Sigma$, uniform space-time grid, discrete $L^\infty$ and $L^2$ grid norms, and the four discrete branches with exact moment identities (Section 2.1).
- [`SpaceTimeCalculus.lean`](Papers/arxiv_2601_10977/SpaceTimeCalculus.lean): Coordinate partial derivative bounds, univariate slice derivatives, and mixed-derivative Lipschitz estimates from $C^3$ space-time Fréchet derivative bounds.
- [`InterpolationAndTaylor.lean`](Papers/arxiv_2601_10977/InterpolationAndTaylor.lean): Bilinear spatial and trilinear space-time interpolants, second- and third-order space-time Taylor remainder bounds, and trilinear form identities.
- [`DirichletNonUniform.lean`](Papers/arxiv_2601_10977/DirichletNonUniform.lean): Boundary-clipped stopping-time increments $\hat\tau_k = \tau_k - t_n$, adaptive convex weights, non-uniform Dirichlet scheme (Algorithm 1), unconditional positivity and discrete maximum-principle stability, and the $\mathcal{O}(\sqrt{\Delta t})$ truncation analysis for the naive equal-weight ($1/4$) scheme under a boundary-clipped branch $\hat\tau_1 = \Delta t^2 < \Delta t$ (Remark 1).
- [`DirichletNonUniformConv.lean`](Papers/arxiv_2601_10977/DirichletNonUniformConv.lean): $\mathcal{O}(\Delta t^{3/2})$ pointwise quadrature consistency (Lemma 1) and $\mathcal{O}(\Delta t^{1/2})$ global $L^\infty$ convergence under $\Delta t = h_1 = h_2$ for the non-uniform Dirichlet scheme (Theorem 1).
- [`DirichletUniform.lean`](Papers/arxiv_2601_10977/DirichletUniform.lean): Uniform stopping-time increment $\hat\tau = \tau - t_n$, strictly diagonally dominant $Z$-matrix linear system (Algorithm 2), Varah inverse infinity-norm bound, nonsingular $M$-matrix monotonicity, and unconditional positivity and discrete maximum-principle stability.
- [`DirichletUniformConv.lean`](Papers/arxiv_2601_10977/DirichletUniformConv.lean): $\mathcal{O}(\Delta t^2)$ pointwise quadrature consistency and $\mathcal{O}(\Delta t)$ global $L^\infty$ convergence under $\Delta t = h_1 = h_2$ for the uniform stopping-time Dirichlet scheme (Theorem 2).
- [`NeumannReflective.lean`](Papers/arxiv_2601_10977/NeumannReflective.lean): Specular boundary reflection operator, reflective Neumann scheme (Algorithm 3), unconditional positivity and maximum-principle stability, and $\mathcal{O}(\Delta t^{1/2})$ global $L^\infty$ convergence under homogeneous Neumann boundary conditions and $\Delta t = h_1 = h_2$ (Section 2.2, Theorem 3).
- [`PeriodicScheme.lean`](Papers/arxiv_2601_10977/PeriodicScheme.lean): Toroidal coordinate wrapping, periodic scheme (Algorithm 4), unconditional positivity and maximum-principle stability, and $\mathcal{O}(\Delta t)$ global $L^\infty$ convergence for spatially periodic solutions under $\Delta t = h_1 = h_2$ (Section 2.3, Theorem 4).
- [`BenchmarksAndComparison.lean`](Papers/arxiv_2601_10977/BenchmarksAndComparison.lean): $\mathcal{O}(\Delta t^{1/2} + (h_1^2 + h_2^2)/\Delta t)$ global error bound on a uniform rectangular grid with general step sizes $(h_1, h_2, \Delta t)$ without assuming $\Delta t = h_1 = h_2$ (Remark 2), explicit Linear Interpolation Semi-Lagrangian (LISL) CFL condition and positivity preservation (Section 3), and exact analytical PDE and boundary/periodicity verifications for the Dirichlet, Neumann, and periodic test cases (Section 4).

## Key Formalized Results

| Source Reference | Lean Declaration(s) |
|:--- |:--- |
| Diffusion factorization ($A A^\top = \Sigma$) | `diffusionMatrixA`, `diffusionMatrixA_mul_transpose` |
| Non-uniform Dirichlet scheme (Algorithm 1), positivity & stability | `nonUniformStep`, `nonUniformScheme`, `nonUniformScheme_nonneg`, `nonUniformScheme_sup_le` |
| Naive equal-weight ($1/4$) scheme under a boundary-clipped branch (Remark 1) | `naiveBranch_counterexample_coeff`, `naiveScheme_order_half_remark` |
| Non-uniform $\mathcal{O}(\Delta t^{3/2})$ pointwise quadrature estimate (Lemma 1) | `nonUniformPointwiseQuadrature_sub_le` |
| Non-uniform Dirichlet $\mathcal{O}(\Delta t^{1/2})$ convergence (Theorem 1) | `nonUniformScheme_error_le`, `theorem1_nonUniform_convergence` |
| Uniform stopping-time Dirichlet system (Algorithm 2), $M$-matrix & Varah bound | `uniformStopMatrix`, `uniformStopMatrix_varah_bound`, `uniformStopMatrix_isNonsingularMMatrix`, `uniformStopMatrix_isMonotone` |
| Uniform stopping-time positivity, stability & $\mathcal{O}(\Delta t)$ convergence (Theorem 2) | `uniformStopScheme_nonneg`, `uniformStopScheme_sup_le`, `uniformStopScheme_error_le`, `theorem2_uniform_convergence` |
| Reflective Neumann scheme (Algorithm 3), stability & $\mathcal{O}(\Delta t^{1/2})$ convergence (Theorem 3) | `neumannScheme`, `neumannScheme_nonneg`, `neumannScheme_sup_le`, `theorem3_neumann_convergence` |
| Periodic scheme (Algorithm 4), stability & $\mathcal{O}(\Delta t)$ convergence (Theorem 4) | `periodicScheme`, `periodicScheme_nonneg`, `periodicScheme_sup_le`, `theorem4_periodic_convergence` |
| General step-size $(h_1, h_2, \Delta t)$ global error bound (Remark 2) | `nonUniformScheme_general_mesh_error_le` |
| Linear Interpolation Semi-Lagrangian (LISL) explicit CFL positivity (Section 3) | `lislSpatialOp`, `lislExplicitStep`, `SatisfiesLISLCFL`, `lislExplicitStep_nonneg` |
| Exact anisotropic benchmark PDE models (Section 4.1–4.3) | `dirichletTestSol_isSolution`, `neumannTestSol_isSolution`, `neumannTestSol_isHomogeneousNeumannBC`, `periodicTestSol_isSolution`, `periodicTestSol_isPeriodicXY` |
