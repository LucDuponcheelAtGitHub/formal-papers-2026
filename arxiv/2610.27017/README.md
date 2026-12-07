# Formalization of *Data-driven accelerated multigrid method for Riesz space fractional diffusion equations* (`arXiv:2610.27017v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The notes below record one minor index-order statement discrepancy identified while formalizing Yang Hu and Juan Zhang, *Data-driven accelerated multigrid method for Riesz space fractional diffusion equations* (`arXiv:2610.27017v1`, `Fde_arxiv.tex`). All counterexamples and adjusted formulations referenced below are compiled under standard Lean axioms in [`Papers/arxiv_2610_27017/GeneratingSymbol.lean`](Papers/arxiv_2610_27017/GeneratingSymbol.lean) and propagated cleanly through [`Papers/arxiv_2610_27017/TwoGridZeroDiffusion.lean`](Papers/arxiv_2610_27017/TwoGridZeroDiffusion.lean).

### 1. Kronecker-Factor Coordinate Ordering in Theorem 2.1 (`Fde_arxiv.tex:497-540`)

- **Source statement (`arXiv:2610.27017v1`, Section 2, Theorem 2.1, Equation (2.7))**:
  Using the bivariate Fourier coefficient convention from Definition 2.2, Equation (2.5) (`Fde_arxiv.tex:397-410`),
  $$f_{[k_1, k_2]} = \frac{1}{4\pi^2} \int_{-\pi}^{\pi} \int_{-\pi}^{\pi} f(\theta_1, \theta_2) e^{-\mathbf{i}(k_1 \theta_1 + k_2 \theta_2)}\, \mathrm{d}\theta_1\, \mathrm{d}\theta_2, \qquad T_n^{(2)}(f) = \sum_{|k_1| < n_1} \sum_{|k_2| < n_2} f_{[k_1, k_2]}\, J_{n_1}^{[k_1]} \otimes J_{n_2}^{[k_2]},$$
  and the zero-diffusion system matrix from Section 2 (Equations (2.3)–(2.4) with $d \equiv 0$, `Fde_arxiv.tex:348, 507`),
  $$A_N = I_N \otimes T_N^{\gamma_1} + \frac{\eta_2}{\eta_1}\, T_N^{\gamma_2} \otimes I_N,$$
  Theorem 2.1 asserts that $A_N = T_n^{(2)}(f_{\gamma_1, \gamma_2})$ with Equation (2.7):
  $$f_{\gamma_1, \gamma_2}(\theta_1, \theta_2) = f_{\gamma_1}(\theta_1) + \frac{\eta_2}{\eta_1}\, f_{\gamma_2}(\theta_2).$$
- **Note**: Under Definition 2.2 (Equation (2.5)), the first angular variable $\theta_1$ indexes the left Kronecker factor $J_{n_1}^{[k_1]}$ and $\theta_2$ indexes the right Kronecker factor $J_{n_2}^{[k_2]}$. Consequently,
  $$T_N^{(2)}\bigl((\theta_1, \theta_2) \mapsto f_{\gamma_1}(\theta_1)\bigr) = T_N^{\gamma_1} \otimes I_N, \qquad T_N^{(2)}\bigl((\theta_1, \theta_2) \mapsto f_{\gamma_2}(\theta_2)\bigr) = I_N \otimes T_N^{\gamma_2},$$
  so the literal formula $f_{\gamma_1, \gamma_2}(\theta_1, \theta_2) = f_{\gamma_1}(\theta_1) + \frac{\eta_2}{\eta_1} f_{\gamma_2}(\theta_2)$ generates
  $$T_N^{(2)}(f_{\gamma_1, \gamma_2}) = T_N^{\gamma_1} \otimes I_N + \frac{\eta_2}{\eta_1}\, I_N \otimes T_N^{\gamma_2},$$
  which swaps the two Kronecker factors relative to $A_N = I_N \otimes T_N^{\gamma_1} + \frac{\eta_2}{\eta_1} T_N^{\gamma_2} \otimes I_N$ whenever $\gamma_1 \neq \gamma_2$ or $\eta_2 / \eta_1 \neq 1$. In the proof of Theorem 2.1 (`Fde_arxiv.tex:511-535`), $I_N \otimes T_N^{\gamma_1}$ is assigned $\widetilde{f}_{\gamma_1}(\theta_1, \theta_2) = f_{\gamma_1}(\theta_1)$ whose Fourier coefficients are nonzero along $k_2 = 0$, whereas Definition 2.2 places $k_1$ on the outer (left) Kronecker factor and $k_2$ on the inner (right) Kronecker factor.

  Specifically, on the concrete problem $\Omega = (0, 1)^2$, $T = 1$, $N = 3$, $M = 1$, $\gamma_1 = 5/4 \in (1, 2)$, $\gamma_2 = 7/4 \in (1, 2)$, and $d \equiv 0$, every mesh-diffusion parameter satisfies $\eta_1 > 0$, $\eta_2 > 0$, and $\eta_{\mathrm{ratio}} = \eta_2 / \eta_1 > 0$, yet comparing entries $((0, 1), (0, 0))$ and $((0, 2), (0, 0))$ of $T_3^{(2)}(f_{\gamma_1, \gamma_2})$ and $A_3$ yields the inconsistent scalar equations $-53 r / 32 = -37 / 32$ and $-7 r / 128 = -5 / 128$ ($r = \eta_{\mathrm{ratio}}$), so $T_3^{(2)}(f_{5/4, 7/4}) \neq A_3$ for every $r \in \mathbb{R}$.
- **Formalization resolution**:
  1. **Counterexample**: `Papers.arxiv_2610_27017.realBTTBSymbol_zeroDiffusionSymbol_ne_zeroDiffusionMatrix` and `Papers.arxiv_2610_27017.zeroDiffusionMatrix_ne_realBTTBSymbol_counterexample` in `Papers/arxiv_2610_27017/GeneratingSymbol.lean` formally refute $T_3^{(2)}(f_{5/4, 7/4}) = A_3$ on the concrete intended-domain `RieszDiffusionPDE` above.
  2. **Adjusted formulation A (swapped-argument symbol)**: Defining $\widetilde{f}_{\gamma_1, \gamma_2}(\theta_1, \theta_2) \coloneqq f_{\gamma_1}(\theta_2) + \frac{\eta_2}{\eta_1} f_{\gamma_2}(\theta_1)$ (`zeroDiffusionGeneratingSymbol`) gives the exact equality `realBTTBSymbol_zeroDiffusionGeneratingSymbol`: $T_N^{(2)}(\widetilde{f}_{\gamma_1, \gamma_2}) = A_N$ for all $N \in \mathbb{N}$ and $\gamma_1, \gamma_2 \in (1, 2)$.
  3. **Adjusted formulation B (Kronecker-swap permutation similarity)**: For the unswapped symbol $f_{\gamma_1, \gamma_2}$ (`zeroDiffusionSymbol`), `realBTTBSymbol_zeroDiffusionSymbol` proves $T_N^{(2)}(f_{\gamma_1, \gamma_2}) = T_N^{\gamma_1} \otimes I_N + \frac{\eta_2}{\eta_1} (I_N \otimes T_N^{\gamma_2})$ and `realBTTBSymbol_zeroDiffusionSymbol_eq_reindex` proves it is permutation-similar to $A_N$ via `Equiv.prodComm (Fin N) (Fin N)`, so both matrices share identical spectra, constant diagonals, and mesh-independent two-grid convergence properties (established for both in `GeneratingSymbol.lean` and `TwoGridZeroDiffusion.lean`).

## Source & Attribution

- **Title**: *Data-driven accelerated multigrid method for Riesz space fractional diffusion equations*
- **Author(s)**: Yang Hu, Juan Zhang
- **Copyright**: Copyright © 2026 Yang Hu, Juan Zhang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2610.27017 (`arXiv:2610.27017v1`); arXiv math.NA (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and the companion `README.md` form an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Verification Summary

This repository contains a Lean 4 formalization of Yang Hu and Juan Zhang, *Data-driven accelerated multigrid method for Riesz space fractional diffusion equations* (`arXiv:2610.27017v1`, `Fde_arxiv.tex`), verified under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry` placeholders:

- **Sections 1–2 (`FractionalDiscretization`, `ImplicitSchemeBridge`, `GeneratingSymbol`)**: Continuous 2D Riesz space fractional diffusion initial-boundary value problem (`RieszDiffusionPDE`, `IsClassicalRieszSolution`) and Caputo–Riemann–Liouville boundary coincidence; shifted Grünwald–Letnikov fractional difference weights (recurrence, product formula, monotonicity, inverse-quadratic decay, and zero series sum); SPD shifted Grünwald matrices; homogeneous-Dirichlet stencil-to-matrix bridge to the backward-Euler Kronecker system; univariate and bivariate generating symbols via Abel–Poisson regularization and dominated convergence; $C^1([-\pi, \pi]^2)$ regularity; spectral enclosures; and a counterexample plus sharp Kronecker-factor repairs for the coordinate-swap discrepancy in Theorem 2.1 (`## Formalization Notes`).
- **Section 3 (`TwoGridZeroDiffusion`, `TwoGridVariableDiffusion`)**: Weighted Jacobi smoother, 2D full-weighting restriction/prolongation operators, and Ruge–Stüben energy inner products and two-grid convergence theorem; mesh-independent weighted Jacobi smoothing range $\omega \in (0, 2 a_0 / \|f_{\gamma_1, \gamma_2}\|_\infty)$ and full-weighting approximation bound for the zero-diffusion BTTB matrix (including origin asymptotics and compact attainment); nonnegative diagonal perturbation stability; time-uniform convergence across $1 \le m \le M$ for bounded nonnegative diffusion $d(x, y, t)$; and the universal $(0, 1]$ relaxation convergence window via strict convexity $2^\gamma < 2\gamma$ on $(1, 2)$.
- **Sections 4–5 (`GaussianProcessPrior`, `GaussianProcessRegression`, `MultigridVCycle`, `BenchmarkPDEs`, `TwoGridVariableDiffusion`)**: Squared-exponential Gaussian kernel and positive definiteness of prior/noisy/joint covariance matrices; Schur-complement predictive mean and variance with strict uncertainty reduction and ridge-regression variational optimality; explicit joint Gaussian probability space proving exact `MeasureTheory.condExp` posterior mean and variance identities; clamped GPR relaxation selector; recursive multilevel Galerkin V-cycle algorithm with coarsest matrix order $\le 1000$, $O(N_0^2)$ arithmetic work, and finite-iteration $\mathrm{RRES} \le 10^{-7}$ stopping; and full benchmark verification across Examples 3.1, 5.1, and 5.2.
- **Empirical / Numerical Scope**: Numerical MATLAB benchmark iteration counts and wall-clock CPU times (Tables 2–3) and empirical parameter-sweep plots (Figures 1–3) in `Fde_arxiv.tex` are experimental timings rather than mathematical theorems; their underlying PDEs, exact solutions, diffusion bounds, dyadic grid hierarchies, and GPR positive definiteness are formalized, while hardware CPU measurements are excluded.

## Module Structure

- [`Papers/arxiv_2610_27017.lean`](Papers/arxiv_2610_27017/): Root entry point importing all nine formalization modules.
- [`Papers/arxiv_2610_27017/FractionalDiscretization.lean`](Papers/arxiv_2610_27017/FractionalDiscretization.lean): Continuous 2D Riesz PDE, shifted Grünwald weights, and discrete system matrices (Sections 1–2).
- [`Papers/arxiv_2610_27017/ImplicitSchemeBridge.lean`](Papers/arxiv_2610_27017/ImplicitSchemeBridge.lean): Homogeneous Dirichlet extensions and 1D/2D stencil-to-matrix equivalences (Section 2).
- [`Papers/arxiv_2610_27017/GeneratingSymbol.lean`](Papers/arxiv_2610_27017/GeneratingSymbol.lean): Univariate/bivariate generating symbols, $C^1$ regularity, spectral enclosures, and Theorem 2.1 counterexample + repairs (Section 2).
- [`Papers/arxiv_2610_27017/GaussianProcessPrior.lean`](Papers/arxiv_2610_27017/GaussianProcessPrior.lean): Gaussian covariance kernel, Gram/noisy/joint matrices, Schur-complement posterior formulas, and ridge optimality (Section 4).
- [`Papers/arxiv_2610_27017/GaussianProcessRegression.lean`](Papers/arxiv_2610_27017/GaussianProcessRegression.lean): Joint Gaussian probability space, Bayesian `condExp` identities, experimental grids, and GPR relaxation selector (Sections 4–5).
- [`Papers/arxiv_2610_27017/TwoGridZeroDiffusion.lean`](Papers/arxiv_2610_27017/TwoGridZeroDiffusion.lean): Weighted Jacobi, 2D full-weighting prolongation, Ruge–Stüben two-grid framework, and zero-diffusion convergence (Section 3).
- [`Papers/arxiv_2610_27017/MultigridVCycle.lean`](Papers/arxiv_2610_27017/MultigridVCycle.lean): Recursive multilevel V-cycle solver, dyadic coarsening ($\le 1000$ coarsest order), $O(N_0^2)$ work bound, and `RRES` stopping (Sections 3, 5).
- [`Papers/arxiv_2610_27017/BenchmarkPDEs.lean`](Papers/arxiv_2610_27017/BenchmarkPDEs.lean): Benchmark PDEs, exact solutions, Caputo coincidence, diffusion bounds, and SPD matrices for Examples 3.1, 5.1, and 5.2 (Sections 3, 5).
- [`Papers/arxiv_2610_27017/TwoGridVariableDiffusion.lean`](Papers/arxiv_2610_27017/TwoGridVariableDiffusion.lean): Diagonal perturbation stability, time-uniform TGM/V-cycle convergence, $(0, 1]$ window, and end-to-end GPR + multigrid synthesis (Sections 3–5).

## Paper-to-Lean Correspondence

| Paper Item (`arXiv:2610.27017v1`) | Lean 4 Declarations (`Papers.arxiv_2610_27017`) |
|:--- |:--- |
| Section 1, Equation (1.1) (2D Riesz space fractional PDE) | `RieszDiffusionPDE`, `rieszDiffusionCoeff`, `rieszDerivX`, `rieszDerivY`, `IsClassicalRieszSolution`, `rieszDerivX_eq_caputo`, `rieszDerivY_eq_caputo` |
| Section 2, Lemma 2.1 (shifted Grünwald weights) | `grunwaldCoeff`, `grunwaldCoeff_eq_prod`, `grunwaldCoeff_strictAntiOn`, `grunwaldCoeff_partial_sum`, `grunwaldCoeff_le_inv_sq`, `hasSum_grunwaldCoeff`, `tsum_grunwaldCoeff`, `tsum_grunwaldCoeff_ne_one` |
| Section 2, Equations (2.1)–(2.4) (implicit discretization) | `grunwaldMatrix`, `posDef_grunwaldMatrix`, `systemMatrixUnscaled`, `systemMatrix`, `systemRhs`, `zeroDiffusionMatrix`, `posDef_zeroDiffusionMatrix`, `posDef_systemMatrix`, `implicitFiniteDifference_iff_systemMatrix_mulVec` |
| Section 2, Definitions 2.1–2.2, Equation (2.5) (Toeplitz & BTTB symbols) | `Matrix.realToeplitzSymbol`, `Matrix.realBTTBSymbol`, `Matrix.bttbSymbol`, `Matrix.realBTTBSymbol_eq_double_sum_kronecker` (`PaperLib`) |
| Section 2, Lemma 2.2, Equation (2.6) (symbol of $T_N^\gamma$) | `grunwaldSymbol`, `grunwaldSymbol_nonneg`, `grunwaldSymbol_le`, `contDiff_grunwaldSymbol`, `realToeplitzSymbol_grunwaldSymbol` |
| Section 2, Theorem 2.1, Equation (2.7) (symbol of $A_N$) | `zeroDiffusionSymbol`, `zeroDiffusionGeneratingSymbol`, `realBTTBSymbol_zeroDiffusionGeneratingSymbol`, `realBTTBSymbol_zeroDiffusionSymbol`, `realBTTBSymbol_zeroDiffusionSymbol_eq_reindex`, `zeroDiffusionMatrix_ne_realBTTBSymbol_counterexample` (`## Formalization Notes`) |
| Section 2, Remark 2.1 & Lemma 2.3 (Equation (2.8), BTTB symmetry & spectrum) | `zeroDiffusionSymbol_abs`, `continuous_zeroDiffusionSymbol`, `bttbSymbol_eq_realBTTBSymbol_of_abs_even`, `bttbSymbol_eigenvalues_mem_Icc`, `zeroDiffusionMatrix_eigenvalues_mem_Icc` |
| Section 3, Table 1 & Definition 3.1 (Equations (3.1)–(3.6), TGM & energy norms) | `weightedJacobiStep`, `twoGridRestriction`, `twoGridProlongation`, `twoGridCoarseMatrix`, `twoGridIterStep`, `energyInner0_eq_euclidean_inner`, `energyInner1_eq_euclidean_inner`, `energyInner2_eq_euclidean_inner` |
| Section 3, Lemmas 3.1–3.2 (Equations (3.7)–(3.8), Ruge–Stüben TGM & Jacobi smoothing) | `rugeStuben_twoGrid_lemma`, `weightedJacobi_smoothing_lemma`, `weightedJacobi_smoothing_lemma_real` |
| Section 3, Theorem 3.1 (Smoothing property for $A_N$) | `zeroDiffusionDiag`, `zeroDiffusionSymbolSupNorm`, `zeroDiffusionMatrix_smoothing_property`, `bttbZeroDiffusion_smoothing_property` |
| Section 3, Lemma 3.3 & Theorem 3.2 (Approximation property for $A_N$) | `bttbSymbol_fullWeighting_approximation`, `grunwaldSymbol_ge_one_sub_cos`, `zeroDiffusionSymbol_div_two_sub_cos_ge`, `tendsto_zeroDiffusionSymbol_div_two_sub_cos_atTop`, `zeroDiffusionMatrix_approximation_property`, `zeroDiffusionMatrix_twoGrid_convergence` |
| Section 3, Lemmas 3.4–3.5 (Equation (3.9), diagonal perturbations) | `diagPerturbation_spectralRadius_le`, `exists_min_energyNorm0_sub_mulVec`, `diagPerturbation_approximation_of_bounds`, `diagPerturbation_approximation_property` |
| Section 3, Corollaries 3.1–3.2, Theorem 3.3 & Corollary 3.3 | `IsNonnegBoundedDiffusion`, `pdeSystemMatrix`, `pdeSystemMatrix_time_uniform_smoothing`, `pdeSystemMatrix_time_uniform_approximation`, `pdeSystemMatrix_twoGrid_convergence`, `two_rpow_lt_two_mul`, `one_lt_two_mul_zeroDiffusionDiag_div_supNorm`, `pdeSystemMatrix_twoGrid_convergence_of_omega_mem_Ioc` |
| Section 3, Example 3.1 | `example31Sol`, `example31ZeroPDE`, `example31VarPDE`, `isClassicalRieszSolution_example31ZeroPDE`, `isClassicalRieszSolution_example31VarPDE`, `example31Sol_rieszDeriv_eq_caputo`, `isNonnegBoundedDiffusion_example31VarPDE` |
| Section 4, Equations (4.1)–(4.5) (GPR prior & Bayesian conditioning) | `gprKernel`, `gprCovMatrix`, `gprNoisyCov`, `gprJointCov`, `gprPosteriorMeanScalar`, `gprPosteriorVarScalar`, `gprPosteriorVarScalar_lt_prior`, `gprPosteriorMeanScalar_optimality`, `Ω_gpr`, `P_gpr`, `gpr_condExp_eq_posteriorMean`, `gpr_condVar_eq_posteriorCov`, `gprClampedOmega` |
| Section 5 (V-cycle, RRES stopping, Examples 5.1–5.2) | `vCycleGridSize`, `vCycleDOF`, `IsAdmissibleCoarsestLevel`, `vCycleWork_vCycleDOF_le_of_admissible`, `vCycleErrorMatrix`, `vCycleSolve`, `relInfResidual`, `exists_vCycleSolve_relInfResidual_le_ten_pow_neg_seven`, `example51PDE`, `example52PDE`, `gprClampedOmega_pdeSystemMatrix_convergence`, `benchmark_examples_gpr_twoGrid_convergence` |
