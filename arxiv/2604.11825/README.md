# Quantum Algorithms for Young Measures — Applications to Nonlinear Partial Differential Equations

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of:

- **Shi Jin, Nana Liu, Mária Lukáčová-Medviďová, and Yuhuan Yuan**, *"Quantum algorithms for Young
  measures -- applications to nonlinear partial differential equations"*, `arXiv:2604.11825v1`
  (`https://arxiv.org/abs/2604.11825`).

## Formalization Notes

The notes below record three mathematical statement discrepancies identified in the compiled LaTeX
source of:

- Shi Jin, Nana Liu, Mária Lukáčová-Medviďová, and Yuhuan Yuan, *"Quantum algorithms for Young
  measures -- applications to nonlinear partial differential equations"*, `arXiv:2604.11825v1`
  (`arXiv1.tex`).

Each item below occurs in the compiled manuscript prior to `\end{document}`, is amended in the
corresponding Lean 4 definitions and theorems inside `namespace Papers.arxiv_2604_11825`, and is
accompanied by a machine-checked counterexample and amended formulation under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

---

### 1. Omitted Entropy Function in the Weak Entropy Inequality (Section 2, Definition 2.1)

- **Source location**: `arXiv:2604.11825v1`, Section 2, Definition 2.1,
  Eq. (2.4) (`arXiv1.tex`, line 252).
- **Statement in manuscript**: For a conservative state variable `u(t, x) \in \mathbb{R}^n`,
  concave physical entropy `\eta : \mathbb{R}^n \to \mathbb{R}`, and entropy flux
  `q : \mathbb{R}^n \to \mathbb{R}^d`, the weak form of `\partial_t \eta(u) + \mathrm{div}_x q(u) \ge 0`
  (Eq. (2.2), line 239) is written as
  ```math
  \int_0^T \int_\Omega \left( \partial_t \tilde{\psi}(t, x)\, u(t, x)
    + \nabla_x \tilde{\psi}(t, x) \cdot q(u(t, x)) \right) dx\, dt \le 0
  ```
  for all `\tilde{\psi} \in C^1_c((0, T) \times \Omega)` with `\tilde{\psi} \ge 0`.
- **Note**: The time-derivative integrand omits `\eta` and writes `u(t, x)` in
  place of `\eta(u(t, x))` (compare Eq. (2.2) at line 239 and the measure-valued entropy
  inequality Eq. (2.7) at line 290, both of which integrate `\eta`). For `n > 1`,
  `u(t, x) \in \mathbb{R}^n` is vector-valued whereas `\nabla_x \tilde{\psi} \cdot q(u) \in \mathbb{R}`
  is scalar; even in the scalar `1`-dimensional inviscid Burgers case (`d = 1, n = 1`), the
  smooth centered rarefaction wave `u(t, x) = x / (t + 1)` on `(0, 1) \times (1, 2)` with concave
  entropy `\eta(u) = -u^2` and entropy flux `q(u) = -\frac{2}{3} u^3` satisfies `\partial_t u + \partial_x(u^2/2) = 0`
  and `\partial_t \eta(u) + \partial_x q(u) = 0` classically, yet yields
  ```math
  -\partial_t u - \partial_x q(u) = \frac{x}{(t + 1)^2} + \frac{2 x^2}{(t + 1)^3} \ge \frac{1}{4} > 0
  ```
  on `(0, 1) \times (1, 2)`, making the literal Eq. (2.4) integral strictly positive
  against any nonzero nonnegative bump `\tilde{\psi} \in C^1_c((0, 1) \times (1, 2))`.
- **Formal repair and counterexample**: `Papers.arxiv_2604_11825.IsWeakEntropySolution`
  (`Papers/arxiv_2604_11825/MeasureValuedDefs.lean`) pairs `\partial_t \tilde{\psi}` with
  `\eta(u(t, x))`, recovering exact equivalence with Dirac measure-valued entropy solutions in
  `isMeasureValuedEntropySolution_dirac_iff`, while `erratum1_weak_entropy_missing_eta_burgers`
  proves the smooth Burgers rarefaction counterexample.

---

### 2. Multidimensional Lax–Friedrichs Central Stencil, Initial-Step Right-Hand Side, and Nonzero Bound (Section 2.3 & Section 4.2)

- **Source location**: `arXiv:2604.11825v1`, Section 2.3 (Eq. (2.17), `arXiv1.tex`, lines 478,
  498, 507, and 511; see also Section 4.2, lines 774–775 and 782).
- **Statements in manuscript**:
  1. In the `d > 1` generalization of `\widetilde{D}` (line 507; analogously line 775), the central
     block `\mathbb{I}_{N_x^d} \otimes b_{N_\xi^n}` (with
     `b_l = -\overline{u}_l + 2 \varepsilon_l \overline{u}_l \Delta t / h_x^2`) is placed inside
     `\sum_{i=1}^d`.
  2. In Eq. (2.17) (line 478; analogously line 782), the all-steps linear system is
     written `M \mathbf{F} = (\mathbf{1}_{N_x \times 1}; \mathbf{0}_{n N_x \times 1})`.
  3. Lines 498 and 511 state that the total number of nonzero elements of `M` is equal to
     `N_t N_x^d N_\xi^n [2(d + 1)n + 1]` (`N_t N_x N_\xi^n (4n + 1)` when `d = 1`).
- **Mathematical discrepancies**:
  1. Summing `\mathbb{I}_{N_x^d} \otimes b_{N_\xi^n}` inside `\sum_{i=1}^d` multiplies the
     `-\overline{u}_l` backward-Euler contribution from Eq. (2.14) (line 418) by `d`
     whenever `d \ge 2`, so spatially constant stationary distributions no longer satisfy the
     discrete conservation law.
  2. Setting the entire conservation-block right-hand side of `M \mathbf{F}` to `\mathbf{0}` omits
     the initial-data contribution `-\widetilde{D} \mathbf{F}^0` in the first time step `j = 0`
     (compare `\mathbf{c}_j = (\mathbf{1}; -\widetilde{D} \mathbf{F}^j)` at line 470, and note the
     normalization-block height `N_t N_x^d` across `N_t` steps); when `\overline{u}_1 = 1` on a
     `1`-cell phase grid, `(\mathbf{1}; \mathbf{0})` makes primal feasibility unsatisfiable.
  3. Because the `N_t \times N_t` nilpotent shift `\mathbb{J}_{N_t}(0)` in
     `B = \mathbb{J}_{N_t}(0)^T \otimes \widetilde{D} + \mathbb{I}_{N_t} \otimes \widetilde{B}` has
     `N_t - 1` superdiagonal ones rather than `N_t` (and stencil coefficients may vanish), the
     formula `N_t N_x^d N_\xi^n [2(d + 1)n + 1]` is a sharp upper bound rather than an exact
     equality (for `N_t = N_x = N_\xi = d = n = 1`, `\mathrm{nnz}(M) \le 2 < 5`).
- **Formal repair and counterexample**: `stencilB`, `detSingleStepD`, `detAllStepRHS`
  (`Papers/arxiv_2604_11825/FiniteVolumeLP.lean`), `detSingleStepDWithBoundary`,
  `detAllStepMatrixWithBoundary`, `detAllStepRHSWithBoundary`
  (`Papers/arxiv_2604_11825/FiniteVolumeBoundaryLP.lean`), and `randSingleStepD`,
  `randAllStepRHS` (`Papers/arxiv_2604_11825/RandomCollocationLP.lean`) keep `-\overline{u}_l`
  outside `\sum_{i=1}^d` and include `-\widetilde{D} \mathbf{F}^0` at `j = 0`, establishing exact
  equivalence with Eq. (2.14) and Eq. (4.11) in `isPrimalFeasible_detAllStepMatrix_iff`,
  `isPrimalFeasible_detAllStepMatrixWithBoundary_iff`, and `isPrimalFeasible_randAllStepMatrix_iff`
  alongside the upper bounds `nnz_detAllStepMatrix_le_exact`, `nnz_detAllStepMatrix_le`, and
  `nnz_detAllStepMatrixWithBoundary_le`. All three counterexamples are machine-checked in
  `erratum2_multidim_stencil_and_nnz`.

---

### 3. Log-Barrier Sign and Multiplier Dimension in the Interior-Point Appendix (Appendix B)

- **Source location**: `arXiv:2604.11825v1`, Appendix B (`arXiv1.tex`,
  lines 1285, 1302, 1308, and 1322).
- **Statements in manuscript**:
  1. Line 1322 writes the logarithmic barrier Lagrangian along the central path `\mathbf{F}(\tau) > 0`
     as
     ```math
     \mathcal{L}(\mathbf{F}(\tau), \Theta)
       = \Xi^T \mathbf{F}(\tau) - \Theta^T (M \mathbf{F}(\tau) - \mathbf{c})
         - \tau \log(-\mathbf{F}(\tau)).
     ```
  2. Lines 1285, 1302, and 1308 state that `M` has `2 N_t N_x^d` rows and `\mathbf{c}` has size
     `2 N_t N_x^d`, while `\Theta` (the Lagrange multiplier paired with `M \mathbf{F} - \mathbf{c}`)
     has size `N_t N_x^d`.
- **Mathematical discrepancies**:
  1. Along the strictly positive central path `\mathbf{F}(\tau) > 0`, every component of
     `-\mathbf{F}(\tau)` is strictly negative and lies outside the real logarithm domain
     `(0, \infty)`; moreover, differentiating `-\tau \sum_i \log(\mathbf{F}_i)` (with positive
     argument `\mathbf{F}_i > 0`) is what produces the perturbed dual stationarity equation
     `\Xi - M^T \Theta - \tau \mathbf{F}^{-1} = 0` (`\mathbf{F}_i \mathbf{s}_i = \tau`) in lines
     1328–1332.
  2. In `\Theta^T (M \mathbf{F} - \mathbf{c})` and `M^T \Theta + \mathbf{s} = \Xi`, the dual vector
     `\Theta` must have the same dimension `r` as the equality-constraint right-hand side
     `\mathbf{c}` (`r = (1 + n) N_t N_x^d` in Section 2.3, which equals `2 N_t N_x^d` for scalar
     conservation laws `n = 1`, differing from `N_t N_x^d` whenever `N_t, N_x \ge 1`).
- **Formal repair and counterexample**: `lpLagrangian`, `logBarrierLagrangian`, and
  `perturbedKKTSystem` (`Papers/arxiv_2604_11825/InteriorPointMethod.lean`) parameterize `M` as an
  `r \times s` matrix with `\mathbf{c}, \Theta \in \mathbb{R}^r` and barrier term
  `-\tau \sum_i \log(\mathbf{F}_i)`, proving Fréchet stationarity equivalence with the perturbed
  KKT system in `logBarrier_stationary_iff_perturbedKKT` and exhibiting the `1`-cell counterexample
  in `erratum3_logBarrier_neg_arg_and_dim_mismatch`.

## Source & Attribution

- **Title**: *Quantum algorithms for Young measures: applications to nonlinear partial differential equations*
- **Author(s)**: Shi Jin, Nana Liu, Maria Lukacova-Medvidova, Yuhuan Yuan
- **Copyright**: Copyright © 2026 Shi Jin, Nana Liu, Maria Lukacova-Medvidova, Yuhuan Yuan (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2604.11825 (`arXiv:2604.11825v1`); arXiv quant-ph (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Namespace**: All definitions, structures, lemmas, and theorems reside inside
  `namespace Papers.arxiv_2604_11825` across the modules in `Papers/arxiv_2604_11825/`.
- **Shared mathematical carriers**: Young measures and barycenters use
  `MeasureTheory.IsYoungMeasure`, `MeasureTheory.youngPairing`, and
  `MeasureTheory.measureBarycenter` (`PaperLib.Analysis.CalculusOfVariations.YoungMeasure`);
  standard-form linear programs and central-path points use `LinearProgramming.IsPrimalFeasible`,
  `LinearProgramming.IsDualFeasible`, `LinearProgramming.IsPrimalOptimal`,
  `LinearProgramming.IsDualOptimal`, and `LinearProgramming.IsCentralPathPoint`
  (`PaperLib.Optimization.LinearProgramming.StandardForm`); interior-point Newton systems use
  `Optimization.InteriorPoint.IsUnreducedNewtonStep` and
  `Optimization.InteriorPoint.IsNormalNewtonStep`
  (`PaperLib.Optimization.InteriorPoint.StandardFormQP`); and sparse Kronecker matrices use
  `Matrix.nnz`, `Matrix.colSparsity`, and `Matrix.kronecker`.
- **Boundary-condition & test-function generality**: `MeasureValuedDefs.lean` quantifies random
  test functions `φ` over `ContinuousOn φ D` matching Definition 4.1 (`arXiv1.tex`, lines
  697–701), and `FiniteVolumeLP.lean` / `FiniteVolumeBoundaryLP.lean` formalize both the general
  Section 2.3 boundary-matrix assembly `detSingleStepDWithBoundary` /
  `detAllStepMatrixWithBoundary` parameterized by arbitrary `R^i` and its exact specialization
  `detSingleStepD` / `detAllStepMatrix` under the periodic boundary conditions used in Section 2
  and Section 4.
- **Numerical simulation figures in Appendix A**: Appendix A (Sections A.1–A.3, Figures 1–8)
  reports numerical simulation plots for inviscid Burgers (rarefaction, shock, and compound wave),
  barotropic Euler (Degond–Tang, two colliding acoustic waves, and Riemann), and 1D Allen–Cahn
  (double interfaces and piecewise-constant initial data) test cases. All mathematical PDE models,
  entropies, energy defects, discrete finite-volume and Allen–Cahn LP formulations, and
  strict-Jensen Dirac-selection results underlying Appendix A are formalized in
  `PrototypeEntropies.lean` and `FiniteVolumeLP.lean`; empirical plot rendering is outside formal
  theorem scope.

## Module Map

| Module | Paper Sections | Key Formalized Content |
|:--- |:--- |:--- |
| `Papers/arxiv_2604_11825/MeasureValuedDefs.lean` | Sections 2.0–2.2 (Definitions 2.1–2.2, Eqs. (2.3)–(2.10)), Section 4.1 (Definition 4.1, Eqs. (4.3)–(4.8)) | Weak and weak entropy solutions, deterministic and random measure-valued entropy solutions (with `ContinuousOn φ D` test functions), exact Dirac recovery equivalences, density-induced Young measures, and continuous LP feasibility |
| `Papers/arxiv_2604_11825/PrototypeEntropies.lean` | Section 2.2 (Examples 1–3), Appendices A.1–A.3 | Bregman strict-Jensen Dirac selection on convex sets, inviscid Burgers variance = energy defect, barotropic Euler strict convexity on `{ϱ > 0}`, full compressible Euler perfect-gas strict concavity on `{ϱ > 0, ‖m‖²/(2ϱ) < E}`, and Allen–Cahn double-well failure vs. `α ≥ 1` regularized Dirac selection and defect cancellation |
| `Papers/arxiv_2604_11825/FiniteVolumeLP.lean` | Section 2.3 (Eqs. (2.11)–(2.17)), Appendix A.3 | Cell averages, periodic Lax–Friedrichs (`detSingleStepD`) and 1D Allen–Cahn discrete finite-volume LPs, Kronecker assembly `detAllStepMatrix`, exact `LinearProgramming.IsPrimalFeasible` equivalence, row/column counts, feasible `ℓ¹` norm `Nt * Nx ^ d`, `Matrix.nnz` and `maxRowColSparsity` bounds, and scalar CFL feasibility and optimal attainment |
| `Papers/arxiv_2604_11825/FiniteVolumeBoundaryLP.lean` | Section 2.3 (lines 445–509) | General-boundary Kronecker blocks `detSingleStepDWithBoundary`, `detAllStepMatrixWithBoundary`, and `detAllStepRHSWithBoundary` parameterized by arbitrary directional boundary matrices `R^i`, exact periodic specialization theorems (`detSingleStepDWithBoundary_periodic`, `detAllStepMatrixWithBoundary_periodic`, `detAllStepRHSWithBoundary_periodic`), `Matrix.nnz` bounds, and `isPrimalFeasible_detAllStepMatrixWithBoundary_iff` |
| `Papers/arxiv_2604_11825/RandomCollocationLP.lean` | Section 4.2 (Eqs. (4.9)–(4.11), Table 6) | Stochastic collocation + Lax–Friedrichs Kronecker LP `randAllStepMatrix`, exact feasibility equivalence, Table 6 invariants (`r, s, R₁ = Nt * Nx ^ d, nnz, s_M`), collocation CFL feasibility and optimal attainment, and discrete observable quadrature |
| `Papers/arxiv_2604_11825/InteriorPointMethod.lean` | Appendix B (Eq. (B.18)) | Primal–dual LP Lagrangian, KKT optimality, central path and duality gap, repaired log-barrier stationarity, `3 × 3` Newton KKT Jacobian, Schur-complement normal equations, and unique Newton step under full row rank |
| `Papers/arxiv_2604_11825/QuantumLPComplexity.lean` | Sections 3.1–3.2 (Tables 1–5), Section 4.2 (Tables 7–8) | Matrix-level IPM/SIPM/QIPM/QZSG/QCP/QSDP cost scales, diagonal SDP embedding of LP, Table 3 and Table 7 bounds on `detAllStepMatrix` and `randAllStepMatrix`, FxM vs. spectral scaling, deterministic no-advantage, 3D prototype speedups, random PDE quantum advantage threshold `m > n + d + 3`, observable quadrature bottleneck, and end-to-end synthesis `youngMeasure_qlp_end_to_end` |
