# A New Fractional Step Structure Preserving Method for The Landau-Lifshitz-Gilbert Equation (`arXiv:2603.17477v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a Lean 4 formalization of Changjian Xie, *"A New Fractional Step Structure
Preserving Method for The Landau-Lifshitz-Gilbert Equation"*, `arXiv:2603.17477v1` (`2026-03-18`,
`draft1_simulation_v1.tex`).

## Source & Attribution

- **Title**: *A New Fractional Step Structure Preserving Method for The Landau-Lifshitz-Gilbert Equation*
- **Author(s)**: Changjian Xie
- **Copyright**: Copyright © 2026 Changjian Xie (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2603.17477 (`arXiv:2603.17477v1`); arXiv math.NA (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` file are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All Lean declarations in `Papers.arxiv_2603_17477` are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **Formalized mathematical content**:
  - Continuous damped, undamped, and forced Landau–Lifshitz–Gilbert (LLG) equations on
    finite-dimensional inner product spaces (`ContinuousLLG.lean`), pointwise norm preservation,
    Green's first identity on rectangular boxes in $\mathbb{R}^{n+1}$ via the Bochner divergence
    theorem, exact Dirichlet energy conservation for undamped flows, monotone Dirichlet energy
    dissipation for $\alpha \ge 0$ under homogeneous Neumann and periodic boundary conditions, and
    the unforced 1D periodic spin-wave exact solution `spinWaveMag1D` (`spinWaveMagBox1D`).
  - Analytical exact solutions and unit-sphere initial magnetization profiles in
    `ExactBenchmarks.lean`: the exact damped 1D periodic spin-wave solution `dampedSpinWaveMag1D`
    with nonzero Gilbert damping $\alpha$, the 1D and 3D manufactured forced homogeneous Neumann
    benchmarks `exactMag1D` and `exactMag3D`, and all 1D/3D polynomial, cosine, and nested-cosine
    initial magnetization profiles (`initMag1DPoly`–`initMag3DNestedCos`) with unit-norm and
    homogeneous Neumann boundary verifications.
  - Three-dimensional cross-product algebra, linear precession ODE and Crank–Nicolson step, the
    orthogonal Rodrigues–Cayley rotation matrix, closed-form Cramer solvers and complex eigenvalue
    bounds ($\le 1$) for all three fractional-step coefficient matrices, and the Forward/Backward
    Euler Dahlquist linear test analysis (`CayleyAndSpectral.lean`).
  - Symmetric negative-semidefinite discrete Laplacians, Kronecker-sum closure, 1D and 3D
    homogeneous Neumann and periodic finite-difference Laplacians, invertibility and symmetry of
    $I - \Delta t\,\Delta_h$, exact resolvent-defect identities, uniform discrete-$L^2_h$
    contractivity ($C = 1$), and sharp operator bounds for $\Delta_h (I - \Delta t\,\Delta_h)^{-1}$
    (`EllipticResolvent.lean`).
  - Comparison semi-implicit Crank–Nicolson schemes and the proposed three-step linear Gauss–Seidel
    fractional-step schemes (both undamped and with Gilbert damping $\alpha$), unconditional unique
    solvability, reduction of the damped scheme to the undamped scheme at $\alpha = 0$, exact
    multi-step pointwise and discrete-$L^2_h$ norm preservation, and concrete 1D/3D Neumann and
    periodic realizations including the 40-step $20 \times 20 \times 20$ benchmark witness
    (`FractionalStepScheme.lean`).
  - Midpoint Crank–Nicolson norm and discrete Dirichlet energy conservation and quantitative
    $\mathcal{O}(\Delta t^2 + h^2)$ local truncation error (`CrankNicolsonRemark.lean`,
    `NonlinearExistence.lean`); trapezoidal Crank–Nicolson diagonal cancellation, Cramer
    equivalence, exact bilinear error equation, repaired discrete-$H^1_h$ Gronwall stability and
    bootstrap $\mathcal{O}(\Delta t^2 + h^2)$ convergence under $\Delta t \le c_{\mathrm{cfl}} h^2$
    (`CrankNicolsonRemark.lean`, `CrankNicolsonConvergence.lean`), and Banach fixed-point unique
    solvability with non-constant multi-step `spinWaveMag1D` trajectories
    (`NonlinearExistence.lean`).
  - Unconditional non-perturbative $\mathcal{O}(\Delta t + h^2)$ discrete-$L^2_h$ consistency of
    $\Delta_h (I - \Delta t\,\Delta_h)^{-1}$ and of the explicit-$g$, implicit-$g$, and mixed
    Gauss–Seidel fractional-step schemes on $1$-periodic $C^4$ solutions (`ConsistencyAndError.lean`),
    together with exact nonlinear error evolution identities, fixed-mesh discrete-Gronwall
    $\mathcal{O}(\Delta t + h^2)$ convergence for the implicit-$g$ scheme, and cell-centered 3D
    benchmark alignment (`ConsistencyAndError.lean`, `NonlinearExistence.lean`).
- **Deferred / empirical material in the source preprint**:
  - Mesh-independent global nonlinear discrete-$L^2$ convergence of the proposed scheme
    ($\|e_h^n\|_{L^2} \le C(\Delta t + h^2)$ in Section 3.3, line 1063) is explicitly deferred to
    future work by the source preprint (*"which will be proved in the future work"*, Section 3.3,
    line 1065; Section 5, line 1359).
  - Floating-point timing/error tables (Tables 1–5) and rendered PNG profile plots (Figures 1–4) in
    Section 4 are numerical illustrations; their underlying continuous exact fields, boundary
    conditions, initial profiles, cell-centered sampling, and discrete multi-step norm conservation
    are proved symbolically.
- **Statement discrepancies**: Three compiled-source statement discrepancies (in Section 2 lines
  323–329, Section 3 Remark 2 line 793, and Section 3.3 Lemma 1 lines 1072–1084) are documented with
  compiling counterexamples and sharp repaired theorems under [`## Formalization Notes`](#formalization-notes).

## Section-to-Module Mapping

| Source Section (`draft1_simulation_v1.tex`) | Lean Module(s) | Key Formalized Results |
| :--- | :--- | :--- |
| Section 2, Eqs. (1)–(4) | `ContinuousLLG.lean`, `ExactBenchmarks.lean` | Continuous damped/undamped LLG PDE, pointwise norm preservation (`norm_eq_of_isLLGSolutionOn`), Bochner divergence Green identity (`integral_inner_laplacian_box`), Dirichlet energy conservation and dissipation (`dirichletEnergyBox_conserved_of_neumann`, `antitone_dirichletEnergyBox_llg_neumann`), and exact damped 1D periodic spin-wave solution (`dampedSpinWaveMag1D`) |
| Section 2, Eqs. (5)–(6) | `CayleyAndSpectral.lean` | Linear vectorial precession ODE, Crank–Nicolson norm conservation (`norm_eq_of_isCNPrecessionStep`), repaired Rodrigues–Cayley rotation matrix (`cayleyPrecessionMatrix`, `det_cayleyPrecessionMatrix`), counterexample (`paperDisplayedPrecessionMatrix_counterexample`) |
| Section 2, Eqs. (7)–(11), Remark 1 (Eqs. (9)–(10)) & Section 3 | `FractionalStepScheme.lean` | Semi-implicit comparison schemes and undamped/damped 3-step Gauss–Seidel fractional schemes (`undampedFractionalStep`, `dampedFractionalStep`), unconditional unique solvability, multi-step pointwise and discrete-$L^2_h$ norm preservation (`norm_iterate_dampedFractionalStep`) |
| Section 3, Remark 2, Eqs. (12)–(22) | `CrankNicolsonRemark.lean`, `CrankNicolsonConvergence.lean`, `NonlinearExistence.lean` | Midpoint CN norm/Dirichlet-energy conservation (`discreteDirichletEnergy1D_conserved_of_isMidpointCNStep1D`) and $\mathcal{O}(\Delta t^2 + h^2)$ truncation error (`norm_midpointCNLocalTruncation1D_le`, `midpointCNLocalTruncation1D_spinWave_witness`); trapezoidal CN diagonal cancellation, Cramer equivalence (`isTrapezoidalCNStep1D_iff_cramerSolve`), counterexample (`not_uniform_trapezoidalCN_oneStep_l2_bound`), repaired CFL $H^1_h$/$L^2_h$ convergence (`trapezoidalCN_convergence_h1_l2_of_cfl`), and multi-step `spinWaveMag1D` witness (`trapezoidalCN_spinWave_convergence_witness`) |
| Section 3.1, Eq. (23) | `EllipticResolvent.lean`, `ConsistencyAndError.lean` | Exact resolvent-defect identities (`laplacian_helmholtzSolve_sub_laplacian`), unconditional $\mathcal{O}(\Delta t + h^2)$ discrete-$L^2_h$ consistency of $\Delta_h (I - \Delta t\,\Delta_h)^{-1}$ and of explicit-$g$, implicit-$g$, and mixed Gauss–Seidel schemes (`discreteMagL2Norm_mixedGSStabilizedTruncation1D_le`, `spinWaveMag1D_consistency_witness`) |
| Section 3.2 (Eqs. (24)–(25)) & Remark 3 | `CayleyAndSpectral.lean` | Complex characteristic polynomials and inverse eigenvalue bounds ($\le 1$) for fractional-step matrices (`step2CoeffMatrix_inv_eigenvalue_norm_eq_and_le`, `step3CoeffMatrix_inv_eigenvalue_norm_eq_and_le`); Forward Euler conditional stability and Backward Euler unconditional A-stability (`norm_backwardEuler_dahlquist_le`) |
| Section 3.3 & Lemma 1 | `EllipticResolvent.lean`, `ConsistencyAndError.lean`, `NonlinearExistence.lean` | Uniform $L^2_h$ contractivity ($C = 1$, `norm_helmholtzSolveL2_le`), counterexamples and sharp repaired bounds for $\Delta_h (I - \Delta t\,\Delta_h)^{-1}$ (`dt_mul_norm_laplacian_helmholtzSolveL2_le`, `norm_laplacian_helmholtzSolveL2_le_norm_laplacian`), nonlinear error identities (`implicitGStabilized_error_l2Sq_sub_eq`), fixed-mesh Gronwall convergence (`implicitGStabilized_fixedMesh_error_bound`), and unconditional trajectory witness (`exists_implicitGStabilized_spinWave_convergence`) |
| Section 4 | `ContinuousLLG.lean`, `ExactBenchmarks.lean`, `FractionalStepScheme.lean`, `ConsistencyAndError.lean` | Unforced and damped 1D periodic spin-wave solutions (`spinWaveMag1D`, `dampedSpinWaveMag1D`), 1D/3D manufactured exact solutions (`exactMag1D`, `exactMag3D`), homogeneous Neumann verification, 1D/3D unit-sphere initial profiles (`initMag1DPoly`–`initMag3DNestedCos`), 40-step $20^3$ discrete Neumann benchmark (`witness3D_fractionalStep_benchmark`), and cell-centered bridge (`witness3DInitMag_eq_initMag3DPoly_cellCenter`) |

## Formalization Notes

Three minor repairable statement discrepancies were encountered in `draft1_simulation_v1.tex` (`arXiv:2603.17477v1`). For each item, we cite the compiled LaTeX location, summarize the algebraic or spectral mechanism, provide a compiling counterexample under standard Lean axioms on canonical carriers satisfying the paper's standing assumptions, and prove the sharp repaired theorem.

### 1. Displayed Rational Precession Matrix $A$ and Determinant $S$ (`draft1_simulation_v1.tex:323–329`, `arXiv:2603.17477v1`)

- **Source statement**: For the Crank–Nicolson midpoint discretization (Eq. (6))
  $$\frac{\mathbf{m}_h^{n+1} - \mathbf{m}_h^n}{\Delta t}
    = -\frac{\mathbf{m}_h^{n+1} + \mathbf{m}_h^n}{2} \times \mathbf{a}$$
  of $\mathbf{m}_t = -\mathbf{m} \times \mathbf{a}$ (Eq. (5)) with constant $\mathbf{a} = (a_1, a_2, a_3)^T$ and $\beta = \Delta t / 2$, lines 323–329 write $\mathbf{m}^{n+1} = A \mathbf{m}^n$ with
  $$A = \frac{1}{S}\begin{pmatrix}
    1 + \beta^2 a_1^2 & -2\beta a_3 + \beta^2 a_1 a_2 & 2\beta a_2 + \beta^2 a_1 a_3 \\
    2\beta a_3 + \beta^2 a_1 a_2 & 1 + \beta^2 a_2^2 & -2\beta a_1 + \beta^2 a_2 a_3 \\
    -2\beta a_2 + \beta^2 a_1 a_3 & 2\beta a_1 + \beta^2 a_2 a_3 & 1 + \beta^2 a_3^2
  \end{pmatrix}$$
  and state $S = \det(A) = 1 + \beta^2(a_1^2 + a_2^2 + a_3^2)$ (line 308 also contains a minor typographical $\frac{1}{2}\Delta t\,a_3$ in place of $\frac{1}{2}\Delta t\,a_2$ in entry $(1,3)$ of the right-hand matrix factor).
- **Mathematical explanation**: Writing $S_{\mathbf{a}} \mathbf{v} = -\mathbf{v} \times \mathbf{a} = \mathbf{a} \times \mathbf{v}$, the Crank–Nicolson update satisfies $(I + \beta S_{\mathbf{a}})\mathbf{m}^{n+1} = (I - \beta S_{\mathbf{a}})\mathbf{m}^n$. By Rodrigues' / Cayley's formula, $(I + \beta S_{\mathbf{a}})^{-1}(I - \beta S_{\mathbf{a}})$ equals
  $$\frac{1}{S}\begin{pmatrix}
    1 + \beta^2(a_1^2 - a_2^2 - a_3^2) & -2\beta a_3 + 2\beta^2 a_1 a_2
      & 2\beta a_2 + 2\beta^2 a_1 a_3 \\
    2\beta a_3 + 2\beta^2 a_1 a_2 & 1 + \beta^2(a_2^2 - a_1^2 - a_3^2)
      & -2\beta a_1 + 2\beta^2 a_2 a_3 \\
    -2\beta a_2 + 2\beta^2 a_1 a_3 & 2\beta a_1 + 2\beta^2 a_2 a_3
      & 1 + \beta^2(a_3^2 - a_1^2 - a_2^2)
  \end{pmatrix}.$$
  The displayed formula in lines 323–327 omits $-\beta^2(a_j^2 + a_k^2)$ on the diagonal and omits the factor $2$ on the symmetric off-diagonal $\beta^2 a_i a_j$ terms; moreover $S = 1 + \beta^2(a_1^2 + a_2^2 + a_3^2) = \det(I + \beta S_{\mathbf{a}}) = \det(I - \beta S_{\mathbf{a}})$, whereas the Cayley rotation matrix $A$ satisfies $A^T A = I$ and $\det(A) = 1$.
- **Lean counterexample & repair**: `Papers.arxiv_2603_17477.paperDisplayedPrecessionMatrix_counterexample` (`CayleyAndSpectral.lean`) evaluates `paperDisplayedPrecessionMatrix` at $\mathbf{a} = (1, 0, 0)^T$, $\Delta t = 2$ ($\beta = 1$), and $\mathbf{m}^n = (0, 1, 0)^T$ ($\|\mathbf{m}^n\|_2 = 1$), obtaining $\|\mathbf{m}_{\mathrm{bad}}\|_2^2 = 5/4 \neq 1$, refuting both norm conservation and `IsCNPrecessionStep`, while $\det(A) = 1 \neq 2 = S$. The sharp repaired matrix and identities are proved in `Papers.arxiv_2603_17477.cayleyPrecessionMatrix`, `one_add_crossSkewMatrix_mul_cayleyPrecessionMatrix`, `cayleyPrecessionMatrix_eq_inv_mul`, `cayleyPrecessionMatrix_transpose_mul_self`, `det_one_add_crossSkewMatrix`, `det_cayleyPrecessionMatrix`, and `isCNPrecessionStep_iff_cayley`.

### 2. Mesh-Independent One-Step Discrete-$L^2$ Error Inequality for Trapezoidal Crank–Nicolson (`draft1_simulation_v1.tex:793`, `arXiv:2603.17477v1`)

- **Source statement**: In Section 3, Remark 2 (lines 781–799, analyzing Eq. (15) at line 634; Eq. (14) at line 630 also omits the minus sign present in Eq. (15), and line 789 writes $+\boldsymbol{\tau}^n$ rather than $-\boldsymbol{\tau}^n$ relative to line 784), taking the discrete $L^2$ inner product of the trapezoidal error equation with $\mathbf{e}^{n+1}$ is stated on line 793 to yield
  $$\|\mathbf{e}^{n+1}\|_{L^2}^2 \le \|\mathbf{e}^n\|_{L^2}^2
    + C \Delta t \bigl(\|\boldsymbol{\tau}^n\|_{L^2}^2 + \|\mathbf{e}^n\|_{L^2}^2\bigr)$$
  with a constant $C$ independent of $\Delta t$ and $h$.
- **Mathematical explanation**: While $\langle \mathbf{e}^{n+1} \times \Delta_h \mathbf{m}(t^{n+1}), \mathbf{e}^{n+1}\rangle = 0$ pointwise, the exchange-error cross terms $\langle \mathbf{m}^{n+1} \times \Delta_h \mathbf{e}^{n+1}, \mathbf{e}^{n+1}\rangle$ and $-\frac{\Delta t}{2}\langle \mathbf{m}^n \times \Delta_h \mathbf{e}^n, \mathbf{e}^{n+1}\rangle$ do not vanish when $\mathbf{m}^n, \mathbf{m}^{n+1}$ vary in space, and the explicit operator $\mathbf{e}^n \mapsto \frac{\Delta t}{2}\mathbf{m}^n \times \Delta_h \mathbf{e}^n$ has discrete $L^2_h$ norm of order $\Theta(\Delta t / h^2)$. Under $\Delta t = 2 h^2$, a single step strictly amplifies $\|\mathbf{e}^0\|_{L^2_h}^2$ by a fixed ratio $> 1$ as $\Delta t, h \to 0$ even when $\boldsymbol{\tau}^0 \equiv \mathbf{0}$.
- **Lean counterexample & repair**: `Papers.arxiv_2603_17477.not_uniform_trapezoidalCN_oneStep_l2_bound` (`CrankNicolsonRemark.lean`) constructs for every $C \in \mathbb{R}$ an integer $N = 4M \ge 4$, $h = 1/N > 0$, $\Delta t = 2h^2 > 0$, the stationary exact state $\mathbf{m}_{\mathrm{ex}} \equiv (0,0,1)^T$ ($\boldsymbol{\tau}^0 \equiv \mathbf{0}$), and a 4-periodic unit-norm field $\mathbf{m}^0$ with exact trapezoidal update $\mathbf{m}^1$ (`IsTrapezoidalCNStep1D N h dt m0 m1`) satisfying $\|\mathbf{e}^0\|_{L^2_h}^2 = 1$ and $\|\mathbf{e}^1\|_{L^2_h}^2 = 67/49 > 1 + C\Delta t(\|\boldsymbol{\tau}^0\|_{L^2_h}^2 + \|\mathbf{e}^0\|_{L^2_h}^2)$. Under $\Delta t \le c_{\mathrm{cfl}} h^2$, `trapezoidalCN_oneStep_l2_bound_of_cfl` (`CrankNicolsonRemark.lean`), `trapezoidalCN_oneStep_h1_bound_of_cfl`, `trapezoidalCN_convergence_h1_l2_of_cfl`, `trapezoidalCN_convergence_l2_zero_init_of_cfl` (`CrankNicolsonConvergence.lean`), and `trapezoidalCN_spinWave_convergence_witness` (`NonlinearExistence.lean`) prove the repaired mesh-dependent $L^2_h$ bound and $h$-independent discrete-$H^1_h$ / $L^2_h$ convergence of order $\mathcal{O}(\Delta t^2 + h^2)$.

### 3. Uniform $(\Delta t, h)$-Independent $L^2$ Bound for $\Delta_h (I - \Delta t\,\Delta_h)^{-1}$ (`draft1_simulation_v1.tex:1072–1084`, `arXiv:2603.17477v1`)

- **Source statement**: In Section 3.3, Lemma 1 (*Boundedness of Elliptic Operator*, lines 1067–1084), after stating $\|(I - \Delta t\,\Delta_h)^{-1} u\|_{L^2} \le C \|u\|_{L^2}$ with $C$ independent of $\Delta t$ and $h$, lines 1072–1075 add: *"Moreover, $\|\Delta_h (I - \Delta t\,\Delta_h)^{-1} u\|_{L^2} \le C \|u\|_{L^2}$."*
- **Mathematical explanation**: Part 1 holds unconditionally with $C = 1$ for every symmetric negative-semidefinite discrete Laplacian $\Delta_h$ and $\Delta t \ge 0$. For the second operator, on an eigenmode $-\Delta_h u = \mu u$ ($\mu \ge 0$), $-\Delta_h (I - \Delta t\,\Delta_h)^{-1} u = \frac{\mu}{1 + \Delta t\,\mu} u$. On 1D and 3D homogeneous Neumann or periodic grids with $h = 1/N$, the top eigenvalue satisfies $\mu_{\max} = \Theta(N^2)$, so even along $\Delta t = h^2$ (Section 4.1, line 1126) the multiplier $\frac{\mu_{\max}}{1 + \Delta t\,\mu_{\max}}$ grows as $\Theta(N^2) \to \infty$ as $N \to \infty$.
- **Lean counterexamples & repair**: `Papers.arxiv_2603_17477.not_uniform_laplacian_helmholtzSolve_bound_neumann1D` and `Papers.arxiv_2603_17477.not_uniform_laplacian_helmholtzSolve_bound_periodic1D` (`EllipticResolvent.lean`) refute any $(\Delta t, h)$-independent $L^2_h$ bound on $\Delta_h (I - \Delta t\,\Delta_h)^{-1}$ along $\Delta t = h^2$ on 1D homogeneous Neumann and periodic grids. Part 1 is proved with sharp constant $C = 1$ in `norm_helmholtzSolveL2_le`, and Part 2 is repaired via `dt_mul_norm_laplacian_helmholtzSolveL2_le` ($\Delta t\,\|\Delta_h (I - \Delta t\,\Delta_h)^{-1} u\|_{L^2_h} \le \|u\|_{L^2_h}$), `norm_laplacian_helmholtzSolveL2_le_div_dt`, `norm_laplacian_helmholtzSolveL2_le_norm_laplacian` ($\|\Delta_h (I - \Delta t\,\Delta_h)^{-1} u\|_{L^2_h} \le \|\Delta_h u\|_{L^2_h}$), and the $\Delta t$-independent spatial-mesh bounds `norm_laplacian_helmholtzSolveL2_neumann1D_le`, `norm_laplacian_helmholtzSolveL2_periodic1D_le`, `norm_laplacian_helmholtzSolveL2_neumann3D_le`, and `norm_laplacian_helmholtzSolveL2_periodic3D_le`.
