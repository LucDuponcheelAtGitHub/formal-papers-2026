# Formalization of arXiv:2601.11308 — *A Recovery-Based Error Indicator for Finite Difference Methods*

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

- **Paper**: Ferhat Sindy, Annalisa Buffa, and Marco Picasso, *A Recovery-Based Error Indicator for Finite Difference Methods* ([arXiv:2601.11308](https://arxiv.org/abs/2601.11308), DOI `10.1007/s10915-026-03514-2`, *Journal of Scientific Computing*)
- **Compiled source**: `ex_article.tex` (with `ex_shared.tex` and `Fig1.tex`–`Fig3.tex`)
- **Root module**: `Papers/arxiv_2601_11308.lean` (`Papers.arxiv_2601_11308`)
- **Paper-independent finite-element prerequisites (`PaperLib`)**:
  - `PaperLib.NumericalAnalysis.FiniteElement.GradientRecovery.TensorLagrange`
  - `PaperLib.NumericalAnalysis.FiniteElement.GradientRecovery.LeastSquares`
  - `PaperLib.NumericalAnalysis.FiniteElement.GradientRecovery.InterpolationError`
  - `PaperLib.NumericalAnalysis.FiniteElement.GradientRecovery.ErrorIndicator`
  - `PaperLib.NumericalAnalysis.FiniteElement.GradientRecovery.CartesianPPR`
  - `PaperLib.NumericalAnalysis.FiniteElement.GradientRecovery.PatchBoundedness`
  - `PaperLib.NumericalAnalysis.FiniteElement.GradientRecovery.SmoothConsistency`
  - `PaperLib.NumericalAnalysis.FiniteElement.GradientRecovery.RecoveryConsistency`
- **Axioms & scope**: Every formalized declaration is proved unconditionally (zero unproved hypotheses, open conjectures, or `megatheorem`s) under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`). Formalizes the analytical Section 2 PPR definitions and theorems on Cartesian $\mathbb{Q}_r$ meshes (Figure 2, plus abstract algebraic DLSPA for finite-dimensional subspaces in `LeastSquares.lean`), Subsection 3.1 Poisson BVP, `N^2 × N^2` linear system `A^{(2)}` (`r = 1`), `H^1` convergence bounds and recovery indicators, Subsection 3.2 2D wave IBVP and non-natural / RMS natural norms and indicators, the Subsection 4.1 fourth-order interior stencil consistency, broken subdomain PPR consistency for discontinuous coefficients, and exact Section 4 PDE/benchmark witnesses. **Explicitly outside formal scope**: (a) concrete simplicial $\mathbb{P}_r$ meshes (Figure 1), (b) the $r = 3$ linear system $A^{(4)}$ and unspecified one-sided boundary stencils (Subsection 4.1), (c) weak or interface-transmission PDE solution predicates for the discontinuous-coefficient benchmarks (§4.1 Example 3 and §4.2 Example 1), (d) 3D ($d = 4$) FD reconstruction, convergence, RMS, and PPR theorems beyond `IsWaveSolution3D`, `waveStandingSol3D`, and `waveGaussianPulse3D`, and (e) finite-precision numerical simulation tables and plots (`Table1.pdf`, `Table2.pdf`, `Table3.pdf`, `Table4.pdf`, `Table6.pdf`, `Table9.pdf`, `Table12.pdf`, `Table15.pdf`, `Fig4.pdf`–`Fig8.pdf`, `Fig9.png`–`Fig14.png`).

## Formalization Notes

The notes below record statement clarifications and normalization conventions encountered while formalizing **Ferhat Sindy, Annalisa Buffa, and Marco Picasso**, *"A Recovery-Based Error Indicator for Finite Difference Methods"* (`arXiv:2601.11308`, https://arxiv.org/abs/2601.11308, DOI: https://doi.org/10.1007/s10915-026-03514-2; compiled source `ex_article.tex`) in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

All accompanying counterexamples and amended statements are proved on canonical Euclidean and Hilbert–Sobolev spaces in [`Papers/arxiv_2601_11308/Errata.lean`](Papers/arxiv_2601_11308/Errata.lean), [`Papers/arxiv_2601_11308/PoissonProblem.lean`](Papers/arxiv_2601_11308/PoissonProblem.lean), [`Papers/arxiv_2601_11308/WaveProblem.lean`](Papers/arxiv_2601_11308/WaveProblem.lean), and [`Papers/arxiv_2601_11308/RecoveryIndicator.lean`](Papers/arxiv_2601_11308/RecoveryIndicator.lean).

---

### 1. Boundary Nodal Accuracy in the 2D Poisson Convergence Bound (Proposition 3.1)

- **Compiled statement**: In Subsection 3.1 (Proposition 3.1 and its proof), the finite difference nodal accuracy hypothesis is written over interior grid indices only:
  $$\max_{1 \le i, j \le N} \bigl|u_{ij} - u(x_{1,i}, x_{2,j})\bigr| \le C_1 \left(\frac{1}{N + 1}\right)^{r + 1},$$
  whereas the interpolated reconstruction $u_h(x_1, x_2) = \sum_{i = 0}^{N + 1} \sum_{j = 0}^{N + 1} u_{ij} \phi_i(x_1) \phi_j(x_2)$ sums over all grid indices $0 \le i, j \le N + 1$, including boundary nodes where Dirichlet data $u = g$ on $\partial\Omega$ are imposed (equation (3.1)).
- **Counterexample without boundary control**: On $\Omega = (0, 1)^2$ with exact harmonic solution $u \equiv 0$ ($-\Delta u = 0$, $u|_{\partial\Omega} = 0$) and degree $r = 1$, setting $u_{ij} = 0$ at all interior nodes $1 \le i, j \le N$ and $u_{0, j} = 1$ along the left boundary $i = 0$ satisfies $\max_{1 \le i, j \le N} |u_{ij} - u(x_{1,i}, x_{2,j})| = 0 \le C_1 (N + 1)^{-2}$ for every $N$, while
  $$\|\nabla(u - u_h)\|_{L^2((0, 1)^2)} = \sqrt{N + 1} \xrightarrow[N \to \infty]{} +\infty,$$
  exceeding $C h^1 = C / (N + 1)$ for every constant $C > 0$ (`Papers.arxiv_2601_11308.gradientErrorNorm_leftBoundaryWkp2D`, `Papers.arxiv_2601_11308.poisson_interior_only_nodal_accuracy_counterexample`).
- **Formalized hypothesis**: Extending the nodal accuracy bound to $0 \le i, j \le N + 1$—or equivalently enforcing the exact Dirichlet boundary condition $u_{ij} = g(x_{1,i}, x_{2,j})$ at boundary indices $i \in \{0, N + 1\}$ or $j \in \{0, N + 1\}$ together with the interior $(r + 1)$-st order bound—yields the $O(h^r)$ gradient convergence estimate (`Papers.arxiv_2601_11308.poisson_convergence_bounds`, `Papers.arxiv_2601_11308.poisson_convergence_bounds_of_dirichlet_bc`, `Papers.arxiv_2601_11308.poisson_discrete_perturbation_of_full_grid_accuracy`).

---

### 2. Space-Time Aspect-Ratio Coupling in the Wave Convergence Bound (Proposition 3.2)

- **Compiled statement**: In Subsection 3.2 (Proposition 3.2), given arbitrary positive integers $N_x, N_t$ with $r \mid (N_x + 1)$ and $r \mid (N_t + 1)$ and space-time mesh parameter
  $$h = \max\left\{\frac{r}{N_x + 1},\, \frac{r T}{N_t + 1}\right\},$$
  the proposition states $|||u - u_h||| \le C h^r$ with $C > 0$ independent of $h$, referring to the inverse-inequality argument of Proposition 3.1.
- **Counterexample under uncoupled space-time refinement**: On anisotropic space-time cuboids $Q_{ij}^n$ of side lengths $h_x = r / (N_x + 1)$ and $h_t = r T / (N_t + 1)$, the $H^1$–$L^2$ inverse inequality scales with $(\min\{h_x, h_t\})^{-1}$ rather than $h^{-1} = (\max\{h_x, h_t\})^{-1}$. On $\Omega = (0, 1)^2 \times (0, 1)$ ($T = 1$, $r = 1$) with exact wave solution $u \equiv 0$, fixing $N_x$ and letting $N_t \to \infty$ keeps $h = 1 / (N_x + 1)$ constant while the alternating nodal perturbation $u_{ij}^n = (N_x + 1)^{-2}$ for odd $n$ (and $0$ for even $n$) satisfies the second-order finite difference bound $|u_{ij}^n - u(x_{1,i}, x_{2,j}, t^n)| \le (N_x + 1)^{-2} + (N_t + 1)^{-2}$ across all $0 \le i, j \le N_x + 1$ and $0 \le n \le N_t + 1$, yet
  $$|||u - u_h||| = \frac{N_t + 1}{(N_x + 1)^2} \xrightarrow[N_t \to \infty]{} +\infty$$
  (`Papers.arxiv_2601_11308.gradientErrorNorm_waveAlternatingWkp`, `Papers.arxiv_2601_11308.wave_inverse_ineq_without_aspect_ratio_counterexample`, `Papers.arxiv_2601_11308.wave_uncoupled_refinement_counterexample`).
- **Formalized hypothesis**: Imposing a uniform space-time aspect-ratio bound $h \le \gamma \min\{r / (N_x + 1),\, r T / (N_t + 1)\}$ ($\gamma \ge 1$, matching the fixed CFL refinement regime used in Subsection 4.2) together with uniform nodal accuracy across all time levels $0 \le n \le N_t + 1$ yields $|||u - u_h||| \le C h^r$ (`Papers.arxiv_2601_11308.wave_convergence_bounds`).

---

### 3. Denominator Factor $12$ in the Fourth-Order 2D Laplacian Stencil (Subsection 4.1)

- **Compiled display**: In Subsection 4.1, the centered fourth-order five-point discretization of $-\Delta u(x_{1,i}, x_{2,j})$ for $1 < i, j < N$ is printed as
  $$\frac{u_{(i-2)j} - 16 u_{(i-1)j} + 30 u_{ij} - 16 u_{(i+1)j} + u_{(i+2)j}}{\left(\frac{1}{N + 1}\right)^2} + \frac{u_{i(j-2)} - 16 u_{i(j-1)} + 30 u_{ij} - 16 u_{i(j+1)} + u_{i(j+2)}}{\left(\frac{1}{N + 1}\right)^2},$$
  omitting the factor $12$ in both denominators.
- **Verification on a quadratic polynomial**: For the smooth function $u(x_1, x_2) = x_1^2$, $-\Delta u \equiv -2$, whereas the displayed formula without the factor $12$ evaluates identically to $-24 \ne -2$ at every interior grid point $1 < i, j < N$ for every $N \ge 4$ (`Papers.arxiv_2601_11308.printedFourthOrderNegLaplacian2D_quadTestFun2D`, `Papers.arxiv_2601_11308.poissonStencil_uncorrected_sq_coord_ne`).
- **Formalized stencil**: Restoring $12 \left(\frac{1}{N + 1}\right)^2$ in both denominators reproduces $-\Delta(x_1^2) = -2$ identically and achieves fourth-order truncation error $O((N + 1)^{-4})$ on $C^6$ functions (`Papers.arxiv_2601_11308.poissonFourthOrderStencil_sq_coord`, `Papers.arxiv_2601_11308.poissonFourthOrderStencil_consistency_c6`, `Papers.arxiv_2601_11308.correctedFourthOrderNegLaplacian2D_consistency`).

---

### 4. Seminorm and Domain-Volume Dependence in Consistency (Equation (2.3))

- **Compiled statement**: In equation (2.3), the quantifier order is written as *"there exists $C > 0$ such that, for all $h > 0$ and $u \in W_\infty^{r+2}(\Omega)$, $\|\nabla u - \mathrm{G}_h I_h^r u\|_{L^2(\Omega)} \le C h^{r+1}$"*, leaving implicit the dependence of the prefactor on $|u|_{W_\infty^{r+2}(\Omega)}$ (and $|\Omega|^{1/2}$).
- **Counterexample for uniform-in-$u$ constant**: On $\Omega = (0, 1)^2$ with degree $r \ge 1$ and any Cartesian mesh $M$, scaling the smooth polynomial $u_\lambda(x) = \lambda x_1^{r+2} \in W_\infty^{r+2}(\Omega)$ gives $\nabla u_\lambda - \mathrm{G}_{\mathrm{nodal}} I_h^r u_\lambda \ne 0$ for every linear nodal recovery operator $\mathrm{G}_{\mathrm{nodal}}$, so letting $\lambda \to +\infty$ exceeds any fixed bound $C h^{r+1}$ (`Papers.arxiv_2601_11308.consistency_constant_not_uniform_in_u_counterexample`).
- **Formalized bound**: Isolating the geometric constant $C = C(d, r, \gamma) > 0$ explicitly yields $\|\nabla u - \mathrm{G}_h(I_h^r u)\|_{L^2(\Omega)} \le C |\Omega|^{1/2} h^{r+1} \|D^{r+2} u\|_{L^\infty(\Omega)}$ (and the companion $H^{r+2}(\Omega)$ estimate for $d < 2(r + 2)$; `FiniteElement.exists_cartesianPPR_wkpTop_consistency_const`, `Papers.arxiv_2601_11308.paperPPR_consistency_wkpTop`, `Papers.arxiv_2601_11308.paperPPR_consistency_h_sobolev`). On any bounded open hyperrectangle $\Omega = \prod_{k=1}^d (a_k, b_k)$ (Section 2), every Cartesian partition satisfies $h \le \max_k (b_k - a_k)$ automatically (`Papers.arxiv_2601_11308.cartesianMeshSize_le_boxMeshSize`).

## Source & Attribution

- **Title**: *A Recovery-Based Error Indicator for Finite Difference Methods*
- **Author(s)**: Ferhat Sindy, Annalisa Buffa, Marco Picasso
- **Copyright**: Copyright © 2026 Ferhat Sindy, Annalisa Buffa, Marco Picasso (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2601.11308 (`arXiv:2601.11308v1`); DOI: https://doi.org/10.1007/s10915-026-03514-2; *Journal of Scientific Computing*
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Overview

1. **Cartesian Finite-Element & PPR Gradient Recovery Foundations (`PaperLib/NumericalAnalysis/FiniteElement/GradientRecovery/`)**:
   - Tensor-product $\mathbb{Q}_r$ Lagrange finite-element bases, uniform meshes, and $W^{1,2}$ Sobolev embeddings (`TensorLagrange.lean`).
   - Discrete least-squares polynomial approximation (DLSPA) and $\mathbb{Q}_{r+1}$ preservation on $2^d$-cell vertex patches shifted inward at boundaries (`LeastSquares.lean`, `CartesianPPR.lean`, following Figure 2).
   - Bramble–Hilbert tensor-product $\mathbb{Q}_r$ interpolation error bounds and $H^1$/$L^2$ inverse inequalities (`InterpolationError.lean`), recovery indicators and asymptotic exactness (`ErrorIndicator.lean`), multilinear Cartesian PPR extension across vertex/edge/face/interior nodes (`CartesianPPR.lean`), patchwise $H^1$ stability (`PatchBoundedness.lean`), $C^{r+2}$ consistency (`SmoothConsistency.lean`), and $W^{r+2,\infty}$ / $H^{r+2}$ Sobolev consistency (`RecoveryConsistency.lean`).
2. **Section 2 — Recovery-Based Error Indicator (`RecoveryIndicator.lean`)**:
   - Instantiates the continuous piecewise $\mathbb{Q}_r$ space $\mathcal{V}_h^r$ (`paperFiniteElementSpace`), $2^d$-cell vertex patches $\mathcal{K}_v$ (`paperVertexPatch`), DLSPA optimality (`paperVertexPatchPoly_dlspa`, equation (2.1)), vertex evaluation (`paperPPR_at_vertex_node`), edge convex combination with exact geometric ratio $\beta$ (`paperPPR_at_edge_node`), general multilinear convex combination (`paperPPR_at_general_node_convex_comb`), and local/global indicators (`paperLocalIndicator`, `paperGlobalIndicator`).
   - Proves $\mathbb{Q}_{r+1}$ preservation (`paperPPR_poly_preservation`, equation (2.2)), $W^{r+2,\infty}$ and $H^{r+2}$ consistency (`paperPPR_consistency_wkpTop`, `paperPPR_consistency_h_sobolev`, equation (2.3)), patchwise $H^1$ boundedness (`paperPPR_cell_boundedness`, equation (2.4)), superconvergence from supercloseness (equation (2.5) $\implies$ equation (2.6)), two-sided reliability/efficiency sandwich, asymptotic exactness (equation (2.7) $\implies$ equation (2.8)), and a concrete $r = 2$, $M = (2, 2)$ edge-midpoint non-vacuity witness (`exists_section2_ppr_edge_and_exactness_witness`).
3. **Subsection 3.1 & Subsection 4.1 — 2D Poisson FD Reconstruction, Linear System & Benchmarks (`PoissonProblem.lean`, `PoissonLinearSystem.lean`)**:
   - Formalizes $-\Delta u = f$ on $\Omega = (0, 1)^2$ with Dirichlet boundary data $u = g$ (`IsPoissonSolution`, equation (3.1)), uniform FD grid points and coarse $Q_{ij}$ partition (Figure 3), tensor-product $\mathbb{Q}_r$ reconstruction `poissonFDInterp`, Proposition 3.1 (`poisson_convergence_bounds`, `poisson_convergence_bounds_of_dirichlet_bc`), Poisson local/global indicators (equations (3.5)–(3.6)), two-sided sandwich, and asymptotic exactness.
   - Formalizes the column-major $N^2 \times N^2$ FD linear system $A^{(r+1)}\mathbf{u} = \mathbf{f} + \mathbf{b}$ (equation (3.2)), the second-order 5-point matrix $A^{(2)}$ (`poissonSecondOrderMatrix`), symmetry, strict positive definiteness, invertibility, discrete comparison and maximum principles, second-order $O(\Delta x^2)$ / $O(h^2)$ nodal convergence (`poisson_secondOrder_nodal_convergence`, proving equation (3.3) for $r = 1$), unconditional $O(h)$ $H^1$ convergence (`poisson_secondOrder_sol_h1_convergence`), the centered fourth-order interior 2D stencil (`poissonFourthOrderStencil_consistency_c6`), and §4.1 benchmark formulas (`poissonEx1Sol`, `poissonEx2Sol`, `poissonEx3Coeff`).
4. **Subsection 3.2 & Subsection 4.2 — 2D/3D Wave IBVP, Non-Natural & RMS Norms, and Benchmarks (`WaveProblem.lean`, `WaveIndicators.lean`)**:
   - Formalizes the 2D space-time wave IBVP on $\Omega = (0, 1)^2 \times (0, T)$ (equation (3.7), `IsWaveSolution`), exact standing wave `waveStandingSol`, coarse space-time cuboids $Q_{ij}^n$, and Proposition 3.2 (`wave_convergence_bounds`, `wave_convergence_bounds_of_cfl`) in the non-natural space-time $H^1$ norm `waveNonNaturalNorm` (equation (3.9)).
   - Formalizes non-natural spatial/temporal indicators (equations (3.10)–(3.11)), the final-slab RMS operator `rmsFinalSlab`, instantaneous and RMS natural norms (equation (3.12)), RMS local/global indicators (equations (3.13)–(3.14)), two-sided error sandwiches, 2D heterogeneous Gaussian-pulse benchmarks (`waveGaussianPulse2D`, `waveHeterogeneousModulus`, `waveHeterogeneousSpeed`), the 3D ($d = 4$) acoustic wave IBVP (`IsWaveSolution3D`, `waveStandingSol3D`, `waveGaussianPulse3D`), and the joint wave witness `exists_wave_convergence_and_indicator_witness`.
5. **Broken Subdomain PPR & Concrete PDE Recovery Witnesses (`SubdomainRecovery.lean`, `RecoveryWitnesses.lean`)**:
   - Formalizes broken subdomain PPR (`subdomainCartesianPPR`, `subdomainCartesianPPRToLp`) preserving flux jumps across material interfaces, proving exact $L^2(\Omega)$ squared-error additivity and $O(h^{r+1})$ $W^{r+2,\infty}$ consistency on the four checkerboard quadrants of Poisson Example 3 (`poissonEx3BrokenPPR`) and the two heterogeneous halves of Wave Example 1 (`waveHetBrokenPPR`).
   - Binds `poissonPPR` and `wavePPR` / `wavePPRFun` directly into the Poisson and Wave indicator theorems and establishes concrete non-vacuity and jump-discontinuity witnesses (`exists_poisson_cartesianPPR_witness`, `exists_poissonEx3_brokenPPR_witness`, `exists_wave_cartesianPPR_witness`).

## Source-to-Lean Correspondence

| Paper Item | Lean Module(s) | Key Declarations |
|:--- |:--- |:--- |
| Sec. 2, Fig. 2, Eq. (2.1) | `RecoveryIndicator.lean` | `paperFiniteElementSpace`, `paperVertexPatch`, `paperVertexPatchPoly_dlspa`, `paperPPR_at_vertex_node`, `paperPPR_at_edge_node`, `paperPPR_at_general_node_convex_comb`, `paperLocalIndicator`, `paperGlobalIndicator` |
| Sec. 2.1, Eqs. (2.2)–(2.8) | `RecoveryIndicator.lean` | `paperPPR_poly_preservation`, `paperPPR_consistency_wkpTop`, `paperPPR_consistency_h_sobolev`, `paperPPR_cell_boundedness`, `paperPPR_superconvergence_of_supercloseness_*`, `paperPPR_two_sided_sandwich`, `paperPPR_asymptotic_exactness_of_supercloseness_*` |
| Sec. 3.1, Eq. (3.1), Fig. 3, Prop. 3.1, Eqs. (3.4)–(3.6) | `PoissonProblem.lean` | `IsPoissonSolution`, `poissonGridPoint`, `poissonMeshCell`, `poissonFDInterp`, `poisson_convergence_bounds`, `poisson_convergence_bounds_of_dirichlet_bc`, `poissonLocalIndicator`, `poissonGlobalIndicator`, `poisson_indicator_two_sided_sandwich`, `poisson_indicator_asymptotic_exactness` |
| Sec. 3.1, Eqs. (3.2)–(3.3) | `PoissonLinearSystem.lean` | `poissonInteriorIdxEquiv`, `IsPoissonFDLinearSystem`, `poissonSecondOrderMatrix`, `posDef_poissonSecondOrderMatrix`, `poisson_secondOrder_discrete_max_bound`, `poisson_secondOrder_nodal_convergence`, `poisson_secondOrder_sol_h1_convergence` |
| Sec. 3.2, Eqs. (3.7)–(3.9), Prop. 3.2 | `WaveProblem.lean` | `IsWaveSolution`, `waveStandingSol`, `waveGridPoint`, `waveFDInterp`, `waveNonNaturalNorm`, `wave_convergence_bounds`, `wave_convergence_bounds_of_cfl` |
| Sec. 3.2, Eqs. (3.10)–(3.14) | `WaveIndicators.lean` | `waveLocalIndicatorSpatial`, `waveLocalIndicatorTemporal`, `waveGlobalIndicator`, `rmsFinalSlab`, `waveInstantaneousNaturalNorm`, `waveRMSNaturalNorm`, `waveRMSGlobalIndicator`, `waveRMSGlobalIndicator_two_sided_sandwich`, `waveRMSGlobalIndicator_sq_eq_sum` |
| Sec. 4.1, 4th-order stencil & Exs. 1–3 | `PoissonProblem.lean`, `SubdomainRecovery.lean`, `RecoveryWitnesses.lean` | `poissonFourthOrderStencil_consistency_c6`, `poissonEx1Sol`, `poissonEx2Sol`, `poissonEx3Coeff`, `poissonPPR`, `poissonEx3BrokenPPR_consistency`, `exists_poisson_cartesianPPR_witness`, `exists_poissonEx3_brokenPPR_witness` |
| Sec. 4.2, 2D heterogeneous & 3D homogeneous wave examples | `WaveIndicators.lean`, `SubdomainRecovery.lean`, `RecoveryWitnesses.lean` | `waveGaussianPulse2D`, `waveHeterogeneousModulus`, `waveGaussianPulse3D`, `IsWaveSolution3D`, `waveStandingSol3D`, `wavePPR`, `wavePPRFun`, `waveHetBrokenPPR_consistency`, `exists_wave_cartesianPPR_witness` |
| Statement clarifications & counterexamples | `Errata.lean`, `## Formalization Notes` | `poisson_interior_only_nodal_accuracy_counterexample`, `wave_uncoupled_refinement_counterexample`, `poissonStencil_uncorrected_sq_coord_ne`, `consistency_constant_not_uniform_in_u_counterexample` |

## Formalization Context

Four statement clarifications and normalization conventions (boundary nodal accuracy in Proposition 3.1, space-time aspect-ratio coupling in Proposition 3.2, denominator factor `12` in the Subsection 4.1 fourth-order 2D Laplacian stencil, and seminorm/domain-volume dependence in equation (2.3)) are formalized with compiling Lean 4 counterexamples and amended theorems in `Errata.lean` and summarized in `## Formalization Notes`.

## Module Breakdown

| Module | Lines | Description |
|:--- | ---: |:--- |
| `Papers/arxiv_2601_11308/PoissonProblem.lean` | 1,348 | §3.1 Poisson BVP, FD reconstruction, Prop. 3.1, indicators, 4th-order stencil & §4.1 benchmarks |
| `Papers/arxiv_2601_11308/PoissonLinearSystem.lean` | 1,406 | `N^2 × N^2` Poisson FD linear system, 2nd-order matrix `A^{(2)}`, discrete maximum principle & unconditional `H^1` convergence |
| `Papers/arxiv_2601_11308/WaveProblem.lean` | 1,030 | §3.2 2D wave IBVP, space-time FD reconstruction & Prop. 3.2 |
| `Papers/arxiv_2601_11308/WaveIndicators.lean` | 1,145 | Non-natural & RMS natural norms, wave recovery indicators, 2D heterogeneous & 3D wave benchmarks |
| `Papers/arxiv_2601_11308/RecoveryIndicator.lean` | 1,039 | §2 finite-element space, vertex patches, DLSPA, edge/interior PPR formulas, superconvergence & exactness |
| `Papers/arxiv_2601_11308/SubdomainRecovery.lean` | 1,097 | Broken subdomain PPR for discontinuous coefficients & concrete Poisson/Wave `cartesianPPR` bindings |
| `Papers/arxiv_2601_11308/RecoveryWitnesses.lean` | 703 | Non-vacuity and interface-jump witnesses for `poissonPPR`, `poissonEx3BrokenPPR`, and `wavePPR` |
| `Papers/arxiv_2601_11308/Errata.lean` | 1,173 | Compiling counterexamples and adjusted formulations for source statement clarifications |
| `Papers/arxiv_2601_11308.lean` | 117 | Root export umbrella for `Papers.arxiv_2601_11308` |
| **Total (`Papers/arxiv_2601_11308*`)** | **9,058** | |
| **Total including `PaperLib` `GradientRecovery/*` (8 modules)** | **18,039** | |
