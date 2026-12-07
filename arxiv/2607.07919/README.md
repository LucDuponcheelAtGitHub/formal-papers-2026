# Lean 4 Formalization of `arXiv:2607.07919v1` (EVMDOT)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Machine-checked Lean 4 formalization of the mathematical theory, variational derivations,
landscape models, quadrature/regularization objectives, and finite-volume discretization in
*Learning the Energy Landscapes of Dynamical Systems via Energetic Variational Optimal Transport
under Data Quantity--Quality Trade-offs* (`arXiv:2607.07919v1`).

## Formalization Notes

The notes below record four mathematical statement discrepancies and one implicit boundary-condition
convention identified while formalizing Shun Wang, Chun Liu, and Wenrui Hao, *Learning the Energy
Landscapes of Dynamical Systems via Energetic Variational Optimal Transport under Data
Quantity--Quality Trade-offs* (`arXiv:2607.07919v1`, `ws-m3as.tex`). Each discrepancy is paired with
a machine-checked counterexample on genuine Euclidean/discrete carriers and a proved repair in
`Papers.arxiv_2607_07919`.

---

### 1. Factor-of-`2` Normalization in the Dual Hamilton--Jacobi Objective (Eq. (3))

- **Compiled location**: `ws-m3as.tex`, Section 1, Eq. (3),
  lines 87–95 (cf. Appendix A.1).
- **Note**: In Appendix A.1, integrating the Benamou--Brenier
  Lagrangian by parts and completing the square in $u$ yields the dual problem
  $$\sup_{\phi} T \int_{\Omega} \big[\phi(x, T)\rho(x, T) - \phi(x, 0)\rho(x, 0)\big]\,dx
  \quad \text{s.t.} \quad \partial_t \phi + \frac{1}{4}\lvert\nabla\phi\rvert^2 = 0,$$
  whose supremum equals $W_2^2(\rho(\cdot, 0), \rho(\cdot, T))$. Rescaling time $t \mapsto 2t$
  transforms the Hamilton--Jacobi PDE into
  $\partial_t \tilde{\phi} + \frac{1}{2}\lvert\nabla\tilde{\phi}\rvert^2 = 0$, which must be
  evaluated at terminal time $T/2$ (or multiplied by $2T$) to match $W_2^2$. In Section 1
  (Eq. (3), lines 87–95), the paper pairs the unrescaled objective
  $T \int_\Omega [\phi(x, T)\rho(x, T) - \phi(x, 0)\rho(x, 0)]\,dx$ on $[0, T]$ with
  $\partial_t \phi + \frac{1}{2}\lvert\nabla\phi\rvert^2 = 0$; for any subsolution of this equation
  on $[0, T]$, the objective is bounded above by $\frac{1}{2} W_2^2$ rather than $W_2^2$.
- **Counterexample & repair (`Papers/arxiv_2607_07919/BenamouBrenierDuality.lean`)**:
  - `Papers.arxiv_2607_07919.benamouBrenier_printed_hj_half_dual_le_primal` proves the universal
    upper bound
    $T \int_\Omega [\psi(x, T)\rho(x, T) - \psi(x, 0)\rho(x, 0)]\,dx \le \frac{1}{2} T \int_0^T \int_\Omega \rho \Vert u\Vert^2\,dx\,dt$
    when $\partial_t \psi + \frac{1}{2}\Vert\nabla\psi\Vert^2 = 0$.
  - `Papers.arxiv_2607_07919.nonvacuity_translatingBumpDuality` exhibits a compactly supported
    $C^1$ translating unit-mass density on $[-4, 4] \subset \mathbb{R}$ over $[0, 1]$ with primal
    action $W_2^2 = 1$, where $\varphi(x, t) = 2x - t$ ($\partial_t\varphi + \frac{1}{4}\lvert\nabla\varphi\rvert^2 = 0$)
    attains $1$, whereas $\psi(x, t) = x - \frac{1}{2}t$ ($\partial_t\psi + \frac{1}{2}\lvert\nabla\psi\rvert^2 = 0$)
    attains $1/2$.
  - `Papers.arxiv_2607_07919.benamouBrenier_dual_eq_primal_of_hj` proves sharp strong duality
    under $\partial_t\varphi + \frac{1}{4}\Vert\nabla\varphi\Vert^2 = 0$.

---

### 2. Rounded Coordinate of the Upper Well $x_A$ in the Benchmark Potential (Eq. (45))

- **Compiled location**: `ws-m3as.tex`, Section 3.1, Eq. (45),
  lines 315–322.
- **Note**: For the benchmark potential
  $$\psi(x, y) = \Big(\frac{x^2}{2} + \frac{y - 1}{2}\Big)^2 + \frac{((y - 1)^2 - 1)^2}{2},$$
  the text states that the three wells are located at $x_A = (0, 2)^\top$,
  $x_B = (-1, 0)^\top$, and $x_C = (1, 0)^\top$. While $x_B$ and $x_C$ are exact global minima
  ($\psi = 0$), $(0, 2)$ is a rounded approximation: $\nabla\psi(0, 2) = (0, 1/2)^\top \ne 0$ and
  $\psi(0, 2) = 1/4$, so $(0, 2)$ is not a critical point or local minimum. The exact third local
  minimum is $x_A^* = (0, 1 + \sqrt{3}/2)^\top \approx (0, 1.8660)^\top$ with value $\psi(x_A^*) = 7/32 < 1/4$.
- **Counterexample & repair (`Papers/arxiv_2607_07919/BenchmarkPotential.lean`)**:
  - `Papers.arxiv_2607_07919.gradient_benchmarkPotential_nominalA_ne_zero` and
    `Papers.arxiv_2607_07919.not_isLocalMin_benchmarkPotential_nominalA` prove $\nabla\psi(0, 2) \ne 0$
    and $\neg\,\mathrm{IsLocalMin}\,\psi\,(0, 2)$.
  - `Papers.arxiv_2607_07919.isLocalMin_benchmarkPotential_iff` and
    `Papers.arxiv_2607_07919.benchmarkPotential_exactWellA_lt_nominalA` classify all local minima
    of $\psi$ as $\{(0, 1 + \sqrt{3}/2), (-1, 0), (1, 0)\}$ and verify $\psi(0, 1 + \sqrt{3}/2) = 7/32 < 1/4$.

---

### 3. Sign in the Density-Weighted Variance Regularizer (Eq. (49))

- **Compiled location**: `ws-m3as.tex`, Section 3.3, Eq. (49),
  lines 447–455.
- **Note**: Eq. (49) defines
  $\Delta_m = \psi_{nn}(\mathbf{x}; \theta_\psi) - \ln \rho(\mathbf{x}, t_m)$ and penalizes the
  density-weighted variance $\int_\Omega \rho(\mathbf{x}, t_m)(\Delta_m - \mathbb{E}[\Delta_m])^2\,d\mathbf{x}$,
  stating immediately thereafter that minimizing this term encourages
  $\psi_{nn}(\mathbf{x}; \theta_\psi) \approx -\ln \rho(\mathbf{x}, t_m) + \mathrm{const}$ in
  accordance with the stationary Gibbs relation $\psi = -\ln \rho_{ss}$. However, forcing
  $\Delta_m = \psi_{nn} - \ln\rho$ to be constant enforces $\psi_{nn} = +\ln\rho + \mathrm{const}$
  (the opposite sign), whereas the Gibbs relation $\psi_{nn} = -\ln\rho + c$ corresponds to
  zero variance of $\Delta_m^{\mathrm{Gibbs}} = \psi_{nn} + \ln\rho$. At $\psi = -\ln\rho + c$,
  $\Delta_m = -2\ln\rho + c$ has strictly positive variance whenever $\rho$ is non-constant.
- **Counterexample & repair (`Papers/arxiv_2607_07919/QuadratureAndRegularization.lean`)**:
  - `Papers.arxiv_2607_07919.gibbsRegularizationTerm_neg_log_add_const` proves that the Gibbs
    regularizer using $\psi + \ln\rho$ vanishes identically at $\psi(\mathbf{x}) = -\ln\rho(\mathbf{x}) + c$.
  - `Papers.arxiv_2607_07919.printedRegularizationTerm_neg_log_add_const` and
    `Papers.arxiv_2607_07919.printedRegularizationTerm_witnessPositiveDensity2D_pos` prove that
    the printed regularizer Eq. (49) equals $4\,\mathrm{Var}_\rho(\ln\rho)$ at
    $\psi = -\ln\rho + c$ and is strictly positive for the smooth normalized positive density
    $\rho(x_1, x_2) = 1/2 + x_1$ on $[0, 1]^2$.

---

### 4. Separate-Minimum vs. Combined Advection--Diffusion CFL Condition (Algorithm 2)

- **Compiled location**: `ws-m3as.tex`, Appendix A.5,
  Algorithm 2, line 626 (cf. line 617).
- **Note**: Algorithm 2 (line 626) states the explicit
  forward-Euler stability condition
  $$\Delta t \le \min\!\Big(\frac{h}{\max_x \Vert a(x)\Vert_1},\ \frac{h^2}{d\,\sigma^2}\Big),$$
  which bounds the convective and diffusive Courant numbers separately by $1$ rather than bounding
  their sum by $1$. When both convection and diffusion act simultaneously on a cell, the center
  diagonal weight in the explicit update can become negative even when both individual bounds hold.
- **Counterexample & repair (`Papers/arxiv_2607_07919/FiniteVolumeStability.lean`)**:
  - `Papers.arxiv_2607_07919.erratum_printedCFL_not_nonneg_preserving` constructs a smooth
    zero-normal-flux drift $a(x, y) = (\sin(\pi x / 2), 0)$ ($\max \Vert a\Vert_1 = 1$) on
    $\Omega = [0, 2]^2$ with $N = (2, 2)$, $h = 1$, $\sigma = \sqrt{1/2}$, and $\Delta t = 1$
    (satisfying $\Delta t \le \min(1/1, 1/(2 \cdot 1/2)) = 1$), and proves that a nonnegative
    unit-mass initial density evolves in one step to $-\sin(3\pi/4) = -\sqrt{2}/2 < 0$ at the
    interior node $(1, 1)$.
  - `Papers.arxiv_2607_07919.fvmStep_nonneg_of_combinedCFL`,
    `Papers.arxiv_2607_07919.fvmStep_iterate_prob_preserved`, and
    `Papers.arxiv_2607_07919.l1_contractivity_fvmStep_iterate` prove that the combined CFL
    condition
    $$\frac{\Delta t}{h}\sum_{k=0}^{d-1}\big(a_{k,+}^{\mathrm{out}} + a_{k,-}^{\mathrm{out}}\big)
    + \frac{d\,\sigma^2\,\Delta t}{h^2} \le 1$$
    guarantees nonnegativity preservation, probability conservation, and discrete
    $\ell^1$-contractivity across arbitrary time steps. For general spatially varying drift with
    $\Vert a(x)\Vert_1 \le M_1$, this is implied by
    $(2 d M_1 / h + d \sigma^2 / h^2)\Delta t \le 1$
    (`Papers.arxiv_2607_07919.combinedCFLCondition_of_euclidL1Norm_le`), whereas for spatially
    constant drift the sharper bound
    $(\Delta t / h) M_1 + d \sigma^2 \Delta t / h^2 \le 1$ suffices
    (`Papers.arxiv_2607_07919.combinedCFLCondition_constDrift_of_euclidL1Norm_le`).

---

### 5. Normal Boundary Drift in Ghost-Cell Reflection vs. Zero-Flux Equivalence (Appendix A.5)

- **Compiled location**: `ws-m3as.tex`, Appendix A.5, Algorithm 2 and *No-flux boundary discretization*.
- **Note**: Appendix A.5 states that assigning ghost nodes by even reflection
  ($\rho_{\mathrm{ghost}}^n = \rho_{\mathrm{adjacent\ interior}}^n$) is equivalent to setting
  all boundary-face numerical fluxes to zero. While even ghost reflection automatically zeroes the
  normal diffusive flux and recovers the homogeneous Neumann Laplacian stencil
  (`Papers.arxiv_2607_07919.centralDiffLaplacian_evenGhostExtend_left_boundary`), the Donor-Cell
  upwind convective flux across an exterior boundary face vanishes under even reflection if and
  only if the normal drift component on that boundary face vanishes.
- **Formalization (`Papers/arxiv_2607_07919/FiniteVolumeScheme.lean`)**:
  - `Papers.arxiv_2607_07919.fvmStep_eq_fvmGhostStep_of_zeroNormalBoundaryDrift` formalizes the
    exact equivalence between the zero total boundary-face flux update (`fvmStep`) and the even
    ghost-cell reflection update (`fvmGhostStep`) under the explicit vanishing normal boundary
    drift hypothesis `Papers.arxiv_2607_07919.HasZeroNormalBoundaryDrift`.

## Source & Attribution

- **Title**: *Learning the Energy Landscapes of Dynamical Systems via Energetic Variational Optimal Transport under Data Quantity--Quality Trade-offs*
- **Author(s)**: Shun Wang, Chun Liu, Wenrui Hao
- **Copyright**: Copyright © 2026 Shun Wang, Chun Liu, Wenrui Hao (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2607.07919 (`arXiv:2607.07919v1`); arXiv math.DS (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Namespace**: All declarations are isolated inside `namespace Papers.arxiv_2607_07919` and
  re-exported by `Papers/arxiv_2607_07919.lean`.
- **Canonical carriers**: Built directly on `EuclideanSpace ℝ (Fin d)`, `Matrix (Fin d) (Fin d) ℝ`,
  `MeasureTheory.volume`, `gradient`, `fderiv`, `ContDiff` (`Mathlib`), optimal transport /
  Brenier theory (`TauCeti.MeasureTheory.OptimalTransport.*`), and composite trapezoidal rules
  (`PaperLib.NumericalAnalysis.Approximation.Trapezoidal`).
- **Scope boundary**: Neural-network optimization trajectories on synthetic and ADNI datasets
  (empirical training curves and figures) are outside theorem-proving scope; all mathematical
  equations, variational principles, landscape models, quadrature/regularization formulas, and
  finite-volume discretization/stability theorems in the paper are formalized.

## Module Map

| Module | Paper Section | Summary of Formalized Content |
|:--- |:--- |:--- |
| `Papers/arxiv_2607_07919.lean` | Umbrella | Public export of all 11 formalization modules |
| `Papers/arxiv_2607_07919/EuclideanBox.lean` | Sections 2.1–2.3 | Axis-aligned boxes `∏ [a_j, b_j]`, Euclidean divergence/Laplacian, multidimensional divergence & integration by parts |
| `Papers/arxiv_2607_07919/FlowMap.lean` | Sections 1 & 2.1 | CNF instantaneous log-density ODE, Lagrangian flow map, deformation gradient `F = ∂x/∂X`, Euler/Liouville identities, integral & pointwise mass conservation |
| `Papers/arxiv_2607_07919/BenamouBrenierDuality.lean` | Section 1 & Appendix A.1 | Static Monge (Eq. (1)), Brenier theorem (Theorem A.1), linear displacement interpolation (Eq. (2)), Lagrangian completion of square, weak/strong duality, Hamilton--Jacobi time rescaling & Eq. (3) factor-of-2 analysis |
| `Papers/arxiv_2607_07919/EnergeticVariational.lean` | Section 2.2 | Action and Darcy dissipation functionals, LAP & MDP Gâteaux variations, force balance `u = ∇φ`, quadratic Hamiltonian, Hamilton--Jacobi equation |
| `Papers/arxiv_2607_07919/HelmholtzFreeEnergy.lean` | Section 2.2 | Barotropic Helmholtz free energy variation (Eq. (29)), thermodynamic pressure `P(r) = ω'(r)r - ω(r)`, Boltzmann entropy `ω(r) = λ r ln r`, heat equation recovery |
| `Papers/arxiv_2607_07919/FokkerPlanckVariational.lean` | Section 2.3 & Sections 3.1–3.2 | Fokker--Planck PDE (Eq. (30)), fluctuation--dissipation drift, velocity law (Eq. (34)), thermodynamic energy-dissipation law (Eq. (36)), continuous trajectory loss, multi-trajectory potential identifiability |
| `Papers/arxiv_2607_07919/QuadratureAndRegularization.lean` | Section 2.3, Section 3.3, Appendices A.3–A.4 | Tensor-product composite trapezoidal rule (Eq. (39)), discrete EVMDOT loss (Eq. (41), Eq. (43)), Algorithm 1 gradient step, GeLU activation, 2D Gaussian KDE (Eq. (48)), variance regularizer (Eq. (49)) sign analysis |
| `Papers/arxiv_2607_07919/BenchmarkPotential.lean` | Sections 3.1 & 3.2 | Three-well benchmark potential (Eq. (45)), exact local-minima classification `(0, 1 + √3/2)` vs. nominal `(0, 2)`, Waddington potential `ψ = -ln ρ_ss` |
| `Papers/arxiv_2607_07919/GeneMotifs.lean` | Section 3.2, Discussion & Table 1 | Two-gene positive-feedback motif (Eq. (46), three attractors, non-gradient curl flux), three-gene regulatory motif (Eq. (47), Table 1), reduced projection potential |
| `Papers/arxiv_2607_07919/FiniteVolumeScheme.lean` | Appendix A.5 (Algorithm 2) | Uniform Cartesian grid, Donor-Cell upwind flux, 2D 5-point & 3D 7-point Laplacians, ghost reflection and zero-flux boundary step (Appendix A.5), exact discrete mass conservation |
| `Papers/arxiv_2607_07919/FiniteVolumeStability.lean` | Appendix A.5 (Algorithm 2) | Counterexample to separate-minimum CFL positivity, combined advection-diffusion CFL positivity preservation, probability-simplex invariance, and discrete `ℓ¹`-contractivity |

## Formalization Context

Four statement discrepancies and one boundary-condition clarification in `arXiv:2607.07919v1` are
documented with compiling counterexamples and proved theorems in `## Formalization Notes`:

1. **Dual Hamilton--Jacobi normalization (Eq. (3), Section 1)**: Pairing
   $\partial_t \phi + \frac{1}{2}\lvert\nabla\phi\rvert^2 = 0$ on $[0, T]$ with the unrescaled
   objective $T \int_\Omega [\phi(x, T)\rho(x, T) - \phi(x, 0)\rho(x, 0)]\,dx$ yields
   $\frac{1}{2} W_2^2$ rather than $W_2^2$ (whereas $\partial_t \phi + \frac{1}{4}\lvert\nabla\phi\rvert^2 = 0$
   from Appendix A.1 gives $W_2^2$).
2. **Upper well coordinate (Eq. (45), Section 3.1)**: $(0, 2)^\top$ is a rounded value
   where $\nabla\psi(0, 2) = (0, 1/2)^\top \ne 0$; the exact third local minimum is
   $(0, 1 + \sqrt{3}/2)^\top$ with $\psi = 7/32 < 1/4$.
3. **Regularizer sign (Eq. (49), Section 3.3)**: Penalizing the variance of
   $\Delta_m = \psi_{nn} - \ln\rho$ enforces $\psi_{nn} \approx +\ln\rho + \mathrm{const}$ rather
   than the stationary Gibbs relation $\psi = -\ln\rho + \mathrm{const}$ (which corresponds to
   $\psi_{nn} + \ln\rho$).
4. **Explicit Euler CFL condition (Algorithm 2, Appendix A.5)**: The separate-minimum
   bound $\Delta t \le \min(h / \max_x \Vert a(x)\Vert_1,\, h^2 / (d\sigma^2))$ can produce
   negative densities when convection and diffusion act simultaneously; the combined bound
   $(\Delta t / h)\sum_k (a_{k,+}^{\mathrm{out}} + a_{k,-}^{\mathrm{out}}) + d\sigma^2\Delta t / h^2 \le 1$
   guarantees nonnegativity and $\ell^1$-contractivity.
5. **Ghost-cell reflection vs. zero total boundary flux (Appendix A.5)**: Equivalence between even
   ghost-cell reflection (`fvmGhostStep`) and zero total boundary-face flux (`fvmStep`) requires
   vanishing normal boundary drift (`HasZeroNormalBoundaryDrift`).
