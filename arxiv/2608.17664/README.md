# On Robust Alpha-Damping Viscous Scheme (`arXiv:2608.17664`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *On Robust Alpha-Damping Viscous Scheme*
- **Author(s)**: Hiroaki Nishikawa
- **Copyright**: Copyright © 2026 Hiroaki Nishikawa (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2608.17664 (`arXiv:2608.17664v1`); arXiv math.NA (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This Lean 4 formalization covers the mathematical formulations, asymptotic expansions, Fourier stability analyses, multivariable Hessian jump decompositions, finite-volume consistency theorems, multi-step defect-correction convergence trajectories, and finite-dimensional Jacobian invertibility results of Hiroaki Nishikawa's preprint *On Robust Alpha-Damping Viscous Scheme* (`arXiv:2608.17664`, dated `2026-08-18`; the staged source directory `arXiv:2608.17664` contains the single unversioned preprint snapshot).

- **Section 5 CFD benchmarks and plots**: Section 5 presents 2D compressible Navier–Stokes numerical experiments and iteration-history plots for a laminar flat plate ($M_\infty = 0.15, \mathrm{Re}_\infty = 10^6$, 3,525 nodes) and circular cylinder ($M_\infty = 0.15, \mathrm{Re}_\infty = 20$, 103,686 nodes); all mathematical formulations, weak no-slip isothermal wall boundary states, Sutherland viscosity with arithmetic temperature averaging, FC vs. EM jump-comparison statistics, non-orthogonal 2D mixed-element mesh witnesses (allowing inverted cells), 2D affine exactness, and 2D $\Theta(1/h)$ unreconstructed inconsistency results underlying Section 5 are formalized in [`FiniteVolumeScheme.lean`](Papers/arxiv_2608_17664/FiniteVolumeScheme.lean), [`MixedElementMesh.lean`](Papers/arxiv_2608_17664/MixedElementMesh.lean), and [`SolverConvergence.lean`](Papers/arxiv_2608_17664/SolverConvergence.lean).

## Module Structure and Section Mapping

All declarations live under `namespace Papers.arxiv_2608_17664` across the six Lean 4 modules in [`Papers/arxiv_2608_17664/`](Papers/arxiv_2608_17664/) and compile with zero `sorry`s under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

| Module | Paper Section(s) | Key Formalized Contents |
| :--- | :--- | :--- |
| [`FiniteVolumeScheme.lean`](Papers/arxiv_2608_17664/FiniteVolumeScheme.lean) | Section 2 | Steady conservation PDE (`steadyConservationPDE`, `steadyConservationPDE_neg_vis`), mixed-element unstructured grids (`MeshFace`, `BoundaryFace`, `CellCenteredGrid`), discrete conservation & free-stream preservation (`fvmCellResidual`, `sum_cellVolume_smul_fvmCellResidual`, `fvmCellResidual_constFlux_eq_zero_of_closed`), linear reconstruction and `alphaDampingFaceGrad` ($\alpha = 4/3$ and $\alpha = 1$), `sutherlandViscosity`, and `DefectCorrectionLinearization`. |
| [`MixedElementMesh.lean`](Papers/arxiv_2608_17664/MixedElementMesh.lean) | Sections 2, 5 | Weak no-slip isothermal wall boundary states (`PrimitiveFlowState`, `flatPlateWallTemp`, `flatPlateWallTempNondim`, `weakWallRightState`, `flatPlateWallWitness`), FC vs. EM jump comparison metrics (`jumpDiffAtFace`, `fcLargerCount`, `fcLargerFraction`), concrete 2D mixed-element mesh witness `mixed2DMesh` (`isNonInverted`, `isProperlyOriented`, `isCellClosed`, non-orthogonality, `mixed2DMesh_alphaDamping_eval`), and uniquely solvable two-cell linearization `twoCellDiffusionLinearization`. |
| [`OneDimDiffusionScheme.lean`](Papers/arxiv_2608_17664/OneDimDiffusionScheme.lean) | Section 3 | Uniform 1D grid (`gridStep1D`, `cellCenter1D`), central difference operators (`centralDiffGrad1D`, `centralDiffSecond1D`), linear (`alphaFlux1D`), quadratic (`alphaFluxQuad1D`), and unreconstructed (`alphaFluxUnreconNoGrad1D`, `alphaFluxUnreconWithGrad1D`) schemes, 5-point 4th-order stencil at $\alpha = 4/3$, $\mathcal{O}(h^5)$ leading jump expansions (`linReconJump1D_taylor_isBigO`, `quadReconJump1D_taylor_isBigO`), spatial consistency orders ($\mathcal{O}(h^2)$, $\mathcal{O}(h^4)$ at $\alpha = 4/3$, and non-consistency for $\alpha \ne 1$ unreconstructed), and manufactured solution `uExact1D`. |
| [`OneDimFourierStability.lean`](Papers/arxiv_2608_17664/OneDimFourierStability.lean) | Section 3 | 1D Jacobian operator (`jacobianOp1D`, `IsDefectCorrectionStep1D`), complex operators and eigenfunction identities on `fourierMode1D` and `fourierModeShift1D`, Fourier symbols (`lambdaLHS`, `lambdaRHSLin`, `lambdaRHSQuad`, `lambdaRHSUnreconNoGrad`), amplification factors (`ampLin`, `ampQuad`, `ampUnreconNoGrad`), sharp stability characterizations (`stable_ampLin_iff`, `stable_ampLin_Ioc_iff`, `stable_ampLin_four_thirds_iff`, `stable_ampQuad_iff`, `stable_ampUnreconNoGrad_iff`), $h$-ellipticity (`isHEllipticSymbol_alphaLinearWeights_iff`), parameter benchmarks ($\alpha = 4/3, \alpha_{\mathrm{Jac}} \in \{4/3, 5, 3/5\}$; $\alpha = 0$; $\alpha = 1, \alpha_{\mathrm{Jac}} \in \{2/5, 3/2\}$), and Section 3 formalization-note counterexamples. |
| [`EdgeMidpointAnalysis.lean`](Papers/arxiv_2608_17664/EdgeMidpointAnalysis.lean) | Section 4 | Directional Hessian symmetry (`directionalHessian_comm`), path-Taylor expansion (`linearReconstruction_taylor_error_bound`), multivariable Hessian and gradient-error jump decomposition (`solutionJumpAt_hessian_decomp_bound`), upper bounds (`abs_solutionJumpAt_le`, `abs_solutionJumpAt_quadraticLSQ_le`), Hessian elimination at the edge midpoint (`abs_edgeMidpointJump_le`), symmetric bilinear quadratic cancellation (`solutionJumpAt_quadraticForm_eq`, `edgeMidpointJump_quadraticForm_eq_zero`), geometric distance-sum optimality (`edgeMidpoint_minimizes_dist_sum`), `IsBigO` asymptotics (`solutionJumpAt_linearLSQ_isBigO_sq`, `solutionJumpAt_taylor_isBigO`, `solutionJumpAt_quadraticLSQ_taylor_isBigO`, `edgeMidpointJump_quadraticLSQ_isBigO`), and the sharpness witness `mixed2DMesh_fc_smaller_than_em_witness` ($|\Delta u_{\mathrm{FC}}| = 0 < |\Delta u_{\mathrm{EM}}|$). |
| [`SolverConvergence.lean`](Papers/arxiv_2608_17664/SolverConvergence.lean) | Sections 2, 3, 5 | Universal affine exactness of scalar diffusion FVM residuals (`scalarDiffusionFVMResidual_affine_eq_zero`) for both FC and EM evaluations on closed meshes, $\Theta(1/h)$ divergence of the 2D unreconstructed residual on rescaled mixed-element meshes (`mixed2DMeshScaled_unrecon_res_eq`, `mixed2DMeshScaled_unrecon_blowup`), multi-step 1D defect-correction trajectories (`defectCorrectionIter1D_fourierMode_re`, `oneDim_linear_iter_benchmarks`, `oneDim_quadratic_stabilization_iter`, `oneDim_unreconNoGrad_iter_benchmarks`), and tridiagonal matrix invertibility via the 1D Dirichlet Laplacian (`jacobianMatrix1D`, `isUnit_jacobianMatrix1D`, `oneDimLinearization_step_exists_unique`, `oneDimLinearization_N16_exists_unique`, `oneDimLinearization_step_iff_isDefectCorrectionStep1D`). |

## Formalization Notes

Four mathematical statement discrepancies in Section 3 and two sign/unit convention clarifications in Sections 2 and 5 of the compiled LaTeX source `main.tex` (`arXiv:2608.17664`, dated `2026-08-18`) are documented below alongside compiling Lean 4 counterexamples on canonical carriers satisfying the paper's standing assumptions and the repaired formalized statements (under standard Lean axioms).

---

### 1. Real exponential instead of complex Fourier mode (`main.tex`, Section 3, line 418)

- **Compiled source statement**: Section 3 states: *"To analyze the stability of the implicit defect-correction solver, we consider a Fourier mode, $U_0 \exp( x \beta /h )$, where $U_0$ is an amplitude and $\beta$ is a frequency."*
- **Discrepancy**: The imaginary unit $i$ is omitted in the exponent. On a uniform 1D grid $x_k = (k - 1/2)h$ with spacing $h > 0$, the real exponential mode $U_0 \exp(k\beta)$ (`realExpMode1D U0 β k`) is an eigenfunction of the tridiagonal Jacobian operator `jacobianOp1D` with eigenvalue $2\alpha_{\mathrm{Jac}}(\cosh \beta - 1)/h$ rather than $\lambda_{\mathrm{LHS}} = 2\alpha_{\mathrm{Jac}}(\cos\beta - 1)/h$. At $\beta = \pi$, for any $\alpha_{\mathrm{Jac}} > 0$, $h > 0$, and $U_0 \neq 0$, this real-exponential eigenvalue is strictly positive whereas $\lambda_{\mathrm{LHS}}(\alpha_{\mathrm{Jac}}, h, \pi) < 0$. Using the complex Fourier wave $U_0 \exp(i k \beta)$ (`fourierMode1D`) or cell-center shifted wave $U_0 \exp(i (k - 1/2)\beta)$ (`fourierModeShift1D`) produces the trigonometric Fourier symbols $\lambda_{\mathrm{LHS}}$ and $\lambda_{\mathrm{RHS}}$.
- **Lean counterexample** ([`OneDimFourierStability.lean`](Papers/arxiv_2608_17664/OneDimFourierStability.lean)):
  - `Papers.arxiv_2608_17664.jacobianOp1D_realExpMode`
  - `Papers.arxiv_2608_17664.realExpMode1D_eigenvalue_pos_at_pi`
- **Repaired statements** ([`OneDimFourierStability.lean`](Papers/arxiv_2608_17664/OneDimFourierStability.lean)):
  - `Papers.arxiv_2608_17664.jacobianOp1DC_fourierMode`
  - `Papers.arxiv_2608_17664.fluxDiff1DC_fourierMode`
  - `Papers.arxiv_2608_17664.jacobianOp1DC_fourierModeShift`
  - `Papers.arxiv_2608_17664.fourierMode_update_lin`

---

### 2. Magnitude-only stability condition $|\lambda_{\mathrm{RHS}}| < |\lambda_{\mathrm{LHS}}|$ (`main.tex`, Section 3, line 445)

- **Compiled source statement**: Following $s(\beta) = 1 - \lambda_{\mathrm{RHS}}/\lambda_{\mathrm{LHS}}$ and the stability requirement $\max_{\beta \in [0,\pi]} |s(\beta)| < 1$, Section 3 states: *"It is important to note in Equation (3.6) that if $|\lambda_{RHS}| < |\lambda_{LHS}|$, then the solver is stable."*
- **Discrepancy**: The inequality $|\lambda_{\mathrm{RHS}}| < |\lambda_{\mathrm{LHS}}|$ without sign and nonvanishing conditions does not guarantee $|1 - \lambda_{\mathrm{RHS}}/\lambda_{\mathrm{LHS}}| < 1$:
  1. If $\lambda_{\mathrm{RHS}}$ and $\lambda_{\mathrm{LHS}}$ have opposite signs, $|1 - \lambda_{\mathrm{RHS}}/\lambda_{\mathrm{LHS}}| = 1 + |\lambda_{\mathrm{RHS}}/\lambda_{\mathrm{LHS}}| > 1$.
  2. Even when signs do not conflict, if $\lambda_{\mathrm{RHS}}(\beta) = 0$ while $\lambda_{\mathrm{LHS}}(\beta) \neq 0$, strict inequality $|\lambda_{\mathrm{RHS}}(\beta)| < |\lambda_{\mathrm{LHS}}(\beta)|$ holds yet $s(\beta) = 1$. Specifically, for the zero-damping case $\alpha = 0$ with $\alpha_{\mathrm{Jac}} = 4/3$ and $h = 1$, $|\lambda_{\mathrm{RHS}}^{\mathrm{lin}}(0, 1, \beta)| < |\lambda_{\mathrm{LHS}}(4/3, 1, \beta)|$ holds for every $\beta \in (0, \pi]$, while $s(\pi) = 1$ (consistent with the paper's own observation later in Section 3 that $s_{\max} = 1$ at $\alpha = 0$).
  Adding the hypothesis that $\lambda_{\mathrm{RHS}}$ and $\lambda_{\mathrm{LHS}}$ are nonzero and share the same sign makes $|1 - \lambda_{\mathrm{RHS}}/\lambda_{\mathrm{LHS}}| < 1$ hold.
- **Lean counterexample** ([`OneDimFourierStability.lean`](Papers/arxiv_2608_17664/OneDimFourierStability.lean)):
  - `Papers.arxiv_2608_17664.not_stable_at_alpha_zero_despite_lt`
- **Repaired statements** ([`OneDimFourierStability.lean`](Papers/arxiv_2608_17664/OneDimFourierStability.lean)):
  - `Papers.arxiv_2608_17664.abs_one_sub_div_lt_one_of_same_sign`
  - `Papers.arxiv_2608_17664.stable_ampLin_iff`

---

### 3. Missing factor of $2$ in the denominator of the quadratic-reconstruction Fourier symbol (`main.tex`, Section 3, lines 496–500)

- **Compiled source statement**: For the quadratic reconstruction scheme, Section 3 prints
  $$\lambda_{\mathrm{RHS}} = \frac{\alpha(\sin^2 \beta + 2\cos \beta - 2) - 2\sin^2 \beta}{h}.$$
- **Discrepancy**: With quadratic face reconstruction `alphaFluxQuad1D α h u j = alphaFlux1D (α / 2) h u j`, halving the damping coefficient $\alpha$ leaves the averaged central-gradient term $-\sin^2\beta / h$ unchanged, yielding
  $$\lambda_{\mathrm{RHS}}^{\mathrm{quad}} = \frac{\alpha(\sin^2 \beta + 2\cos \beta - 2) - 2\sin^2 \beta}{2h}.$$
  The printed formula (`lambdaRHSQuadPrinted`) equals $2 \lambda_{\mathrm{RHS}}^{\mathrm{quad}}$. Evaluating `1 - lambdaRHSQuadPrinted / lambdaLHS` at $\alpha = 4/3$, $\alpha_{\mathrm{Jac}} = 3/5$, $h = 1$, and $\beta = \pi$ gives amplification magnitude $11/9 > 1$ (falsely predicting instability), whereas the true symbol `lambdaRHSQuad` satisfies $|\mathrm{ampQuad}(4/3, 3/5, \beta)| \le 2/3 < 1$ on $[0, \pi]$, in agreement with Figure 2(a) and the convergence demonstrated in Figure 2(b).
- **Lean counterexamples** ([`OneDimFourierStability.lean`](Papers/arxiv_2608_17664/OneDimFourierStability.lean)):
  - `Papers.arxiv_2608_17664.lambdaRHSQuadPrinted_eq_two_mul_lambdaRHSQuad`
  - `Papers.arxiv_2608_17664.lambdaRHSQuadPrinted_erratum_witness`
- **Repaired statements** ([`OneDimFourierStability.lean`](Papers/arxiv_2608_17664/OneDimFourierStability.lean)):
  - `Papers.arxiv_2608_17664.fluxDiffQuad1DC_fourierMode`
  - `Papers.arxiv_2608_17664.one_sub_div_lambdaLHS_eq_ampQuad`
  - `Papers.arxiv_2608_17664.stable_ampQuad_iff`
  - `Papers.arxiv_2608_17664.ampQuad_four_thirds_three_fifths_le`

---

### 4. Unreconstructed 1D three-point reduction requires dropping the averaged gradient (`main.tex`, Section 3, line 506)

- **Compiled source statement**: Section 3 states: *"Finally, we consider a case, where the damping term is evaluated from solutions at cell centers, i.e., $u_R-u_L = u_{j+1} - u_j$, in the residual. ... Then, with $\alpha=1$, the residual reduces to the three-point finite-difference scheme for diffusion, $( u_{j+1} - 2 u_j + u_{j-1} )/h^2$."* (giving $|s(\beta)| = |1 - \alpha/\alpha_{\mathrm{Jac}}|$ and stability for $\alpha_{\mathrm{Jac}} > 1/2$).
- **Discrepancy**: Substituting only $u_R - u_L = u_{j+1} - u_j$ into the face flux while retaining the averaged central-difference gradient $((\partial_x u)_j + (\partial_x u)_{j+1})/2$ defines `alphaFluxUnreconWithGrad1D`, whose divided flux difference adds a $2h$-spaced central second difference to $\alpha \cdot (u_{j+1} - 2u_j + u_{j-1})/h^2$. On $u(x) = x^2$ at $\alpha = 1$, this yields $4 \neq 2 = u''(0)$, and its amplification factor at $\alpha = 1$, $\alpha_{\mathrm{Jac}} = 3/5 > 1/2$, $\beta = \pi/3$ equals $-23/12$ (unstable, $|{-23/12}| > 1$). The three-point finite-difference scheme at $\alpha = 1$, $|s(\beta)| = |1 - \alpha/\alpha_{\mathrm{Jac}}|$, and stability condition $\alpha_{\mathrm{Jac}} > \alpha/2 = 1/2$ are obtained when the averaged gradient is also omitted (`alphaFluxUnreconNoGrad1D`).
- **Lean counterexamples**:
  - `Papers.arxiv_2608_17664.alphaFluxUnreconWithGradDiff1D_one_sq_ne` ([`OneDimDiffusionScheme.lean`](Papers/arxiv_2608_17664/OneDimDiffusionScheme.lean))
  - `Papers.arxiv_2608_17664.ampUnreconWithGrad_erratum_witness` ([`OneDimFourierStability.lean`](Papers/arxiv_2608_17664/OneDimFourierStability.lean))
- **Repaired statements**:
  - `Papers.arxiv_2608_17664.alphaFluxUnreconNoGradDiff1D_one` ([`OneDimDiffusionScheme.lean`](Papers/arxiv_2608_17664/OneDimDiffusionScheme.lean))
  - `Papers.arxiv_2608_17664.alphaFluxUnreconNoGradDiff1D_one_sub_iteratedDeriv_isBigO_sq` ([`OneDimDiffusionScheme.lean`](Papers/arxiv_2608_17664/OneDimDiffusionScheme.lean))
  - `Papers.arxiv_2608_17664.one_sub_div_lambdaLHS_eq_ampUnreconNoGrad` ([`OneDimFourierStability.lean`](Papers/arxiv_2608_17664/OneDimFourierStability.lean))
  - `Papers.arxiv_2608_17664.stable_ampUnreconNoGrad_one_iff` ([`OneDimFourierStability.lean`](Papers/arxiv_2608_17664/OneDimFourierStability.lean))

---

### 5. Steady conservation PDE viscous-flux sign convention and differentiability guard (`main.tex`, Section 2, line 308)

- **Compiled source statement**: Equation (2.1) (`main.tex`, line 308) writes $\operatorname{div}[\mathcal{F}^{\mathrm{inv}}(\mathbf{w}) + \mathcal{F}^{\mathrm{vis}}(\mathbf{w}, \nabla \mathbf{w})] = \mathbf{0}$, matching the discrete flux sum $\Phi_{jk}^{\mathrm{inv}} + \Phi_{jk}^{\mathrm{vis}}$ in Equation (2.2) (`main.tex`, line 314).
- **Clarification**: `Papers.arxiv_2608_17664.steadyConservationPDE` preserves this $+ \mathcal{F}^{\mathrm{vis}}$ convention (which is equivalent to the $- \mathcal{F}^{\mathrm{vis}}$ convention via negating $\mathcal{F}^{\mathrm{vis}}$, formalized in `Papers.arxiv_2608_17664.steadyConservationPDE_neg_vis`) and includes explicit `DifferentiableAt` guards on $\mathbf{w}$ and the composite flux at $x$ so `fderiv` does not vanish by totalization on non-differentiable fields.

---

### 6. Dimensional vs. nondimensional wall temperature in the flat-plate weak boundary condition (`main.tex`, Section 5.1, line 673)

- **Compiled source statement**: Section 5.1 (`main.tex`, line 673) defines the ghost wall density by $\rho_R = \gamma p_L / T_{\mathrm{wall}}$, where $\gamma = 1.4$ and $T_{\mathrm{wall}} = 300\,\mathrm{[K]}$.
- **Clarification**: The expression $\gamma p_L / T_{\mathrm{wall}}$ uses nondimensional variables normalized by freestream reference values ($\rho_\infty = 1$, $a_\infty = 1$, $T_\infty = 300\,\mathrm{[K]}$, so $p_\infty = 1/\gamma$ and $T_{\mathrm{wall}} = 300/300 = 1$). [`MixedElementMesh.lean`](Papers/arxiv_2608_17664/MixedElementMesh.lean) keeps `flatPlateWallTemp := 300` for the quoted Kelvin figure and defines `flatPlateWallTempNondim := 1` for the consistent nondimensional wall temperature paired with the nondimensional witness `flatPlateWallWitness` (`p_L = 1/\gamma`, giving $\rho_R = 1$) in `flatPlateWallWitness_properties`.

## Verification

Run scoped verification from the repository root:

```bash
lake build
lake exe runLinter --no-build
lake exe module-system 'Papers.arxiv_2608_17664'
lake exe axioms --module 'Papers.arxiv_2608_17664'
```
