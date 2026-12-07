# Lean 4 Formalization of `arXiv:2609.28313`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

- **Degenerate interface coincidence in the $\varphi_{\alpha_0} = 0$ rank-deficiency remark
  (`phiFD_neumann.tex`, Section 2, line 118)**:
  In Section 2 ("Two details that govern the conditioning"), the paper defines
  $\Omega_h^{\mathrm{in}} = \{x_\alpha : \varphi(x_\alpha) < 0\}$ (strict inequality) and notes
  that if $\varphi_{\alpha_0} \approx 0$, the second term of the boundary equation in `(2)` drops
  out so that boundary equations sharing $x_{\alpha_0}$ become proportional and the matrix becomes
  rank deficient. In `Conditioning.lean`, `phiFDMatrix_bdry_row_linear_comb` proves the exact
  identity for arbitrary $\beta_0$ showing that the linear combination
  $\varphi(x_{\alpha_2}) R_{\alpha_1} - \varphi(x_{\alpha_1}) R_{\alpha_2}$ is proportional to
  $\varphi(x_{\beta_0})$ (giving quantitative $O(|\varphi(x_{\beta_0})|)$ near-linear dependence as
  $\varphi(x_{\beta_0}) \to 0$), and `phiFDMatrix_det_eq_zero_of_shared_zero` proves exact
  singularity $\det A = 0$ whenever $\varphi(x_{\alpha_0}) = 0$.
- **Smoothness of the Hadamard quotient $p = F / \varphi$ (`phiFD_neumann.tex`, Section 3,
  lines 126–136)**:
  Section 3 invokes Hardy's inequality / Hadamard's lemma on $F(x) = \nabla \tilde{u}(x) \cdot
  \nabla \varphi(x) - \tilde{g}(x)\,\|\nabla \varphi(x)\|$ along $\partial\Omega = \{\varphi = 0\}$
  to factor $F = p\,\varphi$ with $p$ locally Lipschitz near $\partial\Omega$. Because
  $\|\nabla\varphi\|$ is $C^2$ wherever $\nabla\varphi \neq 0$ (in particular on an open
  neighborhood of $\{\varphi = 0\}$), `exists_lipschitz_continuousNeumannResidual_quotient` in
  `Consistency.lean` establishes global factorization $F = \varphi p$ on $U$ and compact Lipschitz
  regularity of $p = \mathrm{levelSetQuotient}\,\varphi\,F$ under the paper's assumption
  $\nabla\varphi \neq 0$ on $\partial\Omega \cap U$ by combining local $C^1$ Hadamard regularity
  near $\{\varphi = 0\}$ (`Analysis.locallyLipschitzOn_levelSetQuotient`) with local Lipschitz
  regularity of $\varphi^{-1} F$ on $\{x \in U : \varphi(x) \neq 0\}$.

Source: Michel Duprez, Vanessa Lleras, Alexei Lozinski, Vincent Vigon, and Lisl Weynans,
*$\varphi$-FD, a second order finite difference scheme for geometries defined by a level-set
function: the Neumann case*, `arXiv:2609.28313` (`phiFD_neumann.tex`).

None.

## Source & Attribution

- **Title**: *$\varphi$-FD, a second order finite difference scheme for geometries defined by a level-set function: the Neumann case*
- **Author(s)**: Michel Duprez, Vanessa Lleras, Alexei Lozinski, Vincent Vigon, Lisl Weynans
- **Copyright**: Copyright © 2026 Michel Duprez, Vanessa Lleras, Alexei Lozinski, Vincent Vigon, Lisl Weynans (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.28313 (`arXiv:2609.28313v1`); arXiv math.NA (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This directory formalizes the mathematical definitions, linear-system formulation, conditioning
precautions, truncation consistency analysis, and non-convex bean-domain test geometry of
`arXiv:2609.28313` inside `namespace Papers.arxiv_2609_28313` (exported via
`Papers/arxiv_2609_28313.lean`).

- **Unformalized empirical content**: Section 4 also reports empirical discrete
  $L^2$, $H^1$, and $L^\infty$ convergence slopes (`1.99`, `2.02`, `1.98`) and empirical $2$-norm
  condition-number sweeps over 40 bean radii (`Figures 1–2`); as noted in Section 5 ("a full
  stability proof is left to future work"), the paper does not state or prove a discrete stability
  or global $O(h^{-2})$ condition-number theorem, so empirical benchmark tables are not turned into
  artificial wrappers, while every mathematical property of the Section 4 bean domain and
  manufactured solution (non-convexity, regularity, interface nondegeneracy, finiteness, exact PDE
  and Neumann satisfaction, joint consistency/coupling hypotheses, and the two coarse-grid
  boundary-isolated nodes at $h = 1/7$ shown in Figure 1(a)) is proved in `Witnesses.lean`.

## Module Overview

1. **`Papers/arxiv_2609_28313/Scheme.lean`** (`\label{sec:scheme}`, lines 72–118):
   - Cartesian grid `gridPt h α = α h` on `EuclideanSpace ℝ (Fin 2)` (built on
     `NumericalAnalysis.gridPoint` and `NumericalAnalysis.gridShift`) and cardinal directions
     `unitDirs = {e₀, e₁, -e₀, -e₁}`.
   - Level-set interior, boundary, and computational node sets `omegaIn`, `bdryOmega`, and
     `omegaH`.
   - Five-point discrete Laplacian `discreteLaplacian`, boundary-isolation predicates
     `IsBoundaryIsolatedDir` and `IsBoundaryIsolated`, four-branch discrete directional derivative
     `discretePartial` (`\eqref{eq:grad}`) and discrete gradient `discreteGrad` (identified on grid
     restrictions with `NumericalAnalysis.dirCenteredFirstDiff`, `dirForwardSecondOrderDiff`, and
     `dirBackwardSecondOrderDiff`).
   - Nearest-node selector `nearestGridNode` and $\tau$-threshold coupled-interior-node selector
     `tauCoupledNode`, plus continuous and discrete Neumann/PDE residuals
     `continuousNeumannResidual`, `discreteBoundaryData`, `discreteNeumannResidual`,
     `boundaryEquationResidual`, and `interiorEquationResidual`.
2. **`Papers/arxiv_2609_28313/Conditioning.lean`** (`\label{sec:scheme}`, lines 87–119):
   - Finite `N × N` system matrix `phiFDMatrix` and right-hand side `phiFDRhs` on `↥(omegaH φ h)`,
     and exact equivalence `phiFDMatrix_mulVec_eq_phiFDRhs_iff` between `A u = b` and `\eqref{eq:sys}`.
   - Row-by-row sup-norm boundary normalization `supNormBoundaryScale`, exact solution invariance
     `normalizedPhiFDMatrix_mulVec_eq_iff`, boundary row-magnitude balancing
     `rowSupNorm_normalizedPhiFDMatrix_bdry` (`= h⁻²`), interior row-magnitude bounds
     `rowSupNorm_laplacian_interior` (`∈ [h⁻², 4 h⁻² + 1]`), and unnormalized cut sensitivity
     `rowSupNorm_phiFDMatrix_bdry_le`.
   - Quantitative row-cancellation identity `phiFDMatrix_bdry_row_linear_comb` and exact
     singularity / non-invertibility `phiFDMatrix_det_eq_zero_of_shared_zero` and
     `not_isUnit_phiFDMatrix_of_shared_zero` when two distinct boundary nodes share a coupled node
     with $\varphi(x_{\alpha_0}) = 0$.
   - Geometric coupling bounds: `norm_gridPt_sub_nearestInteriorNode_eq` (`= h` on `bdryOmega`) and
     constructive $O(h)$ $\tau$-threshold coupling bounds `exists_mem_tauCoupledSet_and_norm_le`
     and `tauCoupledNode_norm_sub_le_of_compact`.
3. **`Papers/arxiv_2609_28313/Consistency.lean`** (`\label{sec:consistency}`, lines 120–137):
   - Interior $O(h^2)$ consistency: `abs_discreteLaplacian_sub_laplacian_le`,
     `abs_interiorEquationResidual_le` (`≤ (M₄ / 6) h²` via
     `NumericalAnalysis.centeredSecondDiff_sub_iteratedDeriv_two_le` and
     `TauCeti.laplacian_eq_sum_fderiv_fderiv_apply`), `interiorEquationResidual_uniform_of_compact`,
     and `interiorEquationResidual_isBigO`.
   - Level-set $O(h)$ interface distance bounds: `abs_phi_bdryOmega_le` (`≤ M₁ h`) and
     `abs_phi_coupled_le` (`≤ M₁ (C₀ + 1) h`).
   - Global Hadamard quotient factorization $\varphi p = F$ and compact Lipschitz regularity of
     $p = \mathrm{levelSetQuotient}\,\varphi\,F$ (`exists_lipschitz_continuousNeumannResidual_quotient`
     and `..._zero_rhs`, built on `PaperLib.Analysis.Calculus.LevelSetHadamard`).
   - Discrete gradient and Neumann residual error bounds (`O(h²)` at non-isolated nodes and `O(h)`
     at boundary-isolated nodes).
   - Main boundary consistency theorems: explicit polynomial bounds, compact uniform bounds,
     `nearestGridNode` corollaries, and `=O[𝓝[>] 0]` asymptotics proving $O(h^3)$ consistency at
     non-isolated boundary nodes (`abs_boundaryEquationResidual_le_of_not_isolated`,
     `boundaryEquationResidual_isBigO_of_not_isolated`) and $O(h^2)$ consistency at general /
     boundary-isolated nodes (`abs_boundaryEquationResidual_le_of_isolated`,
     `boundaryEquationResidual_isBigO_of_isolated`) for both $g = 0$ and general $g$.
4. **`Papers/arxiv_2609_28313/Witnesses.lean`** (`\label{sec:num}`, lines 138–195):
   - Non-convex bean domain `beanPhi R` (`0.8 x² + (y + 1.4 x²)² - R²`) and manufactured solution
     `mfgSolution K` (`sin(K x) cos(K y)`), proving `C^∞` smoothness, strict non-convexity at
     $R = 1/2$, nonvanishing gradient along $\{\varphi = 0\}$, boundedness and finiteness of
     `omegaH`, exact PDE and Neumann boundary satisfaction, concrete non-isolated boundary nodes
     `posXBoundaryNode h ∈ bdryOmega (beanPhi (1 / 2)) h` (`posXBoundaryNode_mem_bdryOmega_and_not_isolated`)
     witnessing unconditional $O(h^3)$ bounds and `=O[𝓝[>] 0] (h³)` asymptotics alongside joint
     non-vacuity of all consistency and $\tau$-coupling hypotheses, the two concrete
     boundary-isolated nodes `(±3, -5)` at $h = 1/7$ from Figure 1(a), and a concrete
     rank-deficiency witness.

## Reused & Contributed Shared Library Modules

- `PaperLib.Analysis.Calculus.LevelSetHadamard`: intrinsic global level-set Hadamard quotient
  `Analysis.levelSetQuotient`, global $C^k$ regularity `Analysis.contDiffOn_levelSetQuotient`, and
  compact Lipschitz bounds `Analysis.exists_norm_levelSetQuotient_sub_le`.
- `PaperLib.NumericalAnalysis.FiniteDifference.OneSidedDifference`: 1D and directional Euclidean
  second-order centered, forward, and backward first-derivative operators and sharp localized $C^3$
  and $C^2$ Peano remainder bounds.
- `PaperLib.NumericalAnalysis.FiniteDifference.GridFlux`,
  `PaperLib.NumericalAnalysis.FiniteDifference.DirichletLaplacian2D`, and
  `TauCeti.Analysis.InnerProductSpace.Laplacian.Basic`.
