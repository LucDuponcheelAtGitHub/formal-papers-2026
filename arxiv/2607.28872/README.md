# Generalized Vertical Coordinate Transformation Based on SPH(2) (`arXiv:2607.28872`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) of the mathematical framework and analytical identities in:

> Shujiro Fujioka, Kumpei Tsuji, Naoto Mitsume, Mitsuteru Asai,
> *A generalized vertical coordinate transformation based on SPH(2) for efficient free surface flow simulations*,
> `arXiv:2607.28872` (DOI: `10.1016/j.jcp.2025.114407`, *Journal of Computational Physics* 543 (2025) 114407).

All declarations reside inside `namespace Papers.arxiv_2607_28872` across the modules below.

## Module Map

| Module | Paper Section | Formalized Content |
|:--- |:--- |:--- |
| `Papers/arxiv_2607_28872/CubicSplineKernel.lean` | Section 3.1.1 | Piecewise cubic B-spline kernel $w(r, l)$, $C^2(\mathbb{R})$ regularity, radial moments, and 2D/3D Lebesgue partition-of-unity integrals |
| `Papers/arxiv_2607_28872/BaselineSPH.lean` | Section 3.1.1 | Target-particle kernel gradients, neighbor sets $\mathbb{S}_i$, 0th-order SPH interpolation/gradient/divergence/Laplacian, non-uniform stencil counterexample, and Español–Revenga second-derivative tensors |
| `Papers/arxiv_2607_28872/SPH2Operators.lean` | Section 3.1.2 | Renormalized 1st-order gradient/divergence with affine exactness, 2D SPH(2) second-derivative operator $\langle\mathbf{D}\phi\rangle_i^{(2)}$ with quadratic polynomial reproduction, and asymmetric-stencil formalization note witness |
| `Papers/arxiv_2607_28872/VerticalTransform.lean` | Section 2.1 | Generalized VCT map $\widehat{\mathbf{r}} = (x, y, \alpha(x,y)(z + \beta(x,y)))$, inverse map, homeomorphism, $C^k$ regularity, Jacobian matrix $\mathbf{J}$ and inverse, $\det \mathbf{J} = \alpha$, Fréchet derivative, and Lebesgue volume transformation |
| `Papers/arxiv_2607_28872/VCTOperators.lean` | Sections 2.1–2.2 | Covariant gradient, divergence, and six-term Laplacian chain rules $\nabla^2\phi = \mathbf{c}_{\mathrm{trans}} \cdot \widehat{\mathbf{D}}\widehat{\phi}$, and the E-SPH, BF-SPH, BFE-SPH, and $\sigma$-SPH specializations |
| `Papers/arxiv_2607_28872/VolumeSmoothing.lean` | Section 3.6 | Projected-space representative particle volume $(J/\bar{J})V_0$, pairwise reference-Jacobian smoothing updates, positivity and exact conservation for $0 \le C_V \le 1$, min/max bounds, $\ell^2$ contraction, and over-relaxation instability for $C_V > 1$ |
| `Papers/arxiv_2607_28872/VolumeConservation.lean` | Sections 3.6 & 4.4.2 | Sequential neighbor smoothing sweeps, projected-volume invariant, physical-volume conservation (for Condition B and uniform-$J$ Condition C) and drift under spatially varying $J$, density/volume error metrics ($e_\rho$, $e_V$), and pressure-Poisson stabilization analysis |
| `Papers/arxiv_2607_28872/ProjectionAndBoundary.lean` | Sections 3.2–3.5 & 4 | Incompressible Navier–Stokes momentum equations, ISPH predictor-corrector projection, exact physical-vs-VCT projection equivalence, Monaghan summation pressure gradient momentum conservation, Smagorinsky eddy viscosity with wall damping, free-slip Householder reflection, VCT wall normal rotation, pressure Neumann extrapolation, and analytical hydrostatic equilibrium benchmarks |

## Scope

- Every mathematical definition, coordinate transformation, differential chain rule, discrete SPH/SPH(2) consistency theorem, projection equivalence, boundary operator, volume-smoothing invariant, and analytical hydrostatic verification identity in Sections 2, 3, and 4 is formalized and proved in Lean 4 under standard Lean axioms.
- Section 4 contains empirical CFD time-stepping simulations (hydrostatic tank runs, 2D triangular-bump dam break, and 3D dam break benchmarks comparing runtime, memory usage, and experimental gauge hydrographs); these empirical simulation trajectories and runtime measurements lie outside the mathematical formalization, while the analytical hydrostatic pressure solutions, bottom boundary profiles, and discrete relative $L^2$ error definitions are formalized.
- Two minor formula discrepancies in `main.tex` are documented with compiling counterexamples in `## Formalization Notes`.

## Formalization Notes

The notes below record mathematical formula discrepancies identified in `main.tex` (`arXiv:2607.28872`) during formalization.

### 1. Missing Inner Product with $\bm{r}_{ij}$ in the SPH(2) Moment Vector $\bm{p}_{ij}$

- **Location**: `main.tex`, Section 3.1.2 (context of Eq. (25), lines 492–497).
- **Note**: The component definition of $\bm{p}_{ij}$ is written as
  $$\bm{p}_{ij} := \begin{bmatrix} x_{ij}^2 - \sum_{k \in \mathbb{S}_i} V_k x_{ik}^2 \widetilde{\nabla} w_{ik} \\ y_{ij}^2 - \sum_{k \in \mathbb{S}_i} V_k y_{ik}^2 \widetilde{\nabla} w_{ik} \\ x_{ij} y_{ij} - \sum_{k \in \mathbb{S}_i} V_k x_{ik} y_{ik} \widetilde{\nabla} w_{ik} \end{bmatrix},$$
  which subtracts a two-component gradient vector $\sum_{k \in \mathbb{S}_i} V_k q_{ik}^{(m)} \widetilde{\nabla} w_{ik} \in \mathbb{R}^2$ from a scalar monomial $q_{ij}^{(m)} \in \mathbb{R}$. Contracting the vector sum with $\bm{r}_{ij}$ (as in Asai et al., *Journal of Computational Physics* 481 (2023) 112031, Eq. (17)) gives the scalar-valued correction
  $$\bm{p}_{ij} := \bm{q}_{ij} - \sum_{k \in \mathbb{S}_i} V_k \left(\bm{r}_{ij} \cdot \widetilde{\nabla} w_{ik}\right) \bm{q}_{ik}.$$
- **Formalization & Counterexample**: In `Papers/arxiv_2607_28872/SPH2Operators.lean`, `sph2MomentVec` implements the $\bm{r}_{ij}$-contracted formula and `sph2SecondDeriv_quadratic_exact` proves exact reproduction of all 2D quadratic polynomials on arbitrary non-degenerate stencils. Theorem `exists_asymmetric_stencil_sph2_erratum` constructs an explicit six-particle 2D asymmetric stencil on which omitting the $\bm{r}_{ij}$-contracted shift yields $(2, 0, -1)^T \neq (2, 0, 0)^T$ on $\phi(x, y) = x^2$, whereas `sph2SecondDeriv` reproduces $(2, 0, 0)^T$ identically.

### 2. Sign of the $x$-Slope Component in the VCT Rotated Wall Normal $\bm{n} = \bm{R}_x \bm{R}_y \widehat{\bm{n}}$

- **Location**: `main.tex`, Section 3.5 (lines 596–612).
- **Note**: With $\theta_x = \arctan(\partial_x h)$, $\theta_y = \arctan(\partial_y h)$, and the standard right-handed rotation matrices $\bm{R}_x(\theta_y)$ and $\bm{R}_y(\theta_x)$ defined in lines 600–611, applying $\bm{R}_x \bm{R}_y$ to the downward projected bottom outward normal $\widehat{\bm{n}} = (0, 0, -1)^T$ yields
  $$\bm{R}_x(\theta_y)\bm{R}_y(\theta_x)\begin{bmatrix}0 \\ 0 \\ -1\end{bmatrix} = \begin{bmatrix}-\sin\theta_x \\ \sin\theta_y\cos\theta_x \\ -\cos\theta_y\cos\theta_x\end{bmatrix}.$$
  For a bottom boundary $z = h(x, y)$ with fluid above ($z > h(x, y)$), the outward (downward) unit normal is $(\partial_x h, \partial_y h, -1)^T / \sqrt{1 + (\partial_x h)^2 + (\partial_y h)^2}$, whose $x$-component has the same sign as $\partial_x h$ rather than $-\sin(\arctan(\partial_x h))$; additionally, when both $\partial_x h \neq 0$ and $\partial_y h \neq 0$, the product $\bm{R}_x(\theta_y)\bm{R}_y(\theta_x)$ introduces a $\cos\theta_x$ factor in the $y$-component.
- **Formalization & Counterexample**: In `Papers/arxiv_2607_28872/ProjectionAndBoundary.lean`, `rotX`, `rotY`, and `vctWallNormal` formalize the paper's exact definitions, `vctWallNormal_downward_apply` computes the closed-form image of $(0, 0, -1)^T$, and `vctWallNormal_x_slope_discrepancy` evaluates the 2D ramp $h(x, y) = x$ ($\partial_x h = 1, \partial_y h = 0$), where `vctWallNormal` gives first component $-1/\sqrt{2}$ while `bottomOutwardNormal` gives $+1/\sqrt{2}$.

## Source & Attribution

- **Title**: *A generalized vertical coordinate transformation based on SPH(2) for efficient free surface flow simulations*
- **Author(s)**: Shujiro Fujioka, Kumpei Tsuji, Naoto Mitsume, Mitsuteru Asai
- **Copyright**: Copyright © 2026 Shujiro Fujioka, Kumpei Tsuji, Naoto Mitsume, Mitsuteru Asai (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2607.28872 (`arXiv:2607.28872v1`); DOI: https://doi.org/10.1016/j.jcp.2025.114407; Journal of Computational Physics 543 (2025) 114407
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
