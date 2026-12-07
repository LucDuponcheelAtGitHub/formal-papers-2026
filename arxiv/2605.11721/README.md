# Stabilized Dual-SAV Parametric Finite Elements for Constrained Planar Geometric Flows (`arXiv:2605.11721v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical theory, continuous and discrete modified-energy dissipation
theorems, periodic $P^1$ parametric finite element operators, nonlocal $H^{-1}$ pseudoinverse and
rank-one regularization, $(K + 1)$-dimensional algebraic block reduction, reduced-system Fréchet
Jacobian, local implicit-function solvability, and analytical/polygonal test configurations of
`arXiv:2605.11721v1` (`arXiv:2605.11721v1`), verified under **standard Lean axioms** (`propext`,
`Classical.choice`, `Quot.sound`) with zero additional axioms, megatheorems, or open-conjecture
hypotheses.

## Source & Attribution

- **Title**: *A stabilized dual-SAV parametric finite element framework for constrained planar geometric flows with mesh regularization*
- **Author(s)**: Koya Sakakibara
- **Copyright**: Copyright © 2026 Koya Sakakibara (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2605.11721 (`arXiv:2605.11721v1` / `arXiv:2605.11721v1`); arXiv math.NA (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Formalized mathematical content (Sections 2–7)**:
  - **Section 2 (`Defs.lean`, `MetricStabilization.lean`)**: `1`-periodic closed regular planar curves lifted from $\mathbb{S}^1 = \mathbb{R}/\mathbb{Z}$ (`AddCircle (1 : ℝ)`), arc-length derivative $\partial_s$, Frenet–Serret relations $\partial_s \bm{\tau} = \kappa \bm{\nu}$ and $\partial_s \bm{\nu} = -\kappa \bm{\tau}$, unique normal-tangential velocity decomposition $\partial_t \bm{\gamma} = V_\nu \bm{\nu} + V_\tau \bm{\tau}$, curve $L^2(\bm{\gamma})$ inner product and zero-mean velocity subspace $\mathbb{V}_0(\bm{\gamma})$, perimeter $L(\bm{\gamma})$, weighted Dirichlet mesh regularization energy $E_{\mathrm{mesh}}(\bm{\gamma})$, Helfrich-type bending energy and normal force, continuous $L^2$ metric positivity, nonlocal $H^{-1}$ metric pairing via mean-zero Laplace–Beltrami potentials $-\partial_s^2 \psi_U = U$ with integration by parts and strict positivity, and Laplacian/biharmonic/hybrid stabilization forms.
  - **Sections 3 & 4 (`ContinuousDualSAV.lean`)**: Constrained dual-energy reference gradient flow, independent geometric and mesh scalar auxiliary functionals $S_{\mathrm{g}}(\bm{\gamma})$ and $S_{\mathrm{m}}(\bm{\gamma})$, modified continuous dual-SAV system `(3.1a)–(3.1e)`, Remark 3.2 exact cancellation of the Lagrange-multiplier coupling and exact recovery $r_{\mathrm{g}}(t) = S_{\mathrm{g}}(\bm{\gamma}(t))$ along constrained smooth trajectories, **Theorem 4.1 (`continuous_orthogonal_sav_dissipation`)** proving $\frac{\mathrm{d}}{\mathrm{d}t} r_{\mathrm{g}}^2 = -\mathcal{G}_{\nu,\bm{\gamma}}(V_\nu, V_\nu) \le 0$ and $\frac{\mathrm{d}}{\mathrm{d}t} r_{\mathrm{m}}^2 = -\mathcal{G}_{\tau,\bm{\gamma}}(V_\tau, V_\tau) \le 0$, Remark 3.1 (`csfCircle_virtualMeshSAV_ne_meshSAV`), and exact smooth circle solutions for unconstrained curve shortening flow $R(t) = \sqrt{1 - 2t}$ and area-preserving circle evolution.
  - **Section 5 (`TimeDiscreteDualSAV.lean`)**: Frozen-metric curve update $\bm{\gamma}^{n+1} = \bm{\gamma}^n + \Delta t(V_\nu^{n+1}\bm{\nu}^n + V_\tau^{n+1}\bm{\tau}^n)$, zero-order-in-time stabilized semi-implicit dual-SAV scheme `(5.1a)–(5.1e)`, Remark 5.4 constraint-independence of the algebraic SAV cancellation (`unconstrained_modified_energy_dissipation`), **Theorem 5.2 (`time_discrete_modified_energy_dissipation`)**, multi-step monotonicity, and a concrete Helfrich/perimeter non-vacuity witness on `closedCircleCurve 1`.
  - **Sections 6.1–6.4 (`PolygonalFEM.lean`, `SpatialDiscretization.lean`)**: Periodic polygonal curves on `Polygon (EuclideanSpace ℝ (Fin 2)) N`, nodal unit tangents and rotated normals, periodic $P^1$ lumped mass matrix $\mathbf{M}_{\mathrm{L},h}^n \succ 0$ and Laplace–Beltrami stiffness matrix $\mathbf{K}_h^n \succeq 0$ with $\ker \mathbf{K}_h^n = \mathrm{span}\{\mathbf{1}\}$, discrete zero-mean subspace $\mathbb{V}_{h,0}^n$, discrete $H^{-1}$ metric matrix $\mathbf{M}_{\mathrm{L},h}^n (\mathbf{K}_h^n)^\dagger \mathbf{M}_{\mathrm{L},h}^n$ via Moore–Penrose pseudoinverse `Matrix.pinv`, equivalence with rank-one completion $(\mathbf{K}_h^n + \sigma \mathbf{m}^n(\mathbf{m}^n)^\top)^{-1}$ on zero-mean loads, biharmonic and hybrid stabilization matrices, nodal Galerkin variational-to-matrix equivalence, full-space and subspace Riesz solvability (with `IsFullyDiscreteDualSAVStep` and `IsFullyDiscreteSubspaceStep` agreeing at $W_\nu = \top$), and **Theorem 6.1 (`fully_discrete_modified_energy_dissipation`, `fully_discrete_subspace_modified_energy_dissipation`)**.
  - **Sections 6.5–6.7 (`BlockReduction.lean`, `NewtonReducedSystem.lean`)**: Dual zero-mean projection $\Pi_{0,h}^{n,*}$ and Remark 6.4 compatibility, frozen linear response vectors, explicit scalar update for $r_{\mathrm{m},h}^{n+1}$ `(6.14)` with denominator $\ge 1$, $(K + 1)$-dimensional reduced residual $\bm{R}(\bm{\Xi})$, Remark 6.3 & Algorithm 1 exact bidirectional equivalence (`block_reduction_iff_fully_discrete`, `block_reduction_subspace_iff_fully_discrete`), closed-form Jacobian $\mathbf{J}(\bm{\Xi})$ `(6.21)–(6.26)` proved to be the genuine Fréchet derivative via `HasFDerivAt` (`hasFDerivAt_reducedResidual` and Remark 6.5 `hasFDerivAt_reducedResidual_hMinusOne`), and Remark 6.6 local smooth solvability via `ContDiffAt.implicitFunction` (`reduced_system_local_solvability`).
  - **Section 7 (`PolygonalFEM.lean`, `SpatialDiscretization.lean`, `ContinuousDualSAV.lean`, `NewtonReducedSystem.lean`)**: Diagnostic quantities ($Q_{\mathrm{mesh}}^n \ge 1$ with equality iff equilateral, relative area/length errors $e_A^n, e_L^n$, geometric SAV gap $\mathrm{Gap}_{\mathrm{g}}^n$), exact shrinking-circle accuracy benchmark, rank-one $H^{-1}$ curve-diffusion operator identity, and concrete $K = 0, 1, 2$ polygonal PFEM instantiations on `Polygon.planarRectangleOneTwo`. Floating-point numerical tables and empirical plots (`Tables 2–6`, `Figures 1–5`) are simulation outputs outside deductive theorem proving.

## Canonical Shared Carriers Reused

- Planar Euclidean geometry and curves: `EuclideanSpace ℝ (Fin 2)`, `AddCircle (1 : ℝ)`, `EuclideanGeometry.planarUnitTangent`, `EuclideanGeometry.planarUnitNormal`, `EuclideanGeometry.planarSignedCurvature`, `EuclideanGeometry.rot90`, `EuclideanGeometry.stdPlaneOrientation`.
- Polygonal curves: `Polygon (EuclideanSpace ℝ (Fin 2)) N`, `Polygon.edgeVec`, `Polygon.edgeLength`, `Polygon.perimeter`, `Polygon.HasNondegenerateEdges`, `Polygon.IsEquilateral`, `Polygon.signedArea`, `Polygon.unitSquarePolygon`, `Polygon.planarRectangleOneTwo`.
- Linear algebra and calculus: `LinearMap.BilinForm`, `Matrix.PosDef`, `Matrix.PosSemidef`, `Matrix.pinv`, `Matrix.hermitianPseudoInverse`, `HasDerivAt`, `HasFDerivAt`, `ContDiffAt.implicitFunction`.

## Module Structure

All declarations reside inside `namespace Papers.arxiv_2605_11721` and are re-exported by [`Papers/arxiv_2605_11721.lean`](Papers/arxiv_2605_11721/):

| Module | Sections | Highlights |
|:--- |:--- |:--- |
| [`Defs.lean`](Papers/arxiv_2605_11721/Defs.lean) | 2.1, 2.2, 3.1, 7.5 | Periodic planar curve kinematics, Frenet–Serret equations, velocity decomposition, energies, `savScalar` |
| [`MetricStabilization.lean`](Papers/arxiv_2605_11721/MetricStabilization.lean) | 2.3, 7.2, 7.5 | Continuous $L^2$ and $H^{-1}$ metric forms, Laplacian/biharmonic/hybrid stabilizations, reference circle formulas |
| [`ContinuousDualSAV.lean`](Papers/arxiv_2605_11721/ContinuousDualSAV.lean) | 3, 4, 7.2 | Continuous dual-SAV system, $r_{\mathrm{g}} = S_{\mathrm{g}}$ recovery, Theorem 4.1 (`continuous_orthogonal_sav_dissipation`), circle flows |
| [`TimeDiscreteDualSAV.lean`](Papers/arxiv_2605_11721/TimeDiscreteDualSAV.lean) | 5 | Semi-implicit frozen-metric dual-SAV scheme, Theorem 5.2 (`time_discrete_modified_energy_dissipation`), multi-step decay |
| [`PolygonalFEM.lean`](Papers/arxiv_2605_11721/PolygonalFEM.lean) | 6.1, 6.2, 7.1, 7.4 | Polygonal nodal frame, diagnostics, periodic $P^1$ mass/stiffness matrices, `discreteHMinusOneMatrix`, rank-one completion |
| [`SpatialDiscretization.lean`](Papers/arxiv_2605_11721/SpatialDiscretization.lean) | 6.1–6.4, 7.1 | Galerkin variational-matrix equivalence, subspace Riesz solvability, Theorem 6.1 (`fully_discrete_modified_energy_dissipation`) |
| [`BlockReduction.lean`](Papers/arxiv_2605_11721/BlockReduction.lean) | 6.5, 6.7 | Dual zero-mean projection, linear responses, explicit $r_{\mathrm{m},h}^{n+1}$ update, $(K+1)$-dim `reducedResidual`, Algorithm 1 equivalence |
| [`NewtonReducedSystem.lean`](Papers/arxiv_2605_11721/NewtonReducedSystem.lean) | 6.6, 7.3, 7.5 | Newton step, exact Fréchet Jacobian (`hasFDerivAt_reducedResidual`), `reduced_system_local_solvability`, $K = 1, 2$ PFEM models |
