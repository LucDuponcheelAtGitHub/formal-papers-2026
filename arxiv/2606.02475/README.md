# Physics-Informed Residuals for Adaptive Mesh Refinement in Finite-Difference PDE Solvers

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 (`v4.36.0`, with standard axioms `propext`, `Classical.choice`, and `Quot.sound`) of the mathematical framework, adaptive mesh refinement algorithms, error metrics, and benchmark PDE formulations from Henry Kasumba and Ronald Katende (`arXiv:2606.02475`).

## Source & Attribution

- **Title**: *Physics-Informed Residuals for Adaptive Mesh Refinement in Finite-Difference PDE Solvers*
- **Author(s)**: Henry Kasumba, Ronald Katende
- **Copyright**: Copyright © 2026 Henry Kasumba, Ronald Katende (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2606.02475 (`arXiv:2606.02475v2`); arXiv math.NA (2026-06-05)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Formalized mathematical content**: All mathematical definitions, structural invariants, PDE equivalences, exact manufactured solution proofs, and nonuniform finite-volume/finite-difference discretisation properties in Sections 2.1–2.9, together with exact parameter-count, mesh-count, and arithmetic comparison identities derived from Sections 3–5.
- **Empirical / numerical boundary**: The paper's stochastic PyTorch/Adam PINN training runs (`3000` training steps, seed `2026`), numerical BDF ODE time integration, and measured simulation error tables (Tables 2–4 and Figures 1–5) are empirical computational experiments rather than deductive theorems and are not executed or reproduced inside Lean; `Metrics.lean` instead formalizes the exact metric definitions and verifies the arithmetic comparisons among the reported figures.

## Module Map

| Source section | Lean module | Key formalized content |
|:--- |:--- |:--- |
| §2.1–2.2, §2.6 | [`Framework.lean`](Papers/arxiv_2606_02475/Framework.lean) | `IsPdeDomain`, `IsGeneralPdeSolution`, composite loss `pinnAmrLoss` and nonnegativity/global-minimum theorems, `fourierFeatureMap`, `IsPaperPinnArch`, parameter counts (`20665`, `20810`, `21028`), `pointwiseResidual`, `cellIndicatorSq`, `cellIndicator`, and joint witness `exists_paperPinn_joint_witness`. |
| §2.3–2.4 | [`Refinement.lean`](Papers/arxiv_2606_02475/Refinement.lean) | Hyperrectangular cell carrier `AxisBox d`, `2^d` dyadic subdivision (`refineMesh`), disjointness and volume conservation, uniform-grid refinement counts (`192`, `2304`, `512`), non-strict `thresholdMark`, greedy decreasing-sort `greedyDorflerMark` with cardinality optimality, bounded AMR loop (`amrMeshSeq`, `amrStopLevel`), monotonicity, and Binev–DeVore leaf bound. |
| §2.5, §3–5 | [`Metrics.lean`](Papers/arxiv_2606_02475/Metrics.lean) | Continuous $L^2(\Omega)$ error `relL2Error`, Sobolev $H^1(\Omega)$ error `relH1Error`, space-time $L^2$ error `spaceTimeRelL2Error`, complex squared error `complexSqError`, Navier–Stokes `nsVelocityRelError` / `nsPressureRelError` with non-collapse witness, `dofGain`, piecewise-constant discrete $\ell^2$ bridge, `uniformGridVertexCount` (`2401`, `729`), and exact reported reductions (`3.20x`, `6.85%`, `67.5%`, `76.39%`). |
| §2.7 | [`Burgers.lean`](Papers/arxiv_2606_02475/Burgers.lean) | 1D viscous Burgers PDE (`ν_B = 0.01 / π`), initial/boundary compatibility, residual-indicator bridge, Wood's exact Dirichlet solution and non-solution witnesses, nonuniform 1D mesh carrier `NonuniformGrid1D`, Rusanov convective flux consistency/monotonicity/telescoping, nonuniform face-gradient diffusion with discrete $H^1$ energy dissipation, and uniform 3-point stencil specialization. |
| §2.8 | [`NLS.lean`](Papers/arxiv_2606_02475/NLS.lean) | 2D forced cubic NLS proxy on `(0, 1)^2`, equivalence between complex PDE and coupled `(p, q)` real system, `C^∞` manufactured fields `(p*, q*)` with amplitude/phase separation, exact forcing verification, residual indicator bridge, and positive perturbation witness. |
| §2.9 | [`NavierStokes.lean`](Papers/arxiv_2606_02475/NavierStokes.lean) | 3D forced incompressible Navier–Stokes proxy on `(0, 2π)^3` (`ν_NS = 0.05`, `μ = 0.2`, `α_c = 1`), `C^∞` manufactured velocity and pressure, pointwise/classical divergence-freeness, exact derived body forcing, `IsClassicalNavierStokesOn` verification, combined momentum/continuity indicator bridge, and positive non-solenoidal perturbation witness. |
| Umbrella | [`../arxiv-2606.02475.lean`](Papers/arxiv_2606_02475/) | Top-level module re-exporting all six submodules. |

## Verification

- Build: `lake build`
- Lint: `lake exe runLinter --no-build`
- Axiom audit: `lake exe axioms --module 'Papers.arxiv_2606_02475'`
- Module-system check: `lake exe module-system 'Papers.arxiv_2606_02475'`
