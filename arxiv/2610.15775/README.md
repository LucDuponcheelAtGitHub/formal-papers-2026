# GPU-Accelerated Nested Schur-Complement Solvers for Atmospheric Flow Simulations Using Horizontally-Explicit, Vertically-Implicit Schemes and Discontinuous Galerkin Methods

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical content of `arXiv:2610.15775v1` (`arXiv:2610.15775`).

## Formalization Notes

None. See `## Formalization Notes`.

## Source & Attribution

- **Title**: *GPU-Accelerated Nested Schur-Complement Solvers for Atmospheric Flow Simulations Using Horizontally-Explicit, Vertically-Implicit Schemes and Discontinuous Galerkin Methods*
- **Author(s)**: Marco Artiano, Andrés M. Rueda-Ramírez, Oswald Knoth, Hendrik Ranocha, and Gregor Gassner
- **Copyright**: Copyright © 2026 Marco Artiano, Andrés M. Rueda-Ramírez, Oswald Knoth, Hendrik Ranocha, and Gregor Gassner (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2610.15775 (`arXiv:2610.15775` / `arXiv:2610.15775v1`, submitted 2026-10-11); arXiv math.NA (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers Sections 2–4 and Appendices A–B of `arXiv:2610.15775v1` (`arXiv:2610.15775`) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero external megatheorems and zero open-conjecture or conditional hypotheses:

- **Formalized**: All mathematical definitions, governing PDEs and thermodynamic relations (Section 2), curvilinear split-form LGL-DGSEM spatial discretizations and ES-LMARS surface fluxes (Section 3.1), transformed Rosenbrock–W time-integration theory and the three-stage $L$-stable SSP-based Rosenbrock–W scheme (Section 3.2 and Appendix A), HEVI projection/lift operators, vertical acoustic linearization, and exact column Jacobian assembly (Section 3.3), nested local and global Schur-complement solvers in both two-sided heptadiagonal (`4 N_z × 4 N_z`) and one-sided uniform `3 N_z × 3 N_z` banded condensations (Sections 4, 4.1, and 4.2), and preservation of linear invariants (total mass and total potential-temperature density) across Rosenbrock–W stages and global HEVI columns (Appendix B).
- **General prerequisite infrastructure**: Reusable Rosenbrock–Wanner and $W$-method order, stage-transformation, and $A$-/$L$-stability foundations are formalized in `PaperLib/NumericalAnalysis/TimeIntegration/WMethods.lean`.
- **Outside formalization scope**: Sections 5 and 6 of the preprint describe GPU kernel implementation details in `Trixi.jl` / `KernelAbstractions.jl`, floating-point throughput benchmarks, and empirical 2D/3D atmospheric flow test cases (inertia–gravity waves, baroclinic instability, mountain-induced baroclinic wave, gap flow, and vortex shedding) without mathematical theorem statements or proofs.

## Section-to-Module Mapping

| Paper Section (`arXiv:2610.15775v1`) | Lean Module | Mathematical Content |
|:--- |:--- |:--- |
| General `W`-method prerequisites | `PaperLib/NumericalAnalysis/TimeIntegration/WMethods.lean` | `RosenbrockWannerTableau`, standard vs. transformed stage systems and equivalence, Butcher stability reduction, order-1/2/3 `W`-method conditions, Rosenbrock–Euler witness |
| Section 2 | `Papers/arxiv_2610_15775/EulerEquations.lean` | 3D dry-air compressible Euler state, Exner function and ideal-gas equivalence, exact pressure derivative and sound speed, conservative flux tensor, Coriolis/gravity source, geopotential identity |
| Section 3.1 | `Papers/arxiv_2610_15775/DGSEMSplitForm.lean` | Curvilinear LGL-DGSEM strong and split-form operators, entropy-conserving two-point Euler flux, non-conservative gravity flux, free-stream preservation, element-wise mass/`ϱθ` conservation, consistent ES-LMARS surface Riemann flux |
| Section 3.2 & Appendix A (, order/SSP) | `Papers/arxiv_2610_15775/RosenbrockWSSP.lean` | `sspRosW3Tableau` (`γ̂ = 1 - 1 / √2`), Table 1 transformed coefficients, zero-Jacobian reduction to Shu–Osher SSPRK(3,3) and convex forward-Euler SSP decomposition, exact order-2 conditions, order-3 impossibility for nonzero constant diagonal |
| Section 3.2 & Appendix A (, stability) | `Papers/arxiv_2610_15775/RosenbrockWStability.lean` | Stability function `R(z) = P(z) / (1 - γ̂ z)³`, unique determination of `γ̂ = 1 - 1 / √2` from `lim_{|z| → ∞} R(z) = 0`, `E`-polynomial identity `E(y) = γ̂⁴ y⁴ + γ̂⁶ y⁶ ≥ 0`, `A`-stability and `L`-stability on the closed left half-plane |
| Section 3.3 (, projection/lift) | `Papers/arxiv_2610_15775/HEVIProjection.lean` | Nodal and column restriction/lift matrices `P`, `L` (`L = Pᵀ`, `P L = I`), approximate HEVI Jacobian `J = L J^V P`, equivalence of full 5-variable stage solve with 3-variable vertical solve plus orthogonal horizontal/vertical momentum lift |
| Section 3.3 (, vertical Jacobian) | `Papers/arxiv_2610_15775/HEVIJacobian.lean` | Momentum flux tensor and normal projection identities, vertical acoustic flux and Jacobian eigenstructure (`0, ±c`), Rusanov-type interface flux, no-flux wall boundary operators, block-tridiagonal column Jacobian `verticalJacobian` |
| Section 3.3 (, exact linearization) | `Papers/arxiv_2610_15775/HEVILinearization.lean` | Exact Frechet derivative `hasFDerivAt_verticalResidual` of the nonlinear vertical DGSEM column residual `verticalResidual` at EOS-linearized slope `α = γ p / (ρθ)` |
| Sections 4 & 4.1 | `Papers/arxiv_2610_15775/LocalSchurElimination.lean` | General `2 × 2` and upper-triangular `3 × 3` Schur-complement linear-system equivalence, element-local `3 × 3` variable-grouped block structure (`A₁₂ = 0`, diagonal `A₁₁`, `A₂₂`), reduction to `(N + 1) × (N + 1)` vertical-momentum `localSchurComplement` |
| Section 4.2 | `Papers/arxiv_2610_15775/GlobalSchurCondensation.lean` | Column system `columnSystemMatrix`, block-diagonal interior elimination, two-sided global Schur condensation (`4 N_z × 4 N_z`, heptadiagonal `IsBanded 3 3`), one-sided hybrid condensation (uniform `3 N_z × 3 N_z`, banded `IsBanded 4 5`), solution equivalence |
| Appendix B | `Papers/arxiv_2610_15775/LinearInvariants.lean` | `IsLinearInvariant`, `HasJacobianInvariant`, stage-by-stage Rosenbrock–W linear-invariant conservation, `W_ϱ` and `W_{ϱθ}` invariance of `verticalResidual` and `verticalJacobian`, global multi-column HEVI conservation |
