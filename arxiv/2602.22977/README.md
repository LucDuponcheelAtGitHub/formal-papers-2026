# Coupling between Phase Separation and Geometry on a Closed Elastic Curve: Free Energy Minimization and Dynamics

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Hanchun Wang, Ronojoy Adhikari, and Michael E. Cates**, *Coupling between Phase Separation and Geometry on a Closed Elastic Curve: Free Energy Minimization and Dynamics*, `arXiv:2602.22977v2` (J. Chem. Phys. 164, 234902 (2026); DOI: `10.1063/5.0331589`).

All declarations live in `namespace Papers.arxiv_2602_22977` and are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Scope

Every analytical definition, kinematic identity, variational derivation, nondimensionalization scaling, sharp-interface proposition (Appendix C Propositions 1–5), continuous gradient-flow dissipation law, exact PDE conservation law (turning number, total concentration mass, dimensionless coverage, and geometric loop closure), and truncated Fourier representation property in `arXiv:2602.22977v2` is formalized and proved in Lean 4 on canonical real, complex, Euclidean, $L^2$, and smooth submanifold-chart carriers. Sections IV–V numerical optimization sweeps (`trust-constr`), Dedalus pseudo-spectral/SBDF2 simulations, and phase-diagram plots are empirical computational illustrations rather than mathematical theorems and are noted as such.

No formalization divergences were encountered; see `## Formalization Notes`.

## Module Overview

| Module | Source Coverage | Key Results |
|:--- |:--- |:--- |
| `Papers/arxiv-2602.22977/Frenet.lean` | Section II.B (`sec: kinematics`, Eqs. (4)–(7)), Sections II.C, II.E, Appendices A.1 & B | Planar Frenet frame `(unitTangentVec, unitNormalVec, rot90)`, arclength operators `(arcDeriv, arcDeriv2)`, curve reconstruction `(reconstructAngle, reconstructCurve)`, geometric closure (`closureVector`, `IsClosedLoop`), turning number (`totalTurning`, `HasTurningNumber`), total concentration and dimensionless coverage, and circular-loop benchmark. |
| `Papers/arxiv-2602.22977/FreeEnergy.lean` | Sections II.D–II.E, III.B, Appendix B (`secapp: nondimension`) | Double-well potential $W(c) = \frac{1}{4}c^2(1-c)^2$, Bogomol'nyi interfacial tension lower bound, dimensional and nondimensional bending/metric/well/interface/field/total free energies, uniform $N=0$ circular branch, characteristic scales $(L_0, E_0, T_0)$, and dimensionless rescaling theorems. |
| `Papers/arxiv-2602.22977/Kinematics.lean` | Sections II.B–II.C, Appendix A.1 (`secapp: variation`) | Smooth evolving planar curves (`EvolvingPlanarCurve`), Schwarz mixed-partial proofs of $\partial_t h$, $\partial_t g$, $\partial_t \theta$, and $\partial_t \kappa$, expanding/rotating circle benchmark (`expandingCircleCurve`), and Lagrangian/Eulerian concentration advection-continuity transport. |
| `Papers/arxiv-2602.22977/SharpInterface.lean` | Section III.A, Section V.B, Appendix C (`prop: optimal_kappa`, `prop:no_kink`) | $L^2([0, L])$ bending minimization and a.e. uniqueness of $\kappa^*(s) = \kappa_0 c(s) + \lambda$ (Proposition C.1), matching coverage $C^* = m / \kappa_0$ and $\kappa_0 < 0$ asymmetry, uniform $L^2$ curvature bounds from diffuse Cahn-Hilliard energies, $C^{0,1/2}$ Hölder continuity of the tangent angle, exclusion of kinks, and $C^1$ regularity of reconstructed curves (Proposition C.2). |
| `Papers/arxiv-2602.22977/ArcConcatenation.lean` | Sections III.A–III.C, Appendix C (Propositions C.3–C.4) | Complex-plane circular-arc concatenation (`arcDisplacement`, `IsClosedArcConfiguration`), equivalence with $C^1$ curve reconstruction (`reconstructedCurve_piecewiseArcCurvature_closed_iff`), evenness of closed alternating cycles (`even_of_alternating_cycle`), finiteness and open-dense non-genericity of $N=2$ closure (Proposition C.3), regular-$M$-gon equal-split closure for even $N = 2M \ge 4$ (Proposition C.4), and $C = 0.43, 0.5$ benchmarks. |
| `Papers/arxiv-2602.22977/ClosureManifold.lean` | Section III.B, Appendix C (`prop:local_manifold_closure`, Proposition C.5) | $(2M-2)$-dimensional admissible perturbation subspace (`admissibleTangentSubspace`), closure map `admissibleClosureMap`, strict Fréchet derivative and rank-$2$ surjectivity for $M \ge 2$, smooth $(2M-4)$-dimensional `Dynamics.SubmanifoldChart`, local isolation for $N=4$, $(N-4)$-dimensional non-equal-split closed families for $N \ge 6$, and $N=4, 6$ benchmark verifications at $C = 0.43, \kappa_0 = 3$. |
| `Papers/arxiv-2602.22977/VariationalForce.lean` | Sections II.D–II.E, Appendix A.2 (`eq:stretch_gradients`, `eq: bend_gradient`, `eq: field_gradient`) | Chemical potential $\mu$, chemical stress $\mathcal{P}$, stretching/bending/field shape force densities $(F_t, F_n)$, overdamped velocities $(v_t, v_n)$, Cahn-Hilliard flux $J = -M\partial_s \mu$, and periodic integration-by-parts variational identities. |
| `Papers/arxiv-2602.22977/FirstVariation.lean` | Section II.D (`eq:shape_deriv_def`), Appendix A.2 | Parametric Leibniz differentiation under the interval integral (`hasDerivAt_intervalIntegral_of_contDiffOn_one`) and exact `HasDerivAt` first-variation laws for $E_{\mathrm{metric}}$, $E_{\mathrm{bending}}$, $E_{\mathrm{field}}$, and $\mathcal{E}$ on `EvolvingPlanarCurve`. |
| `Papers/arxiv-2602.22977/GradientFlow.lean` | Section II.E (`eq:evolution_gkc`, `eq:vt_vn`), Section V.C, Appendix D.2 (`eq:dXdt_raw`) | Coupled Willmore-Cahn-Hilliard `GradientFlowTrajectory` PDE system, exact free-energy dissipation rate (`hasDerivAt_ndTotalEnergy`) and monotonicity (`antitoneOn_ndTotalEnergy`), and exact continuous conservation of turning number, total concentration mass, dimensionless coverage, and geometric loop closure. |
| `Papers/arxiv-2602.22977/GradientFlowBenchmarks.lean` | Sections II.E, IV.A, V.C, Appendices D.1–D.2 | Concrete positive-parameter equilibrium circle (`coupledCircleEquilibriumTrajectory`), strictly dissipative non-stationary expanding Willmore circle (`willmoreExpandingCircleTrajectory`), and truncated Fourier series properties (`fourierTruncated`, zero-mode adjustment and $\partial_\sigma F$ zero-mode annihilation). |
| `Papers/arxiv-2602.22977.lean` | Umbrella export | Re-exports all ten modules under `Papers.arxiv_2602_22977`. |

## Formalization Notes

None. All compiled mathematical definitions, variational and kinematic equations, conservation laws,
and sharp-interface propositions (`arXiv:2602.22977v2`) formalize directly on canonical real,
complex, Euclidean, $L^2$, and smooth submanifold-chart carriers under standard Lean axioms without
statement modifications.

## Source & Attribution

- **Title**: *Coupling between Phase Separation and Geometry on a Closed Elastic Curve: Free Energy Minimization and Dynamics*
- **Author(s)**: Hanchun Wang, Ronojoy Adhikari, Michael E. Cates
- **Copyright**: Copyright © 2026 Hanchun Wang, Ronojoy Adhikari, Michael E. Cates (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2602.22977 (`arXiv:2602.22977v2`); DOI: https://doi.org/10.1063/5.0331589; J. Chem. Phys. 164, 234902 (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
