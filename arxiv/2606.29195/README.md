# Second-Order Area/Volume-Preserving PFEMs for Surface Diffusion via Simpson--Boole Geometric Identities

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of the mathematical definitions, discrete geometric variation identities, exact area/volume conservation theorems, Newton-type linearizations, and equidistant Lagrange finite-difference weights from Zhiqing Pan, Jiwei Jia, and Lian Zhang (`arXiv:2606.29195`). All results are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Second-Order Area/Volume-Preserving PFEMs for Surface Diffusion via Simpson--Boole Geometric Identities*
- **Author(s)**: Zhiqing Pan, Jiwei Jia, Lian Zhang
- **Copyright**: Copyright © 2026 Zhiqing Pan, Jiwei Jia, Lian Zhang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2606.29195 (`arXiv:2606.29195v1`); arXiv math.NA (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

The formalization covers all analytical definitions, geometric variation identities, fully discrete finite-element schemes, exact conservation theorems, Lagrange-multiplier energy-stabilization compatibility, Newton-type solver linearizations, and equidistant finite-difference coefficient formulas in Sections 2–3 and Appendices A–B of `arXiv:2606.29195`. Empirical numerical tables and benchmark plots in Section 4 are outside the scope of formal proof.

## Module Structure

| Source Section / Statement | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Section 2.1–2.2 (`eq:quad-X-2d`, `eq:dA-dalpha`, `eq:area-identity-2d`) | `Papers/arxiv_2606_29195/Curve2D.lean` | `edgeVec2D`, `edgeLen2D`, `unitNormal2D`, `massLumpedInner2D`, `stiffnessInner2D`, `enclosedArea2D`, `areaPairing2D`, `quadInterp2D`, `hasDerivAt_enclosedArea2D_quadInterp2D`, `enclosedArea2D_sub_eq_simpson`, `unitSquare2D` |
| Section 2.3–2.4 (`eq:BGN1-predictor-2d`–`eq:R2-2d`, `thm:area-conservation-2d`) | `Papers/arxiv_2606_29195/Scheme2D.lean` | `IsBgn1Predictor2D`, `spNormal2D`, `IsBgnAcStep2D`, `IsBgnAcTrajectory2D`, `two_step_area_conservation_2d`, `exact_area_conservation_2d`, `IsBgnAcStabilizedStep2D`, `two_step_area_conservation_2d_stabilized`, `residual2D₁`, `residual2D₂`, `newtonJacobian2D₁`, `newtonJacobian2D₂`, `residual2D_linearization_exact` |
| Section 3.1–3.2 (`eq:discrete-J-3d`–`eq:volume-identity-3d`) | `Papers/arxiv_2606_29195/Surface3D.lean` | `SurfaceMesh3D`, `IsClosedSurfaceMesh`, `orientedAreaVec3D`, `triangleArea3D`, `unitNormal3D`, `massLumpedInner3D`, `surfaceGrad3D`, `dirichletInner3D`, `enclosedVolume3D`, `volumeFluxPairing3D`, `quadInterp3D`, `halfStepGeomMinus3D`, `halfStepGeomPlus3D`, `hasDerivAt_enclosedVolume3D_quadInterp3D`, `enclosedVolume3D_sub_eq_boole`, `octahedronMesh`, `octahedronMap` |
| Section 3.3 & Appendix B (`eq:BGN1-predictor-3d-full`–`eq:scheme-3d`, `thm:volume-conservation-3d`, `app:solver-3d`) | `Papers/arxiv_2606_29195/Scheme3D.lean` | `IsBgn1Predictor3D`, `spNormal3D`, `IsBgnVcStep3D`, `two_step_volume_conservation_3d`, `exact_volume_conservation_3d`, `orientedAreaVecDeriv3D`, `hasDerivAt_orientedAreaVec3D`, `residual3D₁`, `residual3D₂`, `newtonJacobian3D₁`, `newtonJacobian3D₂`, `IsNewtonStep3D`, `residual3D₁_const_two_tau`, `tetrahedronMesh` |
| Appendix A (`app:fd-coeff`, `eq:D-mminus`–`eq:D-mplus`) | `Papers/arxiv_2606_29195/FiniteDifferenceCoeffs.lean` | `equidistantNode`, `equidistantLagrangeBasis`, `harmonicSum`, `fdCoeff`, `lagrangeBasis_derivative_eval_eq`, `poly_derivative_eq_sum_fdCoeff`, `fdCoeff_unique`, `poly_time_derivative_eq_sum_fdCoeff`, `quadTimeDerivLeft`, `quadTimeDerivMid`, `quadTimeDerivRight` |
| Umbrella re-export | `Papers/arxiv_2606_29195.lean` | Re-exports all modules in `namespace Papers.arxiv_2606_29195` |
