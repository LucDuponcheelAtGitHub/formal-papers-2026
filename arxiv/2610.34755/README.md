# A High-Order Geometric-Compatible DGSEM with Subcell Limiting for the GPR System

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

- **Author**: Jielin Yang
- **Preprint**: `arXiv:2610.34755v1` (`arXiv math.NA`, 2026) — https://arxiv.org/abs/2610.34755
- **Umbrella Module**: `Papers.arxiv_2610_34755` (`Papers/arxiv_2610_34755.lean`)
- **Axiom Footprint**: Proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`); zero external megatheorem axioms and zero assumed open-conjecture hypotheses.

## Overview & Scope

This directory contains a Lean 4 formalization of the mathematical theory, numerical schemes,
subcell oscillation indicators, temporal mass-drift analysis, and analytical benchmark structures in
`arXiv:2610.34755` (*"A High-Order Geometric-Compatible DGSEM with Subcell Limiting for the GPR
System"*).

In the reduced Godunov–Peshkov–Romenski (GPR) continuum mechanics model, mass density is not evolved
as an independent state variable; instead it is recovered algebraically from the determinant of the
`3 × 3` distortion matrix via $\rho = \rho_0 \det A$. Preserving exact discrete mass conservation at
the semidiscrete level therefore requires discrete geometric compatibility between the nonconservative
distortion discretization and a conservative numerical mass flux. All analytical definitions,
lemmas, propositions, theorems, corollaries, and mathematical remarks from Sections 2–7 and
Appendices A–B of the compiled `main.tex` source are formalized and proved under standard Lean
axioms inside `namespace Papers.arxiv_2610_34755`.

Empirical CFD run tables and plotted shock-tube/explosion/rotor profiles in Section 7 report
floating-point simulation outputs rather than analytical theorems, while the analytical benchmark
PDE solutions, constitutive admissibility properties, convergence-rate formulas, and concrete
scheme instantiations in Section 7 are formalized directly. Lines 3441–3497 of `main.tex`
(`\subsubsection{Strong two-shock fluid Riemann problem}`) appear inside a `\begin{comment}...\end{comment}`
block in the source preprint and are excluded as uncompiled text.

## Formalization Notes

None.

## Module Structure & Source Correspondence

| Lean Module | Source Sections | Key Formalized Contents |
| :--- | :--- | :--- |
| `Papers/arxiv_2610_34755/ModelAlgebra.lean` | §3.1.2–§3.1.3, App. B.1 | Frobenius inner product and norm, Lemma B.1 constrained minimum-change Frobenius projection (`frobeniusMinProj_unique_minimizer`), cofactor rank-one projector, 3D Levi-Civita tensor cross product, exact cofactor/determinant tensor-cross representations, and two-state determinant jump polarization (`det_sub_eq_polarization`). |
| `Papers/arxiv_2610_34755/Model.lean` | §2.1–§2.2, §3.1.1 | Full and reduced GPR state spaces with `NormedAddCommGroup` and `NormedSpace ℝ` instances (`ConsBlock`, `ReducedGPRState`), hyperelastic thermodynamic closures (`GPRClosure`), thermodynamic derivative laws (`hasDerivAt_stiffenedGasEnergy_density`, `hasDerivAt_bartonEnergy_entropy`, `hasDerivAt_bartonEnergy_density`), isochoric distortion relaxation (`IsIsochoricSource`), and stiffened-gas (`stiffenedGasGPRClosure`) and Barton–Romenski (`bartonRomenskiGPRClosure`) closures. |
| `Papers/arxiv_2610_34755/PlanarModel.lean` | §2.3, §3.1.1 | Continuum determinant and recovered-density companion laws (`continuous_companion_det`, `continuous_companion_density`), planar 2D–3C distortion and vector embeddings (`planarDistortionEmbed`, `PlanarReducedGPRState`), and decoupled out-of-plane `A_{33}` evolution (`planar_A33_evolution`). |
| `Papers/arxiv_2610_34755/FVCore.lean` | §3.1.1, §3.1.4–§3.2 | Exact Dal Maso–LeFloch–Murat straight-path distortion jump integral (`dlmStraightPathJumpA_eq`), baseline fluctuations, Tadmor-type determinant defect (`baselineDetDefect_eq`), Lemma 3.1 projected nondissipative distortion pair (`lem_G_core_companion`), smooth equal-state regularity (`gcFluctA_smooth_equal_state_regularity`), and Lemma 3.2 projected Lax–Friedrichs dissipation (`lem_G_PLF`). |
| `Papers/arxiv_2610_34755/FV.lean` | §3.3, Rem. 3.2, App. B.2–B.3 | Complete interface GC-FV operators (`gcfvCellRHS`), Lemma B.2 fixed-normal exchange and normal-reversal orientation identities (`lem_app_GC_exchange_orientation`), Theorem 3.3 cellwise GC-FV companion law (`thm_GC_FV`), Remark 3.2 path-space singularity and endpoint Gram-rank infeasibility (`rem_G_path_regularity`), and Appendix B.3 path-sum defects and cubic/linear bounds (`pathDefects_eq`, `app_GC_path_estimates`). |
| `Papers/arxiv_2610_34755/AcousticTensor.lean` | §3.3.2, App. A | Isentropic hydrodynamic pressure and hyperelastic shear-energy derivatives, normal traction linearization (`acousticAction`, `hasDerivAt_planeWave_mechanicalTraction`), hyperelastic symmetry (`acousticAction_symm`), Schur-complement characteristic polynomial factorization (`det_sub_frozenMechJacobian_eq`, `det_sub_planarFrozenMechJacobian_eq`), planar eigenvalues (`acousticLargestEig_is_root_and_ge_diag`), reference limits, and calibrated LF speeds (`finiteDeformationLFSpeed`, `activeJLFSpeed`). |
| `Papers/arxiv_2610_34755/DGScheme.lean` | §4.1–§4.2, §4.3.1 | 2D Cartesian elements, Legendre–Gauss–Lobatto (LGL) summation-by-parts stiffness/skew identities (`sbp_identities_gll`, `scalarSBPLift_balance`), two-point flux consistency/symmetry and arithmetic-mean bridges (`centralYFlux_eq_arithmeticMeanFlux`, `isConsistentFlux_gcfvYFlux`, `isConsistentFlux_gcfvDensityFlux`), strong-form two-point GC-DG (`gcdgRHS`), Theorem 4.1 nodal density companion compatibility (`thm_GC_DG_compatibility`), and constant-state preservation (`gcdgRHS_const_state`). |
| `Papers/arxiv_2610_34755/SubcellAlgebra.lean` | §4.3.1–§4.3.2 | 1D conservative SBP prefix subcell fluxes (`consPrefixFlux_sub_eq`), Rueda-Ramírez–Gassner (RRG) nonconservative telescoping (`rrgFluctPlus_add_rrgFluctMinus_eq`), high-order conservative `Y`/`ρ` subcell rewrites (`gcdgRHS_Y_eq_subcell`, `gcdgDensitySpatialOp_eq_subcell`), Remark 4.1 endpoint subcell compatibility (`rem_G_endpoint_subcell`), and `J` subcell equivalence (`gcdgSpatialOp_J_eq_subcell`). |
| `Papers/arxiv_2610_34755/DGSubcell.lean` | §4.3–§4.4 | Projected subcell distortion fluctuations (`projSubcellFluctAMinusX`..`projSubcellFluctAPlusY`), Lemma 4.2 (`lem_GC_DG_A_subcell_equivalence`), Theorem 4.3 complete subcell equivalence and nodal companion law (`thm_GC_DG_subcell_equivalence`), low-order subcell GC-FV (`gcfvLowSubcellRHS`, `gcfvLowSubcell_density`), and boundary flux matching (`low_high_boundary_flux_eq`). |
| `Papers/arxiv_2610_34755/GlobalMesh.lean` | §4.5 | Global conforming FV and Cartesian DG meshes (`FVGlobalMesh`, `CartesianDGMesh`, `IsConformingDGTrace`), conforming trace builder (`conformingMeshTraces`), Theorem 4.4 global and periodic semidiscrete mass conservation (`thm_global_semidiscrete_mass`), concrete `2 × 2` periodic/open meshes, and joint non-vacuity (`fv_global_mesh_2x2_joint_nonvacuity`, `dg_global_mesh_2x2_joint_nonvacuity`). |
| `Papers/arxiv_2610_34755/Indicators.lean` | §5.2.1–§5.2.2 | 1D/2D nodal-to-Legendre modal transform (`nodalToLegendre1D`, `nodalToModalScalar`), Parseval modal energy identities (`integral_modalScalarEval_sq`), scale-aware roundoff floors, directional modal energy ratios, clipped-logistic Persson sensors (`clippedLogistic`, `modalAlphaFull`, `modalAlphaTop`, `elementNodalModalAlpha`), and deviatoric distortion indicator (`deviatoricDistortionSensor`). |
| `Papers/arxiv_2610_34755/FaceJumpIndicators.lean` | §5.2.2–§5.2.3, Rem. 5.1–5.2 | Unit-interval `ℝ[X]` chain rule and `m`-fold nodal derivative face jumps (`unitNodalDeriv1D`, `nodalNormalizedFaceJumpScalar`..`Mat3`), directional `CartesianDGMesh` patches (`patchDirX`, `patchDirY`), highest-shell modal energy weights (`highShellWeight`), `meshElementIndicator`, `C_OE` antitonicity (`meshElementIndicator_antitone_cOE`), and constant-patch vanishing (`constant_state_indicator_eq_zero`). |
| `Papers/arxiv_2610_34755/SubcellLimiter.lean` | §5.0–§5.1, §5.3 | Generic cell-average limiter determinant obstruction (`generic_limiter_obstruction_counterexample`), elementwise high–low subcell residual blending, Theorem 5.1 companion law and global mass/`Y` conservation (`thm_SC_companion_blending`, `blendedSubcellRHS_global_Y_balance`), indicator–blending recovery (`blended_degreeDependentIndicator_const_recovery`), and local interfacewise subcell blending (`local_subcell_blend_companion`, `localBlendedSubcellRHS_global_Y_balance`). |
| `Papers/arxiv_2610_34755/SubcellBenchmarks.lean` | §5.1–§5.3, §7.2, §7.5 | Multi-element `2 × 2` periodic and open-boundary subcell-blending joint non-vacuity (`subcell_blending_2x2_joint_nonvacuity`), and admissible intended-domain instantiations with derived acoustic eigenvalues (`acousticLargestEig_BR_reference`, `acousticLargestEig_SG_isotropic`) on five-wave Barton–Romenski copper (`rp2_copper_riemann_joint_nonvacuity`), seven-wave active-`J` GPR (`rp3_seven_wave_activeJ_nonvacuity`), and cylindrical elastoplastic shock relaxation (`cylindrical_elastoplastic_relaxation_properties`). |
| `Papers/arxiv_2610_34755/TimeIntegration.lean` | §6, Rem. 6.1 | Three-stage Shu–Osher SSP–RK3 (`ssprk3Step`), stage boundary-flux accumulation (`ssprk3AccumBoundaryFlux`), 3-point Gauss–Lobatto quadrature correspondence, general order-$p$ accumulated mass-drift bound (`order_p_accumulated_mass_drift`), localized Banach-space $O(\Delta t^4)$ SSP–RK3 local truncation error (`ssprk3Step_fourth_order_local_error`), and Remark 6.1 $O(\Delta t^4)$ one-step / $O(\Delta t^3)$ global mass-drift bounds (`rem_ssprk3_local_and_global_mass_drift`). |
| `Papers/arxiv_2610_34755/DiscreteMassDrift.lean` | §6, Rem. 6.1 | Cubic-scaling proof that `dgGlobalMass` is not globally Lipschitz (`not_globally_lipschitz_dgGlobalMass`), open admissible nodal domain `admissibleDGFieldSet`, $C^3$/$C^\infty$ smoothness of stiffened-gas DG operators (`contDiffOn_gcdgRHS_stiffenedGas`, `contDiffOn_dgBoundaryMassFlux`, `contDiff_dgGlobalMass`), and end-to-end SSP–RK3 mass-drift instantiations (`periodic_bernoulli_relaxation_mass_drift`, `open_equilibrium_mass_drift`). |
| `Papers/arxiv_2610_34755/TimeAndBenchmarks.lean` | §7.1 | Discrete nodal $L^2$ error and temporal mass-drift refinement-rate diagnostics (`discreteNodalL2Error`, `refinementOrder`, `maxNormalizedMassDrift`) and the exact smooth time-dependent 2D translating isentropic vortex solution of the continuum GPR/Euler PDEs (`vortex_exact_gpr_solution`), proving thermodynamic admissibility, $\rho_0 \det A = \rho_e$ for all $(t, x)$, `DistortionPDEAt`, mass conservation, momentum conservation, and total-energy conservation. |

## Shared Mathematical Foundations Used

The formalization states its operators and theorems directly on shared `Mathlib`, `TauCeti`, and
`PaperLib` carriers, including:

- `Matrix.cofactor` (`PaperLib.LinearAlgebra.Matrix.CofactorMinor`) and
  `TauCeti.Analysis.Matrix.Frobenius` (`⟪X, Y⟫_ℝ`) together with
  `TauCeti.Analysis.Calculus.FDeriv.Det.Basic` for `3 × 3` / `2 × 2` distortion cofactors,
  Frobenius inner products, and determinant Fréchet derivatives;
- `Elasticity.deviatoric` (`PaperLib.Analysis.Elasticity.WalpoleProjector`) for Walpole
  deviatoric projections and Frobenius orthogonal decompositions;
- `gllRefNodes`, `gllRefWeights`, `gllDiffMatrix`, `isFSBPOperator_gll`, `nodalExpansion2D`, and
  `IsConsistentFlux` / `IsSymmetricFlux` / `arithmeticMeanFlux`
  (`PaperLib.NumericalAnalysis.SummationByParts.CurvilinearTensor`,
  `PaperLib.NumericalAnalysis.SummationByParts.TwoPointFlux`,
  `PaperLib.NumericalAnalysis.DiscontinuousGalerkin.NodalAdvection`) for LGL quadrature weights,
  SBP differentiation matrices, consistent symmetric two-point fluxes, and 2D nodal polynomials;
- `Polynomial.legendre`, `Polynomial.integral_legendre_mul_legendre`, and
  `Quadrature.gaussLobatto3Unit` (`PaperLib.Analysis.SpecialFunctions.SphericalHarmonics.Legendre`,
  `PaperLib.Analysis.Approximation.LegendreProjection`,
  `PaperLib.NumericalAnalysis.Quadrature.GaussLobatto`) for modal Legendre sensors, Parseval
  identities, and 3-point Gauss–Lobatto temporal flux quadrature;
- `shuOsherStages`, `shuOsherRK3Tableau`, `shuOsherRK3_strong_stability`, and
  `norm_iterate_sub_le_gronwallEnvelope`
  (`PaperLib.NumericalAnalysis.TimeIntegration.RungeKutta`) for SSP–RK3 time integration and
  discrete Grönwall global error propagation.

## Source & Attribution

- **Title**: *A High-Order Geometric-Compatible DGSEM with Subcell Limiting for the GPR System*
- **Author(s)**: Jielin Yang
- **Copyright**: Copyright © 2026 Jielin Yang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2610.34755 (`arXiv:2610.34755`); arXiv math.NA (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and this `README.md` file are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
