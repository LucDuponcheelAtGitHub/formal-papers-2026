# Incremental Aggregation on the Grassmannian for Asynchronous Eigenspace Computation (`arXiv:2608.04406`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Incremental Aggregation on the Grassmannian for Asynchronous Eigenspace Computation*
- **Author(s)**: Xiaolu Wang, Jiang Hu, Hoi-To Wai
- **Copyright**: Copyright © 2026 Xiaolu Wang, Jiang Hu, Hoi-To Wai (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2608.04406 (`arXiv:2608.04406v1`); arXiv math.OC (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This directory contains a complete, `sorry`-free Lean 4 formalization of the mathematical definitions, geometric lemmas, basin-invariance guarantees, and linear convergence / iteration complexity theorems from *Incremental Aggregation on the Grassmannian for Asynchronous Eigenspace Computation* (`arXiv:2608.04406`, `grassia-arxiv.tex`).

All declarations live inside `namespace Papers.arxiv_2608_04406` and are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) on canonical Stiefel/Grassmannian and spectral carriers from `Mathlib`, `TauCeti`, and `PaperLib.Analysis.Matrix.PrincipalAngles`.

## Module Map & Paper Correspondence

| Lean Module | Paper Section / Labels | Main Formalized Results |
| :--- | :--- | :--- |
| `Papers/arxiv_2608_04406.lean` | Root umbrella | Re-exports all eleven formalization modules below. |
| `Papers/arxiv_2608_04406/Defs.lean` | Sections 1–3 | Finite-sum Rayleigh trace objective `compObj`, `totalObj`, Grassmannian tangent projection `grassmannTangentProj`, Riemannian gradients `compRiemGrad` (with shift invariance `compRiemGrad_add_smul_one`), `totalRiemGrad`, spectral gap `eigengap`, spreads `spectralSpread`, `avgSpectralSpread`, Grassmannian logarithm `grassmannLog`, asynchronous trajectory structure `GrassiaTrajectory`, constructive existence (`exists_grassiaTrajectory`, `exists_synchronous_grassiaTrajectory`), and stepsize bounds `cPo`, `etaZero`, `basinB`, `basinA`, `basinR`, `AdmissibleEtaComp`, `etaLoc`. |
| `Papers/arxiv_2608_04406/OneStepAnalysis.lean` | Section 3.2, Appendix B | Euclidean Lipschitz continuity `compRiemGrad_lipschitz`, aggregate gradient bounds (`GrassiaTrajectory.G_spectralNorm_le`, `GrassiaTrajectory.G_norm_le`), polar retraction injectivity & affine representation (`polar_step_injective`, `GrassiaTrajectory.polar_step_injective`), one-step geodesic bound (`GrassiaTrajectory.geodesicDist_step_le`), Grassmannian logarithm decomposition (`GrassiaTrajectory.grassmannLog_decomp`), and one-step descent inequality (`GrassiaTrajectory.one_step_descent`). |
| `Papers/arxiv_2608_04406/EigenspaceGeometry.lean` | Section 3.1, Appendix A.1–A.2, Appendix C | Ordered spectral decomposition (`orderedEigenvalue`, `IsOrderedEigenbasis`, `exists_isOrderedEigenbasis`, `leadingEigenspaceBasis`), angular neighborhood `angularNeighborhood`, block commutator energy identity `gradient_energy_identity`, case-split CS decomposition value-gap identity `exists_csDecomposition_value_gap`, and two-sided chordal/geodesic objective-gap bounds (`totalObj_sub_optObjValue_chordal_bounds`, `totalObj_sub_optObjValue_geodesic_bounds`, `totalObj_sub_optObjValue_geodesic_bounds_of_isMin`). |
| `Papers/arxiv_2608_04406/AngleDependentPL.lean` | Section 3.1, Appendix A.3 | Tight angle-dependent Riemannian Polyak–Łojasiewicz inequality `angle_dependent_gradient_dominance` / `angle_dependent_gradient_dominance_of_isMin`, uniform PL bound `uniform_pl_on_angularNeighborhood`, and sharpness construction `angle_dependent_gradient_dominance_tightness`. |
| `Papers/arxiv_2608_04406/GrassmannWeakConvexity.lean` | Section 3.3, Appendix C.1 (`\label{prop:max-angle}` preliminary) | Strict monotonicity of `θ / tan θ` on `(0, π / 2)` (`strictAntiOn_div_tan`, `div_tan_mul_sin_sq_le_mul_sin_mul_cos`) and weak quasi-convexity of the trace objective on `Gr(d, k)` (`totalObj_weak_quasi_convex_of_isMinOn`, `totalObj_weak_quasi_convex`, `totalObj_uniform_weak_quasi_convex`). |
| `Papers/arxiv_2608_04406/GrassmannCosineLaw.lean` | Section 3.3, Appendix C | Geodesic triangle inequality `grassmannGeodesicDist_triangle`, logarithmic upper bound `grassmannGeodesicDist_le_norm_grassmannLog_sub`, and cosine-law geodesic inequality `grassmann_cosine_law` (`dist_Gr^2(Z, Y) ≤ ‖Log_X(Y)‖_F^2 + ‖Log_X(Z)‖_F^2 - 2 ⟪Log_X(Z), Log_X(Y)⟫_F`). |
| `Papers/arxiv_2608_04406/BasinInvariance.lean` | Section 3.3, Appendix C.1 | Lyapunov potential `lyapunovGamma`, `lyapunovVal`, and basin invariance `lyapunov_basin_invariance` (`dist_Gr(W^t, W*) ≤ α` and `W^t ∈ 𝒱_α` for all `t ≥ 0` under bounded staleness `τ` and admissible stepsize `η`). |
| `Papers/arxiv_2608_04406/Convergence.lean` | Section 3.4, Appendix D.1 | Delayed scalar recurrence `delayed_sequence_recurrence`, broad-basin linear convergence (`broad_basin_obj_linear_convergence`, `broad_basin_linear_convergence`), and concrete radius evaluation `concrete_stepsize_convergence` (`ζ = π / (3 √2)`, `α = π / 3`). |
| `Papers/arxiv_2608_04406/IterationComplexity.lean` | Section 3.4 | Broad-basin iteration complexity `broad_basin_iteration_complexity`, largest-stepsize prefactor scaling `broad_basin_largest_stepsize_scaling`, and end-to-end `𝒪(δ⁻¹ log(1/(δε)))` / `𝒪(τ δ^{-3/2} log(1/(δε)))` bound `broad_basin_largest_stepsize_complexity`. |
| `Papers/arxiv_2608_04406/LocalConvergence.lean` | Section 3.4, Appendix D.2 | Sharper local linear convergence `sharper_local_linear_convergence` (`F(W^0) - F* ≤ 4 δ / 9`), asymptotic local complexity `asymptotic_iteration_complexity`, largest-stepsize scaling `local_largest_stepsize_scaling`, and end-to-end `𝒪((τ + 1) δ⁻¹ log(1/ε))` bound `local_largest_stepsize_complexity`. |
| `Papers/arxiv_2608_04406/ShiftInvarianceAndWitnesses.lean` | Section 3.4 (shift-invariance & joint witnesses) | Componentwise shift invariance of eigenvalues, eigengap, spectral spreads, objective gap, and GRASSIA trajectories (`orderedEigenvalue_add_smul_one`, `eigengap_add_smul_one`, `spectralSpread_add_smul_one`, `avgSpectralSpread_add_smul_one`, `totalObj_sub_optObjValue_add_smul_one`, `grassia_trajectory_shift_invariant`), stationary witness `grassia_nonvacuous_witness_fin2_fin1`, and asynchronous non-stationary joint witness `grassia_async_nonstationary_witness_fin2_fin2`. |

## Scope

- Every theoretical definition, lemma, proposition, theorem, and corollary in Sections 2–3 and Appendices A–D of `arXiv:2608.04406` is formalized and proved with zero `sorry`s.
- Numerical simulation plots in Section 4 are empirical illustrations rather than mathematical theorems and are out of scope.

## Formalization Notes

None.
