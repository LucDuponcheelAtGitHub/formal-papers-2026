# Formalization of `arXiv:2604.05882`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Louis Shuo Wang's lecture note *Lecture Note for Bounded Controls in Continuous-Time and Control of Several Variables* (`ch8.tex`), proved entirely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero additional axioms.

## Source & Attribution

- **Title**: *Lecture Note for Bounded Controls in Continuous-Time and Control of Several Variables*
- **Author(s)**: Louis Shuo Wang
- **Copyright**: Copyright © 2026 Louis Shuo Wang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2604.05882 (`arXiv:2604.05882v1`); arXiv math.OC (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Completeness**: Formalizes all mathematical definitions, propositions, theorems, reductions, structural counterexamples, worked examples, and diagram structures across Part I (§§1.1–1.10) and Part II (§§2.2–2.7) of `ch8.tex` (with §§2.1, 2.8, and §3 consisting of expository motivation, advanced remarks, and bibliography).
- **Canonical carriers**: Built directly over `Mathlib`, `TauCeti`, and `PaperLib` optimal control and Carathéodory ODE machinery (`Dynamics.bolzaCost`, `Dynamics.pontryaginHamiltonian`, `Dynamics.IsPiecewiseAdmissibleProcess`, `Dynamics.pontryagin_maximum_principle_freeEndpoint_of_isLocalMin`, `Dynamics.bolzaCost_le_of_pontryagin_conic_transversality`, `Dynamics.quadControlObjective`, `Dynamics.fbsmSweep`, `Dynamics.relaxedSweep`, `OptimalControl.box_variational_iff_switching_ae`, `Optimization.normalCone`, `ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral`, `ODE.eqOn_zero_of_backwardAdjoint_terminal_zero`, `Set.projIcc`, `Matrix.PosDef`, `Matrix.PosSemidef`).

## Module Map

| Module | Coverage |
|:--- |:--- |
| `Papers/arxiv_2604_05882.lean` | Public barrel module re-exporting all submodules |
| `Papers/arxiv_2604_05882/Defs.lean` | Bolza cost, Hamiltonian evaluations, `IsAdmissibleProcess`, `clampInterval`, `SignConditionsMax`/`Min`, `ComplementaryMax`/`Min` |
| `Papers/arxiv_2604_05882/ScalarBoxAndFBSM.lean` | §§1.3–1.6, 1.8–1.9 & Figures 1–2 (variational sign logic, Proposition 1 projection formula, bang-bang/singular arcs, worked linear-quadratic example, damped/projected FBSM, multi-input normal cones) |
| `Papers/arxiv_2604_05882/PontryaginPrinciple.lean` | §1.10 Theorem 1 (scalar box PMP) & §2.2 Theorem 2 (smooth finite-horizon multi-state/multi-control PMP, componentwise Euclidean form, control bounds, minimization duality, zero-payoff specialization) |
| `Papers/arxiv_2604_05882/PontryaginSufficiency.lean` | §2.2 Mangasarian–Pontryagin sufficiency bridges (conic, free, fixed, mixed-coordinate endpoints) & non-vacuity witnesses (`scalar_box_control_witness`, `multistate_box_control_witness`) |
| `Papers/arxiv_2604_05882/LQRAndPostHoc.lean` | §2.5 Theorem 3 (Riccati symmetry, finite-horizon LQR feedback law, scalar LQR example) & §1.7 (post hoc truncation counterexample) |
| `Papers/arxiv_2604_05882/ExamplesAndReductions.lean` | §§2.3–2.4 (worked multi-state example, structural state elimination, bioreactor reduction) |
| `Papers/arxiv_2604_05882/HigherOrderAndIsoperimetric.lean` | §§2.6–2.7 (higher-order ODE reduction, second-order example, isoperimetric auxiliary-state conversion & worked example) |

## Source-to-Lean Correspondence (`ch8.tex`)

| Source Location | Statement / Topic | Lean Declaration(s) |
|:--- |:--- |:--- |
| §1.1–1.2 (`ch8.tex:78-148`) | Bolza problem, dynamics, Hamiltonian Definition, minimization Remark | `IsAdmissibleProcess`, `Dynamics.bolzaCost`, `Dynamics.pontryaginHamiltonian`, `pontryaginHamiltonian_real`, `pontryaginHamiltonian_euclidean` |
| §1.3 (`ch8.tex:150-190`) | Sign conditions, complementary conditions, one-sided variational derivation | `SignConditionsMax`, `ComplementaryMax`, `SignConditionsMin`, `ComplementaryMin`, `signConditionsMax_iff_complementaryMax`, `complementaryMax_of_oneSided_variational`, `ae_complementaryMax_iff_box_variational` |
| §1.4 (`ch8.tex:191-225`) | Proposition 1 (Projection formula) | `clampInterval`, `clampInterval_eq_projIcc`, `strictConcaveOn_quadHamiltonian`, `isMaxOn_quadHamiltonian_iff`, `eq_clampInterval_of_isMaxOn_quadHamiltonian`, `quadHamiltonian_maximizer_three_regimes` |
| §1.5 (`ch8.tex:226-250`) | Bang-bang switching & singular arc Remark | `isMaxOn_affineHamiltonian_iff`, `eq_ite_of_isMaxOn_affineHamiltonian`, `isMaxOn_affineHamiltonian_singular`, `signConditionsMax_of_isMaxOn_affineHamiltonian` |
| §1.6 (`ch8.tex:251-356`) | Linear-state quadratic-cost worked example & Figure 1 (`fig:bound-interior-bound`) | `workedExampleDynamics`, `workedExampleAdjoint`, `workedExampleOptControl`, `workedExampleOptState`, `workedExample_global_optimality_and_ae_unique`, `workedExample_bound_interior_bound_partition`, `fig1_bound_interior_bound_structure` |
| §1.7 (`ch8.tex:358-380`) | Why post hoc truncation is generally wrong | `postHocUnconstrainedControl_violates_bounds`, `postHocClippedControl_isAdmissible`, `postHocClippedControl_not_optimal` |
| §1.8 (`ch8.tex:381-426`) | Projected & damped forward-backward sweep method (FBSM) | `dampedFBSM`, `dampedFBSM_contractive_convergence`, `projectedBoxControlUpdate`, `projectedFBSM_fixedPoint_isMaxOn`, `projectedFBSM_damped_convergence` |
| §1.9 (`ch8.tex:427-498`) | Multi-input normal cones & Figure 2 (`fig:normal-cone`) | `gradient_mem_normalCone_of_isMaxOn`, `isMaxOn_iff_gradient_mem_normalCone_of_concaveOn`, `mem_normalCone_boxSet_iff_complementaryMax`, `isMaxOn_separableQuad_boxSet_iff`, `fig2_interior_normalCone`, `fig2_rightEdge_normalCone`, `fig2_topRightCorner_normalCone`, `fig2_topLeftCorner_normalCone` |
| §1.10 (`ch8.tex:500-529`) | Theorem 1 (PMP with box-constrained scalar control) | `pontryagin_box_scalar`, `pontryagin_box_scalar_real`, `scalar_box_control_witness` |
| §2.2 (`ch8.tex:548-637`) | Theorem 2 (Smooth finite-horizon PMP), componentwise form, bounds, endpoints | `pontryagin_smooth_finite_horizon`, `pontryagin_smooth_finite_horizon_of_bounded`, `pontryagin_smooth_finite_horizon_min`, `pontryagin_smooth_finite_horizon_euclidean`, `pontryagin_box_control_euclidean`, `pontryagin_smooth_finite_horizon_no_payoff`, `bolzaCost_le_of_pontryagin_conic_admissible_max`, `bolzaCost_le_of_pontryagin_mixed_endpoint_admissible_max`, `multistate_box_control_witness` |
| §2.3 (`ch8.tex:639-704`) | Worked multi-state example (`C = -7`, optimal cost `4`) | `multiStateOpt_state_eqs`, `multiStateOpt_isAdmissible`, `multiStateOpt_adjoint_and_stationarity`, `multiStateOpt_cost_eq_four`, `multiStateOpt_cost_identity`, `multiStateOpt_isGlobalMin_and_unique` |
| §2.4 (`ch8.tex:705-751`) | Structural state elimination & bioreactor reduction | `structElim_admissible_to_reduced`, `structElim_lift_to_full`, `structElim_optimality_iff`, `bioreactorExplicitZ_solves_ode`, `bioreactorExplicitZ_unique`, `bioreactorCostObj_eq`, `bioreactor_admissible_iff_reduced`, `bioreactor_min_iff_reduced_max` |
| §2.5 (`ch8.tex:752-863`) | Theorem 3 (LQR feedback law), Riccati symmetry, scalar LQR example | `isSymm_of_isRiccatiSolution`, `lqrClosedLoop_isAdmissible`, `lqrCost_eq_completion_of_squares`, `lqr_feedback_law`, `scalarLqr_optimal`, `scalarLqr_optimal_cost` |
| §2.6 (`ch8.tex:864-930`) | Higher-order ODE reduction & second-order example | `higherOrderODESolutionOn_iff_firstOrderLiftedSolutionOn`, `firstOrderLiftedSolutionOn_recover`, `higherOrderODESolutionOn_to_isAdmissibleProcess`, `secondOrder_lift_and_firstOrder_bvp`, `secondOrder_unbounded_below` |
| §2.7 (`ch8.tex:931-1015`) | Isoperimetric auxiliary-state conversion & worked example (optimal cost `14`) | `iso_to_augmented_admissible`, `augmented_to_iso_admissible`, `iso_problem_iff_augmented_problem`, `isoExOpt_eqs_and_constraints`, `isoExOpt_isAdmissible`, `isoExOpt_cost_eq_fourteen`, `isoExOpt_cost_identity`, `isoExOpt_isGlobalMin_and_unique` |
