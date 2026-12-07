# Last-Iterate Convergence of Frank--Wolfe for Nonlinear Variational Inequalities on Polytopes

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Last-Iterate Convergence of Frank--Wolfe for Nonlinear Variational Inequalities on Polytopes*
- **Author(s)**: Tobias Harks
- **Copyright**: Copyright © 2026 Tobias Harks (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2610.17127 (`arXiv:2610.17127v1`); arXiv math.OC (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all definitions, lemmas, propositions, theorems, corollaries, and auxiliary examples in the compiled manuscript `fw_nonlinear_polytopes.tex` (`arXiv:2610.17127`), including a complete self-contained proof of the external weighted perceptron cycling bound (`thm:weighted`) and all differential-inclusion compactness and gap-decay arguments.

## Canonical Upstream Carriers

All statements use shared upstream mathematical objects across `Mathlib`, `TauCeti`, and `PaperLib`:
- Compact polytopes and faces: `Convex.IsPolytope` (`PaperLib.Geometry.Convex.Zonotope`), `Set.extremePoints` (`Mathlib.Analysis.Convex.Extreme`), `Convex.IsFace` & extreme-point theorems (`PaperLib.Analysis.PolyhedralBanach.Polytope`), `Convex.supportFaceSet` (`PaperLib.Geometry.Convex.Polytope.NormalCone`), and `PointedCone.isClosed_of_fg` (`PaperLib.Optimization.Conic.FinitelyGenerated`).
- Variational inequalities and monotonicity: `GameTheory.IsVariationalInequalitySol`, `GameTheory.IsMonotoneOperatorOn`, and `GameTheory.IsStronglyMonotoneOperatorOn` (`PaperLib.Optimization.GameTheory.VariationalInequality`).
- Absolute continuity, differential inclusions, and Ascoli compactness: `ODE.IsAbsolutelyContinuousOn` & `ODE.lipschitzOnWith_isAbsolutelyContinuousOn` (`PaperLib.Analysis.ODE.DifferentialInclusion`), and `ArzelaAscoli.isCompact_closure_range_of_equicontinuous` (`TauCeti.Topology.ContinuousMap.Ascoli`).
- Real Gamma function: `Real.Gamma` (`Mathlib.Analysis.SpecialFunctions.Gamma.Basic`) and finite-dimensional Euclidean inner product spaces `EuclideanSpace ℝ (Fin d)` (`Mathlib.Analysis.InnerProductSpace.PiL2`).

## Module Map & Source Correspondence

| Module | Source items formalized | Key Lean declarations |
|:--- |:--- |:--- |
| `Papers/arxiv_2610_17127/Defs.lean` | VI, exact/inexact/delayed FW iterates, exposed face $F_*$, face coercivity, $V$, $G$, schedules, $\rho_k, w_k$, $N_{\mathrm{tail}}^R$ | `IsContDiffNear`, `viSolutionSet`, `lmoSet`, `approxLmoSet`, `exposedSolFace`, `exposedSolSubspace`, `IsFaceCoerciveAt`, `fwGap`, `dualGap`, `IsAdmissibleSchedule`, `IsVertexFWTrajectory`, `IsInexactVertexFWTrajectory`, `IsDelayedVertexFWTrajectory`, `tailAccuracyCount` |
| `Papers/arxiv_2610_17127/UniquenessAndRescaling.lean` | Lemma 1 (`lem:unique`), strong monotonicity comparison & counterexample, Section 3.2 rescaling & Gamma bounds (`sec:rescale`), Lemma 4 (`lem:dual-growth`) | `eq_of_isVariationalInequalitySol_of_hasFaceCoercivityAt`, `isFaceCoerciveAt_of_isStronglyMonotoneOperatorOn`, `not_isStronglyMonotoneOperatorOn_rectCounterexample`, `gammaRho_smul_sub_succ`, `exists_gammaRho_asymp_bounds`, `exists_gammaWeight_asymp_bounds`, `exists_radial_quadratic_growth`, `dualGap_le_inner_add_sq` |
| `Papers/arxiv_2610_17127/DiffInclusion.lean` | Appendix A.1 gap decay (`sec:gap-decay`, `eq:hough-gap-decay`) and Appendix A.2 Theorem 5 (`thm:appendix-di-compactness`) | `exists_subseq_tendsto_approx_diffInclusion_Icc`, `exists_subseq_tendsto_approx_diffInclusion_exhausting`, `hasDerivAt_inf_inner_eq_of_differentiable`, `fwGap_continuous_decay` |
| `Papers/arxiv_2610_17127/Attraction.lean` | Lemma 2 (`lem:uniform-fw`) and Appendix B.1 inexact uniform attraction & face identification (`app:inexact-proof`) | `tendsto_sup_infDist_approxFWTrajectory`, `exists_common_index_inexact_vertex_face_identification`, `tendsto_sup_infDist_generalFWTrajectory`, `tendsto_sup_norm_sub_generalFWTrajectory_of_unique`, `exists_common_index_vertex_face_identification` |
| `Papers/arxiv_2610_17127/PerceptronCycling.lean` | Theorem 3 (`thm:weighted`), Lemma 3 (`lem:absorb`), and tangential orthogonal-projection shift reduction | `tangentialOp`, `tangentialEquiv`, `inner_tangentialOp_shift_eq`, `linearized_oracle_perturbation_le`, `exists_weighted_cycling_bound`, `weighted_cycling_sup_bound`, `norm_le_of_state_dependent_tolerance` |
| `Papers/arxiv_2610_17127/MainRates.lean` | Theorem 1 (`thm:app-fw`), Corollary 1 (`cor:general-schedules`) & monotone-weight / schedule-factor estimates, Corollary 2 (`cor:affine-harmonic`), Corollary 3 (`cor:gap-distance`), Figure 1 roadmap witness | `uniform_last_iterate_rate`, `uniform_last_iterate_rate_of_one_le`, `general_schedule_last_iterate_rate`, `general_schedule_rate_of_eventually_nondecreasing_weights`, `power_schedule_last_iterate_rate`, `two_step_max_le_scheduleRateFactor_of_monotone_weights`, `affine_harmonic_last_iterate_rate`, `gap_and_sq_dist_rates`, `roadmap_harmonic_last_iterate_rate` |
| `Papers/arxiv_2610_17127/Extensions.lean` | Theorem 4 (`thm:inexact`), Section 5.1 / Appendix B.2 inexact gap rates (`app:inexact-gaps`), Corollary 5 (`cor:delays`) | `inexact_vertex_last_iterate_rate`, `inexact_vertex_rate_preserves_exponent`, `inexact_vertex_gap_and_sq_dist_rates`, `delayed_vertex_last_iterate_rate` |
| `Papers/arxiv_2610_17127/LowerBounds.lean` | Theorem 2 (`thm:schedule-characterization`), Proposition 1 (`prop:gap-sharpness`), Corollary 4 (`cor:oracle-tail`) | `fwGap_squareLowerBoundOp`, `dualGap_squareLowerBoundOp`, `schedule_lower_bound_square`, `not_uniform_littleO_inv_of_isAdmissibleSchedule`, `reciprocal_two_step_lower_bound`, `reciprocal_gap_exponents_tight`, `general_schedule_gaps_not_littleO`, `oracle_tail_upper_bounds`, `oracle_tail_matching_lower_bounds`, `oracle_tail_general_schedule_not_littleO` |
| `Papers/arxiv_2610_17127/SimplexObstruction.lean` | Proposition 2 (`prop:simplex-oracle`) | `simplex_sq_dist_lower_bound`, `simplex_gap_lower_bounds`, `simplex_lmo_calls_lower_bound`, `simplex_oracle_obstruction` |
| `Papers/arxiv_2610_17127.lean` | Root umbrella re-exporting all modules | Imports all 9 modules under `Papers.arxiv_2610_17127` |
