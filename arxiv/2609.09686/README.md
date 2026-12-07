# Counterexamples for BFGS-Type Methods under Arbitrary Strong Wolfe Constants

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Rui Diao, *Counterexamples for BFGS-type methods under arbitrary strong
Wolfe constants* (`arXiv:2609.09686v1`, `2026-09-09`), proved under standard Lean axioms.

## Source & Attribution

- **Title**: *Counterexamples for BFGS-type methods under arbitrary strong Wolfe constants*
- **Author(s)**: Rui Diao
- **Copyright**: Copyright © 2026 Rui Diao (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.09686 (`arXiv:2609.09686v1`); arXiv math.OC (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` (`## Formalization Notes`) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Formalized results**: Every definition, construction, lemma, proposition, corollary, and
  theorem in Sections 1–5, Section 7, and Appendix A of `main.tex`
  (`arXiv:2609.09686v1`), including Theorem 1, Lemmas 2–6, Corollary 7,
  Lemmas 8–12, Corollary 13, and Lemmas 14–21, concrete trajectory realizations for the positive
  Broyden family (`θ ≥ 0`), BFGS, DFP, L-BFGS (`m ≥ 1`), and Hestenes–Stiefel conjugate gradient,
  the coordinate extension to `ℝⁿ` for all `n ≥ 2`, Zoutendijk series convergence with
  non-vanishing unit gradients, `O(max(c₁⁻², (1 - c₂)⁻²))` Lipschitz gradient scaling,
  unboundedness of the initial sublevel set in `ℝ²` (sharpness of Powell's level-set hypothesis),
  and exact-arithmetic instantiations at `(c₁, c₂) = (1 / 10, 9 / 10)` (`δ = 1 / 60`,
  `ρ = 1 / 2`).
- **Numerical illustration (Section 6)**: Table 1 reports IEEE-754
  double-precision and high-precision (`3,100`-digit) floating-point simulation logs from a
  companion Python script; the underlying exact-arithmetic parameter choices and trajectory
  properties at `(c₁, c₂) = (1 / 10, 9 / 10)` and `m = 5` are proved in `Calibration.lean` and
  `MainTheorem.lean`.

## Formalization Notes

None.

## Module Map

All declarations live in `namespace Papers.arxiv_2609_09686` and are exported by
`Papers/arxiv_2609_09686.lean`:

| Module | Source Sections & Labels | Key Declarations |
| :--- | :--- | :--- |
| `SmoothBlocks.lean` | Appendix A | `smoothTransition_symm`, `smoothStep`, `smoothWindow`, `integral_smoothTransition_Icc`, `integral_smoothWindow_Icc`, `integral_mul_smoothWindow_spike` |
| `Orbit.lean` | Sections 3.1–3.3 | `quarterTurn`, `headingAngle`, `stepDir`, `orbitGrad`, `orbitPt`, `orbitSegment`, `orbitPolyline`, `segment_separation`, `polyline_non_self_intersecting`, `summable_zoutendijkCos_sq` |
| `TubeGeom.lean` | Section 3.4 | `fermiTau`, `fermiN`, `fromFermi`, `vertexDisk`, `segStrip`, `openSegStrip`, `meetingCollar`, `tubeDomain`, `disjoint_closure_segStrip`, `ball_meets_at_most_two_strips_one_disk`, `closure_segStrip_inter_succ_not_mem_tubeDomain_subset_wedge` |
| `LineSearch.lean` | Section 2 | `SatisfiesArmijoStep`, `SatisfiesWeakWolfeStep`, `SatisfiesStrongWolfeStep`, `SatisfiesGoldsteinStep`, `IsFirstLocalMin`, `IsClassCDirection`, `IsClassCTrajectory`, `conjugate_descent_ray_unique`, `not_exists_nonzero_orthogonal_fin1` |
| `ClassCMethods.lean` | Section 2 | `hestenesStiefelDir`, `hestenesStiefelDir_isClassC`, `hestenesStiefelDir_eq_prp`, `quasiNewtonDir_isClassC`, `broydenPositiveUpdate`, `posDef_broydenPositiveUpdate`, `broydenPositiveDir_isClassC`, `lbfgsInvOp`, `posDef_lbfgsInvOp`, `lbfgsDir_isClassC` |
| `StripTemplate.lean` | Sections 4.1–4.3 | `surplusHeight`, `axialCurv`, `axialVel`, `axialProfile`, `transTilt`, `stripTemplate`, `stripExt`, `vertexQuad`, `vertexVal`, `limitVal`, `centerOfMass`, `integral_axialCurv_Icc`, `armijoRatio_eq_centerOfMass`, `tendsto_vertexVal` |
| `StripHessian.lean` | Sections 4.2–4.3 | `stripHessConst`, `norm_fderiv_fderiv_stripExt_le`, `norm_hessianOperator_stripExt_le_on_segStrip`, `tubeInterpolant`, `contDiffOn_tubeInterpolant`, `norm_hessianOperator_tubeInterpolant_le` |
| `CutoffAssembly.lean` | Section 4.3 | `innerRadius`, `vertexBump`, `transCutoff`, `axialWindow`, `segBump`, `bumpSum`, `tubeCutoff`, `tsupport_tubeCutoff_subset`, `tubeCutoff_eq_one_of_mem_innerDisk`, `tubeCutoff_eq_one_of_mem_orbitPolyline`, `norm_fderiv_fderiv_tubeCutoff_le` |
| `GlobalObjective.lean` | Section 4.3 | `globalObj`, `globalHessConst`, `contDiff_globalObj`, `limitVal_sub_le_globalObj`, `norm_fderiv_fderiv_globalObj_le`, `norm_hessianOperator_globalObj_le`, `lipschitzWith_gradient_globalObj` |
| `Calibration.lean` | Section 3.2 & Sections 5–7 | `calibratedDelta`, `calibratedRatio`, `calibratedSplit`, `counterexampleObj`, `heading_lock`, `exists_calibrated_parameters`, `orbit_step_line_search`, `IsClassCTrajectory.counterexampleObj_eq_orbitPt`, `summable_zoutendijk_counterexampleObj`, `lipschitzConst_counterexampleObj_le`, `not_isBounded_sublevel_counterexampleObj` |
| `ConcreteTrajectories.lean` | Section 2 & Section 5.2 | `firstLocalMinStep`, `broydenIter`, `bfgsIter`, `dfpIter`, `lbfgsIter`, `hsIter`, `broyden_orbit_trajectory`, `broyden_isClassCTrajectory`, `lbfgs_orbit_trajectory`, `lbfgs_isClassCTrajectory`, `hs_orbit_trajectory`, `hs_isClassCTrajectory` |
| `PlaneExtension.lean` | Section 1 (`line 86`) | `projPlane`, `embedPlane`, `extendFromPlane`, `blockDiag2`, `IsClassCTrajectory.lift_extendFromPlane`, `broydenIter_extendFromPlane_orbit`, `lbfgsIter_extendFromPlane`, `hsIter_extendFromPlane` |
| `MainTheorem.lean` | Section 1 & Section 5.2 (`\label{thm:main}`, `line 86`) | `calibratedLipschitzConst`, `UnitLineSearchStep`, `counterexampleObj_main_theorem`, `exists_counterexample_classC`, `counterexample_broydenPositive`, `counterexample_bfgs`, `counterexample_dfp`, `counterexample_lbfgs`, `counterexample_hestenesStiefel`, `counterexampleObjRn`, `exists_counterexample_rn` |
