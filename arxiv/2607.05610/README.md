# A Free Boundary Analysis of Tumor Invasion Driven by Angiogenesis (`arXiv:2607.05610v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical definitions, stationary analysis, parabolic barrier
estimates, free-boundary survival theorems, growth/contraction dichotomy, exponential invasion
regime, and initial-profile examples from `arXiv:2607.05610v2`.

## Source & Attribution

- **Title**: *A free boundary analysis of tumor invasion driven by angiogenesis*
- **Author(s)**: Serena Dipierro, Edoardo Proietti Lippi, Caterina Sportelli, Enrico Valdinoci
- **Copyright**: Copyright © 2026 Serena Dipierro, Edoardo Proietti Lippi, Caterina Sportelli, Enrico Valdinoci (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2607.05610 (`arXiv:2607.05610v2`); DOI: https://doi.org/10.1016/j.nonrwa.2026.104782
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every declaration in `Papers/arxiv_2607_05610/` resides in `namespace Papers.arxiv_2607_05610`
and is proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no
additional axioms and no conditional conjecture hypotheses. Figure 1 (`EVOL.png` in Section 1.2)
is a numerical illustration of the model equations rather than a theorem statement; its underlying
parameter configuration (`\Gamma = u_B = \mu = 1`, `\lambda = 2`, `\varepsilon = 1/10`,
`\widetilde u = 3/4`, `\underline u = 1`, `\overline u = 2`) is formalized in
`Papers/arxiv_2607_05610/Examples.lean` (`figureOneParams`) to instantiate concrete radial and
three-dimensional solutions and verify joint satisfiability of the main-theorem hypotheses. Two
auxiliary statement discrepancies in Lemmas 5.2 and 5.3 (which do not affect Theorem 1.3 or any
other main result) are documented with compiling counterexamples in [Formalization Notes](#formalization-notes).

## Module Map

All modules are re-exported by the top-level umbrella `Papers/arxiv_2607_05610.lean`:

- **`Papers/arxiv_2607_05610/Defs.lean`** — Section 1 model formulation on `EuclideanSpace ℝ (Fin 3)`
  and `[ε, s(t)]`: parameter bundle `AngiogenesisParams` (`equilDensity`, `proliferationRate`,
  `HasBoundaryOrder`, `HasSurvivalRegime`, `HasInitialBounds`), spherical shells `sphericalShell`
  and `closedSphericalShell`, logarithmic chemotactic sensitivity `logSensitivity`, explicit
  harmonic chemoattractant profile `chemoattractantDensity` (`radial_harmonic_eq_chemoattractantDensity`,
  `logSensitivity_chemoattractant_drift_eq`), radial Laplacian and drift reduction in dimension 3
  (`radial_laplacian_sub_two_drift_three`), spherical-shell mass conservation equivalence with the
  free-boundary ODE (`mass_conservation_free_boundary_iff`), and classical solution structures
  `IsClassicalRadialSolution` and `IsClassical3DSolution` (`IsClassicalRadialSolution.to3DSolution`).
- **`Papers/arxiv_2607_05610/Comparison.lean`** — Section 1 rotational symmetry and classical
  parabolic comparison principles on moving domains `[\varepsilon, s(t)]` and `B_{s(t)} \setminus \overline{B_\varepsilon}`
  (`parabolic_comparison_radial`, `parabolic_sub_super_comparison_radial`,
  `parabolic_comparison_3D`, `IsClassical3DSolution.rotational_symmetry`).
- **`Papers/arxiv_2607_05610/Stationary.lean`** — Section 2 stationary free-boundary analysis:
  `stationaryDensity` and Proposition 2.1 (`stationary_system_solution`), hyperbolic subadditivity
  Proposition 2.2 (`sinh_add_sinh`, `sinh_add_sinh_lt_sinh_add`), necessary and sufficient condition
  `\Gamma u_B / \lambda < \widetilde u` and minimal stationary radius `stationaryRadius` in
  Proposition 2.3 (`exists_stationary_radius_iff`, `eps_lt_stationaryRadius`,
  `stationaryRadius_integral_eq_zero`, `stationaryMoment_pos_of_lt_stationaryRadius`), stationary
  classical solutions (`isClassicalRadialSolution_stationary`, `isClassical3DSolution_stationary`),
  and hyperbolic Taylor remainder bounds (`IsHyperbolicTaylorConst`, `isHyperbolicTaylorConst_one`).
- **`Papers/arxiv_2607_05610/Preliminaries.lean`** — Section 3 preliminary estimates and barriers:
  invariant-region bounds Lemma 3.1 (`eps_lt_radius`, `radial_solution_bounds`), interface speed
  and exponential radius bounds Lemma 3.2 (`radius_deriv_bounds`, `radius_exp_bounds`), exponential
  decay auxiliary Lemma 3.3 (`decayAux`, `thresholdTimeT1`, `sub_decayAux_pos`), and hyperbolic
  barrier ODE/time-derivative identities Lemma 3.4 (`survivalBarrierV`, `survivalBarrierV_ode`,
  `hasDerivAt_t_survivalBarrierV`).
- **`Papers/arxiv_2607_05610/SurvivalStep1.lean`** — Section 4 Step 1 oscillatory escape:
  `barrierFreqM`, `deltaZero` (`deltaZero_pos`, `continuousOn_deltaZero`), strict subsolution
  estimate `survivalBarrierV_pde_strict_neg`, and Proposition 4.1 (`proposition_4_1`).
- **`Papers/arxiv_2607_05610/Survival.lean`** — Section 4 Step 2 uniform tumor survival and compact
  parameter control: `barrierFreqMtilde`, `deltaOne`, Proposition 4.2 (`proposition_4_2`),
  `deltaStar`, Theorem 1.1 (`theorem_1_1`, `theorem_1_1_explicit`, `theorem_1_1_3D`), and
  Proposition 1.2 (`compactSurvivalBound`, `proposition_1_2`).
- **`Papers/arxiv_2607_05610/VolumeIdentity.lean`** — Section 5 normalized active shell volume
  `scaledTumorVolume`, initial moment constant `initialVolumeConstant`, and the exact differential-
  integral identity Lemma 5.1 (`lemma_5_1`).
- **`Papers/arxiv_2607_05610/Dichotomy.lean`** — Section 5 boundary-gradient barriers and dichotomy
  analysis: canonical `eLpNorm` outer-layer derivative norm `outerLayerDerivSupNorm`, Lemma 5.2
  (`outerGradientBoundBeta`, `lemma_5_2`), Lemma 5.3 (`lemma_5_3`, `lemma_5_3_of_uUnder_le`,
  `lemma_5_3_of_gt_equilDensity`), `dichotomyThresholdM`, `theorem_1_3_of_lower_bound`, and the
  counterexamples documented in [Formalization Notes](#formalization-notes).
- **`Papers/arxiv_2607_05610/DichotomyCounterexamples.lean`** — Solution-level counterexample
  (`lemma_5_2_unguarded_solution_disproof`) to the unguarded statement of Lemma 5.2 in
  [Formalization Notes](#formalization-notes) via a short-time two-sine-mode moving-strip parabolic supersolution on
  `[s(t) - L_0, s(t)]`.
- **`Papers/arxiv_2607_05610/Invasion.lean`** — Section 6 `\kappa`-independent survival barrier and
  inner gradient control: Proposition 1.4 (`kappaIndepBarrierAlpha`, `kappaIndepRadiusBound`,
  `proposition_1_4_explicit`, `proposition_1_4`), Proposition 6.1 (`largeKappaInnerGradBound`,
  `proposition_6_1`), and threshold quadratic Lemma 6.2 (`kappaStar`, `lemma_6_2`,
  `lemma_6_2_strict_of_ge`).
- **`Papers/arxiv_2607_05610/ExponentialGrowth.lean`** — Section 6 exponential tumor expansion:
  `hasInitialBounds_of_invasion_hyp`, `outer_radial_deriv_nonneg`, `invasionRateCoeff`,
  `scaledTumorVolume_deriv_ge`, Remark 1.6 (`theorem_1_5_remark`), and Theorem 1.5
  (`theorem_1_5_explicit`, `theorem_1_5`).
- **`Papers/arxiv_2607_05610/ThreeDim.lean`** — Rotational symmetry reduction and three-dimensional
  classical solution framework (`extractedRadialProfile`, `extractedRadialProfile_properties`,
  `u₀_endpoints_3D`), three-dimensional Proposition 1.4 (`proposition_1_4_explicit_3D`,
  `proposition_1_4_3D`), weak parabolic integration by parts (`rect_int_continuousOn`,
  `weakRhs`, `weak_parabolic_radial_ibp_3D`), and three-dimensional invariant-region /
  super-barrier domination (`radial_3D_bounds_and_superBarrier`).
- **`Papers/arxiv_2607_05610/ThreeDimCutProfile.lean`** — `C^{1,1}` boundary-cutoff spatial test
  profiles (`cutProfile`, `cutProfileDeriv`, `cutProfileDeriv2`), weak parabolic identity
  (`weak_ibp_cutProfile_3D`), single-time flux lower bound (`cutProfile_spatial_lower_3D`), moving
  endpoint stability (`cutProfile_slice_sub_le`), and tail approximation
  (`cutProfile_endpoint_tail_est`).
- **`Papers/arxiv_2607_05610/ThreeDimGrowth.lean`** — Three-dimensional lifts of Theorem 1.5 and
  Remark 1.6 (`theorem_1_5_explicit_3D`, `theorem_1_5_remark_3D`, `theorem_1_5_3D`).
- **`Papers/arxiv_2607_05610/ThreeDimDichotomyBounds.lean`** — Three-dimensional subcritical
  invariant-region and velocity bounds (`radial_bounds_and_deriv_3D`), automatic strict positivity
  of `u_0` (`equilDensity_lt_u₀_of_outerLayer_lip_3D`), outer and inner exponential sub-barrier
  comparisons (`outer_subbarrier_le_3D`, `inner_subbarrier_le_3D`), and single-subinterval weak
  upper estimates (`subinterval_step_upper_3D`).
- **`Papers/arxiv_2607_05610/ThreeDimDichotomySubinterval.lean`** — Telescoping subinterval weak
  integral upper estimate (`scaledTumorVolume_subinterval_le_3D`) for three-dimensional solutions.
- **`Papers/arxiv_2607_05610/ThreeDimDichotomy.lean`** — Three-dimensional lift of the subcritical
  velocity-vs-boundedness dichotomy under a uniform shell-thickness lower bound
  (`theorem_1_3_of_lower_bound_3D`).
- **`Papers/arxiv_2607_05610/MainResults.lean`** — Complete Theorem 1.3 for both radial and
  three-dimensional classical solutions via `compactSurvivalBound`
  (`hasInitialBounds_of_dichotomy_hyp`, `theorem_1_3_of_hasInitialBounds`, `theorem_1_3`,
  `hasInitialBounds_of_dichotomy_hyp_3D`, `theorem_1_3_of_hasInitialBounds_3D`, `theorem_1_3_3D`).
- **`Papers/arxiv_2607_05610/AppendixExamples.lean`** — Appendix A Chebyshev integral inequality
  (`chebyshev_integral_le`), Example A.1 (`linearInitialDensity`, `example_A_1`,
  `theorem_1_5_linearInitialDensity`), and Example A.2 (`dippedLayerWidth`, `example_A_2`, smooth
  witness `dippedInitialDensity`, `example_A_2_smooth_witness`,
  `theorem_1_5_dippedInitialDensity`).
- **`Papers/arxiv_2607_05610/Examples.lean`** — Concrete non-vacuity witnesses on `figureOneParams`
  (`figureOneParams_hasSurvivalRegime`, `figureOneParams_stationary_solutions_nonvacuous`,
  `figureOneParams_invasion_nonvacuous`, `figureOneParams_dichotomy_nonvacuous`), re-exporting
  `AppendixExamples`.

## Formalization Notes

Source: Serena Dipierro, Edoardo Proietti Lippi, Caterina Sportelli, and Enrico Valdinoci,
*"A free boundary analysis of tumor invasion driven by angiogenesis"*, `arXiv:2607.05610v2`
(DOI: `https://doi.org/10.1016/j.nonrwa.2026.104782`).

All five main results of the paper — Theorem 1.1, Proposition 1.2, Theorem 1.3, Proposition 1.4,
and Theorem 1.5 (together with Remark 1.6) — as well as the stationary analysis of Section 2, the
preliminary barriers of Section 3, Propositions 4.1 and 4.2 of Section 4, Lemma 5.1 of Section 5,
Proposition 6.1 and Lemma 6.2 of Section 6, and Examples A.1 and A.2 of Appendix A hold as stated
in `arXiv:2607.05610v2`. Below we record two standalone statement discrepancies in auxiliary
boundary-gradient lemmas of Section 5 where an initial-datum hypothesis from Theorem 1.3 is used in
the proof without being repeated in the lemma statement.

### 1. Lemma 5.2

- **Compiled statement vs. proof**: Lemma 5.2 explicitly assumes the parameter ordering in
  equation (1.20) and the outer-layer derivative bound in equation (1.23) on `[s(0) - C_K, s(0)]`,
  while omitting the inner-layer lower bound in equation (1.22),
  `u_0(r) \ge \underline u` for `r \in [\varepsilon, s(0) - C_K]`, which is part of the parent
  statement of Theorem 1.3 and is invoked explicitly in the proof of Lemma 5.2 to establish
  `\phi(r, 0) \le \underline u \le u_0(r)` on `[\varepsilon, s(0) - C_K]`.
- **Counterexamples without equation (1.22)**:
  1. `Papers.arxiv_2607_05610.lemma_5_2_unguarded_solution_disproof` in
     `Papers/arxiv_2607_05610/DichotomyCounterexamples.lean` constructs concrete survival-regime
     parameters `P : AngiogenesisParams`, a singleton compact subcritical diffusivity set
     `K = {\kappa} \subset (0, \lambda / (\mu(\overline u - \widetilde u)))` with Proposition 1.2
     constant `C_K = compactSurvivalBound P K s_0`, a smooth profile
     `u_0 \in C^\infty(\mathbb{R})` satisfying `P.HasInitialBounds s_0 u_0`,
     `u_0(\varepsilon) = \underline u`, `u_0(s_0) = \overline u`, and the outer-layer derivative
     bound in equation (1.23) (with `u_0 = \overline u` across `[s_0 - C_K, s_0]` while dipping to
     `\Gamma u_B / \lambda` just to the left of `s_0 - C_K`), and `S > 0`, such that **every**
     classical radial solution `(u, s)` starting from `(u_0, s_0)` with `\dot s(t) \ge -S` for all
     `t > 0` violates the stated conclusion of Lemma 5.2,
     `\partial_r u(s(t), t) \le \beta(\overline u - \Gamma u_B / \lambda)`, at an explicit short
     positive time `t_* > 0` (via a moving-strip two-sine-mode supersolution).
  2. `Papers.arxiv_2607_05610.lemma_5_2_subbarrier_init_counterexample` in
     `Papers/arxiv_2607_05610/Dichotomy.lean` additionally constructs a smooth polynomial initial
     datum falsifying the proof's intermediate initial barrier comparison `\phi(r, 0) \le u_0(r)`
     inside `[\varepsilon, s_0 - C_K]`.
- **Formalized statement**: `Papers.arxiv_2607_05610.lemma_5_2` includes the inner-layer
  assumption `\forall r \in [\varepsilon, s(0) - C_K], \underline u \le u_0(r)` from Theorem 1.3.
  Theorem 1.3 (`Papers.arxiv_2607_05610.theorem_1_3`) already carries this hypothesis and is
  unaffected.

### 2. Lemma 5.3

- **Compiled statement vs. proof**: Lemma 5.3 assumes only equation (1.20) and that `(u, s)` is a
  solution of equations (1.12) and (1.18), and concludes
  `\partial_r u(\varepsilon, t) \ge -\sqrt{\lambda}(\underline u - \Gamma u_B / \lambda)` for all
  `t > 0`. In the proof, the initial comparison
  `\psi(r) := \Gamma u_B / \lambda + (\underline u - \Gamma u_B / \lambda)
  e^{-\sqrt{\lambda}(r - \varepsilon)} \le \underline u \le u_0(r)` on `[\varepsilon, s(0)]` uses
  `u_0(r) \ge \underline u` across all of `[\varepsilon, s(0)]`, which is stronger than both the
  global standing bound `u_0(r) \ge \Gamma u_B / \lambda` (equation (1.11)) and the Theorem 1.3
  inner-layer assumption `u_0(r) \ge \underline u` on `[\varepsilon, s(0) - C_K]`.
- **Counterexamples**:
  1. `Papers.arxiv_2607_05610.lemma_5_3_unguarded_solution_disproof` in
     `Papers/arxiv_2607_05610/Dichotomy.lean` exhibits concrete survival-regime parameters `P`,
     an initial radius `s_0 > \varepsilon`, and a smooth polynomial `u_0 \in C^\infty(\mathbb{R})`
     satisfying `P.HasInitialBounds s_0 u_0`, `u_0(\varepsilon) = \underline u`, and
     `u_0(s_0) = \overline u` such that **every** classical radial solution `(u, s)` starting from
     `(u_0, s_0)` satisfies `\partial_r u(\varepsilon, t) < -\sqrt{\lambda}(\underline u -
     \Gamma u_B / \lambda)` on a nonempty open interval of positive times `t > 0`.
  2. `Papers.arxiv_2607_05610.lemma_5_3_subbarrier_init_counterexample` in
     `Papers/arxiv_2607_05610/Dichotomy.lean` exhibits concrete survival-regime parameters `P` and
     a smooth polynomial `u_0` satisfying all hypotheses of Theorem 1.3 simultaneously (including
     `u_0 \ge \underline u` on `[\varepsilon, s_0 - C_K]` and the outer-layer derivative bound on
     `[s_0 - C_K, s_0]`), yet dipping below `\psi(r)` inside `(s_0 - C_K, s_0)`.
- **Formalized statements and impact on Theorem 1.3**:
  `Papers/arxiv_2607_05610/Dichotomy.lean` provides both `lemma_5_3` (under `\psi(r) \le u_0(r)` on
  `[\varepsilon, s(0)]`, with `lemma_5_3_of_uUnder_le` under `\underline u \le u_0(r)`) and the
  steepened variant `lemma_5_3_of_gt_equilDensity`, which holds whenever
  `u_0(r) > \Gamma u_B / \lambda` on `[\varepsilon, s(0)]` with the steeper exponent
  `\sqrt{\lambda + \alpha}` from Section 6 (`kappaIndepBarrierAlpha`). Because the hypotheses of
  Theorem 1.3 automatically imply `u_0(r) > \Gamma u_B / \lambda` across `[\varepsilon, s(0)]`
  (`equilDensity_lt_u₀_of_outerLayer_lip`), substituting `lemma_5_3_of_gt_equilDensity` into the
  proof of Theorem 1.3 establishes `Papers.arxiv_2607_05610.theorem_1_3` with the exact
  hypotheses and conclusion of `arXiv:2607.05610v2`.
