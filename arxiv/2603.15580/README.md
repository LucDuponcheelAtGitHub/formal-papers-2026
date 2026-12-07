# Formalization of `arXiv:2603.15580v1`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical models, constrained least-squares misfit hierarchy,
derivative-free Gauss–Newton regression theory, trust-region subproblems, and analytical
dynamical-systems calibration testbed in Leticia Becher's PhD thesis on marine biogeochemical
modeling and parameter calibration for the Paranaguá Estuarine Complex (PEC).

## Source & Attribution

- **Title**: *A Data-Constrained Framework for Marine Biogeochemistry Modeling with Applications to the Paranaguá Estuarine Complex*
- **Author(s)**: Leticia Becher
- **Copyright**: Copyright © 2026 Leticia Becher (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2603.15580 (`arXiv:2603.15580v1`); arXiv physics.geo-ph (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Formalized mathematical content**: every mathematical definition, proposition, corollary,
  proof, governing differential equation, conservation law, weighting normalization, surrogate
  optimization subproblem, and analytical ODE calibration analysis in the compiled source of
  `arXiv:2603.15580v1` (Chapters 1–5, `SymbolsAndAcronyms.tex`, and `apendice.tex` Algorithm 1).
  Where compiled statements require mathematical refinements (such as distinguishing normal
  equations from exact linear interpolation in Proposition 3.2, rank/poisedness hypotheses in
  Corollaries 3.4–3.5, closed vs. half-open box trust-region bounds in Eq. (3.34), the
  logarithmic sign and period-2 rescaling in §§4.1.1–4.1.2, and integer-grid sampling in
  §4.1.3), both compiling counterexamples to the literal text and sharp repaired theorems are
  proved; see `## Formalization Notes` below.
- **Computational & empirical boundary**: empirical digitization and moving-average smoothing of
  estuarine field time series, variable-step BDF (`SciPy` `solve_ivp`) numerical integrations,
  coarse-grid heuristic scans, and finite-budget Python `DFO-LS` trajectories plotted in Chapter 2
  §2.3, Chapter 4 numerical experiments, Chapter 5 Cases 1–7, and the Appendix are numerical
  case-study outputs rather than deductive theorems; we formalize the underlying mathematical
  models, equilibria, limit-cycle asymptotics, curve densification, smooth 4-quadrant partition,
  Jacobian Hopf feasibility region, penalty bounds, and parameter-identifiability theorems that
  govern those experiments.

## Module Map

| Module | Source Coverage (`arXiv:2603.15580v1`) | Key Formalized Results |
| :--- | :--- | :--- |
| `Papers/arxiv-2603.15580/BiogeochemicalModel.lean` | `SymbolsAndAcronyms.tex`, `chapterModel.tex` §§1.1–1.3 (Examples 1.1–1.4), `chapterPEC.tex` §2.2, `chapterCalibratingEstuary.tex` §§5.2–5.4 | Monod kinetics (`monodFactor`); single-box NP SMS trajectories (`IsSingleBoxNPSolution`), Cauchy uniqueness (`exonebox02_cauchy_unique`), total-nitrogen conservation (`r = 1`) and export monotonicity (`r ≤ 1`), and positive-biomass steady states; three-box advection–diffusion conservation (`threeBoxAdvectionDiffusionConservation`); spherical cell volume (`sphereVolumeFromDiameter`), allometric conversions, and limiting factors (`pecTempFactor`, `pecSalinityFactor`, `pecTotalLimitingFactor`); Knudsen two-box balance (`IsKnudsenBalance`); coupled PEC upper-box ODEs, inflow persistence (`IsPecStationaryState.cPhy_pos_of_inflow`), nitrate-only calibration ODE (`IsPecNitrateOnlySolution`), two-species diatom growth bounds (`twoSpeciesVmax_bounds`), and unique river-load-monotone stationary nitrate concentration (`existsUnique_nonneg_pecNitrateRHS_eq_zero`, `pecStationaryNitrate_strictMonoOn_wRiver`). |
| `Papers/arxiv-2603.15580/CalibrationMisfit.lean` | `chapterOptimization.tex` §§3.1–3.2, §3.4 (Definition 3.1, Eqs. 3.1–3.11, 3.15–3.17, §3.4.2), `chapterFramework.tex` §4.0 (Eq. 4.1, Example 4.1), `chapterCalibratingEstuary.tex` §5.1, `apendice.tex` §A.4 | Inequality/equality `constraintSet`; Euclidean constrained local and global minimizers (`IsConstrainedLocalMinimizer`, `IsConstrainedGlobalMinimizer`) bridged to Mathlib's `IsLocalMinOn`/`IsMinOn` with compact Weierstrass attainment; full and half-scaled `leastSquaresMisfit`; DFO-LS `IsOrderedCandidatePool` and `dfolsPoolUpdate` descent; 24-entry relative PEC monthly residual (`pecMonthlyResidual`) and 3-month cyclic moving average (`cyclicThreeMonthAvg`); unweighted vs. volume-weighted multi-tracer misfit hierarchy (`unweightedRegionalResidual_smul`, `multiTracerMisfit`, `noisyMultiTracerMisfit`) with partition-of-unity sums, positive tracer unit-rescaling invariance, and exact-fit characterizations. |
| `Papers/arxiv-2603.15580/TrustRegionSubproblems.lean` | `chapterOptimization.tex` §§3.4.3–3.4.4, Box 3.2, Eqs. (3.18), (3.27)–(3.34), `chapterCalibratingEstuary.tex` §5.2 Eqs. (5.1)–(5.2) | Affine residual surrogate `linearResidualModel`, Gauss–Newton quadratic surrogate `dfolsQuadModel` bridged to `Optimization.trQuadModel`, Levenberg–Marquardt regularization (`posDef_regularizedGaussNewton`), convexity and strict convexity; BFGS rank-two secant and positive-definiteness preservation (`bfgs_hessian_box_properties`); ball and box (`Optimization.productSet`) trust-region attainment, uniqueness, first-order criticality via `Optimization.criticality_tfae`, half-open box counterexample, and PEC 2-parameter feasible box (`pecTwoParamFeasibleBox`). |
| `Papers/arxiv-2603.15580/DfolsRegression.lean` | `chapterOptimization.tex` §§3.4.1–3.4.3 (Propositions 3.2–3.3, Corollaries 3.4–3.5, Eqs. 3.18–3.26), `apendice.tex` §A.4 | Sample pool `dfolsPool` (`y_0 = ω`), augmented `(p + 1) × (n + 1)` design matrix `dfolsDesignMatrix` and displacement block `dfolsDispMatrix`, block-rank theorem `dfolsDesignMatrix_rank_eq_one_add_dispMatrix_rank`, decoupling into `Matrix.IsLeastSquaresSol` and normal equations (`isDfolsRegressionMinimizer_iff_normal_eq`) plus unconditional existence (`exists_isDfolsRegressionMinimizer`); exact Proposition 3.3 block-rank equivalence (`prop02_span_iff_full_column_rank`); repaired Corollaries 3.4–3.5, counterexamples, and 2D non-degenerate regression witness (`dfolsRegression_2d_witness`). |
| `Papers/arxiv-2603.15580/DynamicalTestbed.lean` | `chapterFramework.tex` §§4.0–4.1.3 (Example 4.2, `subsec:ODE001`, `subsec:ODE002`, `odeSinCos`) | Autonomous fixed points, attracting fixed points (`IsAttractingFixedPoint`), and periodic trajectories; scalar linear ODE global uniqueness, attracting equilibrium `a / b`, equilibrium and finite-time residuals (`scalarLinearTimeResidual`); 1- and 2-parameter logarithmic-harmonic planar ODE analytical solutions (`hasDerivAt_cyclicSol`, `cyclicRHS_solution_eq_cyclicSol`), general `(x0, y0)` limit-cycle convergence (`cyclicSol_tendsto_limitCycle`), finite-spinup trajectory residual (`cyclicTrajectoryResidual`), and period-2 rescaling; sinusoidal Cauchy uniqueness (`IsSinCosSolution.eq_sinCosSol`), integer-grid aliasing (`sinCosSol_add_two_pi_int_mul_int`), diameter-`< 2π` recovery, `α = 0` non-identifiability counterexample, and coarse midpoint Riemann sum bias (`sinMidpointRiemannSum`). |
| `Papers/arxiv-2603.15580/SelkovCalibration.lean` | `chapterFramework.tex` §§4.1.4–4.2 (`subsec:Selkov`, `fig:001`, `fig:006`, `fig:003`), `chapterCalibratingEstuary.tex` §5.4 | Sel'kov equilibrium, Fréchet Jacobian determinant/trace Hopf locus (`selkovEquilJacobian_trace_nonneg_iff`), and ceiling-bounded feasibility penalty (`selkovPenalty_bounds`, `selkovPenalty_eq_zero_iff`); piecewise linear curve densification (`linearInterpSegment`, step bound `≤ Δc`); smooth 4-quadrant transition partition (`quadrantWeight`, partition of unity, continuity); nearest-observation distance residual (`nearestObsDist`, `quadrantObsResidual`), heuristic and capped heuristic misfits (`selkovHeuristicMisfit`, `cappedHeuristicMisfit`), 4-quadrant witness, and cross-module PEC stationary riverine weight calibration uniqueness (`isConstrainedGlobalMinimizer_pecStationaryNitrateResidual_iff`). |
| `Papers/arxiv-2603.15580.lean` | Umbrella entry point | Re-exports all six submodules above. |

## Formalization Notes

The items below record minor statement refinements and typographical discrepancies encountered in
the compiled LaTeX source of `arXiv:2603.15580v1`, together with the compiling Lean 4
counterexamples and sharp repaired theorems in `namespace Papers.arxiv_2603_15580`.

1. **Proposition 3.2 (`prop01`, `chapterOptimization.tex:257-276`, `arXiv:2603.15580v1`): Least-squares normal equations vs. exact linear system**
   - *Source text*: Proposition 3.2 states that minimizing the affine residual regression sum of
     squares (`prob001`) is equivalent to solving the exact linear system $W [\bar{r}_i, \bar{J}(i,:)^T]^T = [r_i(y_0), \dots, r_i(y_p)]^T$ (`prob002`) for $i = 1, \dots, m$.
   - *Mathematical refinement*: As `chapterOptimization.tex:401-419` subsequently notes, when $p \ge n$ the overdetermined system (`prob002`) need not admit an exact solution for nonlinear residuals, whereas (`prob001`) always admits a global minimizer characterized by the normal equations $W^T W \theta_i = W^T b_i$ (`prob002ls`, line 410). Equivalence with exact equality in (`prob002`) holds when every $b_i$ lies in $\mathrm{range}(W)$.
   - *Lean 4 formalization*: `Papers.arxiv_2603_15580.prop01_exact_system_counterexample` (`DfolsRegression.lean`) exhibits $n = 1, m = 1, p = 2$, $r(z) = z_0^2$, $\omega = 0$, $y_1 = 1, y_2 = 2$, where (`prob001`) has a minimizer while (`prob002`) has no solution; `isDfolsRegressionMinimizer_iff_isLeastSquaresSol`, `isDfolsRegressionMinimizer_iff_normal_eq`, `exists_isDfolsRegressionMinimizer`, and `isDfolsRegressionMinimizer_iff_exact_of_consistent` establish the repaired equivalences.

2. **First Corollary to Proposition 3.3 (`chapterOptimization.tex:393-395`, `arXiv:2603.15580v1`): Overdetermined system vs. spanning sample displacements**
   - *Source text*: States that the $(p + 1) \times (n + 1)$ linear system (`prob002`) is overdetermined iff $\{y_1 - \omega, \dots, y_p - \omega\}$ spans $\mathbb{R}^n$.
   - *Mathematical refinement*: Spanning $\mathbb{R}^n$ is equivalent to $W$ having full column rank $n + 1$ (`prop02_span_iff_full_column_rank`), which implies $n \le p$ and minimizer uniqueness. However, for $p = n = 1$ with $y_1 \neq \omega$, $\{y_1 - \omega\}$ spans $\mathbb{R}^1$ while $W \in \mathbb{R}^{2 \times 2}$ is square; conversely, for $n = 2, p = 3$ with collinear distinct points, $p > n$ holds without spanning $\mathbb{R}^2$.
   - *Lean 4 formalization*: `cor01_counterexample_span_not_strict_overdetermined` and `cor01_counterexample_overdetermined_not_span` verify both counterexamples; `cor01_unique_minimizer_of_span` and `cor01_strict_overdetermined_full_rank_iff` prove the sharp characterizations (`DfolsRegression.lean`).

3. **Second Corollary to Proposition 3.3 (`chapterOptimization.tex:397-399`, `arXiv:2603.15580v1`): Exact solvability for $p < n$**
   - *Source text*: States that when $p < n$, (`prob002`) has at least one exact solution.
   - *Mathematical refinement*: Universal exact solvability requires $W$ to have full row rank $p + 1$, i.e., linear independence of $\{y_1 - \omega, \dots, y_p - \omega\}$.
   - *Lean 4 formalization*: `cor02_underdetermined_counterexample` exhibits $n = 3, m = 1, p = 2 < n$ with collinear distinct points where (`prob002`) has no solution; `linearIndependent_displacements_iff_full_row_rank`, `cor02_exact_solution_of_linearIndependent`, and `cor02_multiple_exact_solutions_of_lt` provide the repaired theorems (`DfolsRegression.lean`).

4. **Subsections 4.1.1 & 4.1.2 (`chapterFramework.tex:188-201,214,353-367,382`, `arXiv:2603.15580v1`): Sign in `edo21label`/`edo2label` and period-2 time rescaling**
   - *Source text*: Eqs. (`edo21label`) and (`edo2label`) write $+\ln(e^a + (t+c)^{-1})$ in the $y'$ component and state the solution $(\ln(e^a+(t+c)^{-1})+\cos t+x_0, \ln(e^b+(t+c)^{-1})+\sin t+y_0)$, and lines 214/382 write $s = \pi t$ for a period-2 rescaling.
   - *Mathematical refinement*: Differentiating $y(t)$ yields $y'(t) = -\frac{(t+c)^{-2}}{e^b+(t+c)^{-1}} + \cos t$, matching $-\ln(e^a + (t+c)^{-1})$ in $y'$; period-2 rescaling in $s$ corresponds to $t = \pi s$ ($s = t/\pi$), whereas $t = s/\pi$ has period $2\pi^2$.
   - *Lean 4 formalization*: `printedCyclicRHS_not_solved_by_cyclicSol`, `printedCyclicRHS1_not_solved_by_cyclicSol`, and `not_periodic_cyclicLimitCycle_div_pi` establish the counterexamples; `hasDerivAt_cyclicSol`, `hasDerivAt_cyclicSol_oneParam`, `cyclicRHS_solution_eq_cyclicSol`, and `isPeriodicTrajectory_cyclicLimitCycle_rescaled` prove the repaired claims (`DynamicalTestbed.lean`).

5. **Subsection 4.1.3 (`chapterFramework.tex:441-448`, `arXiv:2603.15580v1`): Integer-grid sampling in `equivSolodeSinCos`**
   - *Source text*: Eq. (`equivSolodeSinCos`) writes $(\sin(\bar{a} t), \cos(\bar{a} t)) = (\sin(a_{\mathrm{Obs}} t), \cos(a_{\mathrm{Obs}} t))$ for $\bar{a} = a_{\mathrm{Obs}} + 2\pi k$ ($k \in \mathbb{Z}$) prior to introducing discrete observation instants.
   - *Mathematical refinement*: Shift invariance holds at integer times $t \in \mathbb{Z}$, not arbitrary real times $t \in \mathbb{R}$.
   - *Lean 4 formalization*: `sinCosSol_shift_counterexample` refutes $t = 1/2$, while `sinCosSol_add_two_pi_int_mul_int`, `sinCosSol_one_eq_iff`, `sinCosSol_eq_on_intGrid_iff_of_diam_lt`, and `isConstrainedGlobalMinimizer_sinCosWeighted_iff` establish exact integer-grid aliasing and uniqueness on diameter-$< 2\pi$ sets (`DynamicalTestbed.lean`).

6. **Minor display and prose typographical notes (`chapterPEC.tex:147`, `chapterOptimization.tex:123,610`, `arXiv:2603.15580v1`)**
   - In `chapterPEC.tex:147`, prose below Eq. (`smsSal`) writes "$\beta(10) = 0$ and $\beta(20) = 0$", whereas Eq. (`smsSal`) and Figure 2.5 evaluate to $\beta(20) = 1$ and $\beta(10) = 3/10$, vanishing iff $S \le 40/7$ (`pecSalinityFactor_twenty`, `pecSalinityFactor_ten`, `pecSalinityFactor_eq_zero_iff` in `BiogeochemicalModel.lean`).
   - In `chapterOptimization.tex:123` Eq. (3.10), $r_q^{\mathrm{Noise}}(\omega)$ is typeset with noiseless $\tilde{r}_{q,j}(\omega)^2$ instead of $\tilde{r}_{q,j}^{\mathrm{Noise}}(\omega)^2$ from Eq. (3.11) (line 129); `noisyTracerResidual` uses `noisyWeightedRegionalResidual` (`noisyTracerResidual_ne_tracerResidual_witness` in `CalibrationMisfit.lean`).
   - In `chapterOptimization.tex:610` Eq. (`searchboundstr`), the upper box bound is printed with strict $<$ while lines 602 and 612 define $\Gamma^k = \prod_i [\Delta_{\ell i}^k, \Delta_{u i}^k]$ as closed intervals; `boxTrustRegion` uses closed intervals (`exists_isConstrainedGlobalMinimizer_boxTrustRegion_of_lt` vs. `halfOpenBox_trustRegion_counterexample` in `TrustRegionSubproblems.lean`).
