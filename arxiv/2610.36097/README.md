# Formalization of `arXiv:2610.36097v1`: *Minimax-Optimal Small-Loss Bounds for Online Linear Optimisation on $\ell_p$ Balls*

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Minimax-Optimal Small-Loss Bounds for Online Linear Optimisation on $\ell_p$ Balls*
- **Author(s)**: Jack J. Mayo
- **Copyright**: Copyright © 2026 Jack J. Mayo (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2610.36097 (`arXiv:2610.36097v1`); arXiv cs.LG (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This package formalizes all 43 compiled definitions, algorithms, lemmas, propositions, theorems, and corollaries (together with the coordinate root reduction of Appendix `app:oracle-errors`) of Jack J. Mayo's paper *Minimax-Optimal Small-Loss Bounds for Online Linear Optimisation on $\ell_p$ Balls* (`arXiv:2610.36097v1`, main file `triangle_gap_alt.tex`).

Three general, paper-independent foundational developments were upstreamed into add-only `PaperLib/` leaf modules:

- `PaperLib.Analysis.Convex.LpStrongConvexity`: Ball–Carlen–Lieb 2-point inequality and $(r-1)$-strong convexity of $\frac{1}{2}\|v\|_r^2$ on $\ell_r$ spaces ($1 < r \le 2$), plus Kindermann's scalar and separable approximate Bregman symmetry $D_P(v, u) \le \frac{2}{r-1} D_P(u, v)$.
- `PaperLib.Optimization.VariationalAnalysis.ConjugateMoreauEnvelope`: Moreau–Yosida envelope duality $(\Omega_0 + \frac{q}{2}\|\cdot\|^2)^* = e_q(\Omega_0^*)$, differentiability, cocoercivity, and proximal optimality $x = \nabla P(y - qx)$.
- `PaperLib.Optimization.OnlineConvex.MetaGrad`: Anytime full-matrix sleeping-grid MetaGrad over compact convex domains $U \subseteq B_2^d(0, \sigma)$ with second-order regret bound $O(\sqrt{V_T^u \Gamma_T} + D\Gamma_T)$, $\Gamma_T = O(d \log(T+1))$.

## Module Structure & Source Mapping

All paper-specific declarations live inside `namespace Papers.arxiv_2610_36097` across 33 modules re-exported by `Papers.arxiv_2610_36097` (`Papers/arxiv-2610.36097.lean`):

- `Defs.lean`: Dual exponents (`dualExp`), primal/support norms (`primalNorm`, `lpBall`, `supportFun`), subgradient selection `ftlSelect`, Bregman divergences, oblique projection `transverseProj`, Hessian `supportHessian`, online protocol (`negCumLoss`, `cumLossNorm`, `slack`, `shiftedLoss`, `regret`, `ftlSeq`, `ftlRegret`, `widthProfile`), regularisers and potentials (`potential`, `IsBoundedRegulariser`, `IsShiftedLossStable`, `def:stability`, `regF1`, `regF2`, `capF2`, `regBQ`, `potBQ`), stability constants (`tildeKappa`, `etaBar`, `tThresh`, `Mp`, `barKappa`, `mp`, `dStar`, `epsP`), and one-clock schedules (`beta2`, `beta1`, `actionOf`).
- `Learners.lean`: Algorithm 1 (`alg:one-clock`: `algOneClockState`, `algOneClockAction`), Algorithm 2 (`alg:lp-hybrid`: `HybridMode`, `HybridState`, `algLpHybridState`, `algLpHybridAction`), tuning/switching/FTL constants, deterministic causality (`IsCausalAction`), randomized learners (`RandomizedCausalLearner`), adaptive adversaries (`Adversary`, `AdmissibleAdversary`), `minimaxRegret`, `leastCoeff`, and `infSmallLossCoeff`.
- `SupportGeometry.lean`: Basic norm/duality bounds and `lem:bounded-regulariser` (`boundedRegulariser_spec`, `boundedRegulariser_lpBall_spec`).
- `SupportCurvature.lean`: `lem:support-curvature` (projection bounds, homogeneity normalisation, Hessian `supportHessian` positive semidefiniteness, kernel, scaling, reflection, and locally uniform cubic-remainder Taylor expansions).
- `RadialCore.lean`: `lem:scalar-power`, `lem:norm-increment`, `lem:radial-decoupling`, and `lem:radial-control`.
- `RadialRegulariser.lean`: `lem:power` (`isShiftedLossStable_regF1`, `radialRegulariser_spec`) and `lem:effective-dual-point` (`effective_dual_point_general`, `potBQ_effective_dual_point`).
- `QuadReduction.lean`: `lem:quad-reduction` (`quad_reduction`), `lem:dual-convexity` (`dual_halfNormSq_bregman_ge`, `dual_sphere_bregman_ge`), and uniform stability (`tildeKappa_bounds`, `isShiftedLossStable_regF2_tilde`).
- `QuadraticUpper.lean`: `lem:weighted-scalar` (`weighted_scalar`), `lem:diagonal-comparison` (`diagonal_comparison`), and `thm:quadratic-log` upper bound (`isShiftedLossStable_regF2`, `barKappa_asymptotic`).
- `QuadraticLower.lean`: `prop:quad-constant-lower` and `thm:quadratic-log` uniform asymptotic lower bound (`lowerKappa_le_of_isShiftedLossStable`, `lowerKappa_le_leastQuadStabConst_le_barKappa`, `lowerKappa_asymptotic`, `uniform_quadStabConst_tendsto`).
- `OracleReduction.lean`: Appendix `app:oracle-errors` exact monotone scalar coordinate root reduction (`oracleCoordRoot`, `oracleScalarRoot`, `oracleAction_eq_gradient_potBQ`, `actionOf_before_after_crossover`).
- `AlgebraAndSwitchingCore.lean`: `lem:exact-closure` (`exact_closure`), `lem:symmetry-contraction` (`bregmanDiv_segment_contraction`), `lem:switch-accounting` (`switch_accounting`, `algLpHybrid_switch_accounting`), and `lem:doubling` (`doubling_regretVs_le`, `doubling_regret_le`).
- `RadialTrackingAndFTL.lean`: `lem:radial-tracking` (`radial_tracking`), `lem:radius-ftl` (`radius_ftl_stability`), and `prop:ftl-log-p` (`ftl_regret_cutoff_le`, `ftl_regret_const_le`, `ftlConst_asymptotic`).
- `Tuning.lean`: `prop:tuning` core increment and block-budget inequalities (`tuning_stability_step`, `tuning_support_deficit`, `tuning_pot_step_le`, `tuning_block_budget`).
- `StandaloneTuning.lean`: `prop:tuning`(i) (`standalone_regret_tuning_bound`), finite coefficient `oneClockFiniteCoeff` (`algOneClock_finite_regret`), and `p = 2` constant `71` (`algOneClock_regret_two`).
- `Switching.lean`: `prop:tuning`(ii) (`algLpHybrid_calibrated_budget`), `lem:calibrated-cost` (`algLpHybrid_calibrated_cost`), `lem:single-safe` (`algLpHybrid_regret_le_two_ftlRegret`, `algLpHybrid_U_le`, `algLpHybrid_width_rate`), zero-slack FTL coincidence (`algLpHybrid_of_slack_zero`), `hybridFiniteCoeff` (`algLpHybrid_finite_regret`), and `p = 2` constant `159` (`algLpHybrid_regret_two`).
- `CollinearBias.lean`: `lem:empirical-limits` (`algOneClock_empirical_limits`) and `lem:collinear-bias` (`algOneClock_collinear_bias`).
- `StandaloneSeparation.lean`: `prop:standalone-separation` parts (a) and (b) (`standalone_separation_two`, `standalone_separation_gt_two`).
- `UnknownWidth.lean`: `prop:unknown-width` (`unknown_width_ftl_forced`, `unknown_width_incompatible`).
- `MeasurableLearners.lean`: Measurability of `actionOf` and coupled game trajectories (`algOneClockLearner`, `coupledPrefix_measurable`, `expectedCoupledRegret_oblivious`).
- `Minimax.lean`: `prop:minimax` (`minimaxRegret_lt_one`, `minimaxRegret_ge_one`).
- `PushReverseConstruction.lean`, `PushReverseInvariants.lean`, `UniversalLower.lean`: Push–reverse lower-bound construction, `prop:universal-finite` (`universal_finite_lower_bound`), and `thm:universal-lower` (`hasSmallLossCoeffFor_lower_bound`, `universal_lower_coeff_bound`).
- `FtlLowDim.lean`: `lem:scalar-potential` (`scalar_potential_ineq`) and `cor:ftl-low-dim` (`ftl_regret_low_dim_le`).
- `SharpCoefficients.lean`: `oneClockSharpCoeff`, `hybridSharpCoeff`, sharp small-loss regret bounds (`algOneClock_sharp_regret`, `algLpHybrid_sharp_regret`), and `(2 + o(1)) p / log p` asymptotics (`oneClockCoeffAsymp`, `hybridCoeffAsymp`).
- `MainTheorems.lean`: Headline bundled theorems `thm_universal_lower` (`thm:universal-lower`) and `thm_main` (`thm:main`), plus the joint non-vacuity and non-degeneracy witness `stochastic_hypotheses_nonvacuous_witness`.
- `StochasticSignal.lean`, `StochasticAdaptation.lean`, `StochasticPopulation.lean`: `thm:stochastic-signal` (`thm_stochastic_signal`), including Bregman-information identity, hindsight decomposition, population cost bounds, and simultaneous `min` expected regret rate for Algorithms 1, 2, and FTL.
- `LocalStochastic.lean`, `LocalStochasticRate.lean`: `prop:local-stochastic` (`prop_local_stochastic`), including covariance matrix, hindsight correction limit, FTL limit `ftl_local_regret_limit`, Algorithm 1 limit `algOneClock_local_regret_limit`, Algorithm 2 limsup `algLpHybrid_local_regret_limsup`, and exact vanishing characterization of the smoothing bias.
- `Baselines.lean`, `NormPerturbationBaseline.lean`: `lem:doubling` (`doubling_scheme_regret`), `prop:euclidean-prior` (`euclidean_prior_regret`), `lem:norm-perturbation-regulariser` (`norm_perturbation_regulariser`), `prop:general-prior` (`general_prior_regret`, `general_prior_lpBall_regret`), and `prop:metagrad-prior` (`metagrad_prior_regret`, `metagrad_prior_lpBall_regret`).

## Formalization Notes

None.
