# Formalization of `arXiv:2602.06824v3` (RanSOM)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of:

- **Title**: *RanSOM: Second-Order Momentum with Randomized Scaling for Constrained and Unconstrained Optimization*
- **Authors**: El Mahdi Chayti, Mohamad Fakhouri
- **Source**: [arXiv:2602.06824v3](https://arxiv.org/abs/2602.06824) (`preprint.tex`, `appendix_body.tex`)

## Source & Attribution

- **Title**: *RanSOM: Second-Order Momentum with Randomized Scaling for Constrained and Unconstrained Optimization*
- **Author(s)**: El Mahdi Chayti, Mohamad Fakhouri
- **Copyright**: Copyright © 2026 El Mahdi Chayti, Mohamad Fakhouri (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2602.06824 (`arXiv:2602.06824v3`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- Every mathematical definition, assumption, lemma, proposition, theorem, and corollary from the compiled paper (`preprint.tex` and `appendix_body.tex`, `arXiv:2602.06824v3`) is formalized in `namespace Papers.arxiv_2602_06824` with zero `sorry`s.
- Empirical benchmark tables and experimental plots (`figures/cifar/*.pdf`, `figures/constrained/movielens_logcosh_curves.pdf`, `generated/{cifar,constrained}/*.tex`) are experimental evaluations outside formal theorem scope; the inline schematic TikZ diagram (`\label{fig:bias_diagram}`, `preprint.tex:92-105`) illustrates the momentum lag definition `eq:bias_def` and update template `eq:mom_template` already formalized in `Defs.lean` and `ErrorRecursion.lean`.

## Formalization Notes

None.

## Module Structure

Root export: [`Papers/arxiv_2602_06824.lean`](Papers/arxiv_2602_06824/).

| Module | Contents |
| --- | --- |
| `Defs.lean` | Core norms (`dualNorm`, `geomOpNorm`), ball/set LMOs (`l2BallLmo`, `linfBallLmo`, `IsBallLmo`, `IsSetLmo`), Assumptions 4.1–4.4 (`IsWellDefinedObjective`, `HasGlobalHessianBound`, `HasPointwiseL0L1HessianBound`, `HasNormCompatibility`, `HasAffineHeavyTailedNoise`), paper constants (`steinTildeCB`, `steinTildeCA`, `pathSigma`, `pathAlpha`, `convESigmaG`, `convESigmaH`, `convELambdaG`, `convELambdaH`, `convBSigmaG`, `convBSigmaH`), trajectories (`RanSomeTrajectory`, `RanSombTrajectory`) |
| `Smoothness.lean` | Ray-integral Taylor & gradient-variation bounds under pointwise `(L₀, L₁)` smoothness, compact effective smoothness, `linfSeminorm`, `spectralSeminorm` / `matrixNuclearNorm` / `spectralBallLmo` (`\ell_\infty` & spectral norm compatibility), equivalence with `Convex.dualNorm` |
| `BlockGeometry.lean` | Product/block seminorm `blockMaxSeminorm`, `blockBallLmo`, `dualNorm_blockMaxSeminorm`, `hasNormCompatibility_blockMaxSeminorm`, mixed Euclidean/spectral block witness `mixedBlock_hasNormCompatibility_and_lmo` |
| `SteinMoments.lean` | Exponential (`Exp(1/η)`) and Beta (`Beta(1, 1/η - 1)`) raw, reciprocal, MGF, and Stein-weight moments (`expMeasure_steinPlusStepMoment_le_five`, `betaMeasure_one_steinPlusStepMoment_le`, `steinTildeCB_le`, `steinTildeCA_le`) |
| `SteinIdentities.lean` | Master integration-by-parts identity (`lem:app:master`), Exponential & Beta Stein identities (`lemma:stein`, `lem:app:stein`), gradient-path conditioning (`rem:app:master-cond`, `ransome_stein_condExp_eq_zero*`, `ransomb_stein_condExp_eq_zero`) |
| `MartingaleBounds.lean` | Hilbert von Bahr–Esseen (`lem:app:vbe`), affine noise peeling (`lem:app:peeling`), weighted martingale sum (`lem:app:affine-mds`), geometric series bounds (`lem:app:geom`) |
| `ErrorRecursion.lean` | Unconstrained descent (`ransome_descent_inequality`), unrolled momentum error recursion (`error_recursion_step`, `error_recursion_unroll`), mini-batch martingale bounds (`batched_mean_martingale_norm_le`), abstract/split momentum error bounds |
| `Convergence.lean` | Schedule optimization helper (`momentum_schedule_bound`), abstract `RanSOM-E` and `RanSOM-B` convergence rates (`ransome_convergence_general`, `ransomb_convergence_general`), convex feasibility (`ransomb_convex_feasibility`) |
| `TrajectoryAnalysis.lean` | Explicit `RanSomeTrajectory` integrability, martingale-difference decomposition, and trajectory momentum error bounds |
| `TrajectoryConvergence.lean` | Trajectory-level `RanSomeTrajectory` convergence under global smoothness (`ransome_trajectory_convergence*`) |
| `ConstrainedTrajectory.lean` | Trajectory-level `RanSombTrajectory` feasibility, descent, Hessian-correction martingale bounds, and convergence (`ransomb_trajectory_feasibility`, `ransomb_trajectory_convergence`) |
| `PointwiseDescent.lean` | Pointwise `(L₀, L₁)` unconstrained (`lem:app:descent`, `lemma:main_descent`) and constrained (`lem:app:descent-b`) expected descent inequalities |
| `PointwiseHessianNoise.lean` | Unconstrained pointwise `(L₀, L₁)` path-residual and batched Hessian-noise moment bounds (`lem:app:hess-noise`, `eq:app:T2-final`) |
| `PointwiseConstrainedNoise.lean` | Constrained pointwise `(L₀, L₁)` path-residual and Hessian-noise moment bounds (`lem:app:hess-noise-b`, `eq:app:T2-b`, `eq:app:hess-noise-b`) |
| `PointwiseErrorRecursion.lean` | Pointwise `(L₀, L₁)` per-step and Cesàro average momentum error bounds for `RanSOM-E` (`lem:app:error`, `lem:app:avg-error`, `lemma:main_error`) and `RanSOM-B` (`rem:app:avg-error-b`) |
| `TuningAndRestarts.lean` | Explicit uncoupled & coupled step-size/momentum tuning (`lem:app:tuning`, `eq:app:betaT`, `rem:app:tuning-e`), oracle complexity (`cor:oracle_complexity`), unknown-horizon doubling restarts (`prop:app:restart`) |
| `PointwiseConvergence.lean` | General pointwise `(L₀, L₁)` `RanSOM-E` master convergence (`thm:app:conv-e`) and tuned regimes (`rem:app:tuning-e` for `Λ_h = 0`, `q ≤ p`, `q > p`, `σ_g = 0`) |
| `MainConvergence.lean` | Main-text `RanSOM-E` convergence (`cor:app:conv-e-simple`, `thm:expsom_convergence`), random-output identity (`uniformFinPMF`, `ransome_main_random_output_eq`), end-to-end oracle complexity (`ransome_oracle_complexity`), unknown-horizon restarts (`ransome_restart_convergence`) |
| `ConstrainedPointwiseConvergence.lean` | Constrained pointwise `(L₀, L₁)` `RanSOM-B` master convergence (`thm:app:conv-b`), tuned rate (`rem:app:tuning-b`), simplified bound (`cor:app:conv-b-simple`), main-text theorem (`thm:betasom_convergence`, `ransomb_main_convergence`) |
| `Witnesses.lean` | Explicit non-degenerate `Measure.infinitePi` joint-hypothesis witnesses for `RanSOM-E` (`ransome_nonvacuous_quadratic`, `ransome_end_to_end_nonvacuous`, `ransome_general_end_to_end_nonvacuous`) and `RanSOM-B` (`ransomb_nonvacuous_ball`, `ransomb_end_to_end_nonvacuous`) |
| `PointwiseWitnesses.lean` | Unbounded-Hessian (`L₁ = 1 > 0`, `expCoshObj`) and global-smoothness `Measure.infinitePi` witnesses for all 9 `v3` pointwise, main-text, constrained, oracle-complexity, and restart theorems |
| `Counterexamples.lean` | Hypothesis-necessity & remark witnesses (`local_L0L1_unbounded_exp_step_counterexample`, `local_L0L1_descent_inequality_counterexample`, `batched_stein_error_counterexample` for `rem:app:no-batch`, `norm_compatibility_one_sided_counterexample`, `init_drift_doubling_counterexample`, `ransomb_init_drift_doubling_counterexample`, `betaMeasure_one_steinWeight_mean` and `uniform_stein_identity_counterexample` for `rem:app:stein-weight`) |

## Source-to-Lean Mapping

| Paper Label / Result | Lean Declaration(s) | Module |
| --- | --- | --- |
| `\label{alg:expsom}` (RanSOM-E) | `RanSomeTrajectory`, `IsBallLmo`, `l2BallLmo`, `linfBallLmo`, `spectralBallLmo`, `blockBallLmo` | `Defs.lean`, `Smoothness.lean`, `BlockGeometry.lean` |
| `\label{alg:betasom}` (RanSOM-B) | `RanSombTrajectory`, `IsSetLmo`, `frankWolfeGapGrad` | `Defs.lean` |
| `\label{lemma:stein}` / `\label{lem:app:stein}` | `stein_exponential_identity_hasLaw`, `stein_beta_identity_hasLaw` | `SteinIdentities.lean` |
| `\label{lem:app:master}` / `\label{rem:app:master-cond}` | `stein_master_identity`, `ransome_stein_condExp_eq_zero_of_pointwise`, `ransomb_stein_condExp_eq_zero` | `SteinIdentities.lean` |
| `\label{def:app:moments}` | `expMeasure_steinPlusStepMoment_le_five`, `betaMeasure_one_steinPlusStepMoment_le`, `steinTildeCB_le`, `steinTildeCA_le` | `SteinMoments.lean` |
| `\label{ass:well_defined}` / `\label{ass:app:wd}` | `IsWellDefinedObjective` | `Defs.lean` |
| `\label{ass:geometric_smoothness}` / `\label{ass:app:smooth}` | `HasGlobalHessianBound`, `HasPointwiseL0L1HessianBound` | `Defs.lean`, `Smoothness.lean` |
| `\label{ass:norm_compatibility}` / `\label{ass:app:kappa}` | `HasNormCompatibility`, `hasNormCompatibility_linfSeminorm`, `hasNormCompatibility_spectralSeminorm`, `hasNormCompatibility_blockMaxSeminorm` | `Defs.lean`, `Smoothness.lean`, `BlockGeometry.lean` |
| `\label{ass:noise}` / `\label{ass:app:noise}` | `HasAffineHeavyTailedNoise` | `Defs.lean` |
| `\label{lem:app:vbe}` / `\label{lemma:vonbahr}` | `vonBahrEsseen_hilbert` | `MartingaleBounds.lean` |
| `\label{lem:app:peeling}` / `\label{lemma:peeling}` | `affine_noise_peeling` | `MartingaleBounds.lean` |
| `\label{lem:app:affine-mds}` | `weighted_affine_martingale_sum_sharp`, `weighted_affine_martingale_sum` | `MartingaleBounds.lean` |
| `\label{lem:app:geom}` | `geom_series_rpow_le`, `geom_series_rpow_root_le`, `geom_series_rpow_root_le_two` | `MartingaleBounds.lean` |
| `\label{lem:app:descent}` / `\label{lemma:main_descent}` | `ransome_descent_pointwise_expectation`, `ransome_main_descent_expectation` | `PointwiseDescent.lean` |
| `\label{lem:app:descent-b}` / `\label{lemma:constrained_descent}` | `ransomb_descent_pointwise_expectation`, `ransomb_descent_pointwise_expectation_le_two`, `ransomb_trajectory_descent` | `PointwiseDescent.lean`, `ConstrainedTrajectory.lean` |
| `\label{lem:app:hess-noise}` | `ransome_hessian_noise_bound_pointwise` | `PointwiseHessianNoise.lean` |
| `\label{lem:app:hess-noise-b}` | `ransomb_hessian_noise_bound_pointwise` | `PointwiseConstrainedNoise.lean` |
| `\label{lem:app:error}` / `\label{lemma:error}` | `ransome_pointwise_error_bound_five` | `PointwiseErrorRecursion.lean` |
| `\label{lem:app:avg-error}` / `\label{lemma:main_error}` | `ransome_pointwise_average_error_bound_five`, `ransome_main_error_bound` | `PointwiseErrorRecursion.lean` |
| `\label{rem:app:avg-error-b}` | `ransomb_pointwise_average_error_bound` | `PointwiseErrorRecursion.lean` |
| `\label{lem:app:tuning}` / `\label{eq:app:betaT}` / `\label{rem:app:tuning-e}` | `explicit_tuning_bound`, `explicit_tuning_bound_unbounded`, `tuningBeta_mul_T_ge`, `tuning_coupled_q_le_p`, `tuning_coupled_q_gt_p_rate` | `TuningAndRestarts.lean` |
| `\label{thm:app:conv-e}` / `\label{rem:app:tuning-e}` | `ransome_pointwise_convergence_master`, `ransome_pointwise_convergence_tuned_uncoupled`, `ransome_pointwise_convergence_tuned_q_le_p`, `ransome_pointwise_convergence_tuned_q_gt_p`, `ransome_pointwise_convergence_tuned_zero_grad_noise` | `PointwiseConvergence.lean` |
| `\label{cor:app:conv-e-simple}` | `ransome_main_convergence_fixed` | `MainConvergence.lean` |
| `\label{thm:expsom_convergence}` | `ransome_main_convergence`, `ransome_main_convergence_sharp`, `ransome_main_random_output_eq` | `MainConvergence.lean` |
| `\label{cor:oracle_complexity}` / `\label{eq:sample-complexity}` | `oracle_complexity_bound`, `ransome_oracle_complexity` | `TuningAndRestarts.lean`, `MainConvergence.lean` |
| `\label{prop:app:restart}` / `\label{eq:app:phi-doubling}` | `restartPhi_doubling`, `restart_proposition`, `ransome_restart_convergence` | `TuningAndRestarts.lean`, `MainConvergence.lean` |
| `\label{thm:app:conv-b}` / `\label{rem:app:tuning-b}` | `ransomb_pointwise_convergence_master`, `ransomb_pointwise_convergence_tuned` | `ConstrainedPointwiseConvergence.lean` |
| `\label{cor:app:conv-b-simple}` / `\label{thm:betasom_convergence}` | `ransomb_simplified_convergence`, `ransomb_main_convergence` | `ConstrainedPointwiseConvergence.lean` |
| `\label{rem:app:no-batch}`, `\label{rem:app:stein-weight}` & necessity witnesses | `batched_stein_error_counterexample`, `betaMeasure_one_steinWeight_mean`, `uniform_stein_identity_counterexample`, `local_L0L1_*_counterexample`, `norm_compatibility_one_sided_counterexample`, `init_drift_doubling_counterexample` | `Counterexamples.lean` |
| Joint non-vacuity witnesses (`L₁ = 0` & `L₁ > 0`) | `ransome_nonvacuous_quadratic`, `ransomb_nonvacuous_ball`, `ransome_pointwise_master_nonvacuous`, `ransome_oracle_complexity_nonvacuous`, `ransome_restart_convergence_nonvacuous`, `ransomb_pointwise_master_nonvacuous`, `ransomb_main_convergence_nonvacuous` | `Witnesses.lean`, `PointwiseWitnesses.lean` |
