# An analysis of Mirror-Descent Soft Actor-Critic (`arXiv:2609.35466v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Denis Zorba and Michal Valko, *An analysis of Mirror-Descent Soft Actor-Critic* (`arXiv:2609.35466v1`, `main_arxiv.tex`).

## Formalization Notes

**Authors:** Denis Zorba, Michal Valko  
**Source:** `main_arxiv.tex` (`arXiv:2609.35466v1`)

None.

## Source & Attribution

- **Title**: *An analysis of Mirror-Descent Soft Actor-Critic*
- **Author(s)**: Denis Zorba, Michal Valko
- **Copyright**: Copyright © 2026 Denis Zorba, Michal Valko (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.35466 (`arXiv:2609.35466v1`); arXiv cs.LG (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Verification

All mathematical definitions, assumptions, algorithm updates, lemmas, propositions, theorems, corollaries, and remarks compiled in `main_arxiv.tex` (`arXiv:2609.35466v1`) are formalized in Lean 4 inside `namespace Papers.arxiv_2609_35466` with zero `sorry`s and verified solely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero external axioms or megatheorems. All theorem hypotheses match the source paper assumptions and are jointly instantiated on a non-degenerate Appendix K MDP and linear Fourier critic witness in `ImplementationWitness.lean`.

The two empirical training-curve plots in the preprint (Figures 1 and 2, depicting numerical simulation curves from Appendix K) are non-theorem numerical figures and sit outside the mathematical theorem scope; the Appendix K MDP and Fourier critic model underlying those experiments is formalized and verified in `ImplementationWitness.lean`.

## Module Map

| Module | Contents |
|---|---|
| `Papers/arxiv_2609_35466.lean` | Public barrel re-exporting all 21 leaf modules (`Papers.arxiv_2609_35466`) |
| `Defs.lean` | Action space `ActionSpace M` $(-1, 1)^M$, $\Lambda$, $\tanh$ equivalence, Dupuis–Ellis invariance (Lemma 1), `EntropyRegMDP`, trajectory value `extValueFn` / `valueFn`, $Q$-function, occupancy measure |
| `PolicyAndAlgorithm.lean` | Squashed Gaussian policy class $\Pi_\Sigma$ (`actorPolicy`), `actorObjective`, EMA replay `emaReplaySeq`, Gibbs/mirror targets, Algorithm 1 (`projectedSACState`), Assumptions 1–3, `approxError` |
| `BellmanAndOccupancy.lean` | EMA replay comparison (Lemma 3), feature covariance eigenvalue lower bound, soft Bellman contraction, `optBellmanValue`, `optPolicy` |
| `LegendreCurvature.lean` | Legendre differential operator $\mathcal{T}$ (Definition 4), $\tanh$ pullback Hessian identity, `HasBoundedCriticCurvature`, `criticCurvatureSup` |
| `PotentialAndSquash.lean` | Log-cosh potential Hessian sandwich bounds and Gaussian squashing constant $c_{\Sigma, \mathrm{R}}$ |
| `FourierCriticAndConvexity.lean` | Linear Fourier critic `fourierCritic` (Remark 1) and second-order strong convexity / $L$-smoothness / cocoercivity lemmas |
| `DynamicProgramming.lean` | Infinite-horizon trajectory marginal, bounded action entropy, and policy Bellman equation (Theorem 4, Part I) |
| `OptimalPolicy.lean` | Universal lower bound and trajectory optimality of `optPolicy` (Theorem 4, Part II) |
| `BoundedLogDensityAndThreePoint.lean` | Class $M_\Lambda$ (`HasBoundedLogDensity`), explicit/recursive mirror target formulas, uniform log-density bounds, three-point inequality (Lemma 6) |
| `PerformanceAndOccupancy.lean` | Bounded-operator occupancy inversion, performance difference (Lemma 4), occupancy $L^2(\rho)$ concentrability (Lemma 7) |
| `SquashedGaussian.lean` | Squashed Gaussian pushforward density and uniform entropy lower bound $-K_{\Sigma, \mathrm{R}}$ (Lemma 5) |
| `TargetEntropyAndObjective.lean` | Target entropy continuity in KL (Theorem 5) and log-cosh potential decomposition of `actorObjective` |
| `ActorGradient.lean` | Diagonal Gaussian reparameterization and uniform actor gradient bound (Lemma 8) |
| `MirrorRegret.lean` | Proximal optimality of `mirrorTarget`, statewise and telescoped mirror-descent regret bounds |
| `ActorObjectiveHessian.lean` | $C^2$ regularity, exact Hessian integral formula, `actorStrongConvexConst`, and `actorSmoothConst` |
| `ActorObjectiveConvexity.lean` | Strong convexity, $L$-smoothness, and cocoercivity along mirror and Gibbs iterates (Theorem 2) |
| `ConstrainedMinimizer.lean` | Constrained minimizers $w_*^n$, $w_{\mathrm{G},*}^n$, quadratic growth, and projected gradient contraction |
| `PolicyDrift.lean` | Target policy drift bounds $\|w_*^{n+1} - w_*^n\|_2^2 \le C_{\mathrm{drift}} \lambda$ (Lemma 9 and Gibbs bound) |
| `ActorTracking.lean` | Actor tracking bounds (Lemma 2 and Corollary 1) |
| `MainConvergence.lean` | Main value-gap bound (Theorem 1) and tuned $O(N^{-1/5} + \varepsilon_{\mathrm{approx}}(N))$ convergence rate (Theorem 3) |
| `ImplementationWitness.lean` | Concrete Appendix K 2-state, 2-action MDP and linear Fourier critic jointly instantiating all assumptions, Theorem 2, Lemma 2, Theorem 1, Theorem 3, and non-degeneracy (`appK_nondegenerate`) |

## Source-to-Lean Result Map

| Source Result (`main_arxiv.tex`) | Lean Declaration(s) |
|---|---|
| Definition 1 (`def:pushforward-pullback`) | `integral_pushforward_bounded` (`Defs.lean`) |
| Definition 2 (Squashed Gaussian Policies) | `actorGaussianKernel`, `gaussianKernelClass`, `actorPolicy`, `admissiblePolicyClass` (`PolicyAndAlgorithm.lean`) |
| Lemma 1 (`lem:dupuis-ellis`) | `klDiv_map_measurableEquiv`, `klDiv_map_of_measurable_bijective` (`Defs.lean`) |
| Algorithm 1 (`algo:SAC_fixed_replay`) | `projectedSACState`, `actorIter`, `replayIter` (`PolicyAndAlgorithm.lean`) |
| Assumption 1 (`ass:Q_oracle`) | `IsCriticOracle` (`PolicyAndAlgorithm.lean`) |
| Assumption 2 (`as:optimal_occupancy`) | `HasOccupancyConcentrability` (`PolicyAndAlgorithm.lean`) |
| Assumption 3 (`as:policy_Evalues`) | `HasPosFeatureEigenvalue` (`PolicyAndAlgorithm.lean`) |
| Definition 3 (`def:gaussian_approximation_error`) | `actorApproxError`, `approxError` (`PolicyAndAlgorithm.lean`) |
| Theorem 1 (`thm:conv_1`, `thm:main_final_bound`) | `thm_conv_1_explicit`, `thm_conv_1` (`MainConvergence.lean`) |
| Definition 4 (`def:differential_operator`) | `actionDiagMatrix`, `legendreDiffOp` (`LegendreCurvature.lean`) |
| Theorem 2 (`thm:strong_convexity_L_smoothness_objective`) | `strongConvexOn_actorObjective_mirrorTarget`, `hasLipschitzGrad_actorObjective_mirrorTarget`, `cocoerciveOn_actorObjective_mirrorTarget` (and `_gibbsTarget`) (`ActorObjectiveConvexity.lean`) |
| Lemma 2 (`lemma:actor_tracking`) | `lemma_actor_tracking` (`ActorTracking.lean`) |
| Corollary 1 (`cor:gibbs_actor_tracking`) | `gibbs_actor_tracking` (`ActorTracking.lean`) |
| Theorem 3 (`thm:tuned_convergence_rate`) | `thm_tuned_convergence_rate_of_curvBound`, `thm_tuned_convergence_rate` (`MainConvergence.lean`) |
| Definition 5 (`def:ema_replay`) | `emaReplaySeq`, `emaReplaySeq_eq_explicit` (`PolicyAndAlgorithm.lean`, `BellmanAndOccupancy.lean`) |
| Lemma 3 (`lem:replay_measure_comparison`) | `emaReplaySeq_ge_one_sub_discount_smul`, `featureMinEigenvalue_emaReplaySeq_ge` (`BellmanAndOccupancy.lean`) |
| Theorem 4 (`thm:dynamics_programming`) | `contractingWith_softBellmanOp`, `optBellmanValue`, `optPolicy`, `extValueFn_optPolicy_le`, `expectedValue_optPolicy_le_expectedValue` (`BellmanAndOccupancy.lean`, `DynamicProgramming.lean`, `OptimalPolicy.lean`) |
| Lemma 4 (`lem:performance_diff`) | `valueFn_sub_valueFn_optPolicy`, `expectedValue_sub_expectedValue_optPolicy` (`PerformanceAndOccupancy.lean`) |
| Lemma 6 (`lemma:three_point`) | `three_point_kl_mirror` (`BoundedLogDensityAndThreePoint.lean`) |
| Remark 1 (`rem:linear_fourier_critic`) | `fourierBasis`, `fourierCritic`, `fourierCritic_curvature_condition` (`FourierCriticAndConvexity.lean`) |
| Lemma 9 (`lemma:policy_drift`) | `lemma_policy_drift` (`PolicyDrift.lean`) |
| Lemma 5 (`lem:uniform_entropy_bound`) | `actionEntropy_actorPolicy_eq`, `entropyLowerBound_le_actionEntropy_actorPolicy`, `hasBoundedActionEntropy_actorPolicy` (`SquashedGaussian.lean`) |
| Theorem 5 (`thm:main_value_bound`) | `abs_actionEntropy_actorPolicy_sub_mirrorTarget_le`, `thm_main_value_bound` (`TargetEntropyAndObjective.lean`) |
| Lemma 7 (`lemma:occupancy_L2_bounds`) | `occupancy_L2_bounds` (`PerformanceAndOccupancy.lean`) |
| Lemma 8 (`lem:uniform_actor_gradient_bound`) | `norm_gradient_actorObjective_mirrorTarget_le`, `norm_gradient_actorObjective_gibbsTarget_le` (`ActorGradient.lean`) |
| Appendix K (`sec:implementation_details`) | `appKMDP`, `appKFourierCritic`, `appK_actorObjective_strongConvex_smooth_cocoercive`, `appK_tracking_and_conv_1`, `appK_thm_tuned_convergence_rate`, `appK_nondegenerate` (`ImplementationWitness.lean`) |
