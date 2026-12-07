# Solving Parameter-Robust Avoid Problems with Unknown Feasibility using Reinforcement Learning

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical definitions, theorems, propositions, lemmas, corollaries, and analytical examples from **arXiv:2602.15817v1**.

## Formalization Notes

The following notes document literal statement discrepancies encountered while formalizing `arXiv:2602.15817v1` (*"Solving Parameter-Robust Avoid Problems with Unknown Feasibility using Reinforcement Learning"*). Each item cites the exact compiled source location in `arXiv:2602.15817v1`, gives a compiling Lean counterexample on genuine intended-domain objects, and identifies the repaired Lean theorem.

### 1. Codomain and Infeasible Value Sign in the Sum-Over-Time RL Objective

- **Source location (`arXiv:2602.15817v1`)**: `camera.tex:175, 179` (`eq:avoid_problem_sum`), `camera.tex:215`, and `subtex/proofs.tex:46, 49`.
- **Note**: `camera.tex:175` declares $V : \tilde{\mathcal{X}} \to \{0, 1\}$, and `camera.tex:215` states that every policy attains a worst-case value of $1$ on infeasible problems, whereas `eq:avoid_problem_sum` (`camera.tex:179`) and `eq:robust_rl` (`camera.tex:196`) sum $-\mathbb{1}\{h_\theta(\mathbf{x}_k) > 0\}$, giving $V(\mathbf{x}_0; \theta) = -1 \notin \{0, 1\}$ on unsafe initial states (while `subtex/proofs.tex:46, 49` sums the positive indicator $+\mathbb{1}\{h_\theta(\mathbf{x}_k) > 0\}$).
- **Lean counterexample**: `Papers.arxiv_2602_15817.exists_camera_avoidValue_codomain_mismatch` (on real state/control/parameter space `ℝ → ℝ → ℝ → ℝ`) and `Papers.arxiv_2602_15817.acc_errata_witness` (directly on the 2D Adaptive Cruise Control system), showing `avoidValue` equals `-1 ∉ {0, 1}`.
- **Amended formalization**: `Papers.arxiv_2602_15817.lem_reach_avoid_equivalence` keeps the negative-indicator reward `avoidNegCost` / `avoidValue` (`∈ {-1, 0}`) alongside the nonnegative cost `avoidSumCost` / `avoidCostValue` (`∈ {0, 1}`), relating them by `avoidValue_eq_neg_avoidCostValue` and `robustReward_eq_neg_one_of_infeasible` (`robustReward = -1`, `robustCost = 1`).

### 2. Sign Omission in the Constrained Max-Set Formulation

- **Source location (`arXiv:2602.15817v1`)**: `camera.tex:227` (`eq:max_ci_set`).
- **Note**: The constraint in `eq:max_ci_set` writes $\max_{\pi_{(\cdot)} \in \mathcal{M}} \min_{\theta \in \Theta'} \sum_{k=0}^{T_{\theta,\mathbf{x}_0}} \mathbb{1}\{h_\theta(\mathbf{x}_k) > 0\} = 0$ without the minus sign of `eq:robust_rl` (dually requiring $\min_\pi \max_\theta$). Literally, whenever $\Theta'$ contains at least one feasible parameter, the inner minimum over $\theta \in \Theta'$ can vanish even though infeasible parameters remain in $\Theta'$.
- **Lean counterexample**: `Papers.arxiv_2602_15817.exists_camera_maxCISet_literal_constraint_witness` constructs `(f, s₀, h)` on `ℝ` and `Θ' = [-1, 1]` where `sSup_π sInf_θ avoidSumCost = 0` while `Θ'` is infeasible at `-1`, and `Papers.arxiv_2602_15817.acc_errata_witness` shows the inner `sInf_θ avoidSumCost` vanishes for `accBrakePolicy` on the infeasible box `accThetaSet`.
- **Amended formalization**: `Papers.arxiv_2602_15817.isGreatest_maxFeasibleParamSet_robustReward` (for `maxRobustReward = sup_π inf_θ avoidNegCost = 0`) and `Papers.arxiv_2602_15817.isGreatest_maxFeasibleParamSet_robustCost` (for `minRobustCost = inf_π sup_θ avoidSumCost = 0`).

### 3. Attenuation Transform Omitted in the Mixture Conditional Identity

- **Source location (`arXiv:2602.15817v1`)**: `camera.tex:295` (`eq:ci_clsfy:mixture_error_pos`).
- **Note**: Defining $\zeta \coloneqq \frac{1-\alpha}{\alpha} \frac{\rho(\theta)}{p_{\tilde{\Theta}^*}(\theta)}$, `camera.tex:295` writes $p_{\mathrm{mix}}(\mathfrak{f}=1 \mid \theta) = 1 - (1 - p^\pi(\mathfrak{f}=1 \mid \theta)) \zeta$, whereas Appendix A.6 (`subtex/proofs.tex:202`) defines the attenuation factor as $(1 + \frac{\alpha}{1-\alpha} \frac{p_{\tilde{\Theta}^*}(\theta)}{\rho(\theta)})^{-1} = (1 + \zeta^{-1})^{-1}$.
- **Lean counterexample**: `Papers.arxiv_2602_15817.exists_camera_zeta_formula_mismatch` exhibits a probability space on `Fin 2` with `pDf = ![2, 0]` supported strictly on `ΘStar = {0}`, `ρ = ![3 / 2, 1 / 2]`, `α = 1 / 3`, where `pMixCond = 2 / 5` while `1 - (1 - pPi 0) * zetaRatio = -1 / 2`.
- **Amended formalization**: `Papers.arxiv_2602_15817.mixAttenuation_eq_inv_one_add_inv_zetaRatio`, `Papers.arxiv_2602_15817.pMixCond_eq_one_sub_mul_attenuation`, and `Papers.arxiv_2602_15817.thm_ci_clsfy_probs`.

### 4. Clipped Rejection-Sampling Fixed-Point Integral

- **Source location (`arXiv:2602.15817v1`)**: `subtex/proofs.tex:99-108` (and derivation lines `146-170`).
- **Note**: The proof substitutes the unclipped branch into $q^{(\infty)}(\mathfrak{f}=0) = \int q^{(\infty)}(\mathfrak{f}=0 \mid \theta) p(\theta)\, d\theta$ to conclude $q^{(\infty)}(\mathfrak{f}=0) = (1 - \alpha) p^\pi(\mathfrak{f}=0)$ and claims the closed form $\max(0, p^\pi(\mathfrak{f}=0 \mid \theta) - \alpha \frac{p_{\tilde{\Theta}^*}(\theta) p^\pi(\mathfrak{f}=0)}{p(\theta)})$. Whenever clipping at $0$ occurs with positive measure, truncating raises the normalization integral $z = \int q(\theta) p(\theta)\, d\theta$ strictly above $(1 - \alpha) p^\pi(\mathfrak{f}=0)$, so the claimed formula is not a fixed point of the coupled update `rejCondStep`.
- **Lean counterexamples**: `Papers.arxiv_2602_15817.exists_claimed_rejection_fixedPoint_not_fixedPoint` (`3 / 5 ≠ 13 / 20`, with true fixed point `![0, 3 / 5]`) and `Papers.arxiv_2602_15817.exists_claimed_worst_policy_fixedPoint_not_fixedPoint` under `pPi₀ ≡ 1` (`2 / 3 ≠ 13 / 18`).
- **Amended formalization**: `Papers.arxiv_2602_15817.exists_rejFixedPoint_of_pos` proves existence and uniqueness of a positive self-consistent fixed-point integral `zStar` solving `∫ rejThresholdCandidate α p pDf pPi₀ zStar * p = zStar` (and `Papers.arxiv_2602_15817.rejThresholdFixedPoint_eq_of_ae_nonclip` recovers the closed form when the unclipped branch is a.e. nonnegative).

### 5. Absorbing-Zero Fixed Points in the Worst-Case Policy Classifier Bound

- **Source location (`arXiv:2602.15817v1`)**: `subtex/proofs.tex:174-180` (Appendix A.4, Proposition 2, `prop:clsfy_worst_policy_bound`).
- **Note**: Since $0$ is an absorbing state for the rejection-sampling iterates (`subtex/proofs.tex:114`), arbitrary fixed points of `rejCondStep` under `pPi₀ ≡ 1` can be zeroed on part of the parameter space, reducing the normalization $z = \int q(\theta) p(\theta)\, d\theta$ below $1 - \alpha$ and violating the error bound $q^{(\infty)}(\mathfrak{f}=0 \mid \theta) \leq \epsilon$ on the remaining support.
- **Lean counterexample**: `Papers.arxiv_2602_15817.exists_absorbing_fixedPoint_violating_worst_policy_bound` constructs an exact fixed point `q = ![2 / 3, 0]` under `pPi₀ ≡ 1` satisfying `(1 - ε) * (p 0 / pDf 0) ≤ α` with `ε = 11 / 20 < 2 / 3 = q 0`.
- **Amended formalization**: `Papers.arxiv_2602_15817.rejThresholdFixedPoint_worst_policy_z_ge` (`1 - α ≤ z`) and `Papers.arxiv_2602_15817.repaired_worst_policy_bound` prove the bound for every canonical threshold fixed point `q = rejThresholdCandidate α p pDf 1 z` satisfying `z = ∫ q * p`.

### 6. Terminal-State Term and Horizon Monotonicity in Chain MDP Variance

- **Source location (`arXiv:2602.15817v1`)**: `subtex/chains.tex:64, 66` (Appendix B.1, `app:chain_example`, Figure `fig:app:reinforce_variance`).
- **Note**: Line 64 writes $\mathrm{Var}[g(T)] = \sum_{t=1}^{H-1} P(T=t)(g(t) - \mathbb{E}[g(T)])^2$, omitting the terminal event $T = H$ (which has probability $\pi^{H-1}$ and $g(H) = 0$, contributing $\pi^{H-1} (\mathbb{E}[g(T)])^2$ to the variance). Additionally, line 66 states that variance increases with $H$ for $\pi = 0.5, \gamma = 0.99$, whereas the true variance dips slightly from $1$ at $H = 2$ to $39603 / 40000$ at $H = 3$ before increasing (e.g., to $3022846207 / 1600000000 > 1$ at $H = 4$).
- **Lean counterexample**: `Papers.arxiv_2602_15817.exists_chainGradVar_ne_truncated` (at $H = 2, \pi = 1/2, \gamma = 99/100$, `chainGradVar = 1 ≠ 1 / 2 = chainGradVarTruncated`), `Papers.arxiv_2602_15817.chainGradVar_three_lt_two`, and `Papers.arxiv_2602_15817.chainGradVar_two_lt_four`.
- **Amended formalization**: `Papers.arxiv_2602_15817.chainGradVar` and `Papers.arxiv_2602_15817.chainGradVar_sub_truncated_eq` (`chainGradVar - chainGradVarTruncated = π ^ (H - 1) * chainGradMean ^ 2`).

### 7. Algorithm 1 Update Formula and Compactness / Uniform-Bound Hypotheses in Saddle-Point Convergence

- **Source location (`arXiv:2602.15817v1`)**: `subtex/saddle_point.tex:15, 90-101` (Appendix C, Lemma 3 `thm:regret_sublinear` and following Corollary).
- **Note**: First, Algorithm 1 line 15 (`subtex/saddle_point.tex:15`) typesets $\mu_{t+1} = \psi_t(\mu) + \arg\min_{\mu \in \mathcal{M}} \sum_{s=1}^t J(\mu, \theta_s)$ with $\psi_t(\mu)$ outside the $\arg\min$, whereas the convergence proof (`subtex/saddle_point.tex:107`, matching `camera.tex:347`) minimizes $\psi_t(\mu) + \sum_{s=1}^t J(\mu, \theta_s)$ over $\mathcal{M}$. Second, `thm:regret_sublinear` (`subtex/saddle_point.tex:90-101`) assumes only that $\psi$ is closed and $m$-strongly convex on $\mathcal{M}$ without assuming compactness of $\mathcal{M}$ (or a uniform bound $\psi(\mu) - \min_z \psi(z) \leq B$ on $\mathcal{M}$ and attainment of $\min_{\mu \in \mathcal{M}} J(\mu, \bar{\theta}_T)$). On $\mathcal{M} = \mathbb{R}$, $\Theta = [-1, 1]$, $J(\mu, \theta) = \mu\theta$, and $\psi(x) = x^2 / 2$, `IsSaddleAssump` holds and $\psi$ is closed $1$-strongly convex attaining $0$ at $0$, yet `playerRegret1` is unbounded over $u \in \mathcal{M}$ at every $T \geq 1$ and $J(\cdot, \bar{\theta}_1)$ is unbounded below.
- **Lean counterexamples**: `Papers.arxiv_2602_15817.exists_alg1_unbounded_regularizer_failure` and `Papers.arxiv_2602_15817.exists_alg1_exact_rollout_unbounded_failure`.
- **Amended formalization**: `Papers.arxiv_2602_15817.thm_regret_sublinear_alg1FTRLObj`, `Papers.arxiv_2602_15817.tendsto_saddlePoint_dualityGap_zero_alg1`, and `Papers.arxiv_2602_15817.exists_alg1_rollout_of_compact` under explicit uniform regularizer bound / compactness hypotheses.

### 8. Interpretations of Unit Coverage Gain and Unit Unique Coverage

- **Source location (`arXiv:2602.15817v1`)**: `subtex/experiments.tex:28, 46` (Appendix G.1, `app:coverage_metrics`).
- **Note**: Line 28 states that $\mathrm{CovGain}_m = 1$ means $\mathfrak{s}_m = \mathfrak{s}_{\mathrm{any}}$; without assuming `m` loses zero coverage relative to DR (`safeDRUnion ≤ᵐ[μ] safeSet m`, i.e., `covLoss = 0` when `μ safeDRUnion ≠ 0`), $\mathrm{CovGain}_m = 1$ can occur alongside positive coverage loss. Line 46 states that $\mathrm{UniqueCov}_m = 1$ means the safe set of method $m$ is a superset of every other method's safe set; for $|\mathcal{M}| \geq 3$, two other methods can share a positive-measure safe region disjoint from method $m$, giving them zero *unique* coverage and leaving $\mathrm{UniqueCov}_m = 1$ without $m$ being a superset.
- **Lean counterexamples**: `Papers.arxiv_2602_15817.coverageMetrics_fin4_witness` (exhibiting `covGain = 1`, `covLoss = 1`, and `¬ (safeSet 2 =ᵐ[μ] safeAny safeSet)`) and `Papers.arxiv_2602_15817.exists_uniqueCov_eq_one_not_superset` (on 3 methods over `Fin 4` with `uniqueCov ... 0 = 1` while `safeSet 1`, `safeSet 2` are not a.e. subsets of `safeSet 0`).
- **Amended formalization**: `Papers.arxiv_2602_15817.covGain_eq_one_iff_ae_eq_of_ae_le` (equivalence under `safeDRUnion ≤ᵐ[μ] safeSet m`) and `Papers.arxiv_2602_15817.uniqueCov_eq_one_of_superset` (sufficient condition from superset inclusion).

## Source & Attribution

- **Title**: *Solving Parameter-Robust Avoid Problems with Unknown Feasibility using Reinforcement Learning*
- **Author(s)**: Oswin So, Eric Yang Yu, Songyuan Zhang, Matthew Cleaveland, Mitchell Black, Chuchu Fan
- **Copyright**: Copyright © 2026 Oswin So, Eric Yang Yu, Songyuan Zhang, Matthew Cleaveland, Mitchell Black, Chuchu Fan (retained under CC BY 4.0). Source TeX notice (`camera.tex:638-640`):
  > © 2025 Massachusetts Institute of Technology.
  > Delivered to the U.S. Government with Unlimited Rights, as defined in DFARS Part 252.227-7013 or 7014 (Feb 2014). Notwithstanding any copyright notice, U.S. Government rights in this work are defined by DFARS 252.227-7013 or DFARS 252.227-7014 as detailed above. Use of this work other than as specifically authorized by the U.S. Government may violate any copyrights that exist in this work.
- **Source**: https://arxiv.org/abs/2602.15817 (`arXiv:2602.15817v1`); arXiv cs.LG / cs.RO / math.OC (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope & Verification Status

All modules build in Lean 4 (`v4.36.0`, `module` system) with zero `sorry`s under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). Notice the following scope boundaries:

- **Formalized mathematics**: Section 3 (problem formulation), Section 4.1 (variational feasibility classifier and rejection-sampling fixed-point analysis), Section 4.2 through `eq:saddlepoint:rl_problem` (proximal linearized FTRL and saddle-point optimization), Appendices A.1–A.6 (proofs), Appendix B (single-chain and multi-chain REINFORCE MDP analysis), Appendix C (Algorithm 1 FTRL + best-response saddle-point convergence), Appendix G.1 (coverage evaluation metrics), and Appendices H–I (nonconvex-nonconcave sensitivity toy and bilinear game GDA vs. FTRL).
- **Outside formalization scope**: The practical exploration and FGE reset-mixture RL algorithm combining PPO, exploration/rehearsal/base mixture scheduling, and learned policy-classifier selection (`camera.tex` Sections 4.3–4.4, `subsec:expanding_CI`, `subsec:algo`, and Appendix F `alg:fge`, `alg:reset_dist` — while Section 4.1 + Appendix A.4 rejection-sampling theory is formalized), empirical deep RL benchmarks and neural network / PPO approximations (Section 5: MuJoCo, Dubins, fixed-wing aircraft simulator, Kinetix lunar lander), and additional ablations, UED comparisons, baseline setups, environment details, hyperparameters, and compute resources (Appendices D–E, G.2–G.5).
- **Dependencies**: Uses Mathlib together with `PaperLib.Optimization.Control.StateRollout` (discrete-time closed-loop trajectory rollouts) and `PaperLib.Optimization.OnlineConvex.FTRL` (strongly convex FTRL regret and saddle-point duality-gap convergence).
- **Discrepancies documented in `## Formalization Notes`**: Eight statements or formulas in `arXiv:2602.15817v1` exhibit mathematical or domain discrepancies under literal reading; each has a compiling Lean counterexample and a repaired Lean theorem in the corresponding module.

## Module Mapping

| Source Location (`arXiv:2602.15817v1`) | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Section 3 (`eq:dynamics`, `eq:avoid_problem_max`, `eq:avoid_problem_sum`, `eq:robust_rl`, `eq:max_ci_set`), Appendices A.1–A.2, Fig. 2 (`fig:acc`) | `AvoidReachability.lean` | `closedLoopTraj_eq_stateRollout`, `prop_reachability_rl_equivalence`, `lem_reach_avoid_equivalence`, `robustReward_eq_neg_one_of_infeasible`, `isGreatest_maxFeasibleParamSet`, `acc_joint_theorems_witness`, `acc_errata_witness` |
| Section 4.1 (`eq:ci_clsfy:vi`, `eq:ci_clsfy:mixture_cond`, `eq:ci_clsfy:mixture_error_pos`), Appendices A.3, A.6, Fig. 3 (`fig:pmix`) | `FeasibilityClassifier.lean` | `pMixCond`, `mixJointMeasure`, `classifierJointMeasure`, `klDiv_mixJoint_classifierJoint_pMixCond`, `klDiv_mixJoint_classifierJoint_eq_zero_iff`, `pMixCond_eq_one_sub_mul_attenuation`, `thm_ci_clsfy_probs`, `thm_ci_clsfy_probs_of_klDiv_eq_zero` |
| Section 4.1 (`camera.tex:302`), Appendix A.4 (`prop:clsfy_worst_policy_bound`) | `RejectionSampling.lean` | `rejThresholdCandidate`, `rejSamplerDensity`, `rejCondStep`, `rejCondStep_eq_self_iff`, `exists_rejFixedPoint_of_pos`, `rejThresholdFixedPoint_eq_of_ae_nonclip`, `repaired_worst_policy_bound`, `witness_joint_theorems` |
| Section 4.2 (`eq:saddlepoint:approx_ftrl`), Appendix A.5, Appendix C (`assmp:saddle`, `thm:saddle_regret`, `thm:regret_sublinear`, Corollary) | `SaddlePointConvergence.lean` | `proxLinearFTRLObj`, `approxFTRLNext`, `isMaxOn_proxLinearFTRLObj_iff`, `fderiv_proxLinearFTRLObj_eq_zero_iff`, `IsSaddleAssump`, `thm_saddle_regret`, `thm_regret_sublinear_alg1FTRLObj`, `tendsto_saddlePoint_dualityGap_zero_alg1`, `exists_alg1_rollout_of_compact`, `quadratic_saddle_joint_witness` |
| Appendix B (`app:chain_example`, single-chain and multi-chain MDP, Figs. `single_chain_main.pdf`, `reinforce_variance.pdf`, `multi_chain_main.pdf`) | `ChainMDP.lean` | `chainStopPMF`, `chainGradRaw_eq_closedForm`, `chainGradMean_eq_closedForm`, `chainGradMean_two_eq_deriv`, `chainGradMean_gamma_one_eq_deriv`, `chainGradDiscounted_mean_eq_deriv`, `chainGradVar`, `chainGradVar_sub_truncated_eq`, `multiChainVar_equalized`, `multiChainVar_lt_worst`, `multiChainWitness_reduction` |
| Section 4.2 (`fig:gda_vs_fge`), Appendix G.1 (`app:coverage_metrics`), Appendix H (`eq:saddle_point_sense`), Appendix I (`app:bilinear_game`) | `SensitivityAndMetrics.lean` | `sensObj`, `isSaddlePointOn_sensObj_iff`, `maximinValue_sensObj`, `not_convexOn_sensObj_slice`, `not_concaveOn_sensObj_slice`, `gdaIter_normSq`, `not_tendsto_gdaIter_zero`, `ftrl_bilinear_average_converges`, `safetyRate`, `covGain`, `covLoss`, `uniqueCov`, `covGain_eq_one_iff_ae_eq_of_ae_le`, `uniqueCov_eq_one_of_superset`, `coverageMetrics_fin4_witness` |
| Umbrella re-export | `Papers/arxiv-2602.15817.lean` | Re-exports all six submodules |
