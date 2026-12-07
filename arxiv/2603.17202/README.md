# Linear-Quadratic Gaussian Games with Distributed Sparse Estimation

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Tianyu Qiu, Filippos Fotiadis, Xinjie Liu, Christian Ellis, Jesse Milzman, Wesley Suttle, Ufuk Topcu, and David Fridovich-Keil, *Linear-Quadratic Gaussian Games with Distributed Sparse Estimation* (`arXiv:2603.17202v1`), proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Linear-Quadratic Gaussian Games with Distributed Sparse Estimation*
- **Author(s)**: Tianyu Qiu, Filippos Fotiadis, Xinjie Liu, Christian Ellis, Jesse Milzman, Wesley Suttle, Ufuk Topcu, David Fridovich-Keil
- **Copyright**: Copyright © 2026 Tianyu Qiu, Filippos Fotiadis, Xinjie Liu, Christian Ellis, Jesse Milzman, Wesley Suttle, Ufuk Topcu, David Fridovich-Keil (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2603.17202 (`arXiv:2603.17202v1`); arXiv eess.SY (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Notes

The following typographical and proof-detail discrepancies in `arXiv:2603.17202v1` (`sensor_selection.tex`) were identified and resolved with formal Lean 4 counterexamples and repaired theorems under standard Lean axioms:

1. **Identity Matrix Dimension in Joint Posterior Error and Covariance Updates (`sensor_selection.tex:61,63`, eqs. (9b) and (9d), `arXiv:2603.17202v1`)**:
   - *Source text*: Writes $(I_{n^2} - \mathcal{K}_{t+1})$ in $\mathbf{e}_{t+1} = (I_{n^2} - \mathcal{K}_{t+1})\mathbf{e}_{t+1}^- - \mathbb{K}_{t+1}\mathbf{v}_{t+1}$ and $\Sigma_{t+1} = (I_{n^2} - \mathcal{K}_{t+1})\Sigma_{t+1}^-(I_{n^2} - \mathcal{K}_{t+1})^\top + \mathbb{K}_{t+1}V_{t+1}\mathbb{K}_{t+1}^\top$.
   - *Resolution & witness*: Since each of the $N$ agents estimates the $n$-dimensional joint state, the stacked error $\mathbf{e}_t \in \mathbb{R}^{Nn}$ and $\mathcal{K}_{t+1} \in \mathbb{R}^{Nn \times Nn}$ require $I_{Nn}$ rather than $I_{n^2}$ whenever $N \neq n$. Formalized using the canonical identity matrix on `Fin N × PlayerBlockIdx G.stateDim` in `Papers.arxiv_2603_17202.LQGame.jointPostError_update_eq` and `Papers.arxiv_2603_17202.LQGame.jointPostCovUpdate`, with counterexample `Papers.arxiv_2603_17202.jointErrorDim_ne_sq_witness` (`N = 3`, `n = 12`, `36 ≠ 144`).

2. **Replicated Process Noise Lift in Joint Prior Error and Covariance Updates (`sensor_selection.tex:60,62`, eqs. (9a) and (9c), `arXiv:2603.17202v1`)**:
   - *Source text*: Writes $\mathbf{e}_{t+1}^- = (\mathcal{A}_t + \mathcal{B}_t)\mathbf{e}_t + \mathbf{w}_t$ and $\Sigma_{t+1}^- = (\mathcal{A}_t + \mathcal{B}_t)\Sigma_t(\mathcal{A}_t + \mathcal{B}_t)^\top + W_t$.
   - *Resolution & witness*: Because each agent's prior error eq. (8a) shares the same joint noise $\mathbf{w}_t \in \mathbb{R}^n$, stacking across $i \in [N]$ yields $(\mathbf{1}_N \otimes I_n)\mathbf{w}_t$ (`Papers.arxiv_2603_17202.repNoiseVec`) with covariance $(\mathbf{1}_N \mathbf{1}_N^\top) \otimes W_t$ (`Papers.arxiv_2603_17202.repNoiseCov`), formalized in `Papers.arxiv_2603_17202.LQGame.jointPriorError_update_eq`, `Papers.arxiv_2603_17202.LQGame.jointPriorCovUpdate`, and `Papers.arxiv_2603_17202.LQGame.vecCov_jointPriorErr_succ`, with counterexample `Papers.arxiv_2603_17202.replicated_process_noise_cov_witness`.

3. **Transpose on Individual Observation Matrix $C_t^i$ (`sensor_selection.tex:98-99,111,123,128`, eqs. (11), (12), and (13), `arXiv:2603.17202v1`)**:
   - *Source text*: Writes $K_t^{i\star}(C_t^i\Sigma_t^{i-}C_t^{i\top} + V_t^i) = \Sigma_t^{i-}C_t^i$ and $\|K_t^i(C_t^i\Sigma_t^{i-}C_t^{i\top} + V_t^i) - \Sigma_t^{i-}C_t^i\|_F^2$.
   - *Resolution & witness*: For general $C_t^i \in \mathbb{R}^{p_i \times n}$, conformability and trace minimization of eq. (10b) require $\Sigma_t^{i-} C_t^{i\top}$ (which coincides with $\Sigma_t^{i-} C_t^i$ when $C_t^i = I_n$). Formalized with $\Sigma_t^{i-} C_t^{i\top}$ in `Papers.arxiv_2603_17202.optimalGain_minimizes_trace` and `Papers.arxiv_2603_17202.groupLassoObj`, with counterexample `Papers.arxiv_2603_17202.untransposed_kalmanGain_not_trace_optimal`. Also note in eq. (13) (`sensor_selection.tex:123`), $\mathrm{vec}(K S) = (S^\top \otimes I)\mathrm{vec}(K)$ equals $(S \otimes I)\mathrm{vec}(K)$ by symmetry of $S = C_t^i \Sigma_t^{i-} C_t^{i\top} + V_t^i$.

4. **Mixed-Support Case in the Proof of Theorem 1 (`sensor_selection.tex:219`, Eq. (24), `arXiv:2603.17202v1`)**:
   - *Source text*: In Case 2 ($K_t^i[\rho] = \mathbf{0}$ for some $\rho$), writes $\lambda_t^{i\rho} \ge \|2 K_t^{i\star}(\Sigma_t^{i-} + V_t^i)^2 E_\rho\|_F$, omitting the cross-block coupling term $\hat{K}_t^i (\Sigma_t^{i-} + V_t^i)^2 E_\rho$ when $\hat{K}_t^i[\rho] = \mathbf{0}$ while $\hat{K}_t^i[\rho'] \neq \mathbf{0}$ for $\rho' \neq \rho$.
   - *Resolution & witness*: Theorem 1 itself remains true for all optimal solutions. We prove Theorem 1 (`Papers.arxiv_2603_17202.reset_triggered_of_regularization_le`) directly via the unified directional subgradient bound `Papers.arxiv_2603_17202.interagentGroupLasso_minimizer_grad_bound` ($\|(\hat{K}_t^i - K_t^{i\star})(\Sigma_t^{i-} + V_t^i)^2[\rho]\|_F \le \lambda_t^{i\rho} / 2$), and witness the mixed-support inequality failure in `Papers.arxiv_2603_17202.thm1_case2_mixed_support_counterexample`.

## Scope & Mathematical Overview

All mathematical definitions, algebraic derivations, optimization equivalences, closed-loop stochastic covariance recurrences, Algorithm 1 rollout, and main theorems from `arXiv:2603.17202v1` are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero additional axioms. Numerical simulation plots in Section IV (`experiment.tex`) are empirical evaluations; the exact 3-robot double-integrator formation game parameters and quadratic objectives from Section IV are instantiated as formal witnesses in `FormationGameExample.lean`.

| Module | Paper Section | Key Formalized Results |
| :--- | :--- | :--- |
| `Papers/arxiv-2603.17202/Model.lean` | Section II (`lqgg.tex`) | `LQGame`, `LQGame.jointA`, `LQGame.jointB`, `LQGame.jointW`, `LQGame.jointV`, `LQGame.jointStep`, `LQGame.agentQuadraticCost`, `LQGame.expectedAgentQuadraticCost_eq_sum`, `LQGame.IsGaussianNoiseModel` |
| `Papers/arxiv-2603.17202/ErrorPropagation.lean` | Sections III.A–III.B (`sensor_selection.tex`) | `LQGame.actualJointControl_eq`, `LQGame.jointState_update_eq`, `LQGame.indPriorError_update_eq`, `LQGame.indPostError_update_eq`, `LQGame.jointPriorError_update_eq`, `LQGame.jointPostError_update_eq`, `LQGame.extract_jointPostCov_eq_joseph`, `optimalGain_minimizes_trace`, `deriv_trace_indPostCovJoseph_eq_zero_iff` |
| `Papers/arxiv-2603.17202/GroupLassoConic.lean` | Sections III.C–III.D (`sensor_selection.tex`) | `exists_groupLasso_minimizer`, `groupLassoObj_eq_vecGroupLassoObj`, `groupLasso_equiv_conic_program` (Proposition 1 via `ProperCone.secondOrderCone`), `lqGame_groupLasso_equiv_conic_program`, `thresholdResetGain`, `adaptiveAgentLambda` |
| `Papers/arxiv-2603.17202/CovarianceSparsity.lean` | Section III.E (`sensor_selection.tex`) | `interagentGroupLasso_minimizer_grad_bound`, `interagentGroupLasso_perturbation_bound`, `optimalGain_interagentBlock_norm_ge`, `reset_triggered_of_regularization_le` (Theorem 1), `thresholdReset_triggered_of_regularization_le`, `LQGame.interagent_reset_triggered`, `thm1_case2_mixed_support_counterexample` |
| `Papers/arxiv-2603.17202/StochasticErrorPropagation.lean` | Sections II, III.A–III.B (`lqgg.tex`, `sensor_selection.tex`) | `LQGame.closedLoopTrajectory`, `LQGame.vecCov_jointPriorErr_zero`, `LQGame.vecCov_jointPriorErr_succ` (eq. (9c)), `LQGame.vecCov_jointPostErr_eq` (eq. (9d)), `LQGame.vecCov_indPriorErr_eq` (eq. (10a)), `LQGame.vecCov_indPostErr_eq_joseph` (eq. (10b)), `exists_gaussianNoiseModel_witness` |
| `Papers/arxiv-2603.17202/SparseAlgorithm.lean` | Algorithm 1 (`algorithms/lqg_game_play.tex`) | `LQGame.IsAlgorithm1RawSchedule`, `LQGame.IsAlgorithm1GainSchedule`, `LQGame.exists_algorithm1RawSchedule`, `LQGame.exists_algorithm1ResetSchedule`, `LQGame.exists_algorithm1ResetSchedule_adaptive`, `LQGame.algorithm1_stochastic_cov_eq`, `LQGame.algorithm1_ind_cov_eq`, `LQGame.algorithm1_reset_triggered`, `LQGame.algorithm1_expectedAgentQuadraticCost_eq_sum`, `exists_nontrivial_algorithm1_witness` |
| `Papers/arxiv-2603.17202/FormationGameExample.lean` | Section IV (`experiment.tex`) | `doubleIntegratorA`, `doubleIntegratorB`, `formationLQGame`, `formationLQGame_stateCostMat_posSemidef`, `formationLQGame_ctrlCostMat_posSemidef`, `formationLQGame_agentStageCost_eq`, `formationLQGame_agentTerminalCost_eq`, `formationLQGame_agentQuadraticCost_eq`, `formationLQGame_initCov_posDef`, `formationLQGame_indV_posDef`, `formationLQGame_adaptiveLambda_pos`, `formationLQGame_interagent_reset_triggered`, `formationLQGame_reset_threshold_unconditional_witness` |
