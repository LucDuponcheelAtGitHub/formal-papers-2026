# Cross-Epoch Adaptive Rollout Optimization for RL Post-Training (`arXiv:2606.05606v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical model, convex-duality formulation, projected online gradient ascent analysis, and $O(\sqrt{K})$ regret guarantee of **CERO** (*Cross-Epoch Adaptive Rollout Optimization*) from `arXiv:2606.05606v1`. All results are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero extra axioms.

## Formalization Notes

All references below are to `paper.tex` (`arXiv:2606.05606v1`).

### 1. Truncation Residual from Projecting onto $\Theta_\epsilon = \prod_{i=1}^M [\epsilon, c_i]$ (Appendix A, Step 2, and Theorem 1)

- **Source statement**: In Appendix A, Step 2 (`paper.tex`, lines 893--920), the proof notes that $-\mathrm{ALG} = \max_{\boldsymbol{\theta} \in \Theta} \sum_{k=1}^K \psi_k(\boldsymbol{\theta})$ over $\Theta = \prod_{i=1}^M [0, c_i]$, states that *"The error caused by replacing $\Theta$ with $\Theta_\epsilon$ can be absorbed into the prompt-level dual regret term"*, and writes Eq. `(6)` (`\label{eq:utility-oco-control}`, lines 907--920) and Theorem 1 (`\label{thm:rollout-allocation-regret}`, line 569) without an explicit $\epsilon$-dependent residual:
  $$-\mathrm{ALG} \le \sum_{k=1}^K \sum_{i=1}^M \left[\frac{1}{K} U_i^*(\theta_i^k) - \theta_i^k N_{i,k}\right] + \mathrm{Reg}_\theta(K), \qquad \mathrm{Reg} \le \mathrm{Reg}_\theta(K) + \mathrm{Reg}_\mu(K).$$
- **Clarification & repair**: For prompt $i$ with total allocation $n_i = \sum_{k=1}^K N_{i,k}$, the unconstrained dual maximizer is $\theta_i^\star = c_i \exp(-c_i n_i) \in (0, c_i]$. When $\theta_i^\star < \epsilon$, clamping $\theta_i^\star$ to $\tilde{\theta}_i = \max(\epsilon, \theta_i^\star) = \epsilon \in [\epsilon, c_i]$ incurs a gap bounded by $\epsilon n_i$ (`expUtil_truncation_bound` in [`CeroAlgorithm.lean`](Papers/arxiv_2606_05606/CeroAlgorithm.lean)):
  $$-(1 - e^{-c_i n_i}) \le \bigl(U_i^*(\tilde{\theta}_i) - \tilde{\theta}_i n_i\bigr) + \epsilon n_i.$$
  Summing over $i = 1, \dots, M$ gives the exact Step 2 inequality (`step2_utility_oco_control`) and Theorem 1 bound (`thm_rollout_allocation_regret`):
  $$\mathrm{Reg} \le \mathrm{Reg}_\theta(K) + \mathrm{Reg}_\mu(K) + \epsilon \sum_{i=1}^M \sum_{k=1}^K N_{i,k}.$$
  Choosing $\epsilon \le \bigl(M \sqrt{K} N_{\max}\bigr)^{-1}$ bounds $\epsilon \sum_{i,k} N_{i,k} \le \sqrt{K}$, preserving the $O(\sqrt{K})$ rate of Theorem 1 (`thm_rollout_allocation_regret_sqrt`).
- **Mechanized counterexample**: `Papers.arxiv_2606_05606.exists_step2_truncation_counterexample` in [`CeroAlgorithm.lean`](Papers/arxiv_2606_05606/CeroAlgorithm.lean) instantiates $M = 1, K = 1, N_{\max} = 1, B = 1, \eta = 1, q_1 = 1, \epsilon = 1, \bar{\mu} = 1$ with $\theta_1^1 = 1, \mu^1 = 0, N_{1,1} = 1$, where $\mathrm{Reg}_\theta(1) = 0$ and
  $$-\mathrm{ALG} = -(1 - e^{-1}) > -1 = \frac{1}{1} U_1^*(1) - 1 \cdot 1 + \mathrm{Reg}_\theta(1).$$

### 2. Implicit Domain Bounds $0 < \epsilon \le c_i$ and $1 \le \bar{\mu}$ (Theorem 1, and Lemma 1)

- **Source statement**: Theorem 1 (`paper.tex`, lines 561--570) and Lemma 1 (`\label{lem:oco-dual-regret}`, Appendix A, lines 1107--1120) assume $\epsilon > 0$ and $\bar{\mu} < \infty$ for the compact projection domains $\Theta_\epsilon = \prod_{i=1}^M [\epsilon, c_i]$ and $\mathcal{M} = [0, \bar{\mu}]$.
- **Clarification**:
  1. For $\Theta_\epsilon = \prod_{i=1}^M [\epsilon, c_i]$ to be nonempty (and for $\theta^1 \in \Theta_\epsilon$ to exist), each prompt must satisfy $\epsilon \le c_i = \eta q_i$.
  2. In Appendix A, Step 3 (`paper.tex`, line 932), the bound $[z]_+ \le \max_{\mu \in [0, \bar{\mu}]} \mu z$ for $z = \sum_{k=1}^K (\sum_{i=1}^M N_{i,k} - b)$ requires $1 \le \bar{\mu}$ (for $0 \le \bar{\mu} < 1$ and $z > 0$, $\max_{\mu \in [0, \bar{\mu}]} \mu z = \bar{\mu} z < z = [z]_+$).
  Both conditions are included explicitly in `lem_oco_dual_regret`, `step3_budget_oco_control`, `thm_rollout_allocation_regret`, and `thm_rollout_allocation_regret_sqrt`.

## Source & Attribution

- **Title**: *Cross-Epoch Adaptive Rollout Optimization for RL Post-Training*
- **Author(s)**: Yiming Zong, Yige Wang, Jiashuo Jiang
- **Copyright**: Copyright © 2026 Yiming Zong, Yige Wang, Jiashuo Jiang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2606.05606 (`arXiv:2606.05606v1`); arXiv cs.LG (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Formalization Notes

- **Formalized version**: `arXiv:2606.05606v1` (`paper.tex`).
- **Covered mathematical content**:
  1. Ideal learnability $p_i(1 - p_i)$, Beta-Binomial posterior mean and variance via `TauCeti.Probability.betaMeasure` and `ProbabilityTheory.betaBinomialPosteriorKernel`, Bayesian posterior informativeness score $q_i$, and saturating rollout utility $U_i(N) = 1 - \exp(-\eta q_i N)$ (Section 3 & Section 3.1).
  2. Concave Fenchel conjugate $U_i^*(\theta_i)$ on $[0, c_i]$, exact biconjugate identification via `TauCeti.fenchelConjugate`, the integer rollout allocation problem $\mathrm{OPT}(\mathcal{X})$, existence of an integer maximizer, and weak Lagrangian duality $\mathrm{OPT}(\mathcal{X}) \le L_{\mathcal{X}}(\boldsymbol{\theta}, \mu)$ (Section 2.1 & Appendix A Step 1).
  3. Projected online concave gradient ascent in real Hilbert spaces (`Optimization.metricProj`, `Optimization.hilbertSubdiff`), compact dual domains $\Theta_\epsilon = \prod_{i=1}^M [\epsilon, c_i]$ (`Optimization.productSet`) and $\mathcal{M} = [0, \bar{\mu}]$, coordinatewise `Set.projIcc` projection, and Lemma 1 (`\label{lem:oco-dual-regret}`, Appendix A & Appendix B).
  4. Prompt-wise threshold rollout rule $N_{i,k} = N_{\max} \cdot \mathbf{1}\{\theta_i^k > \mu^k\}$, constructive primal-dual CERO trajectories (Algorithm 1), Steps 2–4 of Appendix A, and Theorem 1 establishing $O(\sqrt{K})$ regret and budget-violation bounds.
- **Boundary clarifications & formalization notes**: Two minor domain/truncation conditions omitted in the paper's presentation ($\epsilon \sum_{i,k} N_{i,k}$ truncation residual in Appendix A Step 2 / Theorem 1, and $\epsilon \le c_i$, $\bar{\mu} \ge 1$) are recorded with a compiling counterexample in `## Formalization Notes`.
- **Out of scope**: Empirical LLM post-training experiments (Section 5) and the remaining-budget clipped implementation variant noted in Section 4 (line 444, which the paper explicitly excludes from its theoretical regret analysis).

## Module Overview

All Lean declarations live in namespace `Papers.arxiv_2606_05606`:

- [`Papers/arxiv_2606_05606.lean`](Papers/arxiv_2606_05606/): Root umbrella module re-exporting all submodules.
- [`Papers/arxiv_2606_05606/BetaInformativeness.lean`](Papers/arxiv_2606_05606/BetaInformativeness.lean): `idealLearnability`, `betaPosteriorMean`, `betaPosteriorVar`, `betaInfoScore`, `betaBinomialPosterior_infoScore_eq`, `condDistrib_betaInfoScore_eq`, `ceroUtility`, `ceroUtility_strictMono`, `strictConcaveOn_ceroUtility`.
- [`Papers/arxiv_2606_05606/FenchelDuality.lean`](Papers/arxiv_2606_05606/FenchelDuality.lean): `concaveConj`, `ceroConj`, `mul_sub_ceroConj_eq_expUtil`, `concaveConj_expUtil_eq_ceroConj`, `expUtil_eq_sInf_ceroConj`, `coe_neg_ceroConj_eq_fenchelConjugate`, `fenchelConjugate_negExpUtilExt_biconj`, `IsFeasibleAlloc`, `optValue`, `exists_isFeasibleAlloc_max`, `dualObj`, `epochDualObj`, `dualObj_eq_mul_epochDualObj`, `optValue_le_dualObj`.
- [`Papers/arxiv_2606_05606/OnlineGradientAscent.lean`](Papers/arxiv_2606_05606/OnlineGradientAscent.lean): `projAscentStep`, `IsProjAscentTraj`, `sum_sub_le_of_isProjAscentTraj`, `sum_sub_le_sqrt_of_isProjAscentTraj`, `ceroThetaDomain`, `ceroMuDomain`, `metricProj_ceroThetaDomain_apply`, `metricProj_ceroMuDomain`, `thetaDomainDiam`, `muDomainDiam`, `promptDualReward`, `budgetDualReward`, `promptDualSupergrad`, `budgetDualSupergrad`, `lem_oco_dual_regret`.
- [`Papers/arxiv_2606_05606/CeroAlgorithm.lean`](Papers/arxiv_2606_05606/CeroAlgorithm.lean): `ceroAllocRule`, `ceroAllocRule_maximizes`, `IsCeroTrajectory`, `ceroRolloutTheta`, `ceroRolloutMu`, `ceroRolloutAlloc`, `isCeroTrajectory_ceroRollout`, `onlineAlgUtility`, `ceroRegret`, `expUtil_truncation_bound`, `step2_utility_oco_control`, `step3_budget_oco_control`, `step4_offline_comparison`, `thm_rollout_allocation_regret`, `thm_rollout_allocation_regret_sqrt`, `exists_step2_truncation_counterexample`, `exists_cero_nontrivial_witness`.

## Source-to-Lean Index

| Paper Reference (`paper.tex`, `arXiv:2606.05606v1`) | Lean Declaration (`Papers.arxiv_2606_05606`) |
|:--- |:--- |
| Ideal learnability $p_i(1-p_i)$ (Sec. 3 & 3.1) | `idealLearnability`, `idealLearnability_le_one_fourth` |
| Beta posterior mean, variance, and informativeness $q_i$ (Sec. 3 & 3.1) | `betaPosteriorMean`, `betaPosteriorVar`, `betaInfoScore`, `betaInfoScore_eq`, `betaBinomialPosterior_infoScore_eq` |
| Saturating rollout utility $U_i(N) = 1 - e^{-\eta q_i N}$ (Sec. 3) | `ceroUtility`, `hasDerivAt_ceroUtility`, `ceroUtility_strictMono`, `strictConcaveOn_ceroUtility` |
| Concave Fenchel conjugate $U_i^*(\theta_i)$ & biconjugacy (Sec. 2.1, App. A Step 1) | `ceroConj`, `ceroConj_eq_neg_mul_log`, `expUtil_eq_sInf_ceroConj`, `coe_neg_ceroConj_eq_fenchelConjugate`, `fenchelConjugate_negExpUtilExt_biconj` |
| Offline allocation problem $\mathrm{OPT}(\mathcal{X})$ & Lagrangian dual $L_{\mathcal{X}}(\boldsymbol{\theta}, \mu)$ (Sec. 2.1) | `IsFeasibleAlloc`, `optValue`, `exists_isFeasibleAlloc_max`, `dualObj`, `epochDualObj`, `dualObj_eq_mul_epochDualObj`, `optValue_le_dualObj` |
| Algorithm 1 (`\label{alg:rollout-allocation}`, Sec. 4) | `ceroAllocRule`, `ceroAllocRule_maximizes`, `IsCeroTrajectory`, `isCeroTrajectory_ceroRollout` |
| Lemma 1 (`\label{lem:oco-dual-regret}`, App. A & App. B) | `lem_oco_dual_regret` |
| Appendix A Steps 2–4 & Theorem 1 (`\label{thm:rollout-allocation-regret}`, Sec. 4.1) | `expUtil_truncation_bound`, `step2_utility_oco_control`, `step3_budget_oco_control`, `step4_offline_comparison`, `thm_rollout_allocation_regret`, `thm_rollout_allocation_regret_sqrt` |
