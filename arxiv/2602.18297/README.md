# Analyzing and Improving Chain-of-Thought Monitorability Through Information Theory (`arXiv:2602.18297v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the information-theoretic definitions, bounds, refinement guarantees, estimator analysis, and counterexamples from *"Analyzing and Improving Chain-of-Thought Monitorability Through Information Theory"* (`arXiv:2602.18297v2`).

## Formalization Scope & Status

- **Verification status**: All sound mathematical definitions, lemmas, propositions, corollaries, algorithms, and counterexamples compiled in `arXiv:2602.18297v2` (Sections 2–3 and Appendices B.2.2, H–J) are formalized in Lean 4 strictly inside `namespace Papers.arxiv_2602_18297` under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero external megatheorems.
- **Refuted source claims** (see [Formalization Notes](#formalization-notes)):
  1. **Corollary J.3 Part 2 (`cor:bias_variance` Part 2, `content/appendix.tex:2796`)** — claiming that the variance of the per-rollout estimator $\hat{I}_i$ decreases as $K$ increases at rate $O(1/K)$ — is **false** under the paper's standing and positivity assumptions. A concrete counterexample with full kernel support, $I(O; Z \mid X) > 0$, and positive uplift $\delta > 0$ is proved to have strictly increasing variance from $K = 1$ to $K = 2$ and uniform lower bound $\mathrm{Var}(\hat{I}_i) \ge \frac{1}{32}(\log(9/5))^2$ for all $K \ge 2$ (`InfoNCEVariance.lean`). No downstream paper result depends on this claim, and we additionally formalize an Efron–Stein $O(1/K)$ bound on the conditional variance of the *group average* $\bar{I}_K$ given a fixed prompt.
  2. **Appendix I.1 Remark I.3 converse (`content/appendix.tex:1934–1936`)** — claiming equivalence between $H_\pi(Y \mid X) > T_\alpha$ and positive uplift $\delta > 0$ — is **disproved** on a `Fin 3` instance (`not_forall_fanoThreshold_lt_of_uplift_pos` and `exists_positive_uplift_with_condEntropy_le_fanoThreshold` in `VInformationAndFano.lean`), while its sound forward implication is proved (`uplift_pos_of_fanoThreshold_lt`).
- **Empirical & non-theorem sections**: Sections 4–5 (`Experiments and Results`, `Conclusion`), Appendices A–G (outside Algorithm 1 in B.2.2), and Appendices K–N consist exclusively of empirical LLM evaluations, completion transcripts, hyperparameters, related-work summaries, compute disclosures, and LLM usage notes, containing no mathematical theorems, lemmas, propositions, corollaries, or proofs.

## Source & Attribution

- **Title**: *Analyzing and Improving Chain-of-Thought Monitorability Through Information Theory*
- **Author(s)**: Usman Anwar, Tim Bakker, Dana Kianfar, Cristina Pinneri, Christos Louizos
- **Copyright**: Copyright © 2026 Usman Anwar, Tim Bakker, Dana Kianfar, Cristina Pinneri, Christos Louizos (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2602.18297 (`arXiv:2602.18297v2`); arXiv cs.LG (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Map

| Module | Contents |
| :--- | :--- |
| [../arxiv-2602.18297.lean](Papers/arxiv_2602_18297/) | Umbrella exporting all 9 submodules under `Papers.arxiv_2602_18297` |
| [Defs.lean](Papers/arxiv_2602_18297/Defs.lean) | Monitors, `AutoregressivePolicy`, `jointPMF`, Bayes-optimal/approx monitors, `pmfArgmax`, accuracies, `uplift` |
| [GapBounds.lean](Papers/arxiv_2602_18297/GapBounds.lean) | Finite-PMF TV/$\ell^1$ identity, discrete Pinsker, `tripleJointPMF` CMI formula, general Bayesian accuracy-gap bound |
| [NecessaryConditions.lean](Papers/arxiv_2602_18297/NecessaryConditions.lean) | $\ell^1$ max difference, uplift upper bound, CMI decomposition, non-sufficiency & post-hoc CoT witnesses |
| [ApproximateMonitors.lean](Papers/arxiv_2602_18297/ApproximateMonitors.lean) | Misspecification error, Pinsker accuracy bound, KL decomposition, policy-as-monitor, action-vs-CoT gap, $\Delta_{\mathrm{info}}$ |
| [TwoChannelActivation.lean](Papers/arxiv_2602_18297/TwoChannelActivation.lean) | Two-channel verbalized-CoT / activation policy and Bayesian activation-vs-CoT accuracy gap |
| [VInformationAndFano.lean](Papers/arxiv_2602_18297/VInformationAndFano.lean) | Practical output monitor, predictive $\mathcal{V}$-info, shared-family DPI counterexample (`vInfo_not_dpi`, `practicalCoT_surpasses_output_nonvacuous`), Fano bound, $\alpha_{\mathrm{CoT}}$ threshold |
| [RefinementMonitorability.lean](Papers/arxiv_2602_18297/RefinementMonitorability.lean) | Additive CoT refinement, Blackwell dominance, log-loss non-harming, strict binary-attribute improvement (`prop:refinement-preserves-monitorability`), full-support witness |
| [ObjectivesAndInfoNCE.lean](Papers/arxiv_2602_18297/ObjectivesAndInfoNCE.lean) | Oracle RL reward, proxy bound, GRPO-InfoMax, conditional InfoNCE equivalence, CMI & $\log K$ bias bounds |
| [InfoNCEVariance.lean](Papers/arxiv_2602_18297/InfoNCEVariance.lean) | `miEstVariance`, Corollary J.3 Part 2 counterexample & disproofs, Efron–Stein group-average variance bound |

## Source Correspondence

| Source Location (`arXiv:2602.18297v2`) | Lean Module & Declarations |
| :--- | :--- |
| `paper.tex:325–382`, `appendix.tex:1676` (Monitors & generative DAG, `fig:cot_model`, Def 2.1–2.3, Def H.3) | `Defs.lean`: `OutputMonitor`, `CoTMonitor`, `PromptMonitor`, `PracticalOutputMonitor`, `AutoregressivePolicy`, `jointPMF` |
| `def:bayes_optimal_cot_monitor` (Def 2.4), `def:approximate-monitor` (Def 2.5), `eq:acc-definition`, `def:delta-uplift-cot-monitorability` (Def 2.6) | `Defs.lean`: `bayesOptimalCoTMonitor`, `bayesOptimalPromptMonitor`, `approxCoTMonitor`, `cotMonitorAccuracy`, `promptMonitorAccuracy`, `outputMonitorAccuracy`, `uplift` |
| `lem:max-diff-l1` (Lem H.1, `appendix.tex:1358`) | `NecessaryConditions.lean`: `ciSup_sub_ciSup_le_sum_abs`, `abs_ciSup_sub_ciSup_le_sum_abs` |
| `prop:uplift-bounded-by-mi` (Prop 2.7, `paper.tex:389`, `appendix.tex:1376`) | `GapBounds.lean`: `bayesAccuracyGap_nonneg`, `bayesAccuracyGap_le_sqrt_two_cmi`; `NecessaryConditions.lean`: `uplift_nonneg`, `uplift_le_sqrt_two_cmi` |
| `corr:uplift-requires-positive-mi` (Cor 2.8, `paper.tex:397`) | `NecessaryConditions.lean`: `condMutualInfoRVReal_label_pos_of_uplift_pos` |
| `lem:decomp` (Lem 2.9, `paper.tex:407`, `appendix.tex:1440`) | `NecessaryConditions.lean`: `condMutualInfoRVReal_label_cot_given_output_prompt_eq_zero`, `condMutualInfoRVReal_output_cot_eq_add` |
| `prop:IAZ-necessary-not-sufficient-clean` (Prop 2.10, `paper.tex:418`) & Rmk 2.11 (`427`) | `NecessaryConditions.lean`: `condMutualInfoRVReal_output_pos_of_uplift_pos`, `exists_positive_output_cmi_zero_uplift`, `condMutualInfoRVReal_output_pos_of_outputKernel_nontrivial`, `exists_positive_uplift_and_cmi`, `exists_posthoc_cot_positive_cmi` |
| `prop:accuracy-01` (Lem 2.12, `paper.tex:440`, `appendix.tex:1487`) | `ApproximateMonitors.lean`: `abs_accuracy_sub_approx_le`, `abs_accuracy_sub_approx_le_ennreal` |
| `prop:misspecification-error` (Prop 2.13, `paper.tex:470`, `appendix.tex:1546`) | `ApproximateMonitors.lean`: `misspecErrorENNReal_le_infoGapENNReal_add_elicitationErrorENNReal`, `misspecError_le_infoGap_add_elicitationError` |
| `cor:policy-as-monitor` (Cor 2.14, `paper.tex:489`) | `ApproximateMonitors.lean`: `infoGap_self`, `misspecErrorENNReal_policy_as_monitor_le`, `misspecError_policy_as_monitor_le` |
| `prop:refinement-preserves-monitorability` (Prop H.2 & Blackwell remark, `appendix.tex:1604–1651`) | `RefinementMonitorability.lean`: `expectedLogLossCoT_bayesOptimal_eq_condEntropy`, `bayesOptimalPreCoTMonitor_expectedLogLoss_eq_condEntropy`, `condEntropyRVReal_refined_le`, `condEntropyRVReal_refined_le_det`, `bayesOptimalCoTMonitor_expectedLogLoss_le_preCoT`, `condEntropyRVReal_le_of_condMutualInfo_eq_zero`, `exists_binary_attr_strict_improvement_of_refinement`, `exists_binary_attr_strict_improvement_of_jointPMF`, `exists_nonvacuous_refinement_improvement` |
| `prop:bayes-gap-cot-and-action-monitor` (Prop I.4, `appendix.tex:2026`, `2101`) | `ApproximateMonitors.lean`: `bayesGap_action_cot_nonneg`, `bayesGap_action_cot_le_sqrt_two_cmi`, `cmi_label_output_given_prompt_cot_le_min` |
| Marginal misspecification $\Delta_{\mathrm{info}}$ (Prop I.5, `appendix.tex:2150–2234`) | `ApproximateMonitors.lean`: `monitorCMI`, `deltaInfo`, `promptMisspecErrorENNReal_le_misspecErrorENNReal`, `deltaInfo_eq_sub_klDiv`, `deltaInfo_nonneg` |
| `prop:bayes-gap-activation-vs-cot` (Prop I.6, `appendix.tex:2256`) | `TwoChannelActivation.lean`: `TwoChannelPolicy`, `bayesGap_activation_cot_nonneg`, `bayesGap_activation_cot_le_sqrt_two_cmi` |
| Predictive $\mathcal{V}$-info (Def H.4, Rmk H.5, Prop H.6, `appendix.tex:1764–1874`) | `VInformationAndFano.lean`: `condVInfoCoT`, `condVInfoOutput`, `logLoss_proper`, `practicalCoT_surpasses_output`, `practicalCoT_surpasses_output_nonvacuous`, `dpiPolicy`, `dpiV_X`, `dpiV_XZ`, `dpiV_XO`, `vInfo_not_dpi` |
| `lem:fano` (Lem I.1, `appendix.tex:1890`), `prop:alpha_monitorability_necessary` (Prop I.2, `1905`), Rmk I.3 (`1934`) | `VInformationAndFano.lean`: `fano_inequality_cot`, `fanoThreshold`, `cmi_ge_condEntropy_sub_fanoThreshold`, `uplift_pos_of_fanoThreshold_lt`, `exists_positive_uplift_with_condEntropy_le_fanoThreshold`, `not_forall_fanoThreshold_lt_of_uplift_pos` |
| Section 3.1–3.2 (Eq (3)–(4), `paper.tex:542–597`), `alg:grpo-infomax` (App. B.2.2, `appendix.tex:492`) | `ObjectivesAndInfoNCE.lean`: `oracleReward`, `overallOracleReward`, `expectedOracleReward_eq_two_mul_prob_sub_one`, `cmi_output_cot_le_label_add_min_condEntropy`, `miEst`, `miReward`, `overallMIReward`, `grpoGroupAdvantage` |
| `prop:equivalence_infonce` (Prop J.1), `cor:lower_bound` (Cor J.2), `cor:bias_variance` Part 1 (Cor J.3 Part 1, `appendix.tex:2770–2795`) | `ObjectivesAndInfoNCE.lean`: `condInfoNCE`, `miEst_eq_condInfoNCE`, `miEst_le_log_card`, `expectedMIEst_le_log_card`, `expectedMIEst_le_cmi` |
| `cor:bias_variance` Part 2 (Cor J.3 Part 2, `appendix.tex:2796`) & group average | `InfoNCEVariance.lean`: **refuted** (`miEstVariance_one_lt_two`, `miEstVariance_lower_bound`, `not_inv_K_rate_miEstVariance`, `not_antitone_miEstVariance`, `not_forall_inv_K_rate_miEstVariance`, `not_forall_antitone_miEstVariance`); supplemental `variance_groupAvgMIEst_le_div_K` |

## Formalization Notes

This document records mathematical statement discrepancies identified while formalizing
Usman Anwar, Tim Bakker, Dana Kianfar, Cristina Pinneri, and Christos Louizos,
*"Analyzing and Improving Chain-of-Thought Monitorability Through Information Theory"*
(`arXiv:2602.18297v2`).

### 1. Corollary J.3 Part 2 (`\label{cor:bias_variance}` Part 2)

- **Compiled source location**: `content/appendix.tex:2796` (`arXiv:2602.18297v2`, Appendix J.2), Corollary J.3, item 2:
  *"Variance of $\hat{I}_i$ decreases as $K$ increases, with the rate $O(1/K)$."*
- **Statement discrepancy**: The claim is false for the per-rollout mutual information estimator $\hat{I}_i$ defined in Equation (3) (`\label{eq:mi_estimator}`, `content/paper.tex:576–582`; restated at `content/appendix.tex:2764–2766`):
  $$\hat{I}_i = \log \pi(o_i \mid z_i, x_i) - \log \left(\frac{1}{K} \sum_{k=1}^{K} \pi(o_i \mid z_k, x_i)\right).$$
  Specifically:
  1. At $K = 1$, the leave-in marginal likelihood estimator equals $\pi(o_i \mid z_i, x_i)$ identically, so $\hat{I}_i \equiv 0$ (`miEst_one_eq_zero`) and $\mathrm{Var}(\hat{I}_i) = 0$ (`miEstVariance_one_eq_zero`) for every policy $\pi$.
  2. For $K \ge 2$ on any non-trivial policy where $\pi(o \mid z, x)$ depends on $z$, as $K \to \infty$ the denominator $\frac{1}{K}\sum_{k=1}^K \pi(o_i \mid z_k, x_i)$ concentrates around $\pi(o_i \mid x_i)$ rather than $\pi(o_i \mid z_i, x_i)$, leaving $\hat{I}_i$ concentrated near the random variable $\log \frac{\pi(O_i \mid Z_i, X_i)}{\pi(O_i \mid X_i)}$, whose variance is strictly positive whenever $\pi(O \mid Z, X) \neq \pi(O \mid X)$ non-trivially.
- **Lean counterexample & disproof** (`Papers/arxiv_2602_18297/InfoNCEVariance.lean`):
  - Witness: `Papers.arxiv_2602_18297.biasVarianceCounterexamplePolicy` over `Bool × Bool × Bool` (uniform prompt $X$ and CoT $Z$, $\pi(o \mid x, z) = 3/4$ if $o = z$ else $1/4$) paired with `Papers.arxiv_2602_18297.biasVarianceCounterexampleMonitor` ($g(o, x) = \delta_o$).
  - Non-vacuity under all standing and local hypotheses (`Papers.arxiv_2602_18297.exists_standing_nonvacuity_for_bias_variance`): full support ($\forall x\, z\, o,\; \pi(o \mid x, z) \neq 0$), $I(O; Z \mid X) > 0$, and positive monitorability uplift $\delta > 0$.
  - Concrete refutations (proved under standard Lean axioms):
    - `Papers.arxiv_2602_18297.miEstVariance_one_lt_two`: variance strictly increases from $K = 1$ ($0$) to $K = 2$.
    - `Papers.arxiv_2602_18297.miEstVariance_lower_bound`: for every $K \ge 2$ and $i \in \{0, \dots, K-1\}$, $\mathrm{Var}(\hat{I}_i) \ge \frac{1}{32}(\log(9/5))^2 > 0$.
    - `Papers.arxiv_2602_18297.not_inv_K_rate_miEstVariance` and `Papers.arxiv_2602_18297.not_antitone_miEstVariance` (together with universal quantified forms `Papers.arxiv_2602_18297.not_forall_inv_K_rate_miEstVariance` and `Papers.arxiv_2602_18297.not_forall_antitone_miEstVariance`).
- **Downstream impact & valid related bound**:
  - Corollary J.3 Part 2 has **zero downstream mathematical dependents** in `arXiv:2602.18297v2` (every remaining compiled claim is formalized); Corollary J.2 and Corollary J.3 Part 1 (downward bias and $\mathbb{E}[\hat{I}_i] \le \log K$) remain valid and are proved in `ObjectivesAndInfoNCE.lean` (`expectedMIEst_le_cmi`, `expectedMIEst_le_log_card`).
  - Furthermore, for a fixed prompt $x$ and uniform lower-bounded kernel $\pi(o \mid x, z) \ge c > 0$, the within-group conditional variance of the **group average** $\bar{I}_K = \frac{1}{K}\sum_{i=1}^K \hat{I}_i$ (rather than an individual rollout $\hat{I}_i$) does satisfy an $O(1/K)$ upper bound via the Efron–Stein inequality (`Papers.arxiv_2602_18297.variance_groupAvgMIEst_le_div_K`).

### 2. Converse Equivalence in Appendix I.1 Remark I.3 (`content/appendix.tex:1934–1936`)

- **Compiled source location**: `content/appendix.tex:1934–1936` (`arXiv:2602.18297v2`, Remark I.3 following Proposition I.2 `\label{prop:alpha_monitorability_necessary}`):
  *"The bound given in Proposition~\ref{prop:alpha_monitorability_necessary} is not vacuous only if $H_\pi(Y \mid X) > T_\alpha$, or equivalently, if we have positive uplift ($\delta > 0$)."*
- **Statement discrepancy**:
  - The forward direction holds: under the hypotheses of Proposition I.2 ($\kappa = |\mathcal{Y}| \ge 2$, $\alpha \in [1/\kappa, 1]$, $\mathrm{Acc}(m_g^\pi) \ge \alpha$) and $H_\pi(Y \mid X) > T_\alpha$, Fano's inequality for the Bayes-optimal prompt-only monitor yields $\alpha_{\mathrm{Prompt}} < \alpha \le \mathrm{Acc}(m_g^\pi)$, hence $\delta > 0$ (`Papers.arxiv_2602_18297.uplift_pos_of_fanoThreshold_lt`).
  - The claimed equivalence with $\delta > 0$ does not hold in reverse, even when $\alpha = \mathrm{Acc}(m_g^\pi)$: Fano's bound $H_\pi(Y \mid X, Z) \le T_\alpha$ can be strict, leaving room for $H_\pi(Y \mid X, Z) < H_\pi(Y \mid X) \le T_\alpha$ while $\alpha_{\mathrm{Prompt}} < \alpha_{\mathrm{CoT}}$.
- **Lean counterexample & disproof** (`Papers/arxiv_2602_18297/VInformationAndFano.lean`):
  - `Papers.arxiv_2602_18297.exists_positive_uplift_with_condEntropy_le_fanoThreshold` constructs a concrete policy on `Unit × Bool × Fin 3` with $g(o, x) = \delta_o$, achieving $\alpha = \mathrm{Acc}(m_g^\pi) = 7/10 \in [1/3, 1]$, $\alpha_{\mathrm{Prompt}} = 3/5$, and strictly positive uplift $\delta = 1/10 > 0$, while $H_\pi(Y \mid X) = h_b(3/5) < \log 2 < T_{7/10}$.
  - `Papers.arxiv_2602_18297.not_forall_fanoThreshold_lt_of_uplift_pos` states the negated universal form under $\alpha = \mathrm{Acc}(m_g^\pi) \in [1/|\mathcal{Y}|, 1]$ and $\delta > 0$.
- **Downstream impact**: Zero downstream claims in `arXiv:2602.18297v2` depend on the Remark I.3 converse; every remaining compiled claim is formalized.
