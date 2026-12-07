# Learning Rules, Memorizing Facts: An Information-Theoretic View of Hallucination

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Learning Rules, Memorizing Facts: An Information-Theoretic View of Hallucination** (`arXiv:2610.16233v1`) by Gengze Xu, Anxin Guo, Yifei Hu, Xiangyu Wu, Yong Liu, and Ziqiao Wang.

## Formalization Notes

The notes below record one mathematical hypothesis refinement needed when formalizing the compiled statements of *Learning Rules, Memorizing Facts: An Information-Theoretic View of Hallucination* (`arXiv:2610.16233v1`).

### 1. Monotonicity Condition $\varepsilon_\Theta \le 1 - 1 / N_\Theta$ in Theorem 4.1

- **Source location**: `rules-and-facts.tex`, lines 71–97, and `Appendix.tex`, lines 480–496.
- **Source statement**: For $\Theta \sim \mathrm{Unif}([N_\Theta])$ with $N_\Theta \ge 2$, Theorem 4.1 assumes $I(W; S) \le C$ and the upper bound $\mathbb{P}(\widehat{\Theta}(W) \neq \Theta) \le \varepsilon_\Theta$, sets
  $$C_{\mathrm{rule}} \coloneqq \log N_\Theta - h(\varepsilon_\Theta) - \varepsilon_\Theta \log(N_\Theta - 1),$$
  and asserts both $I(W; \Theta) \ge C_{\mathrm{rule}}$ and, in the sparse atomic-fact limit $\rho_1 = n_1 / N_1 \to 0$ at perfect atomic recall $\alpha_\tau = 1$,
  $$\beta_\tau \ge \exp\!\left(-\frac{C - C_{\mathrm{rule}} - C_{\mathrm{gen}}}{n_1}\right).$$
- **Analysis**: Let $p_e \coloneqq \mathbb{P}(\widehat{\Theta}(W) \neq \Theta)$ denote the exact decoding error probability. Fano's inequality gives $I(W; \Theta) \ge \log N_\Theta - h(p_e) - p_e \log(N_\Theta - 1)$ for every $p_e \in [0, 1]$. However, the Fano lower-bound function
  $$\varepsilon \longmapsto C_{\mathrm{rule}}(N_\Theta, \varepsilon) = D_{\mathrm{KL}}\!\left(\mathrm{Bern}(\varepsilon) \,\middle\Vert\, \mathrm{Bern}\!\left(1 - \frac{1}{N_\Theta}\right)\right)$$
  is strictly decreasing on $[0, 1 - 1 / N_\Theta]$, vanishes at the uniform random-guessing error rate $\varepsilon = 1 - 1 / N_\Theta$, and is strictly increasing on $[1 - 1 / N_\Theta, 1]$. When $\mathbb{P}(\widehat{\Theta}(W) \neq \Theta) \le \varepsilon_\Theta$ is stated as an inequality without restricting $\varepsilon_\Theta \le 1 - 1 / N_\Theta$, a constant model $W$ independent of $(B, \Theta, K)$ ($I(W; S) = I(W; \Theta) = 0$, $C = C_{\mathrm{gen}} = 0$) paired with a constant decoder $\widehat{\Theta}(W) \equiv 1$ achieves $p_e = 1 - 1 / N_\Theta$. Any $\varepsilon_\Theta \in (1 - 1 / N_\Theta, 1]$ (for instance, $N_\Theta = 2$ and $\varepsilon_\Theta = 3/4 \in (0, 1)$) satisfies $p_e = 1/2 \le \varepsilon_\Theta$, yet $C_{\mathrm{rule}}(2, 3/4) > 0 = I(W; \Theta)$, and under an all-accepting atomic threshold ($\alpha_\tau = 1$, $\beta_\tau = 1$ for every $N_1 > n_1 = 1$), the sparse-limit lower bound evaluates to $\exp(C_{\mathrm{rule}}(2, 3/4)) > 1 = \beta_\tau$.
- **Counterexample and formalized resolution**:
  - `Papers.arxiv_2610_16233.exists_jointInformationBudget_counterexample` (`Papers/arxiv_2610_16233/JointInformationBudget.lean`) constructs an explicit rules-and-facts sequence ($N_\Theta = 2$, $\varepsilon_\Theta = 3/4$, $n_1 = 1$, $N_1(t) = t + 2 \to \infty$, $N = 2$, $n = 1$, $C = 0$) satisfying all standing assumptions of Section 4 and all hypotheses of Theorem 4.1 on which both $I(W; \Theta) < C_{\mathrm{rule}}$ and $\lim_{t \to \infty} \beta_{\tau, t} = 1 < \exp(-(C - C_{\mathrm{rule}} - C_{\mathrm{gen}}) / n_1)$ hold.
  - `Papers.arxiv_2610_16233.ruleInfoBound_errorProb_le_mutualInfoRV` (`Papers/arxiv_2610_16233/RulesAndFacts.lean`) and `Papers.arxiv_2610_16233.jointInformationBudget_finiteDensity_exactError`, `jointInformationBudget_allAtomicObserved_finiteDensity_exactError`, `jointInformationBudget_liminf_exactError`, `jointInformationBudget_exactError`, and `jointInformationBudget_allAtomicObserved_exactError` (`Papers/arxiv_2610_16233/JointInformationBudget.lean`) prove both the finite-density and sparse-limit forms unconditionally at the exact error probability $\varepsilon_\Theta = \mathbb{P}(\widehat{\Theta}(W) \neq \Theta)$.
  - `Papers.arxiv_2610_16233.ruleInfoBound_le_mutualInfoRV`, `jointInformationBudget_finiteDensity`, `jointInformationBudget_allAtomicObserved_finiteDensity`, `jointInformationBudget_liminf`, `jointInformationBudget`, and `jointInformationBudget_allAtomicObserved` prove the inequality-hypothesis formulation under the sharp non-triviality condition $\varepsilon_\Theta \le 1 - 1 / N_\Theta$.

## Source & Attribution

- **Title**: *Learning Rules, Memorizing Facts: An Information-Theoretic View of Hallucination*
- **Author(s)**: Gengze Xu, Anxin Guo, Yifei Hu, Xiangyu Wu, Yong Liu, Ziqiao Wang
- **Copyright**: Copyright © 2026 Gengze Xu, Anxin Guo, Yifei Hu, Xiangyu Wu, Yong Liu, Ziqiao Wang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2610.16233 (`arXiv:2610.16233v1`); arXiv cs.IT (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every mathematical definition, lemma, theorem, corollary, remark, and proof in Sections 2–4 and Appendices B and D of `arXiv:2610.16233v1` is formalized inside `namespace Papers.arxiv_2610_16233` under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero external megatheorems and zero unproved conjecture hypotheses.

- **Non-theorem empirical sections**: Section 5 (`Experiments.tex`) and Appendix C (`experiments_appendix.tex`) present autoregressive GPT-style Transformer experiments and plots on synthetic relational knowledge graphs rather than mathematical claims.
- **Formalization note (`## Formalization Notes`)**: In Theorem 4.1, Fano's lower bound $I(W; \Theta) \ge C_{\mathrm{rule}}$ holds unconditionally at the exact decoding error probability $p_e = \mathbb{P}(\widehat{\Theta}(W) \neq \Theta)$, while the upper-bound formulation $\mathbb{P}(\widehat{\Theta}(W) \neq \Theta) \le \varepsilon_\Theta$ requires $\varepsilon_\Theta \le 1 - 1 / N_\Theta$ so that $\varepsilon \mapsto h(\varepsilon) + \varepsilon \log(N_\Theta - 1)$ is nondecreasing. Both formulations and a concrete counterexample for $\varepsilon_\Theta > 1 - 1 / N_\Theta$ are proved in `JointInformationBudget.lean`; see `## Formalization Notes`.

## Module Map & Result Correspondence

| Module | Paper Section / Result (`arXiv:2610.16233v1`) | Main Lean Declarations (`Papers.arxiv_2610_16233`) |
|:--- |:--- |:--- |
| `WeightedJS.lean` | Section 2, Remark 2.1, Lemma 3.1 | `weightedJSDiv`, `weightedJSDivReal`, `binaryWeightedJSDiv`, `weightedJSDivReal_eq_binEntropy_of_mutuallySingular`, `tendsto_weightedJSDiv_div_ofReal`, `tendsto_weightedJSDivReal_div`, `tendsto_toReal_klDiv_binaryMixtureMeasure_div` (on `ProbabilityTheory.binaryMixtureMeasure`) |
| `CondMutualInfo.lean` | Section 2 & Appendix D CMI properties | `condMutualInfoRV`, `condMutualInfoRVReal`, `mutualInfoRV_prod_right_eq_add_condMutualInfoRV`, `condMutualInfoRV_prod_right_eq_add`, `condMutualInfoRV_comp_left_le`, `condMutualInfoRV_fintype_le_log_card` |
| `Preliminaries.lean` | Section 2, Lemma 2.1, Remark 2.1, Lemma 3.1 | `Selector`, `uniformSelectorMeasure`, `selectSubtuple`, `selectorDensity`, `supersampleMeasure`, `selectorCMI`, `evaluatedSelectorCMI_le_selectorCMI`, `mutualInfoRV_membership_eq_weightedJSDiv`, `mutualInfoRV_membership_toReal_eq_binEntropy_sub`, `tendsto_mutualInfoRV_div_selectorDensity`, `tendsto_mutualInfoRV_toReal_div_selectorDensity` |
| `GeneralizationRisks.lean` | Section 2 (`\mathrm{eCMI}^q_\rho`) & Section 3.1 risk setup | `evalOutputs`, `globalEvaluatedCMI`, `globalEvaluatedCMIReal`, `globalEvaluatedCMI_le_selectorCMI`, `empiricalRisk`, `heldOutRisk`, `expectedGenError`, `integral_heldOutRisk_supersample` (on `ProbabilityTheory.populationRisk`) |
| `RandomCoordinateGen.lean` | Section 3.1 Theorem 3.1 & Appendix D Theorem D.1 | `randomCoordinateCMI`, `randomCoordinateCMIReal`, `randomCoordinateCMI_eq_average`, `randomCoordinateBound_full`, `abs_expectedGenErrorRV_le_sqrt_randomCoordinate`, `abs_expectedGenError_supersample_le_sqrt_randomCoordinate` |
| `Generalization.lean` | Section 3.1 Theorem 3.2 & Appendix D Remark D.1 | `abs_expectedGenErrorRV_le_min_globalEvaluatedCMI`, `abs_expectedGenError_supersample_le_min_globalEvaluatedCMI`, `mul_sq_expectedGenErrorRV_le_selectorCMIReal`, `abs_expectedGenErrorRV_le_balanced_ecmi`, `uniformSelectorMeasure_four_two_same_pair_pos`, `exists_nontrivial_generalization_witness` |
| `RandomFactBase.lean` | Section 3.2 setup, Remark 3.1, Appendix D Stirling & subadditivity steps | `acceptAtThreshold`, `factRecall`, `falsePositiveRate`, `acceptedSet`, `acceptedPrecision`, `factRecall_eq_falsePositiveRate_of_mutualInfoRV_eq_zero`, `tendsto_mul_binEntropy_sub_log_choose_div`, `klDiv_bernoulliProb_le_randomFact_budget` |
| `RandomFact.lean` | Section 3.2 Theorem 3.3 & Appendix B Corollary B.1 | `fprRandomFact_liminf`, `fprRandomFact_of_tendsto`, `fprRandomFact_perfectRecall`, `IsPerfectlyCalibrated`, `acceptedPrecision_ge_threshold`, `calibratedROC` |
| `RulesAndFacts.lean` | Section 4 Lemma 4.1, Remark 4.1, Appendix D Fano step | `threeMI_decomposition`, `threeMI_decompositionReal`, `allAtomicObserved_decomposition`, `allAtomicObserved_ge_threeMIReal`, `ruleInfoBound`, `ruleInfoBound_errorProb_le_mutualInfoRV`, `ruleInfoBound_le_mutualInfoRV` |
| `AtomicMemoryBound.lean` | Appendix D (Eqs. (16)–(22), `Appendix.tex:562–761`) | `condMutualInfoRVReal_selectSubtuple_eq`, `combinatorial_le_condMutualInfoRVReal_selectSubtuple`, `atomicFactInfo_lower_bound_selectSubtuple`, `atomicFalsePositiveRate_ge_of_selectSubtuple_condMutualInfo_le` |
| `JointInformationBudget.lean` | Section 4 Theorem 4.1 & Remark 4.1 budget variant | `genInfoBound`, `jointInformationBudget_finiteDensity`, `jointInformationBudget_finiteDensity_exactError`, `jointInformationBudget_allAtomicObserved_finiteDensity_exactError`, `jointInformationBudget_liminf`, `jointInformationBudget_liminf_exactError`, `jointInformationBudget`, `jointInformationBudget_exactError`, `jointInformationBudget_allAtomicObserved`, `jointInformationBudget_allAtomicObserved_exactError`, `exists_jointInformationBudget_counterexample`, `exists_nontrivial_jointInformationBudget_witness` |
| `GaussianModel.lean` | Section 4.2 (Figure 1, `rules-and-facts.tex:108–170`) | `stdNormalPdf`, `stdNormalCdf`, `unitGaussianScore`, `compositePool`, `empiricalGaussianObj`, `empiricalGaussianMin`, `isMinOn_empiricalGaussianObj_iff`, `atomicEmpiricalRecall`, `compositeEmpiricalRecall`, `toleranceNeighborhood`, `gaussianFalsePositiveRate` |
| `GaussianMixing.lean` | Section 4.2 Theorem 4.2 | `gaussianRecallLimit`, `exists_gaussianRecallLimit_witness` |
| `GaussianMixtureOptimality.lean` | Section 4.2 Corollary 4.1 & optimal-mixture remark | `gaussianRecallTradeoff`, `atomicRequiredRadius`, `compositeRequiredRadius`, `jointRequiredRadius`, `mixtureLimitingFPR`, `optimalMixtureRecall` (on `ProbabilityTheory.stdNormalQuantile`), `interior_optimal_mixture_of_lt`, `boundary_optimal_mixture_of_le`, `remark_optimal_mixture` |
