# Asymptotically Optimal Best Arm Identification with Fixed-Budget under Differential Privacy

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 (`v4.36.0`) under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`) of `arXiv:2610.04600v1`.

## Formalization Notes

See `## Formalization Notes` (`None.`).

## Source & Attribution

- **Title**: *Asymptotically Optimal Best Arm Identification with Fixed-Budget under Differential Privacy*
- **Author(s)**: Keqin Chen, Jie Bian, Yulian Wu, Vincent Y. F. Tan
- **Copyright**: Copyright © 2026 Keqin Chen, Jie Bian, Yulian Wu, Vincent Y. F. Tan (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2610.04600 (`arXiv:2610.04600v1`); arXiv cs.LG (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope & Boundary Disclosures

Every mathematical definition, algorithm, lemma, sublemma, corollary, theorem, Gibbs sampling
log-concavity derivation, and numerical complexity-comparison example in the compiled source of
`arXiv:2610.04600v1` is formalized inside `namespace Papers.arxiv_2610_04600` under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`), atop `Mathlib`, `TauCeti`, and `PaperLib`
(including the reusable AdaHedge online-regret leaf
`PaperLib/Probability/Decision/OnlineRegret/AdaHedge.lean`). The following scope and modeling
notes apply:

1. **Standing assumptions and multi-horizon sample spaces**: Following Section 3
   (`Sections/problem_setting.tex`), instance optimality statements explicitly carry `2 ≤ K`
   (`[NeZero K]`, ensuring the alternative set $\mathrm{Alt}(\theta^*)$ is nonempty) and
   `HasUniqueBestArm θ_star`. Almost-sure asymptotic upper-bound and slack-decay statements across
   varying budgets $T \to \infty$ are proved both on arbitrary probability spaces $(\Omega, P)$
   equipped with measurable horizon projections `proj T : Ω → AoPriRun K T` having marginal law
   `aoPriMeasure hK ε α β θ_star T` and on the canonical product horizon space
   `Measure.infinitePi (fun T ↦ aoPriMeasure hK ε α β θ_star T)`.
2. **Concrete intended-domain witnesses**: `RoundRobinPolicy.lean` constructs an explicit causal,
   consistent, pure $\varepsilon$-DP two-arm policy (`roundRobinLaplacePolicy`) instantiating all
   hypotheses of Theorem 4.1 (`lowerBound`), and `UpperBound.lean` verifies joint satisfiability of
   pure $\varepsilon$-DP, strict positivity $0 < \tau^*(\theta^*)$, and the almost-sure asymptotic
   error-exponent lower bound for `aoPriPolicy` on a concrete two-arm instance
   (`aoPriTwoArmBenchmark_joint_dp_and_upperBound`).
3. **Empirical simulation plots**: The synthetic numerical simulation figures in Section 7
   (`Sections/experiment.tex`) and Appendix K (`Appendix/additional_experiments.tex`, Figures 1–5)
   report empirical accuracy curves without mathematical theorems and are outside formalization
   scope.

## Module Overview & Source Correspondence

### Reusable Online Learning Leaf (`PaperLib`)

- `PaperLib/Probability/Decision/OnlineRegret/AdaHedge.lean`: horizon-free and scale-free
  AdaHedge forecaster (`ProbabilityTheory.adaHedgeWeight`, `ProbabilityTheory.adaHedgeDist`,
  `ProbabilityTheory.adaHedgeMixGap`, `ProbabilityTheory.adaHedgeCumGap`,
  `ProbabilityTheory.adaHedgeForecaster`), potential increment identity, De Rooij et al. (JMLR 2014)
  regret bound (`ProbabilityTheory.externalRegret_adaHedge_le_rooij`), and Hannan consistency
  (`ProbabilityTheory.tendsto_div_externalRegret_adaHedge_zero`), proved under standard Lean axioms.

### Paper Modules (`Papers.arxiv_2610_04600`)

| Source section & label | Module (`Papers/arxiv_2610_04600/...`) | Main declarations |
|:--- |:--- |:--- |
| Section 3, Section 4 | `Defs.lean` | `paramSpace`, `HasUniqueBestArm`, `bestArm`, `altSet`, `closedAltForArm`, `minGap`, `marginXi`, `lipschitzConst`, `Policy`, `NeighboringTables`, `Policy.IsEpsDP`, `Policy.interactionMeasure`, `IsConsistent`, `bernoulliDiv`, `privDiv`, `empExponent`, `optExponent` |
| Appendix C, Appendix H, Appendix J (`discussion_sampling.tex`) | `Divergence.lean` | `privDiv_eq_sum_bernoulliDiv`, `bernoulliDiv_eq_piecewise`, `tendsto_privDiv_atTop`, `convexOn_bernoulliDiv_fst`, `lipschitzOnWith_bernoulliDiv_snd`, `abs_privDiv_sub_le`, `optExponent_pos`, `concaveOn_log_gibbsArmWeight`, `chenHardness`, `comparison_example1`, `comparison_example2` |
| Section 4 & Appendix D | `LowerBound.lean` | `armMaxCoupling`, `coupledEnvProb`, `auxEnvProb`, `toReal_klDiv_interactionMeasure_le`, `neg_log_errorProb_le`, `lowerBound_of_tendsto_expectedAllocation`, `lowerBound` |
| Section 4 (`\label{thm:LowerBound}` witness) | `RoundRobinPolicy.lean` | `roundRobinLaplacePolicy`, `isEpsDP_roundRobinLaplacePolicy`, `ae_tendsto_roundRobinLaplacePolicy_allocation`, `isConsistent_roundRobinLaplacePolicy`, `lowerBound_roundRobinLaplacePolicy` |
| Section 5 & Appendix E (`\label{apx:trees}`, Algorithms 2–7) | `LaplaceTree.lean` | `LaplaceTree`, `buildTree`, `initForest`, `updateNode`, `updateForest`, `privatePrefixSum`, `computeMeans`, `privMeanEst`, `challengerGibbsMeasure`, `finalGibbsMeasure`, `finalGibbsMeasure_real_bestArm_ne_eq_altSet` |
| Section 5 & Appendix F | `ForestMechanism.lean` | `explorationGamma`, `playedPMF`, `adaLoss`, `laplaceForestMechanism`, `l1_sensitivity_rawForestSums`, `isDifferentiallyPrivate_laplaceForestMechanism`, `forestRunKernel` |
| Section 5 & Appendix F | `AoPriPolicy.lean` | `seqNoisySum_eq_privatePrefixSum`, `aoPriPolicy`, `aoPriPolicy_tableTranscriptMeasure_eq_bind`, `isEpsDP_aoPriPolicy` |
| Section 5 & Appendix I (`\label{lem:GE2}`, martingale filtrations) | `AoPriRun.lean` | `AoPriRun`, `aoPriMeasure`, `aoPriMeasure_map_runTranscript`, `goodEvent2`, `aoPriMeasure_goodEvent2`, `hasSubgaussianMGF_pullCount_sub_playedWeight`, `hasSubgaussianMGF_challenger_fn` |
| Appendix I | `GoodEvents1To5.lean` | `rhoRadius`, `estRadius`, `goodEvent1`, `aoPriMeasure_goodEvent1`, `goodEvent3`, `aoPriMeasure_goodEvent3`, `goodEvent4`, `goodEvent1_inter_goodEvent3_subset_goodEvent4`, `goodEvent5`, `goodEvent1_inter_goodEvent3_subset_goodEvent5`, `col_goodEvent5` |
| Appendix I | `ChallengerRegret.lean` | `challengerObj`, `empChallengerExponent`, `maxRegret`, `minRegret`, `maxRegret_le`, `tendsto_maxRegret_zero`, `challengerGibbs_expectation_sub_le`, `ae_tendsto_minRegret_zero` |
| Appendix I | `GoodEvent6.lean` | `thresholdT6`, `meanEstDev`, `eps6`, `goodEvent6`, `subset_goodEvent6`, `goodEvent1_inter_goodEvent2_inter_goodEvent3_subset_goodEvent6`, `deltaSchedule`, `eps5` |
| Appendix I (`\label{sublem:GE6control3}`–`\label{sublem:GE6control6}`) | `SlackDecay.lean` | `tendsto_avg_meanEstDev_zero`, `tendsto_avg_explorationGamma_zero`, `tendsto_thresholdT6_div_zero`, `tendsto_azumaTerm_zero`, `tendsto_eps5_zero` |
| Section 6, Appendix G, Appendix I | `UpperBound.lean` | `ae_eventually_goodEvent5_and_goodEvent6`, `ae_tendsto_eps6_zero`, `pathwise_upperBound`, `upperBound`, `ae_infinitePi_upperBound`, `aoPriTwoArmBenchmark_joint_dp_and_upperBound` |

## Verification

- `lake build --no-ansi -q PaperLib.Probability.Decision.OnlineRegret.AdaHedge 'Papers.arxiv_2610_04600'`
- `lake exe runLinter --no-build PaperLib.Probability.Decision.OnlineRegret.AdaHedge 'Papers.arxiv_2610_04600'`
- `lake exe module-system PaperLib.Probability.Decision.OnlineRegret.AdaHedge 'Papers.arxiv_2610_04600'`
- `lake exe axioms --module PaperLib.Probability.Decision.OnlineRegret.AdaHedge`
- `lake exe axioms --module 'Papers.arxiv_2610_04600'`
