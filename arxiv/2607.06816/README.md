# Dynamic Driver Allocation Under Latent Demand Regimes: Indexability of a Partially Observed Markov Decision Process (`arXiv:2607.06816v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of the mathematical model, structural theorems, indexability
proof, priority-index monotonicity, multi-store Lagrangian duality, greedy online index policy, and
demand-estimation identities from *Dynamic Driver Allocation Under Latent Demand Regimes:
Indexability of a Partially Observed Markov Decision Process* (`arXiv:2607.06816v1`).

## Formalization Notes

- **Unconditional bounded action intervals (standing condition (A4))**: In `arXiv:2607.06816v1`
  (Section 3.1, Section 3.3, and Appendix A), the authors state standing condition (A4) that the
  upper action bound $a_{\max}$ is non-binding at every backlog visited by the recursion, and invoke
  it in the proofs of Theorem 1 (Backlog Monotonicity) and the subsequent indexability results. The
  formalization proves that the full backward-induction invariant $(H_t)$, Theorem 1, Lemma 5
  (Reduction Lemma), Theorem 2 (Indexability of the Single-Store POMDP), and Corollary 1 (Priority
  Index Monotonicity) hold unconditionally for every finite integer action interval
  $[a_{\min}, a_{\max}]$ ($a_{\min} \le a_{\max}$), even when $a_{\max}$ binds at large backlogs
  (via a three-regime analysis of the $v$-step value difference in `BacklogMonotonicity.lean`).
  The demand-clearing upper bound justifying (A4) on any bounded backlog window is also proved
  explicitly (`Papers.arxiv_2607_06816.optimalActionPrice_le_ceil`).
- **Well-definedness of the Bayesian posterior at zero observation probability**: Equation (3)
  divides by $\sum_k b_t(k) f_k(x_t; d_t, h_t)$. In `Defs.lean`,
  `Papers.arxiv_2607_06816.bayesCorrectVec` falls back to the prior $b_t$ when this denominator
  vanishes; such zero-probability realizations contribute weight zero to the Bellman expectation, and
  the cancellation identity `Papers.arxiv_2607_06816.beliefDenom_mul_bayesUpdate_eq` holds
  unconditionally (including at zero denominator).
- **Rank domain of the priority index**: Equation (17) defines $\Lambda_\ell^{(j)}$ for
  $j = 1, \ldots, a^*_\ell(0)$ with $a_{\min} = 0$. In `Indexability.lean`,
  `Papers.arxiv_2607_06816.priorityIndex` is analyzed for all ranks $j > a_{\min}$, where the set
  $\{\lambda \ge 0 : a^*(\lambda) < j\}$ is proved unconditionally nonempty
  (`Papers.arxiv_2607_06816.nonempty_price_lt_set`) via a price-independent Lipschitz bound on the
  value function.

## Source & Attribution

- **Title**: *Dynamic Driver Allocation Under Latent Demand Regimes: Indexability of a Partially Observed Markov Decision Process*
- **Author(s)**: Pedro Cesar Lopes Gerum, Jiong Liu, Ellen Bernal Cavalheiro, Luiz Felipe Martins, Matteo Giaretti
- **Copyright**: Copyright © 2026 Pedro Cesar Lopes Gerum, Jiong Liu, Ellen Bernal Cavalheiro, Luiz Felipe Martins, and Matteo Giaretti (retained under CC BY 4.0).
- **Source**: [https://arxiv.org/abs/2607.06816](https://arxiv.org/abs/2607.06816) (`arXiv:2607.06816`, staged as `arXiv:2607.06816v1` in `main.tex`); arXiv math.OC (2026).
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) — [https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/) (full legal text: [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Disclaimer of Warranties**: The source work is provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Modifications / Adaptation Notice**: These Lean 4 modules (`Papers/arxiv_2607_06816.lean`, `Papers/arxiv_2607_06816/*.lean`) and companion documentation (`README.md`) constitute an AI-generated Lean 4 formalization adapted from the source preprint. Mathematical definitions, theorems, and proofs have been translated and machine-checked in Lean 4, with generalizations noted in `## Formalization Notes`. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Formalized scope**: Every mathematical theorem, proposition, lemma, corollary, and structural
  identity in the compiled paper (`main.tex`, `arXiv:2607.06816v1`)
  is formalized with zero `sorry`s, including Theorem 1 (Backlog Monotonicity), Theorem 2
  (Indexability of the Single-Store POMDP), Corollary 1 (Priority Index Monotonicity), Lemmas 1–5
  of Appendix A, the Sondik piecewise-linear-convex (PWLC) belief representation (Section 3.3), the
  Section 4.1 demand-estimation identities, the coupled multi-store POMDP Lagrangian decomposition,
  weak duality, dual convexity, and dual-minimizer existence (Section 6.1 and Remark 1), greedy
  clearing-price optimality and the deterministic online index network policy with its Remark 1
  duality-gap bound (Sections 6.2–6.3), the Section 6.3 three-store six-driver example, and the
  Section 5.1 sharpness counterexample for standing condition (A2). Empirical SuperGlovo panel
  experiments, Monte Carlo approximations, and Baum–Welch numerical fits are empirical studies
  outside the formal theorem scope.

## Module Structure

Umbrella module: [`Papers/arxiv_2607_06816.lean`](Papers/arxiv_2607_06816/)
(`Papers.arxiv_2607_06816`, all paper declarations strictly inside
`namespace Papers.arxiv_2607_06816`).

Reusable comparative-statics infrastructure in `PaperLib/`:

- `PaperLib.Optimization.VariationalAnalysis.ComparativeStatics.IncreasingDifferences`
  (`namespace Optimization.ComparativeStatics`): global and restricted increasing/decreasing
  differences predicates, algebraic closure, difference characterizations, negation duality, and
  discrete unit-step criteria on `ℕ`.
- `PaperLib.Optimization.VariationalAnalysis.ComparativeStatics.Topkis`
  (`namespace Optimization.ComparativeStatics`): `smallestArgmax` / `largestArgmax`, Topkis's
  monotone comparative statics theorem, parameter-limit upper semicontinuity, and `sInf` breakpoint
  threshold characterizations.
- `PaperLib.Optimization.VariationalAnalysis.ComparativeStatics.Envelope`
  (`namespace Optimization.ComparativeStatics`): 1D finite max-affine convex piecewise-linear
  functions (`IsFiniteMaxAffine`), global convexity, continuity, differentiability off a finite
  breakpoint set, the finite-choice envelope theorem, and monotonicity/antitonicity off a finite
  exception set.

| Module | Paper Section (`main.tex`) | Key Lean Declarations (`Papers.arxiv_2607_06816.*`) |
|:--- |:--- |:--- |
| [`Defs.lean`](Papers/arxiv_2607_06816/Defs.lean) | Sections 3.1–3.2, 4.1, 6.1 | `StaffingModel`, `periodRewardRaw`, `nextBacklog`, `bayesUpdate`, `beliefDenom_mul_bayesUpdate_eq`, `IsStationaryBelief`, `StaffingModel.withShadowPrice` |
| [`Bellman.lean`](Papers/arxiv_2607_06816/Bellman.lean) | Sections 3.3, 4.1, 5.1, 6.1–6.2 | `valueAtRem`, `valueFunPrice`, `qFunPrice`, `optimalActionPrice`, `expectedDriversPrice`, `superGlovoBaseModel`, `superGlovoPrior` |
| [`ContinuationThreshold.lean`](Papers/arxiv_2607_06816/ContinuationThreshold.lean) | Appendix A (Lemmas 1 and 3) | `IsAntitoneStepDiff`, `HasBoundedStepGrowth`, `clampedContinuation_vstep_antitone`, `antitone_of_threshold` |
| [`BacklogMonotonicity.lean`](Papers/arxiv_2607_06816/BacklogMonotonicity.lean) | Section 3.3 (Theorem 1), Appendix A (Lemmas 2 and 4) | `qFunPrice_translation`, `optimalActionPrice_le_ceil`, `isAntitoneStepDiff_valueFunPrice`, `valueFun_strictAnti`, `optimalAction_mono`, `optimalAction_bounded_step`, `backlog_monotonicity` |
| [`BeliefConvexity.lean`](Papers/arxiv_2607_06816/BeliefConvexity.lean) | Section 3.3 (Sondik PWLC & belief convexity) | `simplexEval`, `simplexMix`, `valueFun_pwlc_alpha`, `valueFun_convex_combo`, `superGlovo_pwlc_witness` |
| [`PriceRegularity.lean`](Papers/arxiv_2607_06816/PriceRegularity.lean) | Sections 6.1–6.2, Appendix A (Lemma 5 envelope calculus) | `isFiniteMaxAffine_valueFunPrice`, `convexOn_valueFunPrice_price`, `continuous_qFunPrice_price`, `exists_finite_hasDerivAt_valueFunPrice`, `exists_finite_hasDerivAt_qFunPrice_diff` |
| [`Indexability.lean`](Papers/arxiv_2607_06816/Indexability.lean) | Sections 6.2–6.3 (Theorem 2, Equation (17), Corollary 1), Appendix A (Lemma 5) | `reduction_lemma`, `hasBoundedStepGrowth_expectedDriversPrice`, `qFunPrice_hasDecreasingDifferences`, `single_store_indexable`, `priorityIndex`, `nonempty_price_lt_set`, `le_optimalActionPrice_iff_lt_priorityIndex`, `index_monotonicity`, `superGlovo_priorityIndex_one_two_eq` |
| [`CausalPolicies.lean`](Papers/arxiv_2607_06816/CausalPolicies.lean) | Sections 3.3, 6.1 (multi-store POMDP and Lagrangian-augmented reward) | `CausalSinglePolicy`, `singlePolicyEvalAtRem_eq_sub`, `valueFunPrice_eq_sSup_causalSinglePolicy`, `CausalNetworkPolicy`, `jointBeliefWeight`, `networkPolicyEvalAtRem_eq_sub` |
| [`LagrangianDuality.lean`](Papers/arxiv_2607_06816/LagrangianDuality.lean) | Section 6.1, Remark 1 (Lagrangian relaxation and dual problem) | `coupledNetworkValue`, `IsFeasibleNetworkPolicy`, `networkOptimalValue`, `networkDual`, `pomdpLagrangianDecomposition`, `coupledNetworkValue_le_networkDual`, `suboptimalityGap_le_networkDual`, `convexOn_networkDual`, `exists_isMinOn_networkDual` |
| [`GreedyIndex.lean`](Papers/arxiv_2607_06816/GreedyIndex.lean) | Sections 6.1–6.3 (Equation (17), online index policy) | `indexOfAction`, `cutoffAlloc`, `pomdp_cutoffAlloc_eq_optimalActionPrice`, `pomdp_greedy_cutoff_maximizes_stage_lagrangian`, `slotPool`, `slotRanking`, `greedyTopSlots`, `greedyAlloc`, `onlineGreedyPolicy`, `isFeasible_onlineGreedyPolicy`, `onlineGreedyPolicy_suboptimalityGap_le` |
| [`AllocationDemo.lean`](Papers/arxiv_2607_06816/AllocationDemo.lean) | Sections 5.1 & 6.3 (3-store example & (A2) sharpness) | `marginalSumObjective`, `demoSlots`, `demoIndex`, `demoTopSix`, `demo_cutoffAlloc_eq`, `demo_greedyAlloc_eq`, `demo_greedy_maximizes_lagrangian`, `counterexampleA2Value`, `not_strictAnti_without_A2` |
| [`Estimation.lean`](Papers/arxiv_2607_06816/Estimation.lean) | Section 4.1 (Equations (7)–(12)) | `calendarBaseline`, `calendarBaseline_minimizes_sse`, `demandShock`, `logShock`, `gmmDensity`, `gmmResponsibility`, `emissionDensity`, `gaussianReal_map_exp_mul_eq_logNormalMeasure`, `emissionMeasure_median_eq`, `logNormalMeasure_coeffVar` |

## Verification

```bash
lake build --no-ansi -q \
  PaperLib.Optimization.VariationalAnalysis.ComparativeStatics.IncreasingDifferences \
  PaperLib.Optimization.VariationalAnalysis.ComparativeStatics.Topkis \
  PaperLib.Optimization.VariationalAnalysis.ComparativeStatics.Envelope \
  Papers.arxiv_2607_06816
lake exe runLinter --no-build \
  PaperLib.Optimization.VariationalAnalysis.ComparativeStatics.IncreasingDifferences \
  PaperLib.Optimization.VariationalAnalysis.ComparativeStatics.Topkis \
  PaperLib.Optimization.VariationalAnalysis.ComparativeStatics.Envelope \
  Papers.arxiv_2607_06816
lake exe axioms --module \
  PaperLib.Optimization.VariationalAnalysis.ComparativeStatics.IncreasingDifferences \
  PaperLib.Optimization.VariationalAnalysis.ComparativeStatics.Topkis \
  PaperLib.Optimization.VariationalAnalysis.ComparativeStatics.Envelope \
  Papers.arxiv_2607_06816
```
