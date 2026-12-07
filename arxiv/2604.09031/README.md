# Adaptive Subproblem Selection in Benders Decomposition for Survivable Network Design Problems

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`, `module` system) formalization of the mathematical models, Benders
feasibility cut duality, cut prediction oracle analysis, adaptive scoring and selection pipeline,
online logistic regression updates, feature normalization, and statistical evaluation metrics from
Tim Donkiewicz's paper *Adaptive Subproblem Selection in Benders Decomposition for Survivable Network
Design Problems*, verified under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Formalization Notes

None.

No mathematical discrepancies were found in the formalizable statements of `arXiv:2604.09031`
(Sections 3–4, Figures `branch-and-benders-cut.tex` and `adaptive_pipeline.tex`, Tables 1–3, the
shifted geometric mean formula in Table 4, and Appendix Section B). Routine edge-case guards that
are implicit or side-noted in the preprint—such as vanishing denominators in `reliability`,
`totalShare`, `avgViolation`, `failedEdgeUtil` (explicitly noted for $\kappa_e > 0$ in Table 1),
Welford sample variance, classification precision/recall/F1, and unexamined-scenario defaults in
`staleness`—are handled via standard guarded definitions.

## Source & Attribution

- **Title**: *Adaptive Subproblem Selection in Benders Decomposition for Survivable Network Design Problems*
- **Author(s)**: Tim Donkiewicz
- **Copyright**: Copyright © 2026 Tim Donkiewicz (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2604.09031 (`arXiv:2604.09031v1`); DOI: https://doi.org/10.4230/LIPIcs.SEA.2026.17; Published (math.OC, DOI 10.4230/LIPIcs.SEA.2026.17)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all formalizable mathematical definitions, duality theorems, algorithmic
specifications, and metric properties in `arXiv:2604.09031` (Sections 3–4, Figures 1–2, Tables 1–3,
the shifted geometric mean formula in Table 4, and Appendix Section B), all proved unconditionally
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) without external axioms
or `sorry`:

- **SNDP Compact Formulation** (Section 3.1): undirected `SimpleGraph` network and directed `Dart`
  flow infrastructure, modular edge capacities and costs, multi-commodity flow conservation,
  surviving-edge capacity constraints, failed-edge flow zeroing, cut-set capacity lower bounds, and
  an explicit three-vertex triangle witness (`triangleSNDP`) separating base-scenario feasibility from
  survivable (`N-1`) feasibility.
- **Benders Decomposition & Exact Farkas Separation** (Section 3.2): master problem, scenario
  multicommodity subproblems, dual ray validity cone, Benders feasibility cuts, cut violation
  magnitudes, weak cut validity, exact subproblem Farkas duality (proving that feasibility of a
  subproblem is equivalent to satisfaction of all valid Benders feasibility cuts), master relaxation
  lower bounds, exact optimality equivalence, and an end-to-end separation and convergence witness
  on `triangleSNDP`.
- **Cut Prediction Oracle & Adaptive Selection** (Sections 4.1 & 4.3, Figure 2, Tables 2–3):
  finite-horizon selection sequences, the cut prediction oracle bound (Remark 1) with strict-gap and
  equality characterizations, a concrete two-iteration, two-scenario Benders LP trajectory witness
  (`exists_partial_selection_lt_oracle_time`) showing that missing cuts can alter optimal master
  iterates and achieve strictly lower total time than the oracle trajectory, stopping criteria
  (`kC`, `pP`, `mM`, `rT`, time limits, enforcing at least one cut when no time limit triggers),
  stabilization schedules (`nS`, `nR`), the five tested method configurations (Table 3), and
  decreasing score sorting with prefix selection optimality.
- **Online Logistic Regression, Welford Normalization & Metrics** (Section 4.2.2, Table 4,
  Appendix Section B): `8`-dimensional scenario feature space, sigmoid infeasibility probabilities,
  regularized Bernoulli negative log-likelihood, exact Fréchet weight gradients and bias derivatives
  matching the online SGD updates, global strong convexity, exact Welford online mean/variance
  invariants and guarded z-score standardization, shifted geometric mean bounds (for `s = 10`,
  Table 4), and binary classification metrics (`accuracy`, `precision`, `recall`, `f1Score`,
  Appendix Section B).
- **Multi-Criteria Score Components** (Sections 4.2.1 & 4.3, Table 1): historical metrics
  (`reliability`, `totalShare`, `avgViolation`, `staleness`), failed-edge capacity/flow/utilization
  (including the `[0, 1]` utilization bound for feasible base flows), topological shortest-path
  betweenness centrality built directly on `SimpleGraph.Path` and `SimpleGraph.dist`, the
  `8`-dimensional feature vector assembly, stabilization reset invariance, and an end-to-end adaptive
  pipeline witness on `triangleSNDP`.

Section 5 and Tables 4–8 (along with the Appendix plots) report empirical solver benchmarks on 135
computational test instances (Gurobi/JuMP runtimes, primal-dual integrals, and Wilcoxon test
outcomes) and are outside formal theorem proving, though the evaluation metrics (shifted geometric
mean in Table 4 and classification metrics in Appendix Section B) and Table 3 method configurations
are formalized.

## Module Mapping

| Source Section / Item | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Section 3.1 (Compact SNDP, Eqs. 1–6) | [ProblemFormulation.lean](Papers/arxiv_2604_09031/ProblemFormulation.lean) | `SNDPInstance`, `IsScenarioFlowFeasible`, `IsCompactFeasible`, `IsCompactOptimal`, `exists_demand_sum_le_cut_capacity_of_isScenarioFlowFeasible`, `triangleSNDP` |
| Section 3.2 (Benders Master/Subproblem, Eq. 17) | [BendersDecomposition.lean](Papers/arxiv_2604_09031/BendersDecomposition.lean) | `BendersCut`, `IsValidDualRay`, `cutViolation`, `satisfiesBendersCut_of_isScenarioFlowFeasible`, `exists_isScenarioFlowFeasible_iff_forall_satisfiesBendersCut`, `isCompactOptimal_iff_isMasterOptimal_and_no_violated_cut` |
| Sections 4.1 & 4.3, Fig. 2, Tables 2–3 | [OracleAndSelection.lean](Papers/arxiv_2604_09031/OracleAndSelection.lean) | `SelectionSeq`, `cut_prediction_oracle_bound`, `exists_partial_selection_lt_oracle_time`, `StoppingConfig`, `isStabilizationRound`, `propBudget`, `stoppingCriterionMet`, `shouldExamineNext`, `zero_lt_cutsFound_of_not_shouldExamineNext`, `exists_isDecreasingScoreOrder`, `selectByOrder` |
| Section 4.2.2, Table 4, Appendix Sec. B | [LogisticRegressionAndMetrics.lean](Papers/arxiv_2604_09031/LogisticRegressionAndMetrics.lean) | `FeatureSpace`, `logisticProb`, `regLogisticLoss`, `hasGradientAt_regLogisticLoss_weights`, `hasDerivAt_regLogisticLoss_bias`, `sgdUpdateWeights`, `sgdUpdateBias`, `WelfordState`, `welford_mean_eq`, `welford_m2_eq`, `shiftedGeomMean`, `f1Score_eq_two_mul_tp_div` |
| Section 4.2.1, Table 1, Section 4.3 Reset | [ScoringFeatures.lean](Papers/arxiv_2604_09031/ScoringFeatures.lean) | `ScenarioHistory`, `reliability`, `totalShare`, `avgViolation`, `staleness`, `failedEdgeCap`, `failedEdgeFlow`, `failedEdgeUtil`, `demandBetweennessCentrality`, `scenarioFeatureVec`, `resetHistory_invariance`, `triangleSNDP_adaptive_pipeline_witness` |
| Umbrella Re-export | [../arxiv-2604.09031.lean](Papers/arxiv_2604_09031/) | Re-exports all five paper modules |

## Verification

Build and audit the umbrella target from the repository root:

```bash
lake build
lake exe runLinter --no-build
lake exe module-system 'Papers.arxiv_2604_09031'
lake exe axioms --module 'Papers.arxiv_2604_09031'
```
