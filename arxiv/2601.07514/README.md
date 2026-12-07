# Formalization of `arXiv:2601.07514v1`: Data-Driven Stochastic VRP with Forecast Duration Integration

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical model, chance-feasibility guarantees, multi-objective evolutionary routing optimization, gradient-boosting duration forecasting framework, uncertainty quantification, and theoretical comparisons in Matteo Garbelli, *Data-Driven Stochastic VRP: Integration of Forecast Duration into Optimization for Utility Workforce Management* (`arXiv:2601.07514v1`).

All definitions, constructions, and theorems are formalized **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and no custom axioms or external axiomatized theorems.

## Source & Attribution

- **Title**: *Data-Driven Stochastic VRP: Integration of Forecast Duration into Optimization for Utility Workforce Management*
- **Author(s)**: Matteo Garbelli
- **Copyright**: Copyright © 2026 Matteo Garbelli (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2601.07514 (`arXiv:2601.07514v1`); arXiv math.OC (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` file are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Mathematical Coverage

- **Formalized scope (`arXiv:2601.07514v1`, compiled manuscript)**:
  - **Stochastic CVRPTW MIP formulation & schedule equivalence** (Section 3.1, Eqs. (1)–(8); Section 5.1): split-depot digraphs (`DepotVertex`), network parameters (`CVRPTWNetwork`), routing schedules (`RoutingSchedule`), objective and flow/visit/big-`M`/soft time-window/binary/capacity/`HasBoundedPlannedSpan` predicates, canonical `scheduleOfRoutes` construction, big-`M` customer subtour elimination, reconciliation of planned MILP span with time-windowed (`windowedEndTime`) and waiting-free (`activeEndTime`, `IsRouteNoWait`) route completion, and converse MIP-to-routes extraction (`routesOfSchedule`) with round-trip inverse, partition, travel-cost, and capacity equivalence.
  - **Chance-constrained reliability & conformal alternative** (Section 3.1, Eq. (9), Proposition 3.1, Remark 3.1): zero-expectation and sub-Gaussian tail concentration for sums of independent sub-Gaussian service residuals, route- and fleet-level chance feasibility (`IsRouteChanceFeasible`, `IsFleetChanceFeasible`, event-restricted/probabilistic/almost-everywhere/everywhere `windowedEndTime` and `realizedSchedule` chance feasibility), `ChanceConstrained.IsMeasureJCCFeasible` bridge, adaptive buffer monotonicity and subadditive risk pooling, and distribution-free Bonferroni conformal route coverage bridged to `Statistics.split_conformal_coverage_ge`.
  - **Multi-objective optimization, NSGA-III niching & route operators** (Section 3.2, Eqs. (12)–(15), Algorithm 1): coherent `RoutePlan`-derived four-objective KPI vector `(travelCost, tardiness, overtime, -served)`, buffered route-overflow penalties, scalarization Pareto efficiency of `stochCVRPTWObjective` minimizers, perpendicular reference-ray association, adaptive reference-point augmentation, and niche counting in `EuclideanSpace ℝ (Fin m)` (`Multiobjective.refLineProj`, `Multiobjective.perpRefDist`, `Multiobjective.adaptRefPoints`, `Multiobjective.associatedRefPoint`, `Multiobjective.nicheCount`), NSGA-III environmental selection (`Multiobjective.nsga3Select`) over `Multiobjective.nonDominatedLayers` with cardinality, `frontZero` elitism, and multi-generation non-regression guarantees (`moeaGenerationStep`, `moeaRun`), chance feasibility of zero-overflow `frontZero` survivors, and permutation/partition preservation plus finite local-search convergence for `swap`, `2-opt`, and `relocate`.
  - **Forecasting architectures, uncertainty estimation & evaluation** (Sections 4.1–4.2.1, Section 5.2, Section 6.0, Appendix A.1): `BinaryDecisionTree.TreeEnsemble`-wired standard and inverse-frequency-weighted gradient boosting risks (with macro-class average equivalence), heterogeneous and dual predictors, separate within-regime dual-weighted risks (`dualComponentWeightedRisk`), class-stratified residual proxy variance estimation (`stratifiedProxyVariance`) with closed-loop Proposition 3.1 integration, MAE/RMSE/MAPE evaluation metrics (`forecastMAE`, `forecastRMSE`, `forecastMAPE`) with zero-target MAPE sharpness guard, Gaussian Expected Improvement (`ProbabilityTheory.expectedImprovement`), `S¹` cyclical temporal encoding, split-gain feature importance conservation, and real/default/forecast duration estimation strategies with buffer tightening.
  - **Joint non-vacuity & Pareto distortion** (Section 6.1–6.1.1): an explicit 2-vehicle, 3-customer capacitated stochastic CVRPTW witness at risk level `α = 1 / 20` jointly satisfying all structural, timing, capacity, `IsRouteNoWait`, and probabilistic constraints; and a coherent `RoutePlan` 2-customer Pareto-landscape distortion witness showing static default durations inverting `moeaPenalizedKPI` and `Multiobjective.frontZero` dominance relative to true/forecast durations.
- **Empirical / industrial boundaries**: Proprietary gas-meter operational logs (`884,349` requests, 2017–2025) and numerical plot/table measurements in Sections 5.2–6.1 and Appendices A.2–B are empirical benchmark reports on non-public data rather than formal mathematical theorems; they are not included as formal claims.

## Module Structure

Root entry point: [`Papers/arxiv_2601_07514.lean`](Papers/arxiv_2601_07514/) (`namespace Papers.arxiv_2601_07514`).

| Module | Contents | Source Sections |
| :--- | :--- | :--- |
| [`Defs.lean`](Papers/arxiv_2601_07514/Defs.lean) | Split-depot vertex carrier, `CVRPTWNetwork`, `RoutingSchedule`, `RoutePlan`, objective & flow/visit/big-`M`/time-window/binary/capacity/`HasBoundedPlannedSpan` predicates | Section 3.1 (Eqs. 1–8), Section 5.1 |
| [`RouteTiming.lean`](Papers/arxiv_2601_07514/RouteTiming.lean) | Split-depot `Fin (n + 2)` equivalence, route walk geometry, `activeEndTime`/`windowedEndTime`/`IsRouteNoWait`, sub-Gaussian & conformal buffers, chance-feasibility predicates | Section 3.1 (Eqs. 9–10), Remark 3.1 |
| [`ScheduleCorrespondence.lean`](Papers/arxiv_2601_07514/ScheduleCorrespondence.lean) | Arc-degree identities, `scheduleOfRoutes`, satisfaction of flow/visit/capacity/time-window/big-`M` constraints, subtour elimination, planned span reconciliation, converse `routesOfSchedule` extraction | Section 3.1 (Eqs. 2–8), Section 5.1 |
| [`ChanceFeasibility.lean`](Papers/arxiv_2601_07514/ChanceFeasibility.lean) | Sub-Gaussian residual concentration, Proposition 3.1 route/fleet/`windowedEndTime`/`realizedSchedule` feasibility, buffer calibration & pooling, Bonferroni conformal & split-conformal coverage | Section 3.1 (Eq. 9, Proposition 3.1, Remark 3.1) |
| [`MOEA.lean`](Papers/arxiv_2601_07514/MOEA.lean) | Coherent `RoutePlan` 4-KPI vector, buffer-overflow penalties, scalarization efficiency, NSGA-III reference-ray association & niching selection (`moeaGenerationStep`, `moeaRun`), `swap`/`2-opt`/`relocate` invariants & local-search termination | Section 3.2 (Eqs. 12–15, Algorithm 1) |
| [`Forecasting.lean`](Papers/arxiv_2601_07514/Forecasting.lean) | `TreeEnsemble`-wired standard & weighted GBDT risks, dual & dual-weighted models, stratified proxy variance, closed-loop Proposition 3.1, MAE/RMSE/MAPE, Bayesian EI, `S¹` encoding, split-gain conservation, Sec. 6.0 strategies | Sections 4.1–4.2.1, Section 5.2, Section 6.0, Appendix A.1 |
| [`Witnesses.lean`](Papers/arxiv_2601_07514/Witnesses.lean) | 2-vehicle 3-customer stochastic CVRPTW non-vacuity witness (`α = 1 / 20`, stochastic `IsRouteNoWait`, `windowedEndTime`) and coherent `RoutePlan` Pareto distortion witness | Section 6 (6.1–6.1.1) |

## Formalization Notes

None.

## Verification

- Formalization scope: verified in Lean `v4.36.0` (`Papers.arxiv_2601_07514`) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
