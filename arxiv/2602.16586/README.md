# Nonparametric Kernel Regression for Coordinated Energy Storage Peak Shaving with Stacked Services

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Nonparametric Kernel Regression for Coordinated Energy Storage Peak Shaving with Stacked Services*
- **Author(s)**: Emily Logan, Ning Qi, Bolun Xu
- **Copyright**: Copyright © 2026 Emily Logan, Ning Qi, Bolun Xu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2602.16586 (`arXiv:2602.16586v1`); IEEE PES GM 2026
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This directory contains a complete Lean 4 formalization of the mathematical formulations, theorems, and algorithmic invariants in `PS.tex` (`arXiv:2602.16586`), verified with zero `sorry`s under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Module Map

| Module | Source Reference (`PS.tex`) | Formalized Contents |
|:--- |:--- |:--- |
| [`Papers/arxiv_2602_16586/Formulation.lean`](Papers/arxiv_2602_16586/Formulation.lean) | Section II-A, Eqs. (1a)–(3c) | `BatteryStorage`, `TariffSchedule`, `socTrajectory`, `IsFeasibleSchedule`, `combinedObj`, `IsCombinedOptimal`, `psStage1Obj`, `IsPSStage1Optimal`, `arbStage2Obj`, `IsArbStage2Feasible`, `IsArbStage2Optimal`, `combinedObj_eq_demand_add_arb_add_ps`, and polyhedral representation (`feasibleScheduleMatrix`, `feasibleScheduleRhs`, `mem_feasibleSchedulePolyhedron_iff`). |
| [`Papers/arxiv_2602_16586/Decomposition.lean`](Papers/arxiv_2602_16586/Decomposition.lean) | Section II-B, Proposition 1, Eqs. (5)–(7) | `exists_threshold_forall_gt_isMinOn_add_smul_iff`, `combinedNonlinearProgram`, `psNonlinearProgram`, `isKKTPoint_combined_rescaled`, `exists_meet_schedule_of_same_peak`, `socTrajectory_le_of_isMinOn_sum_soc`, `equivalence_prop`, and concrete witness `exists_nontrivial_equivalence_instance`. |
| [`Papers/arxiv_2602_16586/KernelRegression.lean`](Papers/arxiv_2602_16586/KernelRegression.lean) | Section III-A, Eqs. (8)–(12) | Periodic feature vector `featureVec` in `EuclideanSpace ℝ (Fin (T + 2))`, `gaussianKernel`, `knnKernelWeight`, Nadaraya–Watson peak predictor `predictedPeakTarget`, cumulative weights `cumWeight`, linear interpolation `alphaBracketInterp`, and $\alpha$-confidence SoC target `alphaConfidenceSoC` with bounds and monotonicity. |
| [`Papers/arxiv_2602_16586/RealTimeControl.lean`](Papers/arxiv_2602_16586/RealTimeControl.lean) | Sections III-B & III-C, Algorithm 1 | `RealTimeDecision`, `realTimeStep`, `realTimeStep_power_bounds`, `realTimeStep_soc_bounds_and_reserve`, `realTimeStep_peak_non_creation`, `realTimeStep_exclusive_of_ps_pos`, `noStorageBaselineCost`, `totalCostSavings`, `totalCostSavings_eq`, and `batteryCycles`. |

## Scope

All mathematical definitions, optimization formulations, Proposition 1 (two-stage peak-shaving and energy-arbitrage decomposition equivalence), nonparametric kernel regression peak and SoC target estimators, Algorithm 1 feasibility/reserve/peak-containment invariants, and Section III-C operational evaluation metrics from `arXiv:2602.16586` are formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). Empirical numerical simulation figures and benchmark tables in Section III-D are outside the scope of formal mathematical theorems.
