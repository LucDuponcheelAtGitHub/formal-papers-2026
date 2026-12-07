# Formalization of arXiv:2611.24628 — *Capacity-Aware Redistribution Control for Mitigation of Cascading Failures in Networks*

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization under standard Lean axioms (`[propext, Classical.choice, Quot.sound]`, with no `sorry` or custom axioms) of Ujjwal Pratap and Christian A. Hans, *Capacity-Aware Redistribution Control for Mitigation of Cascading Failures in Networks*, [arXiv:2611.24628](https://arxiv.org/abs/2611.24628) (`arXiv:2611.24628v1`), built on `Mathlib` and `TauCeti` (`lake build`).

**Scope**: All definitions, models, and analytical results in Sections 2–4 (Propositions 1–3, Theorem 1, Problems 1–2, Example 1, and Remarks 1 and 3), together with the equal and residual-capacity heuristic definitions, uniform-capacity cascade stopping guarantee, and a four-node shared-receiver control witness in Section 5, are formalized in Lean 4. The empirical Python/SciPy/HiGHS Monte Carlo simulations and numerical plots on $10 \times 10$ grid and Barabási–Albert scale-free networks in Section 5 (`fig:simulation-results`) are outside the formalization scope.

## Formalization Notes

None (see `## Formalization Notes`).

## Source & Attribution

- **Title**: *Capacity-Aware Redistribution Control for Mitigation of Cascading Failures in Networks*
- **Authors**: Ujjwal Pratap and Christian A. Hans
- **Copyright**: Copyright © 2026 Ujjwal Pratap and Christian A. Hans (retained under the Creative Commons Attribution 4.0 International license)
- **Source**: [arXiv:2611.24628](https://arxiv.org/abs/2611.24628) (`arXiv:2611.24628v1`)
- **Source Paper License**: [Creative Commons Attribution 4.0 International (CC BY 4.0)](https://creativecommons.org/licenses/by/4.0/) ([legalcode](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Disclaimer of Warranties**: Provided without warranties of any kind under Section 5 of CC BY 4.0 (see the [CC BY 4.0 legalcode](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Modifications / Adaptation Notice**: These Lean 4 modules, and `README.md` are an AI-generated formalization adapted from the source preprint, translating and formalizing the mathematical statements and proofs into Lean 4. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview of Results

1. **Network Model and Failure Dynamics (`Papers.«arxiv-2611.24628».NetworkModel`)**:
   - Irreversible node failure sets (`CascadingFailure.newlyFailed`, `CascadingFailure.prevFailed`, `CascadingFailure.surviving`) and trajectory-level isolation invariants (`CascadingFailure.IsIsolatedOff`, `CascadingFailure.cascade_trajectory_invariant`).
   - Nominal load transfer `Pᵀ *ᵥ x` and total-load conservation (`CascadingFailure.nominalStep`, `CascadingFailure.sum_nominalStep_eq`), together with the initial diffusion transfer matrix `I - ε L` (`CascadingFailure.outDegreeMatrix`, `CascadingFailure.outLaplacian`, `CascadingFailure.maxOutDegree`, `CascadingFailure.initialTransfer`).
   - Topology update `P⁺` (`CascadingFailure.topologyUpdate`), intermediate load `xhat` (`CascadingFailure.intermediateLoad`), the three-node complete-graph comparison (`CascadingFailure.threeNodeCompleteUpdate`), admissible redistribution sets (`CascadingFailure.activeReceivers`, `CascadingFailure.receiverSources`), failed-load balance (`CascadingFailure.IsFailedLoadBalanced`), and state update with additive perturbation (`CascadingFailure.stateUpdate`, `CascadingFailure.phiVec`, `CascadingFailure.stateUpdate_eq_add_phiVec`).

2. **Load Balance and Stochasticity Preservation (`Papers.«arxiv-2611.24628».LoadBalance`)**:
   - Proposition 1: preservation of entrywise nonnegativity, row stochasticity, symmetry, and double stochasticity under `topologyUpdate` and along cascade trajectories (`CascadingFailure.topologyUpdate_mem_rowStochastic`, `CascadingFailure.topologyUpdate_mem_doublyStochastic`, `CascadingFailure.trajectory_rowStochastic`, `CascadingFailure.trajectory_doublyStochastic`).
   - Proposition 2: total-load balance under failed-load balance (`CascadingFailure.sum_intermediateLoad_eq`, `CascadingFailure.sum_stateUpdate_eq`, `CascadingFailure.sum_stateUpdate_eq_of_unserved_eq_zero`, `CascadingFailure.sum_stateUpdate_le`, `CascadingFailure.sum_stateUpdate_eq_iff`).

3. **Lossless Redistribution and Simultaneous Containment (`Papers.«arxiv-2611.24628».Containment`)**:
   - Residual capacities (`CascadingFailure.residualCap`), active receiver neighborhoods (`CascadingFailure.receiverUnion`), admissible and lossless redistributions (`CascadingFailure.IsAdmissibleRedistribution`, `CascadingFailure.IsLosslessRedistribution`), and cut deficiency (`CascadingFailure.cutDeficiency`, `CascadingFailure.maxCutDeficiency`).
   - Theorem 1: weak duality, auxiliary max-flow/min-cut attainment (`CascadingFailure.exists_admissibleRedistribution_sum_eq_maxCutDeficiency`), minimum unavoidable unserved load (`CascadingFailure.isLeast_shed_sum_maxCutDeficiency`), and necessary and sufficient condition for simultaneous lossless containment (`CascadingFailure.exists_losslessRedistribution_iff`).
   - Single-node specialization (`CascadingFailure.exists_losslessRedistribution_singleton_iff`) and the four-node shared-receiver counterexample showing aggregate residual capacity is insufficient (`CascadingFailure.sharedReceiver_example`).

4. **Optimization-Based Redistribution Control (`Papers.«arxiv-2611.24628».ControlDesign`)**:
   - Problem 1 (minimum-shedding redistribution): feasibility iff `xhat j ≤ c j` on surviving nodes (`CascadingFailure.exists_stageOneFeasible_iff`), existence of optimizers (`CascadingFailure.exists_stageOneOptimal`), optimal value `σ⋆ = maxCutDeficiency` (`CascadingFailure.IsStageOneOptimal.sum_shed_eq`), and zero/positivity characterizations.
   - Problem 2 (utilization-balanced redistribution): feasibility from Stage 1 (`CascadingFailure.StageOneFeasible.stageTwoFeasible`), existence via compactness (`CascadingFailure.exists_stageTwoOptimal`), `η⋆ ≤ 1` (`CascadingFailure.IsStageTwoOptimal.eta_le_one`), and tolerance bounds (`CascadingFailure.IsStageTwoOptimal.shed_bounds`).
   - Proposition 3 (failure-free invariance): invariance of `[0, cS]` iff `Bᵀ *ᵥ cS = cS` (`CascadingFailure.failure_free_invariance_iff`), permanent cascade containment after Stage 2 (`CascadingFailure.no_additional_failures_after_stageTwo`), and uniform-capacity doubly stochastic corollary (`CascadingFailure.uniform_cap_doublyStochastic_mulVec_eq`).
   - Remark 3 (directed networks): two-node directed counterexample violating `Bᵀ *ᵥ cS = cS` (`CascadingFailure.directedCounterexample`).

5. **Section 5 Heuristics and Cascade Stopping (`Papers.«arxiv-2611.24628».NumericalResults`)**:
   - Equal redistribution and residual-capacity proportional redistribution rules with failed-load balance (`CascadingFailure.equalRedist`, `CascadingFailure.isFailedLoadBalanced_equalRedist`, `CascadingFailure.residualCapRedist`, `CascadingFailure.isFailedLoadBalanced_residualCapRedist`).
   - Uniform-capacity cascade stopping guarantee (`CascadingFailure.uniform_cap_cascade_stops`) and four-node shared-receiver control witness (`CascadingFailure.sharedReceiver_control_witness`).

## Paper-to-Lean Correspondence

| Paper Item (`arXiv:2611.24628v1`) | Section | Lean Declaration |
|:--- |:--- |:--- |
| Failure & surviving sets (`eq:failure-set`, `eq:previous-set`) | Sec. 2 | `CascadingFailure.newlyFailed`, `prevFailed`, `surviving` |
| Nominal dynamics & conservation (`eq:nominal-phi`, `eq:nominal-conservation`) | Sec. 2 | `CascadingFailure.nominalStep`, `sum_nominalStep_eq` |
| Initial transfer matrix (`eq:initial-transition`) | Sec. 2 | `CascadingFailure.initialTransfer`, `initialTransfer_mem_rowStochastic` |
| Topology update & `xhat` (`eq:p-zero-column`–`eq:p-failed`, `eq:xhat`) | Sec. 2.1 | `CascadingFailure.topologyUpdate`, `intermediateLoad` |
| Three-node complete-graph comparison (`eq:three-node-update`) | Sec. 2.1 | `CascadingFailure.threeNodeCompleteUpdate` |
| Active receivers, balance, state update (`eq:active-neighbors`–`eq:failed-state`) | Sec. 2.2 | `CascadingFailure.activeReceivers`, `IsFailedLoadBalanced`, `stateUpdate` |
| Remark 1: additive perturbation (`eq:phi-meaning`) | Sec. 2.2 | `CascadingFailure.phiVec`, `stateUpdate_eq_add_phiVec`, `stateUpdate_eq_nominalStep_of_empty` |
| Proposition 1 (`prop:stochasticity`, `eq:prop1-rowsum`) | Sec. 3 | `CascadingFailure.topologyUpdate_mem_rowStochastic`, `topologyUpdate_mem_doublyStochastic`, `trajectory_rowStochastic`, `trajectory_doublyStochastic` |
| Proposition 2 (`prop:load-balance`, `eq:total-load-balance`–`eq:prop2-chain`) | Sec. 3 | `CascadingFailure.sum_intermediateLoad_eq`, `sum_stateUpdate_eq`, `sum_stateUpdate_eq_iff` |
| Residual capacity & receiver union (`eq:residual-capacity`, `eq:receiver-union`) | Sec. 3 | `CascadingFailure.residualCap`, `receiverUnion` |
| Theorem 1 (`thm:simultaneous-containment`, `eq:simultaneous-containment`, `eq:cut-deficiency`) | Sec. 3 | `CascadingFailure.exists_losslessRedistribution_iff`, `isLeast_shed_sum_maxCutDeficiency`, `exists_admissibleRedistribution_sum_eq_maxCutDeficiency` |
| Example 1 (`ex:shared-receiver`) | Sec. 3 | `CascadingFailure.sharedReceiver_aggregate_cap_iff`, `sharedReceiver_lossless_iff`, `sharedReceiver_equalRedist_lossless_iff`, `sharedReceiver_example` |
| Remark 2: single-node case | Sec. 3 | `CascadingFailure.exists_losslessRedistribution_singleton_iff` |
| Problem 1 (`prob:stage-one`, `eq:stage-one`–`eq:stage-one-positive`) | Sec. 4.1 | `CascadingFailure.StageOneFeasible`, `IsStageOneOptimal`, `exists_stageOneFeasible_iff`, `exists_stageOneOptimal`, `IsStageOneOptimal.sum_shed_eq` |
| Problem 2 (`prob:stage-two`, `eq:stage-two`–`eq:stage-two-positive`, `eq:sigma-opt`) | Sec. 4.2 | `CascadingFailure.StageTwoFeasible`, `IsStageTwoOptimal`, `IsStageTwoOptimal.eta_le_one`, `IsStageTwoOptimal.shed_bounds`, `exists_stageTwoOptimal` |
| Proposition 3 (`cor:failure-free-invariance`) | Sec. 4.2 | `CascadingFailure.survivingBlock`, `failure_free_invariance_iff`, `no_additional_failures_after_stageTwo`, `uniform_cap_doublyStochastic_mulVec_eq` |
| Remark 3 (`rem:directed`) | Sec. 4.2 | `CascadingFailure.directedCounterAdj`, `directedCounterexample` |
| Heuristic baselines & stopping guarantee | Sec. 5.1 | `CascadingFailure.equalRedist`, `residualCapRedist`, `uniform_cap_cascade_stops`, `sharedReceiver_control_witness` |
| Empirical grid & scale-free simulations (`fig:simulation-results`) | Sec. 5.1–5.2 | Outside formalization scope |
