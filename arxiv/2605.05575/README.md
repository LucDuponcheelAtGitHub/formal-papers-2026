# Maximal Controlled Invariant-MPC: Enhancing Feasibility and Reducing Conservatism through Terminal CBF Constraint in Safety-Critical Control

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of `arXiv:2605.05575v1` under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Formalization Notes

The notes below record two minor notation and threshold discrepancies noted during the Lean 4
formalization of Tanmay Dokania and Yashwanth Kumar Nakka, *Maximal Controlled Invariant-MPC:
Enhancing Feasibility and Reducing Conservatism through Terminal CBF Constraint in Safety-Critical
Control* (`arXiv:2605.05575v1`).

### 1. Indexing of the Transient Distance Constraint in Eq. (30) vs. Eq. (33) (Theorem 1)

- **Location in `arXiv:2605.05575v1`**: Section IV.A, Eq. (30) (`main.tex:461-468`), Theorem 1
  (Eq. (31b), `main.tex:471-480`), and Eq. (33) (`main.tex:498-504`).
- **Observation**: In Eq. (30), the one-step reachable set
  $\mathcal{R}_N^{\mathrm{MPC-MCI}}(\mathbf{x}_0)$ writes the signed distance constraint as
  $d(\mathbf{x}_i) \ge 0$ for $i \in \{0, \ldots, N - 1\}$ (which includes $i = 0$, i.e.
  $d(\mathbf{x}_0) \ge 0$), whereas line 469 ("for MPC-MCI, the distance constraint is imposed for
  the first $N - 1$ steps, and the CBF constraint is imposed for the terminal state"), Eq. (33) in
  the proof of Theorem 1 for $N = 1$ (which expands
  $\mathcal{R}_1^{\mathrm{MPC-MCI}}(\mathbf{x}_0)$ with $d(\mathbf{x}_1) \ge 0$ and
  $h(\mathbf{x}_1) \ge 0$), and the Appendix (`main.tex:651`) impose the transient distance
  constraint on the predicted states $\mathbf{x}_1, \ldots, \mathbf{x}_{N-1}$ (or
  $\mathbf{x}_1, \ldots, \mathbf{x}_N$). If $i = 0$ ($d(\mathbf{x}_0) \ge 0$) is included in
  $\mathcal{R}_1^{\mathrm{MPC-MCI}}(\mathbf{x}_0)$, then for any initial state $\mathbf{x}_0$ with
  $d(\mathbf{x}_0) < 0$ that can step into $\mathcal{X}_{\mathrm{safe}}$ in one step,
  $\mathcal{R}_1^{\mathrm{MPC-MCI}}(\mathbf{x}_0) = \emptyset$ while
  $\mathcal{R}_{1, 1}^{\mathrm{NMPC-DCBF}}(\mathbf{x}_0) \ne \emptyset$.
- **Formalization & Counterexample**:
  - `Papers.arxiv_2605_05575.reachableSetMPCMCI` formalizes the predicted-state formulation from
    Eq. (33), for which `reachableSetNMPC_one_one_eq_reachableSetMPCMCI_one` proves
    $\mathcal{R}_{1, 1}^{\mathrm{NMPC-DCBF}}(\mathbf{x}_0) =
    \mathcal{R}_1^{\mathrm{MPC-MCI}}(\mathbf{x}_0)$ unconditionally for all $\mathbf{x}_0$.
  - `Papers.arxiv_2605_05575.reachableSetMPCMCIInit` formalizes the literal $0 \le i < N$
    formulation of Eq. (30), for which `reachableSetNMPC_one_one_eq_reachableSetMPCMCIInit_one`
    proves $\mathcal{R}_{1, 1}^{\mathrm{NMPC-DCBF}}(\mathbf{x}_0) =
    \mathcal{R}_1^{\mathrm{MPC-MCI, init}}(\mathbf{x}_0)$ whenever $\mathbf{x}_0 \in \mathcal{X}$
    and $d(\mathbf{x}_0) \ge 0$, and `erratum_reachableSetMPCMCIInit_one_ne_of_dist_neg` exhibits a
    concrete witness with $d(\mathbf{x}_0) < 0$ where the two sets differ.

### 2. Outer Branch Thresholds in the Unicycle Recovery Control Law (Section V.A, Eq. (38))

- **Location in `arXiv:2605.05575v1`**: Section V.A, Eq. (38) (`main.tex:552-560`).
- **Observation**: In Eq. (38), the piecewise recovery linear acceleration $a_s$ is printed with
  outer branch conditions $v > a_m \Delta t$ and $v < -a_m \Delta t$ alongside the middle branch
  $-\frac{1}{2} a_m \Delta t \le v \le \frac{1}{2} a_m \Delta t$. Because the factor $\frac{1}{2}$
  is omitted from the two outer inequalities, the velocity intervals
  $(-a_m \Delta t, -\frac{1}{2} a_m \Delta t)$ and $(\frac{1}{2} a_m \Delta t, a_m \Delta t]$ are
  not covered by the three printed cases (and on those intervals, setting $a_s = -2v / \Delta t$
  would exceed the control bound $|a_s| \le a_m$, while setting $a_s = 0$ can decrease $h$).
  Matching the outer branch thresholds to the middle branch endpoints $\pm \frac{1}{2} a_m \Delta t$
  makes $a_s$ total and continuous on $\mathbb{R}$, bounded in $[-a_m, a_m]$, and guarantees
  $h(f(\mathbf{x}, \pi_s(\mathbf{x}))) \ge h(\mathbf{x})$ for every state $\mathbf{x} \in \mathbb{R}^5$.
- **Formalization & Counterexample**:
  - `Papers.arxiv_2605_05575.unicycleRecoveryAccel` and
    `Papers.arxiv_2605_05575.unicycleRecoveryControl` use the matched threshold
    $\frac{1}{2} a_m \Delta t$, and `unicycleCBF_le_unicycleStep_recovery` proves
    $h(f(\mathbf{x}, \pi_s(\mathbf{x}))) \ge h(\mathbf{x})$ for all $\mathbf{x} \in \mathbb{R}^5$.
  - `Papers.arxiv_2605_05575.erratum_unicycle_recovery_gap` provides a concrete unicycle state in
    $\mathcal{X}_{\mathrm{safe}}$ with $v = \frac{3}{4} a_m \Delta t$ where none of the three
    printed branch conditions in Eq. (38) holds and zero acceleration strictly decreases $h$, while
    `unicycleRecoveryControl` preserves $h(f(\mathbf{x}, \pi_s(\mathbf{x}))) \ge h(\mathbf{x})$.

## Source & Attribution

- **Title**: *Maximal Controlled Invariant-MPC: Enhancing Feasibility and Reducing Conservatism through Terminal CBF Constraint in Safety-Critical Control*
- **Author(s)**: Tanmay Dokania, Yashwanth Kumar Nakka
- **Copyright**: Copyright © 2026 Tanmay Dokania, Yashwanth Kumar Nakka (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2605.05575 (`arXiv:2605.05575v1`); arXiv eess.SY (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` form an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Mathematical Summary

Every definition, problem formulation, lemma, corollary, theorem, analytical CBF construction, and
benchmark comparison in `arXiv:2605.05575v1` is formalized under standard Lean axioms (with zero
imported megatheorems and zero open-conjecture assumptions). Empirical CasADi/IPOPT grid-sampling
ratios reported in Table 1 and trajectory plots in Figures 2–3 are numerical simulation statistics;
the underlying 5D nonholonomic unicycle dynamics, obstacle distance and stopping-distance control
barrier function, recovery control law, squared constraint reformulations, reference loop
analysis, and the Appendix 1D double integrator comparison are all formalized and proved
analytically.

## Section-to-Module Mapping

| Paper Section (`arXiv:2605.05575v1`) | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Section III.A: Discrete-Time Nonlinear Control System (Eqs. (1)–(2)) | `Papers.arxiv_2605_05575.InvarianceAndCBF` | `flow`, `flow_eq_stateRollout`, `flow_add`, `flow_succ_eq_shift`, `flow_congr` |
| Section III.B: Controlled Invariance and Discrete-Time CBFs (Definitions 1–3, Eqs. (3)–(8)) | `Papers.arxiv_2605_05575.InvarianceAndCBF` | `IsControlledInvariant`, `IsControlledInvariant.exists_infinite_policy`, `safeSet`, `avoidSet`, `cbfDiff`, `IsDiscreteCBF`, `IsDiscreteCBF.isControlledInvariant_safeSet`, `IsCompatibleCBF`, `maximalControlledInvariantSubset`, `isGreatest_maximalControlledInvariantSubset`, `maximalSafeSet`, `safeSet_subset_maximalSafeSet` |
| Section III.C: Overview of Recent MPC-CBF Approaches (Problems 1–3, Eqs. (9)–(21)) | `Papers.arxiv_2605_05575.InvarianceAndCBF` | `mpcObjective`, `IsVanillaMPCFeasible`, `nmpcDCBFObjective`, `IsNMPCDCBFFeasible`, `isNMPCDCBFFeasible_zero_slack_iff`, `IsDTCBFMPCFeasible` |
| Section IV: Main Result — MPC-MCI, Feasibility, and Safety (Problem 4, Lemma 1, Corollary 0.1, Lemma 2, Eqs. (22)–(28)) | `Papers.arxiv_2605_05575.FeasibilityAndReachability` | `IsMPCMCIValidTrajectory`, `IsMCMCIFeasible`, `feasibleSetMPCMCI`, `mpcMCIOptimalCost`, `shiftControl`, `concatControl`, `isMCMCIFeasible_of_mem_safeSet`, `isMPCMCIValidTrajectory_shiftControl`, `isMCMCIFeasible_step`, `IsRecedingHorizonClosedLoop`, `exists_recedingHorizonClosedLoop_of_mem_safeSet`, `exists_recedingHorizonClosedLoop_of_feasible_zero`, `mem_maximalSafeSet_of_isMCMCIFeasible`, `closedLoop_mem_maximalSafeSet` |
| Section IV.A: Theoretical Comparison of Reachability and Feasibility (Theorem 1, Remark 2, Eqs. (29)–(34)) | `Papers.arxiv_2605_05575.FeasibilityAndReachability` | `reachableSetNMPC`, `reachableSetMPCMCI`, `reachableSetMPCMCIInit`, `reachableSetNMPC_eq_one_one`, `reachableSetNMPC_one_one_eq_reachableSetMPCMCI_one`, `reachableSetNMPC_one_one_eq_reachableSetMPCMCIInit_one`, `reachableSetMPCMCI_subset_succ`, `reachability_enhancement`, `reachableSetNMPC_subset_reachableSetMPCMCI`, `feasibleSetMPCMCI_mono` |
| Section V: 5D Nonholonomic Unicycle Dynamics, Stopping-Distance CBF, Recovery Control Law, and Reference Loop (Eqs. (35)–(41)) | `Papers.arxiv_2605_05575.UnicycleAndAppendix` | `UnicycleState`, `UnicycleControl`, `unicycleControlSet`, `unicycleStep`, `unicycleDist`, `unicycleCBF`, `unicycle_isCompatibleCBF`, `unicycleDistSq`, `unicycleCBFSq`, `unicycleDist_nonneg_iff_unicycleDistSq_nonneg`, `unicycleCBF_nonneg_iff_unicycleCBFSq_nonneg`, `unicycleRecoveryAccel`, `unicycleRecoveryControl`, `unicycleCBF_le_unicycleStep_recovery`, `unicycle_isDiscreteCBF`, `unicycle_mpcMCI_guarantees`, `unicycleSlice`, `unicycleRefState`, `unicycleRefState_dist_pos_and_cbf_neg` |
| Appendix: 1D Double Integrator Comparison with DTCBF-MPC and MPC-MCI | `Papers.arxiv_2605_05575.UnicycleAndAppendix` | `DoubleIntegratorState`, `doubleIntegratorStep`, `doubleIntegratorStateSet`, `doubleIntegratorControlSet`, `doubleIntegratorDist`, `doubleIntegratorCBF`, `doubleIntegrator_isDiscreteCBF`, `appendix_mpcMCI_trajectory_values`, `appendix_mpcMCI_feasible_with_vel_bound`, `appendix_twoStepCBF_step_zero_iff`, `appendix_twoStepCBF_infeasible`, `appendix_strict_reachability_separation` |
