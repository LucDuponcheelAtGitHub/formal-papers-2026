# Distributed Model Predictive Control with Connectivity-based Contracts

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical definitions, constructions, propositions, and theorems of
`arXiv:2609.19912v1` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Distributed Model Predictive Control with Connectivity-based Contracts*
- **Author(s)**: Jorit Geurts, Danilo Saccani, Melanie N. Zeilinger, Andrea Carron
- **Copyright**: Copyright © 2026 Jorit Geurts, Danilo Saccani, Melanie N. Zeilinger, Andrea Carron (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.19912 (`arXiv:2609.19912v1`); arXiv cs.RO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Mathematical Overview

All theoretical sections of `arXiv:2609.19912v1` (Sections II and III, plus the position-invariance
verification of the discrete-time kinematic bicycle model in Section IV-A) are formalized in
`namespace Papers.arxiv_2609_19912` under standard Lean axioms. Section IV-B and Section IV-C
report numerical simulation statistics and hardware telemetry on 1/28-scale miniature vehicles and
contain no additional mathematical theorems.

- **Section II (`Papers/arxiv_2609_19912/ProblemFormulation.lean`)**:
  Multi-agent discrete-time dynamics $x_i(t+1) = f_i(x_i(t), u_i(t))$ and position projection
  $p_i(t) = C_i x_i(t)$ with $C_i = [I_{n_p}\ 0]$ (`posProjMatrix`, `posProj`) and translation
  embedding $\varphi_i(\Delta p) = [\Delta p^\top\ 0^\top]^\top$ (`posEmbed`) on
  `EuclideanSpace ℝ (Fin d)`, connected to `Dynamics.stateRollout` and `Dynamics.rolledOutOutput`;
  Assumption 1 (`SwarmSystem.PositionInvariant`, Equation 3) and its verification for the
  discrete-time Euler and fourth-order Runge--Kutta (`rk4Step`) kinematic bicycle models
  (`kinematicBicycleStep_position_invariant`, `rk4Step_position_invariant`,
  `kinematicBicycleRK4Step_position_invariant`);
  local state and input constraints (Equation 4) and coupled collision-avoidance constraints
  (Equation 5); the time-varying communication graph $\mathcal{G}(p(t))$ (`commGraph`), its
  Laplacian $L(p(t))$ (`commLaplacian`), and its Fiedler eigenvalue $\lambda_2(L(p(t)))$
  (`fiedlerEigenvalue`, bridged to `SimpleGraph.algebraicConnectivity` and
  `SimpleGraph.ascLapEigenvalue`), together with the connectivity characterization
  $\lambda_2(L(p(t))) > 0 \iff \mathcal{G}(p(t))\text{ is connected}$
  (`fiedlerEigenvalue_pos_iff_connected`, Equation 10); and the centralized FHOCP
  (`SwarmSystem.CentralizedFHOCPFeasible`, `SwarmSystem.IsCentralizedFHOCPOptimal`,
  Equations 11a–11g).
- **Section III-A & III-D (`Papers/arxiv_2609_19912/ConnectivityContracts.lean`)**:
  Collision-avoidance contract implication (`SwarmSystem.CollisionContractImplication`,
  Equation 14) and separating-ball safety distance (`norm_sub_ge_of_mem_closedBall_contracts`);
  Definition 1 (`SwarmSystem.CompatibleProposedTrajectory`, Equations 16–20); Definition 2
  (`ValidConnectivityContracts`, Equations 21–22) and the Minkowski difference equivalence
  $\mathcal{C}_{i,k|t} \oplus (-\mathcal{C}_{j,k|t}) \subseteq B_{r_{\mathrm{com}}}(0)$
  (`pairwise_contract_bound_iff_pointwise_add_neg_subset_closedBall`); pairwise midpoint ball
  contracts $\mathcal{B}_{ij,k|t}$ (`pairwiseBallContract`, defined via `midpoint ℝ`, Equation 23)
  and intersection contracts $\mathcal{C}_{i,k|t}$ (`ballConnectivityContract`, Equation 24) with
  symmetry, endpoint inclusion, diameter bound, and convexity
  (`convex_ballConnectivityContract`); Proposition 1
  (`SwarmSystem.prop_ball_contracts_preserve_connectivity`); polytopic/convex inner
  approximations (`innerApprox_validConnectivityContracts`); one-hop neighbor locality
  (`ballConnectivityContract_one_hop_local`); and the tightened-radius robustness buffer
  $r_{\mathrm{com}} - \delta$ (`tightened_radius_robust_connectivity`).
- **Section III-B & III-C (`Papers/arxiv_2609_19912/LocalFHOCP.lean`)**:
  Additive stage and terminal cost decomposition (Equation 27,
  `SwarmSystem.sum_localFHOCPCost_eq_centralizedCost`); local FHOCP feasibility and optimality
  (`SwarmSystem.LocalFHOCPFeasible`, `SwarmSystem.IsLocalFHOCPOptimal`, Equations 28a–28j);
  centralized feasibility bridge (`SwarmSystem.centralizedFHOCPFeasible_of_localFHOCPFeasible`);
  terminal steady-state position translation under Assumption 1
  (`SwarmSystem.terminal_steadyState_position_translation`); and the standard MPC shift operator
  (`shiftedState`, `shiftedInput`, `SwarmSystem.shiftedPos`, Equations 29–32) together with
  one-step shifted trajectory compatibility (`SwarmSystem.shifted_compatibleProposedTrajectory`)
  and one-step local FHOCP feasibility (`SwarmSystem.shifted_localFHOCPFeasible`).
- **Section III-C & III-D (`Papers/arxiv_2609_19912/RecursiveFeasibility.lean`)**:
  Algorithm 1 closed-loop step, unbundled initial-data builder, decentralized local FHOCP solver
  interface, compatible graph update interface, and receding-horizon closed-loop execution traces
  (`SwarmSystem.ContractDMPCStep`, `SwarmSystem.ContractDMPCStep.ofInitial`,
  `SwarmSystem.LocalFHOCPSolver`, `SwarmSystem.CompatibleGraphUpdate`,
  `SwarmSystem.retainGraphUpdate`, `SwarmSystem.contractDMPCClosedLoopTrace`,
  `SwarmSystem.algorithm1Trace`, `SwarmSystem.contractDMPCTrace`); and Theorem 1
  (`SwarmSystem.thm_recursive_feasibility_closedLoop`,
  `SwarmSystem.thm_recursive_feasibility_of_initial`, `SwarmSystem.thm_recursive_feasibility`,
  `SwarmSystem.thm_recursive_feasibility_step`).
- **Joint Non-Vacuity Witness (`Papers/arxiv_2609_19912/SwarmWitness.lean`)**:
  Concrete 3-agent 2D robotic swarm witness with bounded state/input constraint sets
  ($\mathcal{X}_i = B_5(0)$, $\mathcal{U}_i = B_1(0)$), all-pairs collision avoidance, and a
  non-stationary re-optimizing solver (`threeAgentSwarm`, `threeAgentInitialStep`,
  `threeAgentReoptimizingSolver`, `threeAgentSwarm_joint_nonvacuity`).

## Fidelity Inventory

| Paper Item | Source Location | Lean Declaration | Module | Status | Axioms | Notes |
|:--- |:--- |:--- |:--- |:--- |:--- |:--- |
| Agent dynamics & position projection (Eq. 1–2) | Section II, lines 278–288 | `posProjMatrix`, `posProj`, `posEmbed`, `SwarmSystem`, `SwarmSystem.agentStateRollout`, `SwarmSystem.agentPosRollout` | `Papers.arxiv_2609_19912.ProblemFormulation` | Proved | Standard Lean axioms | Bridged to `EuclideanSpace ℝ (Fin d)`, `Dynamics.stateRollout`, and `Dynamics.rolledOutOutput` |
| Assumption 1: Position invariance (Eq. 3) | Section II, lines 290–307; Section IV-A, lines 1023–1028 | `SwarmSystem.PositionInvariant`, `SwarmSystem.PositionInvariantOn`, `SwarmSystem.PositionInvariant.agentStateRollout_add_agentEmbed`, `SwarmSystem.PositionInvariant.steadyState_translate`, `SwarmSystem.PositionInvariantOn.steadyState_translate`, `kinematicBicycleStep_position_invariant`, `rk4Step_position_invariant`, `kinematicBicycleRK4Step_position_invariant` | `Papers.arxiv_2609_19912.ProblemFormulation` | Proved | Standard Lean axioms | Includes rollout invariance, global and admissible-domain equilibrium translation, and Euler / canonical `rk4Step` kinematic bicycle verification |
| Local & collision constraints (Eq. 4–5) | Section II, lines 309–325 | `SwarmSystem.SatisfiesLocalConstraints`, `SwarmSystem.SatisfiesCollisionConstraint` | `Papers.arxiv_2609_19912.ProblemFormulation` | Proved | Standard Lean axioms | Exact componentwise constraints |
| Communication graph & Fiedler eigenvalue (Eq. 6–10) | Section II-A, lines 327–360 | `commGraph`, `commNeighbors`, `commLaplacian`, `fiedlerEigenvalue`, `fiedlerEigenvalue_eq_ascLapEigenvalue_one`, `fiedlerEigenvalue_pos_iff_connected`, `fiedlerEigenvalue_pos_of_connected_subgraph` | `Papers.arxiv_2609_19912.ProblemFormulation` | Proved | Standard Lean axioms | Bridged to `SimpleGraph.lapMatrix`, `SimpleGraph.algebraicConnectivity`, and `SimpleGraph.ascLapEigenvalue` |
| Centralized FHOCP (Eq. 11a–11g) | Section II-B, lines 363–404 | `SwarmSystem.centralizedCost`, `SwarmSystem.CentralizedFHOCPFeasible`, `SwarmSystem.IsCentralizedFHOCPOptimal` | `Papers.arxiv_2609_19912.ProblemFormulation` | Proved | Standard Lean axioms | Includes rollout and connectivity corollaries |
| Collision-avoidance contract implication (Eq. 12–14) | Section III, lines 440–455 | `SwarmSystem.CollisionContractImplication`, `norm_sub_ge_of_mem_closedBall_contracts` | `Papers.arxiv_2609_19912.ConnectivityContracts` | Proved | Standard Lean axioms | Includes separating-ball geometric verification |
| Definition 1: Compatible proposed trajectory (Eq. 16–20) | Section III-A, lines 492–537 | `SwarmSystem.ProposedTrajectoryWitness`, `SwarmSystem.CompatibleProposedTrajectory`, `SwarmSystem.CompatibleProposedTrajectory.subgraph_commGraph` | `Papers.arxiv_2609_19912.ConnectivityContracts` | Proved | Standard Lean axioms | Exact 1-to-1 correspondence with Equations 16–20 |
| Definition 2: Connectivity contracts & Minkowski difference equivalence (Eq. 21–22) | Section III-A, lines 550–582 | `ValidConnectivityContracts`, `pairwise_contract_bound_iff_pointwise_add_neg_subset_closedBall`, `pairwise_contract_bound_iff_pointwise_sub_subset_closedBall` | `Papers.arxiv_2609_19912.ConnectivityContracts` | Proved | Standard Lean axioms | Includes pointwise Minkowski sum/difference equivalence $\mathcal{C}_{i,k|t} \oplus (-\mathcal{C}_{j,k|t}) \subseteq B_{r_{\mathrm{com}}}(0)$ |
| Pairwise ball & intersection contracts (Eq. 23–24) | Section III-A, lines 596–623 | `pairwiseBallContract`, `ballConnectivityContract`, `convex_pairwiseBallContract`, `convex_ballConnectivityContract` | `Papers.arxiv_2609_19912.ConnectivityContracts` | Proved | Standard Lean axioms | Defined via `midpoint ℝ` and `Metric.closedBall`; includes symmetry, endpoint inclusion, diameter bound, and convexity |
| Proposition 1: Ball contracts preserve connectivity | Section III-A, lines 693–736 | `ballConnectivityContract_valid`, `SwarmSystem.prop_ball_contracts_preserve_connectivity`, `innerApprox_validConnectivityContracts` | `Papers.arxiv_2609_19912.ConnectivityContracts` | Proved | Standard Lean axioms | Includes polytopic/convex inner-approximation corollary (lines 738–741) |
| Local FHOCP & cost decomposition (Eq. 27–28j) | Section III-B, lines 744–820 | `SwarmSystem.localFHOCPCost`, `SwarmSystem.sum_localFHOCPCost_eq_centralizedCost`, `SwarmSystem.LocalFHOCPFeasible`, `SwarmSystem.IsLocalFHOCPOptimal`, `SwarmSystem.centralizedFHOCPFeasible_of_localFHOCPFeasible`, `SwarmSystem.terminal_steadyState_position_translation`, `SwarmSystem.terminal_steadyState_position_translation_on` | `Papers.arxiv_2609_19912.LocalFHOCP` | Proved | Standard Lean axioms | Includes centralized feasibility bridge and global / admissible-domain terminal equilibrium translation |
| Standard MPC shift operator (Eq. 29–32) | Section III-C, lines 855–914 | `shiftedState`, `shiftedInput`, `SwarmSystem.shiftedPos`, `SwarmSystem.shiftedPos_tree_compat`, `SwarmSystem.shifted_compatibleProposedTrajectory`, `SwarmSystem.shifted_localFHOCPFeasible` | `Papers.arxiv_2609_19912.LocalFHOCP` | Proved | Standard Lean axioms | Proves one-step compatibility and local FHOCP feasibility of shifted candidate |
| Theorem 1: Recursive feasibility & closed-loop guarantees | Section III-C, lines 829–944 | `SwarmSystem.thm_recursive_feasibility_closedLoop`, `SwarmSystem.thm_recursive_feasibility_of_initial`, `SwarmSystem.thm_recursive_feasibility`, `SwarmSystem.thm_recursive_feasibility_step` | `Papers.arxiv_2609_19912.RecursiveFeasibility` | Proved | Standard Lean axioms | Proved directly on solver-driven closed-loop traces (`contractDMPCClosedLoopTrace`, `algorithm1Trace`) with unbundled $t = 0$ entry point, explicit spanning-subgraph inclusion $\mathcal{T}_t \le \mathcal{G}(p(t))$, per-step re-optimization, and optional adaptive graph updates |
| Distributed contract computation & Algorithm 1 | Section III-D, lines 947–1011 | `ballConnectivityContract_one_hop_local`, `tightened_radius_robust_connectivity`, `SwarmSystem.ContractDMPCStep`, `SwarmSystem.ContractDMPCStep.ofInitial`, `SwarmSystem.LocalFHOCPSolver`, `SwarmSystem.CompatibleGraphUpdate`, `SwarmSystem.contractDMPCClosedLoopTrace`, `SwarmSystem.algorithm1Trace`, `threeAgentReoptimizingSolver`, `threeAgentSwarm_joint_nonvacuity` | `Papers.arxiv_2609_19912.ConnectivityContracts`, `Papers.arxiv_2609_19912.RecursiveFeasibility`, `Papers.arxiv_2609_19912.SwarmWitness` | Proved | Standard Lean axioms | Includes one-hop locality, $r_{\mathrm{com}} - \delta$ buffer, adaptive graph updates, and non-stationary 3-agent 2D robotic swarm witness with bounded state/input sets and all-pairs collision avoidance |
