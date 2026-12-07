# Sparse In-Network Learning via Shortest-Path Backpropagation and Finite-Rate Gating

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **arXiv:2605.23424v1**:

- **Title**: *Sparse In-Network Learning via Shortest-Path Backpropagation and Finite-Rate Gating*
- **Author**: Mohammad Reza Deylam Salehi
- **arXiv Identifier**: `arXiv:2605.23424v1` (https://arxiv.org/abs/2605.23424)
- **Umbrella Module**: [`Papers/arxiv_2605_23424.lean`](Papers/arxiv_2605_23424/)

## Scope & Overview

This directory provides a complete, `sorry`-free Lean 4 formalization of every mathematical
definition, equation, proposition, corollary, proof argument, and exact topological/bandwidth
calculation in `arXiv:2605.23424v1`. Every declaration is proved under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`) with zero custom axioms. Empirical simulation outputs
(the trade-off plots in Figure 3(a)–(b) and the simulated accuracy, test NLL, and KL-rate columns
of Table I in Section IV) are experimental results rather than mathematical claims and are outside
formal proof scope.

## Section-to-Module Mapping

| Paper Section / Element | Lean 4 Module | Key Declarations |
|:--- |:--- |:--- |
| **Section II**: System Model, Active DAG Neighborhoods, Forward Latent Recursion (Eq. 1), Sparse Backward Pass, Risk Functionals (Eq. 2), Per-Epoch Training Bandwidth (Eq. 3), Figure 1 | [`Papers/arxiv_2605_23424/SystemModel.lean`](Papers/arxiv_2605_23424/SystemModel.lean) | `activeParents`, `activeChildren`, `nodeObservation`, `parentLatents`, `NodeModule`, `IsLatentState`, `latentState`, `latentState_eq`, `existsUnique_isLatentState`, `latentState_update_eq_of_not_reachable`, `fusionOutput`, `fusionOutput_update_eq_of_not_reachable`, `backwardError`, `backwardError_eq`, `backwardError_congr_of_adj`, `backwardError_eq_zero_of_not_reachable`, `gateAveragedLoss`, `measurable_gateAveragedLoss_kernel`, `gateAveragedLoss_kernel_le_one`, `empiricalRisk`, `populationRisk`, `integral_empiricalRisk_pi`, `activeEdgeFinset`, `forwardBandwidth`, `backwardBandwidth`, `trainingBandwidth`, `fullBandwidth`, `trainingBandwidth_const_width` |
| **Section II-A & Section III-A**: Capacity-Latency-Reliability Link Cost (Eq. 4), Equal-Width & Heterogeneous Bandwidth Ratios (Eq. 5), Reverse-Dijkstra SPT Routing Optimality (Proposition 1, Eqs. 6–7), Steiner Subgraph Comparison & Separation, Unique Next-Hop Scheduling, Training-Exchange Gain (Eq. 13) | [`Papers/arxiv_2605_23424/ShortestPathTopology.lean`](Papers/arxiv_2605_23424/ShortestPathTopology.lean) | `edgeCost`, `edgeCost_nonneg`, `digraphCostAssignment`, `pathEdgeCost`, `reverseDigraphWalk`, `pathEdgeCost_reverseDigraphWalk`, `walkSubdigraph`, `routingPathCost`, `routingUnionDigraph`, `shortestPathDistance`, `shortestPathDistance_reverse_eq`, `reverseDijkstraDist`, `reverseDijkstraDist_eq_shortestPathDistance`, `spt_routing_optimality`, `exists_spt_routing_optimal`, `steinerSubgraphCost`, `steinerSubgraphCost_routingUnion_le`, `exists_spt_not_steiner_optimal`, `existsUnique_nextHop_of_reverse_isOutForest`, `subsingleton_arrowWalk_of_reverse_isOutForest`, `bandwidth_ratio_const_width`, `bandwidth_ratio_eq_sum_div`, `trainingExchangeGain`, `trainingExchangeGain_const_width`, `trainingExchangeGain_eq_one_sub_sum_div` |
| **Section III**: Finite-Rate Stochastic Gating, KL-to-Prior Bounds, Topology Rate-Distortion Function (Eq. 8), Regularized Training Objective (Eq. 9), Xu–Raginsky Mutual-Information Generalization Bound, Data Processing ($S \to W_{\mathcal{T}} \to L$), Sparse INL Population-Risk Bound (Proposition 2, Eqs. 10–11), Near-Saturation Bound (Corollary 1, Eq. 12) | [`Papers/arxiv_2605_23424/FiniteRateGeneralization.lean`](Papers/arxiv_2605_23424/FiniteRateGeneralization.lean) | `gatingRate`, `gatingRateRV`, `gatingRate_const`, `gatingRate_le_klDiv_prod_prior`, `gatingRate_le_lintegral_klDiv_prior`, `feasibleGateKernels`, `feasibleGateKernels_eq_empty_of_neg`, `feasibleGateKernels_nonempty`, `expectedGatedLoss`, `topologyRateDistortion`, `topologyRateDistortion_anti`, `trainingObjective`, `inlTrainingObjective`, `abs_expected_populationRisk_sub_empiricalRisk_le_sqrt_half`, `abs_expected_populationRisk_sub_empiricalRisk_le`, `mutualInfo_parallelComp_right_le`, `mutualInfoRV_loss_le_mutualInfoRV_weights`, `gatedLoss`, `sparse_inl_population_risk_bound`, `sparse_inl_population_risk_bound_rv`, `topologyRateDistortion_le_add_mul_of_lipschitz`, `near_saturation_population_risk_bound`, `near_saturation_population_risk_bound_rv` |
| **Section IV-A, Figure 2 & Table I**: 10-Node Distributed Classification Topology (`Fin 10`), 27-Edge Candidate Graph vs. 8-Edge Dijkstra SPT, Proposition 1 & Eq. (4) Realization, Exchange Gain $19/27 \approx 70.4\%$, Exact Bit Budgets ($622{,}080$ vs. $184{,}320$ bits/epoch), Non-Vacuity Witnesses | [`Papers/arxiv_2605_23424/SyntheticBenchmark.lean`](Papers/arxiv_2605_23424/SyntheticBenchmark.lean) | `sensorNodes`, `relayNodes`, `fusionNode`, `candidateTopology`, `dijkstraTreeTopology`, `arcCount_candidateTopology`, `arcCount_dijkstraTreeTopology`, `isAcyclic_candidateTopology`, `isAcyclic_dijkstraTreeTopology`, `isOutForest_reverse_dijkstraTreeTopology`, `sensorNodes_reachable_in_dijkstraTreeTopology`, `dijkstraRelay`, `dijkstraSensorPaths`, `routingUnionDigraph_dijkstraSensorPaths`, `syntheticEdgeCost`, `syntheticEdgeCost_eq_edgeCost`, `reverseDijkstraDist_candidateTopology_sensor`, `dijkstraSensorPaths_spt_optimal`, `synthetic_bandwidth_ratio`, `synthetic_trainingExchangeGain`, `synthetic_table_bandwidth_values`, `dijkstraTree_unused_relay_zero_backwardError`, `exists_nontrivial_sparse_inl_risk_witness` |

## Source & Attribution

- **Title**: *Sparse In-Network Learning via Shortest-Path Backpropagation and Finite-Rate Gating*
- **Author / Creator**: Mohammad Reza Deylam Salehi
- **Source**: `arXiv:2605.23424v1` — https://arxiv.org/abs/2605.23424
- **Copyright Notice**: Copyright © 2026 Mohammad Reza Deylam Salehi. Retained under the
  Creative Commons Attribution 4.0 International license.
- **License**: Creative Commons Attribution 4.0 International (CC BY 4.0) —
  https://creativecommons.org/licenses/by/4.0/ (full legal code:
  https://creativecommons.org/licenses/by/4.0/legalcode).
- **Disclaimer of Warranties**: The original work is licensed "as-is" and without warranties or
  representations of any kind, as described in Section 5 of the CC BY 4.0 license
  (https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modification / Adaptation Notice**: The Lean 4 modules in `Papers/arxiv_2605_23424.lean` and
  `Papers/arxiv_2605_23424/` together with this `README.md` constitute an
  AI-generated formal mathematical adaptation of `arXiv:2605.23424v1`, translating the paper's
  definitions, propositions, corollary, proofs, and synthetic network topology into machine-checked
  Lean 4 code.
- **Non-Endorsement Notice**: Nothing in this formalization constitutes or implies endorsement by
  Mohammad Reza Deylam Salehi of this adapted work or its use.
