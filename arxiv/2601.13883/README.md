# Constrained MARL for Coexisting TN-NTN Resource Allocation: Scalability and Flexibility

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization of `arXiv:2601.13883v1` in Lean 4 (`namespace Papers.arxiv_2601_13883`) under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

### 1. Missing Exogenous-Transition Hypothesis in Lemma 2 and Theorem 1 (Section III-B)

- **Source location**: `Mainfile.tex`, lines 121, 159, 189, 203–210, 235, and 237 (`arXiv:2601.13883v1`).
- **Note**: Sections II-B (line 121) and III-A (line 159) formulate the Dec-POMDP / Markov game with a general action-dependent transition kernel $P : \mathcal{S} \times \mathcal{A} \times \mathcal{S} \to \mathbb{R}$, and Section III-B states Lemma 2 (lines 203–206) and Theorem 1 (Optimality preservation, lines 208–210) solely under Assumptions 1 and 2 and satisfaction of constraint (8), without restricting $P$. Under a general action-dependent transition kernel $P(s' \mid s, a)$, both Lemma 2 and both directions of Theorem 1 fail even when Assumptions 1 and 2 hold and all constraint costs are identically zero: earlier agent groups can steer the future state trajectory $s_t$ and thereby alter the state occupancy and optimal return available to later agent groups, as well as create a conflict between maximizing group $m$'s own reward $\bar{r}_m$ and steering the system toward high-reward states for other groups.
- **Formal counterexamples (standard Lean axioms)**:
  In `Papers/arxiv_2601_13883/EndToEndWitness.lean`, on a concrete 2-state (`Bool`), 2-group (`Fin 2`), 2-action-per-group MDP with $\mu = \delta_{\mathrm{false}}$, $\gamma = 1/2$, transition kernel `erratumKernel` (transitioning from `false` to `a 0` and absorbing at `true`), group rewards $\bar{r}_0(s, a_0) = \mathbf{1}_{a_0 = \mathrm{false}}$ and $\bar{r}_1(s, a_1) = 10 \cdot \mathbf{1}_{s = \mathrm{true} \wedge a_1 = \mathrm{true}}$, additive global reward $r = \bar{r}_0 + \bar{r}_1$, and identically zero cost $c \equiv 0$:
  - `Papers.arxiv_2601_13883.counterexample_lemma2_action_dependent_kernel` proves that the optimal subproblem-$1$ value given $\bar{\pi}_0 \equiv \mathrm{false}$ is $0$, whereas given $\bar{\pi}_0 \equiv \mathrm{true}$ it is $10 \neq 0$, refuting literal Lemma 2 under action-dependent kernels.
  - `Papers.arxiv_2601_13883.counterexample_theorem1_action_dependent_kernel` proves both that (i) the sequential policy profile $(\bar{\pi}_0 \equiv \mathrm{false}, \bar{\pi}_1 \equiv \mathrm{true})$ is optimal for both subproblems $m = 0$ and $m = 1$ yet strictly suboptimal for (RL1) ($2 < 10$), and (ii) every sequential policy profile optimal for (RL1) is strictly suboptimal for subproblem $m = 0$, refuting both directions of literal Theorem 1 under action-dependent kernels.
- **Formalization**: As the authors explicitly note for the wireless TN-NTN application in Section III-C1 (`Mainfile.tex:237`: *"Since the evolution of channel state information is independent from past actions of the agents..."*), restricting to an action-independent (exogenous) state transition kernel $P(s, a) = P_{\mathrm{env}}(s)$ (`exoKernel P_env` in `OptimalityPreservation.lean`, and `measExoKernel` in `ContinuousStateMDP.lean`) completely restores Lemma 2 (`lemma2_invariant_optimal_value`, `lemma2_optimal_value_unique_across_prefixes`, `measLemma2_*`) and both directions of Theorem 1 across sequential, BS-factored, and all stationary joint policies (`theorem1_optimality_preservation*`, `measTheorem1_optimality_preservation*`), as well as all downstream TN-NTN specializations in `EndToEndWitness.lean` and `ContinuousChannelWitness.lean`. Note that Lemma 1 (`lemma1_obj_decomposition_general`, `measLemma1_obj_decomposition_general`) and Proposition 1 / Lagrangian relaxation (`OccupancyAndLagrangian.lean`, `ContinuousStateMDP.lean`) remain valid for arbitrary action-dependent kernels $P$.

### 2. Unconstrained Section III-B Optimality vs. Coupled QoS Constraints

- **Source location**: `Mainfile.tex`, lines 170–174, 189, 209, and 235 (`arXiv:2601.13883v1`).
- **Note**: While Section III-A (`Mainfile.tex:170–174`) and the statement of Theorem 1 (`Mainfile.tex:209`) mention the coupled stepwise QoS constraint (8), the Section III-B proof (`Mainfile.tex:189, 214–225`) analyzes the unconstrained objectives, and the authors explicitly observe in Section III-C (`Mainfile.tex:235`): *"The analysis derived in the preceding subsection is optimistic in the sense that it does not account for QoS constraints."* Indeed, when coupled constraints restrict the feasible policy set jointly across groups, earlier groups' choices restrict later groups' feasible actions, breaking both Lemma 2 and Theorem 1 even under exogenous state transitions and Assumptions 1–2.
- **Formal counterexample and conditional preservation (standard Lean axioms)**:
  - `Papers.arxiv_2601_13883.counterexample_constrained_lemma2_theorem1_exogenous` (in `ContinuousChannelWitness.lean`) constructs an exogenous `Bool` MDP (`coupledExoKernel`) with decoupled group rewards (`coupledGroupReward`) satisfying Assumptions 1 and 2 and a coupled stepwise cost `coupledCost s a = 1{a 0 ∧ a 1} ≤ 0`, and proves that (i) group `1`'s constrained-optimal (RL2) value depends on group `0`'s policy (`4 ≠ 0`, breaking constrained Lemma 2), and (ii) `(π₀ ≡ true, π₁ ≡ false)` is feasible (`RL1 = 2`), `π₁ ≡ false` is constrained-optimal for group `1` given `π₀ ≡ true`, and `π₀ ≡ true` maximizes group `0`'s (RL2) objective over all feasible pairs `(π₀, π₁)` (hence under both coordinatewise/Nash and sequential/Stackelberg readings), yet `(π₀ ≡ false, π₁ ≡ true)` is also feasible and achieves strictly higher (RL1) value (`2 < 4`, breaking constrained Theorem 1).
  - Accordingly, `IsOptimalRL2`, `IsOptimalRL1Seq`, `IsOptimalRL1All`, `IsOptimalRL1BSFactored` (and `IsMeasurableOptimalRL*` in `ContinuousStateMDP.lean`) match the unconstrained Section III-B analysis (`Mainfile.tex:189, 235`), while `theorem1_constrained_of_feasible` (and `measTheorem1_constrained_of_feasible`) proves the valid conditional statement matching `Mainfile.tex:209`: any unconstrained (RL2)-optimal sequential profile that satisfies a joint feasibility predicate `IsFeasible` is constrained-optimal for (RL1) over all feasible policies (`IsConstrainedOptimalRL1All`). Constrained QoS handling via Lagrangian relaxation (Section III-D) is formalized separately in `OccupancyAndLagrangian.lean` and `ContinuousStateMDP.lean`.

### 3. General Measurable & Continuous Channel State Spaces

- **Source location**: `Mainfile.tex`, lines 96, 121–132, 169–210, 237, 262, and 273–311 (`arXiv:2601.13883v1`).
- **Formalization**: `OccupancyAndLagrangian.lean` and `OptimalityPreservation.lean` initially formalize MDPs over finite state spaces (`[Fintype S]`) to interface directly with `PaperLib`'s finite-state LP-duality theorem (`ProbabilityTheory.bellman_strong_lp_duality`). To remove this finite-state restriction and cover the continuous complex channel-state space `ChannelState` ($h_{k,n,f} \in \mathbb{C}$, pathloss $\in \mathbb{R}$, `Mainfile.tex:96, 262`), `Papers/arxiv_2601_13883/ContinuousStateMDP.lean` and `Papers/arxiv_2601_13883/ContinuousChannelWitness.lean` generalize Proposition 1, Lagrangian relaxation, Lemma 1, Lemma 2, and Theorem 1 to arbitrary measurable state spaces `[MeasurableSpace S]` via `MeasureTheory.Measure` and `ProbabilityTheory.Kernel` (without `[Fintype S]` or any finite-state surrogate), endow `ChannelState BS User Subchannel` with its canonical Borel measurable structure (`instMeasurableSpaceChannelState`), specialize Lemma 1 and Theorem 1 directly to `S = ChannelState BS User Subchannel`, and construct an atomless continuous CSI probability witness (`exists_continuous_channelState_tn_ntn_witness`).

### 4. Stationary State-Conditioned Policies vs. Dec-POMDP Observation-History Prose

- **Source location**: `Mainfile.tex`, lines 121–127, 161–169, 207–209, 256–262, and 272–309 (`arXiv:2601.13883v1`).
- **Note**: Sections II-B and III-A mention observation spaces $\mathcal{Z}, \bar{\mathcal{Z}}_{n,m}$ and observation-action histories $H_{t,n}, \hat{H}_{t,n,m}$ in prose (`Mainfile.tex:121–126, 161–169, 256–262`), without defining an observation emission kernel $O(z \mid s)$ or belief-state transition dynamics. Conversely, all formal policy equations and theoretical claims in the paper—$\pi(a_t \mid s_t) = \prod_{n\in\mathcal{N}} \pi_n(a_{t,n} \mid s_t)$ (`Mainfile.tex:127`), $\bar{\pi}_m(\bar{a}_{t,m} \mid s, \bar{a}_{t,1:m-1}) = \prod_{n\in\mathcal{N}} \bar{\pi}_{n,m}(\bar{a}_{t,n,m} \mid s, \bar{a}_{t,1:m-1})$ (`Mainfile.tex:169`), Theorem 1's $\bar{\pi}^*(\bar{a}_t \mid s_t)$ (`Mainfile.tex:209`), and Proposition 1's state-occupancy measure $d_{\bar{\pi},\mu}(s)$ (`Mainfile.tex:272–309`)—specify stationary Markovian state-conditioned policies, which are also mathematically required for the state-occupancy formulation of Proposition 1 and Lemma 2 / Theorem 1.
- **Formalization**: Policies in `OccupancyAndLagrangian.lean`, `OptimalityPreservation.lean`, and `ContinuousStateMDP.lean` are formalized as stationary state-conditioned randomized policies `S → PMF A` (and sequential extensions `SeqGroupPolicy S A m := S → PrefixAction A m.2.le → PMF (A m)`), matching the formal equations in `Mainfile.tex:127, 169, 209, 277–309`, while the per-group accumulated rate observation $\Psi_{n,m,k}$ (`accumulatedRateObs`) and active-user metadata $\psi_{t,n,k}$ (`userPresenceMetadata`) are formalized directly in `Decomposition.lean`.


## Source & Attribution

- **Title**: *Constrained MARL for Coexisting TN-NTN Resource Allocation: Scalability and Flexibility*
- **Author(s)**: Cuong Le, Thang X. Vu, Stefano Andrenacci, Symeon Chatzinotas
- **Copyright**: Copyright © 2026 Cuong Le, Thang X. Vu, Stefano Andrenacci, Symeon Chatzinotas (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2601.13883 (`arXiv:2601.13883v1`); arXiv cs.IT (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This formalization covers all mathematical definitions, optimization formulations, structural
assumptions, lemmas, claims, propositions, and theorems from Sections II and III of
`arXiv:2601.13883v1`, built on canonical `Mathlib`, `TauCeti`, and `PaperLib` probabilistic and
MDP carriers (`PMF`, `ProbabilityTheory.prodPMF`, `ProbabilityTheory.IsProbDist`,
`ProbabilityTheory.stateOccupancy`, `ProbabilityTheory.discountedStateDist`,
`ProbabilityTheory.policyOccupancyFlow`, `ProbabilityTheory.randPolicyValue`,
`ProbabilityTheory.optValue`, and `ProbabilityTheory.bellman_strong_lp_duality`):

- **Section II — System Model and Sum-Rate Optimization (`SystemModel.lean`)**:
  - Downlink coexisting terrestrial / non-terrestrial (TN-NTN) OFDM system (`PlatformType`,
    `DownlinkSystem`, `ChannelState`).
  - Intra-BS orthogonal subchannel assignment constraint (Eq. (1):
    `IsBinaryAssignment`, `SatisfiesOrthogonal`) and per-subchannel transmit power bound
    (Eq. (2): `SatisfiesSubchannelPower`).
  - Inter-BS co-channel interference power $g_{k,n,f}$ (`interBSInterference`), subchannel SINR
    (`subchannelSINR`), and Shannon achievable rate $R_{k,n,f}$ (Eq. (3):
    `achievableRate`).
  - Conventional sum-rate maximization problem (Problem (P1):
    `userTotalRate`, `systemSumRate`, `SatisfiesQoS`, `SatisfiesTotalPower`, `IsFeasibleP1`,
    `IsOptimalP1`) subject to user QoS constraints (Eq. (4)) and per-BS total
    power limits (Eq. (5)).
- **Sections III-A, III-B (line 228), III-C, III-E — SRB Decomposition, Exact Action Spaces, Power
  Allocation, and Claim 1 (`Decomposition.lean`)**:
  - Subset Resource Block (SRB) partition (Eq. (7):
    `SRBDecomposition`, `SRBDecomposition.groupOf`) with $\bigcup_{m=1}^M \mathcal{F}_{n,m} =
    \mathcal{F}_n$, $\mathcal{F}_{n_1, m_1} \cap \mathcal{F}_{n_2, m_2} = \emptyset$ for
    $m_1 \neq m_2$, and equal SRB cardinality.
  - Intra-BS agent sets $\mathcal{M}_n$ (`bsAgentSet`), cross-BS interference agent groups
    $\mathcal{G}_m$ (`groupAgentSet`), exact action spaces (`LocalSRBAction`, `GroupSRBAction`,
    `DecomposedSRBAction`, `GlobalAction`), canonical bijection
    `decomposedSRBActionEquivGlobalAction`, exact cardinality formulas, and action-space
    dimensionality reduction by $K^{\frac{N(M-1)F}{M}}$ (`actionSpace_reduction_factor`,
    `card_globalAction_eq_card_groupSRBAction_mul`).
  - Equal-per-SRB uniform active-subchannel transmit power allocation (`srbAssign`,
    `activeSubchannels`, `activeCount`, zero-guarded `srbPower`, `inducedAssign`, `inducedPower`),
    automatic satisfaction of constraints (1), (2), and (5) (`satisfiesOrthogonal_inducedAssign`,
    `satisfiesSubchannelPower_inducedPower`, `satisfiesTotalPower_inducedPower`), and discrete
    power levels $\{p_{\max}/(c M) \mid 1 \le c \le |\mathcal{F}_{n,m}|\}$
    (`inducedPower_mem_discreteLevels`).
  - Global reward $r(s_t, a_t)$ (Eq. (9): `globalReward`), group-$m$ reward
    $\bar{r}_m(s_t, \bar{a}_{t,m})$ (Eq. (10): `groupReward`, `onlyGroupReward`), and **Claim 1**
    (`groupReward_eq_onlyGroupReward`, `claim1_reward_invariant`, `claim1_reward_invariant_pmf`,
    `claim1_reward_decomposition`) verifying Assumptions 1 and 2 both pointwise and in expectation
    over arbitrary `PMF` distributions of other groups' actions.
  - Preceding-agent accumulated data-rate observation $\Psi_{n,m,k}$ (`accumulatedRateObs`),
    truncated QoS violation cost $c_k(s_t, \bar{a}_t)$ (Eq. (11):
    `qosCost`, `qosCost_nonneg`, `qosCost_eq_zero_iff`, `isFeasibleP1_induced_iff_qosCost_eq_zero`),
    and dynamic active-user metadata $\psi_{t,n,k}$ (`userPresenceMetadata`,
    `sum_userPresenceMetadata_le_card_users`).
- **Section III-D — Occupancy Measures, Proposition 1, and Lagrangian Constraint Handling
  (`OccupancyAndLagrangian.lean`)**:
  - Finite-step state distributions (`stateDistAt`) bridged to `ProbabilityTheory.stateOccupancy`,
    `ProbabilityTheory.discountedStateDist`, `ProbabilityTheory.policyOccupancyFlow`, and
    `ProbabilityTheory.randPolicyValue`, with `discountedOccupancyPMF`.
  - **Proposition 1** (Eq. (12):
    `proposition1_discounted_to_avg`, `mul_discountedExpect_eq_occupancyExpect`).
  - Equivalence of average cost constraint (13) and discounted cost constraint (14)
    (`avgCostConstraint_iff_discountedCostConstraint`) and sufficiency for stepwise QoS
    constraint (8) at all reachable state-action pairs (`stepwise_qos_of_avgCost_le_zero`).
  - Lagrangian objective (15) and shaped-reward equivalence (16) (`lagrangianObj`,
    `penalizedReward`, `lagrangianObj_eq_discountedExpect_penalizedReward`), weak duality
    (`discountedExpect_le_lagrangianObj_of_feasible`), penalty feasibility bound
    (`occupancyExpect_cost_le_of_lagrangian_max`), and exact dual partial derivative and
    subgradient update monotonicity (Eqs. (17)–(18): `hasDerivAt_lagrangianObj_lambda`,
    `dualMultiplierUpdate`, `le_dualMultiplierUpdate`).
- **Sections II-B, III-A (Fig. 2), III-B — Sequential & BS-Factored Policies, Lemmas 1–2, and
  Theorem 1 (`OptimalityPreservation.lean`)**:
  - Sequential group policies (`SeqGroupPolicy`, `prefixJointPMF`, `composedJointPolicy`,
    `marginalGroupPolicy`) and BS-factored policies (`BSAction`, `BSFactoredRL1Policy`,
    `LocalSeqAgentPolicy`, `bsFactoredJointPolicy`, `factoredGroupPolicy`,
    `composedJointPolicy_factoredGroupPolicy_eq_bsFactored`).
  - **Assumption 2** (`SatisfiesRewardDecomposition`), general-kernel and exogenous **Lemma 1**
    (`lemma1_obj_decomposition_general`, `lemma1_obj_decomposition`), **Lemma 2** (proved via
    `ProbabilityTheory.bellman_strong_lp_duality`: `rl2OptimalValue`,
    `rl2OptimalValue_eq_tsum_max`, `lemma2_invariant_optimal_value`,
    `lemma2_optimal_value_unique_across_prefixes`), and **Theorem 1 (Optimality preservation)**
    across sequential, BS-factored, and all stationary joint policies
    (`theorem1_optimality_preservation`, `theorem1_optimality_preservation_all_policies`,
    `theorem1_optimality_preservation_bsFactored`,
    `theorem1_optimality_preservation_bsFactored_all_policies`,
    `theorem1_constrained_of_feasible`).
- **Sections III-B, III-C1, IV — End-to-End TN-NTN Specializations, Counterexamples, and
  Benchmark Witness (`EndToEndWitness.lean`)**:
  - Exogenous per-step maximization equivalence (`Mainfile.tex:237`:
    `isOptimalRL1All_pure_of_forall_max`, `forall_reward_le_of_isOptimalRL1All`).
  - End-to-end TN-NTN specializations (`tnNtn_lemma1_obj_decomposition`,
    `tnNtn_theorem1_optimality_preservation`,
    `tnNtn_theorem1_optimality_preservation_all_policies`,
    `tnNtn_theorem1_optimality_preservation_bsFactored`,
    `tnNtn_stepwise_isFeasibleP1_of_avgCost_le_zero`).
  - Concrete counterexamples to literal Lemma 2 and Theorem 1 under general action-dependent
    transition kernels (`counterexample_lemma2_action_dependent_kernel`,
    `counterexample_theorem1_action_dependent_kernel`).
  - Multi-state coexisting TBS + NTBS multi-SRB benchmark instantiation and joint non-vacuity
    witness (`benchmarkTNNTNSystem`, `benchmarkSRBDecomposition`, `benchmarkChannelState`,
    `benchmarkDecomposedAction`, `benchmarkEnvKernel`, `exists_coexisting_tn_ntn_witness`).
- **Sections II-B, III-A, III-B, III-D — General Measurable & Continuous Channel-State Extension
  (`ContinuousStateMDP.lean`)**:
  - Canonical Borel measurable structure on continuous complex channel states (`channelStateEquiv`,
    `instMeasurableSpaceChannelState`, `measurable_achievableRate_channelState`,
    `measurable_globalReward_channelState`, `measurable_onlyGroupReward_channelState`,
    `measurable_qosCost_channelState`).
  - General measurable-state occupancy, **Proposition 1**, and Lagrangian equivalence without
    `[Fintype S]` (`measDiscountedOccupancy`, `measProposition1_discounted_to_avg`,
    `measProposition1_lintegral`, `measAvgCostConstraint_iff_discountedCostConstraint`,
    `measLagrangianObj_eq_discountedExpect_penalizedReward`,
    `measStepwise_ae_qos_of_avgCost_le_zero`).
  - General measurable-state **Lemma 1**, **Lemma 2**, and **Theorem 1**
    (`measLemma1_obj_decomposition_general`, `measLemma1_obj_decomposition`,
    `measLemma2_invariant_optimal_value`, `measLemma2_optimal_value_unique_across_prefixes`,
    `measTheorem1_optimality_preservation`, `measTheorem1_optimality_preservation_all_policies`,
    `measTheorem1_optimality_preservation_bsFactored`, `measTheorem1_constrained_of_feasible`).
- **Sections III-B, III-C1 — Continuous `ChannelState` Specializations, Atomless Witness, and
  Coupled-Constraint Counterexample (`ContinuousChannelWitness.lean`)**:
  - Direct specializations of Lemma 1 and Theorem 1 to `S = ChannelState BS User Subchannel`
    (`channelState_tnNtn_lemma1_obj_decomposition`,
    `channelState_tnNtn_theorem1_optimality_preservation`,
    `channelState_tnNtn_theorem1_optimality_preservation_all_policies`,
    `channelState_tnNtn_theorem1_optimality_preservation_bsFactored`).
  - Atomless continuous CSI probability witness (`continuousChannelMeasure`, `continuousEnvKernel`,
    `exists_continuous_channelState_tn_ntn_witness`).
  - Coupled stepwise constraint counterexample to constrained Lemma 2 and Theorem 1 under exogenous
    transitions (`coupledExoKernel`, `coupledGroupReward`, `coupledGlobalReward`, `coupledCost`,
    `counterexample_constrained_lemma2_theorem1_exogenous`).

Section IV presents empirical Multi-Agent PPO (MAPPO) and Independent
PPO (IPPO) simulation curves; its multi-BS coexisting TBS/NTBS multi-SRB architecture is
instantiated in `benchmarkTNNTNSystem` and `exists_coexisting_tn_ntn_witness`.

## Section-to-Module Mapping

| Paper Section / Result | Lean Module | Main Declarations |
|:--- |:--- |:--- |
| Section II, Eqs. (1)–(5), Problem (P1) | `Papers/arxiv_2601_13883/SystemModel.lean` | `DownlinkSystem`, `ChannelState`, `SatisfiesOrthogonal`, `SatisfiesSubchannelPower`, `interBSInterference`, `achievableRate`, `systemSumRate`, `SatisfiesQoS`, `SatisfiesTotalPower`, `IsFeasibleP1`, `IsOptimalP1` |
| Sections III-A, III-B (line 228), III-C, III-E, Eqs. (7), (9)–(11), Claim 1 | `Papers/arxiv_2601_13883/Decomposition.lean` | `SRBDecomposition`, `LocalSRBAction`, `GroupSRBAction`, `DecomposedSRBAction`, `GlobalAction`, `decomposedSRBActionEquivGlobalAction`, `actionSpace_reduction_factor`, `card_globalAction_eq_card_groupSRBAction_mul`, `srbPower`, `inducedAssign`, `inducedPower`, `globalReward`, `groupReward`, `onlyGroupReward`, `claim1_reward_invariant`, `claim1_reward_invariant_pmf`, `claim1_reward_decomposition`, `accumulatedRateObs`, `qosCost`, `userPresenceMetadata` |
| Section III-D, Proposition 1, Eqs. (12)–(18) | `Papers/arxiv_2601_13883/OccupancyAndLagrangian.lean` | `stateDistAt`, `discountedOccupancyPMF`, `proposition1_discounted_to_avg`, `avgCostConstraint_iff_discountedCostConstraint`, `stepwise_qos_of_avgCost_le_zero`, `lagrangianObj`, `penalizedReward`, `lagrangianObj_eq_discountedExpect_penalizedReward`, `discountedExpect_le_lagrangianObj_of_feasible`, `hasDerivAt_lagrangianObj_lambda`, `dualMultiplierUpdate`, `le_dualMultiplierUpdate`, `occupancyExpect_cost_le_of_lagrangian_max` |
| Sections II-B, III-A (Fig. 2), III-B, Assumptions 1–2, Lemma 1, Lemma 2, Theorem 1 | `Papers/arxiv_2601_13883/OptimalityPreservation.lean` | `SeqGroupPolicy`, `prefixJointPMF`, `composedJointPolicy`, `BSFactoredRL1Policy`, `LocalSeqAgentPolicy`, `bsFactoredJointPolicy`, `factoredGroupPolicy`, `composedJointPolicy_factoredGroupPolicy_eq_bsFactored`, `SatisfiesRewardDecomposition`, `lemma1_obj_decomposition_general`, `lemma1_obj_decomposition`, `rl2OptimalValue`, `lemma2_invariant_optimal_value`, `lemma2_optimal_value_unique_across_prefixes`, `theorem1_optimality_preservation`, `theorem1_optimality_preservation_all_policies`, `theorem1_optimality_preservation_bsFactored`, `theorem1_optimality_preservation_bsFactored_all_policies`, `theorem1_constrained_of_feasible` |
| Sections III-B (formalization note), III-C1 (`Mainfile.tex:237`), IV (benchmark witness) | `Papers/arxiv_2601_13883/EndToEndWitness.lean` | `isOptimalRL1All_pure_of_forall_max`, `forall_reward_le_of_isOptimalRL1All`, `tnNtn_lemma1_obj_decomposition`, `tnNtn_theorem1_optimality_preservation`, `tnNtn_theorem1_optimality_preservation_all_policies`, `tnNtn_theorem1_optimality_preservation_bsFactored`, `tnNtn_stepwise_isFeasibleP1_of_avgCost_le_zero`, `counterexample_lemma2_action_dependent_kernel`, `counterexample_theorem1_action_dependent_kernel`, `benchmarkTNNTNSystem`, `benchmarkSRBDecomposition`, `exists_coexisting_tn_ntn_witness` |
| Sections II-B, III-A, III-B, III-D (general measurable / continuous channel states) | `Papers/arxiv_2601_13883/ContinuousStateMDP.lean` | `channelStateEquiv`, `instMeasurableSpaceChannelState`, `measurable_achievableRate_channelState`, `measurable_globalReward_channelState`, `measurable_onlyGroupReward_channelState`, `measurable_qosCost_channelState`, `measDiscountedOccupancy`, `measProposition1_discounted_to_avg`, `measProposition1_lintegral`, `measAvgCostConstraint_iff_discountedCostConstraint`, `measLagrangianObj_eq_discountedExpect_penalizedReward`, `measStepwise_ae_qos_of_avgCost_le_zero`, `measLemma1_obj_decomposition_general`, `measLemma1_obj_decomposition`, `measLemma2_invariant_optimal_value`, `measLemma2_optimal_value_unique_across_prefixes`, `measTheorem1_optimality_preservation`, `measTheorem1_optimality_preservation_all_policies`, `measTheorem1_optimality_preservation_bsFactored`, `measTheorem1_constrained_of_feasible` |
| Sections III-B, III-C1 (continuous `ChannelState` witness & coupled-constraint counterexample) | `Papers/arxiv_2601_13883/ContinuousChannelWitness.lean` | `channelState_tnNtn_lemma1_obj_decomposition`, `channelState_tnNtn_theorem1_optimality_preservation`, `channelState_tnNtn_theorem1_optimality_preservation_all_policies`, `channelState_tnNtn_theorem1_optimality_preservation_bsFactored`, `continuousChannelMeasure`, `continuousEnvKernel`, `exists_continuous_channelState_tn_ntn_witness`, `coupledExoKernel`, `coupledGroupReward`, `coupledGlobalReward`, `coupledCost`, `counterexample_constrained_lemma2_theorem1_exogenous` |
