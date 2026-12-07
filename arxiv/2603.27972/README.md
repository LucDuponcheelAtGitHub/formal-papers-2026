# Formalization of `arXiv:2603.27972`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formal verification in Lean 4 (`v4.36.0`, `module` system) of the analytical queueing game,
nonlinear opinion dynamics, and Markov chain hitting-time results from Gaspard and Leonard (2026).

## Formalization Notes

The notes below record mathematical discrepancies encountered when formalizing the compiled source
preprint (`conference_101719.tex`, `arXiv:2603.27972`), together
with compiling Lean counterexamples on the canonical definitions and sharp amended statements.

### 1. Proposition 1: Strictly Increasing Costs Required for the Forward Direction

- **Source location**: Section 3 (`conference_101719.tex`, lines 146–161), Definition 1 and Proposition 1.
- **Note**: Definition 1 assumes only that the resource cost functions $c_A, c_B$ are
  nondecreasing (`Monotone`), and Proposition 1 states without extra hypotheses that when $c_A = c_B
  = c$, a configuration $(n_A, n_B)$ is a Nash equilibrium if and only if $|n_A - n_B| \le 1$.
  In the proof, the forward implication invokes the strict inequality $c(n_A) > c(n_B + 1)$ to show
  that an agent in queue $A$ strictly lowers its cost when switching, which requires $c$ to be
  strictly increasing rather than merely nondecreasing (e.g., if $c$ is constant or has flat
  plateaus, unbalanced configurations are also Nash equilibria).
- **Lean counterexample**: `Papers.arxiv_2603_27972.prop1_monotone_counterexample` in
  [CongestionGame.lean](Papers/arxiv_2603_27972/CongestionGame.lean) exhibits $N = 2$ agents both choosing queue $A$ under
  the constant cost $c(n) = 0$ (which is `Monotone c`), satisfying $|n_A - n_B| = 2 > 1$ while
  remaining a pure-strategy Nash equilibrium.
- **Formalized statement**: `isQueueNashEquilibrium_of_abs_choiceImbalance_le_one` proves the backward
  implication for arbitrary `Monotone c`, and `isQueueNashEquilibrium_iff_abs_choiceImbalance_le_one`
  proves the full equivalence under `StrictMono c`.

### 2. Lemma 1: Waiting-Pool Restriction ($n_W = 0$) and Negative Basal Attention ($|u_{0_i}|$)

- **Source location**: Section 4 (`conference_101719.tex`, lines 178–207), definition of $b_\#$ and
  Lemma 1.
- **Discrepancies**:
  1. The preprint sets $b_\# := \min_{\mathcal{X} \notin \mathcal{N}} \{b_k\} = 2$ and quantifies
     Lemma 1 over arbitrary $\mathcal{X}_k \notin \mathcal{N}$. However, whenever $n_W > 0$, a state
     lies outside $\mathcal{N}$ even if $n_A = n_B$ (for example $\boldsymbol{\ell} = (W, W)$), in
     which case $b_k = \Delta Q = 0$, $\sigma_k = -\operatorname{sgn}(0) = 0$, and $\eta_i = 0 < \overline{m}$.
     Moreover, in the signed minimum formula $\{b_k\}$ can take negative values (down to $-N$), so
     $b_\# = 2$ is the minimum of $|b_k|$ outside $\mathcal{N}$ specifically restricted to the
     post-clearing regime $n_W = 0$.
  2. Section 2 permits $u_{0_i} \in \mathbb{R}$, while Lemma 1 bounds $|u_i z_i| \le u_{0_i} + K$,
     which fails when $u_{0_i} < 0$ because $|u_{0_i} + K z_i^2|$ can exceed $u_{0_i} + K$.
- **Lean counterexamples**:
  - `Papers.arxiv_2603_27972.lemma1_waitpool_counterexample` in
    [OpinionDynamics.lean](Papers/arxiv_2603_27972/OpinionDynamics.lean) exhibits $N = 2$ agents in state $\boldsymbol{\ell}
    = (W, W) \notin \mathcal{N}$ satisfying every parameter inequality for $\overline{m} = 1$, yet
    $\eta_0 = 0 < 1$.
  - `Papers.arxiv_2603_27972.lemma1_neg_basalAttn_counterexample` exhibits $N = 2$ agents with
    $n_W = 0$, $\boldsymbol{\ell} = (A, A) \notin \mathcal{N}$, $u_{0_i} = -10$, $\omega_i = 1$,
    $\gamma_i = 1$, and $\overline{m} = 1$, satisfying $2\gamma_i = 2 \ge -9 = \omega_i(u_{0_i} + K) +
    \overline{m}$, yet at $\boldsymbol{z} = (-1, -1)$ we have $\eta_0 = -8 < 1$.
- **Amended statements**:
  - `two_le_abs_queueImbalance_of_countW_eq_zero_not_inNashBand` and
    `exists_abs_queueImbalance_eq_two` in [CongestionGame.lean](Papers/arxiv_2603_27972/CongestionGame.lean) verify
    $\min_{n_W = 0, \mathcal{X} \notin \mathcal{N}} |\Delta Q| = 2$.
  - `cheaperQueueInput_ge_of_countW_eq_zero` (with `0 ≤ p.basalAttn i` and `countW ℓ = 0`) and
    `cheaperQueueInput_ge_of_abs_basalAttn` (with `|p.basalAttn i|` and `countW ℓ = 0`) in
    [OpinionDynamics.lean](Papers/arxiv_2603_27972/OpinionDynamics.lean) prove the sharp bounds.

### 3. Lemma 2: Waiting-Pool Restriction ($n_W = 0$)

- **Source location**: Section 4 (`conference_101719.tex`, lines 209–239), Lemma 2.
- **Note**: Lemma 2 inherits Lemma 1's assumption and states $\sigma_k z_i^{k+1} \ge \beta$ and
  $|z_i^{k+1}| \ge \beta > 0$ for all $i$ without explicitly restricting to $n_W^k = 0$ (and assuming
  Lemma 1 holds for all $\mathcal{X}_k \notin \mathcal{N}$). When $n_W^k > 0$ with $n_A = n_B$, the
  environmental input $b_k = 0$ vanishes; starting from $\boldsymbol{z}_0 = \boldsymbol{0}$, the
  unique ODE trajectory stays at $\boldsymbol{z}(t) \equiv \boldsymbol{0}$, violating $|z_i^{k+1}| \ge
  \beta > 0$. (In the proof of Theorem 1, Lemma 2 is only invoked for $k \ge \tau_W$, where $n_W^k = 0$
  holds.)
- **Lean counterexample**: `Papers.arxiv_2603_27972.lemma2_waitpool_counterexample` in
  [OpinionDynamics.lean](Papers/arxiv_2603_27972/OpinionDynamics.lean) exhibits $N = 2$ agents in $\boldsymbol{\ell} =
  (W, W) \notin \mathcal{N}$ with $\boldsymbol{z}_0 = \boldsymbol{0}$ satisfying all parameter and
  decision-interval inequalities of Lemmas 1–2 for $\overline{m} = 1$, while the exact `nodFlow`
  remains $\boldsymbol{0}$ and $|z_0(\Delta t_D)| = 0 < \beta$.
- **Formalized statement**: `alignedOpinion_ge_opinionLowerBound` and `opinion_abs_ge_uniformLowerBound`
  in [OpinionDynamics.lean](Papers/arxiv_2603_27972/OpinionDynamics.lean) establish the sharp bounds under $n_W = 0$ and
  `|p.basalAttn i|` (and are invoked solely after $\tau_W$ in [FiniteHitting.lean](Papers/arxiv_2603_27972/FiniteHitting.lean)
  and [Theorem1.lean](Papers/arxiv_2603_27972/Theorem1.lean)).

### 4. Section 2, Lemma 2, Theorem 1: Invariant-Box Condition for $[-1, 1]^N$ Invariance

- **Source location**: Section 2 (`conference_101719.tex`, lines 91, 105, 136) and Section 4
  (`conference_101719.tex`, lines 209–249), specifying $\lambda_i \in \mathbb{R}_{0,+}$ ($\lambda_i > 0$
  in Lemma 2 where $1/\lambda_i$ appears) while assuming opinion trajectories remain in
  $[-1, 1]^N$ and defining the Markov chain state space $\mathcal{S} = [-1, 1]^N \times \{0, \pm 1\}^N$.
- **Note**: Because the NOD ODE Eq. (1) has driving term $\tanh(\cdot) \in (-1, 1)$, $[-1, 1]^N$ is
  forward invariant across arbitrary parameters and initial states in $[-1, 1]^N$ only when
  $\lambda_i \ge 1$ (for $0 < \lambda_i < 1$, solutions starting at $z_i^0 = -1$ can exit $[-1, 1]$
  unless the input magnitude satisfies the boundary condition $\tanh(\text{input}) \le \lambda_i$).
  The exact necessary and sufficient condition on $[-1, 1]^N$ is `IsBoxInvariantFor p b`, which is
  implied both by $\lambda_i \ge 1$ (`isBoxInvariantFor_of_one_le_damping`) and by the small-input
  condition $\tanh(\max_{[-1, 1]^N} |\text{input}_i|) \le \lambda_i$ for $0 < \lambda_i < 1$
  (`isBoxInvariantFor_of_tanh_maxInput_le`).
- **Lean counterexample**: `Papers.arxiv_2603_27972.damping_lt_one_counterexample` in
  [OpinionDynamics.lean](Papers/arxiv_2603_27972/OpinionDynamics.lean) exhibits $N = 2$ agents with $\lambda_i = 1/2 > 0$,
  $\omega_i = K = \alpha_i = 0$, $\gamma_i = 1$, $\boldsymbol{\ell} = (A, A) \notin \mathcal{N}$,
  and $\boldsymbol{z}_0 = (-1, -1)$ for which the exact unclamped ODE flow leaves $[-1, 1]^2$ at
  positive time $t > 0$ (`1 < |nodFlow p b z₀ t 0|`).
- **Amended statements**: Flow invariance (`abs_nodFlow_le_one`, `hasDerivAt_nodFlow_coord`,
  `isBoxInvariantFor_iff_abs_nodFlow_le_one`), Markov-chain box invariance
  (`abqmKernel_opinionBox_eq_one`, `markovChainLaw_ae_mem_opinionBox`), Lemma 2
  (`alignedOpinion_ge_opinionLowerBound`, `opinion_abs_ge_uniformLowerBound`), and Theorem 1
  (`supermartingale_waitPoolDriftProcess`, `lintegral_waitPoolClearTime_le`,
  `abqmKernel_inNashBand_ge`, `prob_nashPostWaitTime_gt_le`, `lintegral_nashPostWaitTime_le`,
  `finite_expected_nash_hitting_time`) take `(hlam : ∀ i, 0 < p.damping i)` and the sharp
  `IsBoxInvariantFor` predicate, accommodating both $\lambda_i \ge 1$
  (`theorem1_n2_intended_domain_witness`) and $0 < \lambda_i < 1$
  (`theorem1_n2_small_damping_witness`).

### 5. Section 2 vs. Sections 3–5: Explicit Numerical Integration, Incomplete Information, and Service Rates

- **Source location**: Section 2 (`conference_101719.tex`, lines 89–145) vs. Sections 3–5
  (`conference_101719.tex`, lines 146–378).
- **Note**: Section 2 introduces the general ABQM framework with possibly nonzero queue service
  rates $\mu_A, \mu_B$, agent-specific environmental observations `envObs`, incomplete opinion
  estimates $\hat{\boldsymbol{z}}$, and a time-explicit numerical integration scheme over each
  decision interval (`conference_101719.tex`, line 136), whereas the analytical theorems in
  Sections 3–4 analyze the zero-service complete-information exact-ODE regime ($\mu_A = \mu_B = 0$,
  $\hat{\boldsymbol{z}} = \boldsymbol{z}$, $b_k = \Delta Q_k$, and `nodFlow`).
- **Structural scope ($\mu_A = \mu_B = 0$)**: Section 2 fixes the Markov chain state space to
  $\mathcal{S} = [-1, 1]^N \times \{0, \pm 1\}^N$ with no exited/served queue state and no
  intra-interval transition probability law for nonzero $\mu_A, \mu_B$, so the queue-transition
  kernel is mathematically specified on $\mathcal{S}$ only in the $\mu_A = \mu_B = 0$ regime.
- **Formalized generalizations**: [ABQMMarkovChain.lean](Papers/arxiv_2603_27972/ABQMMarkovChain.lean)
  defines the incomplete-information vector field `nodGeneralVectorField`, the `m`-step
  time-explicit forward Euler scheme `nodEulerStep`/`nodEulerIter`, and parameterized Markov
  kernels `abqmKernelOf` / `abqmEulerKernel` (with general `IsMarkovKernel` instances and wait-pool
  drift identities `abqmKernelOf_countW_nonincreasing`, `integral_abqmKernelOf_snd`,
  `integral_abqmKernelOf_countW_sub`), specializing cleanly to `abqmKernel` under
  `abqmNextOpinion` in Sections 3–4.

## Source & Attribution

- **Title**: *A Framework for Exploring Social Interactions in Multiagent Decision-Making for Two-Queue Systems*
- **Author(s)**: Mallory E. Gaspard, Naomi Ehrich Leonard
- **Copyright**: Copyright © 2026 Mallory E. Gaspard, Naomi Ehrich Leonard (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2603.27972 (`arXiv:2603.27972v1`); arXiv math.OC (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied. All formalized theorems compile `sorry`-free under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Scope

- **Model regime**: Formalizes the discrete-time Agent-Based Queueing Model (ABQM) Markov chain
  over $\mathcal{S} = [-1, 1]^N \times \{W, A, B\}^N$ both for general explicit Euler /
  incomplete-information opinion updates (`abqmKernelOf`, `abqmEulerKernel`) and in the analytical
  zero-service complete-information exact-ODE regime of Sections 3–4 ($\mu_A = \mu_B = 0$,
  $\hat{z}_j = z_j$, $b_k = \Delta Q_k = n_A - n_B$, `abqmKernel`).
- **Standing assumptions and sharpened hypotheses**: Standing assumptions from Sections 2–4
  ($\lambda_i > 0$ with `IsBoxInvariantFor`, $\omega_i, K, \alpha_i, \gamma_i \ge 0$, $N \ge 1$) and
  sharpened conditions (`StrictMono c` in Proposition 1, $n_W = 0$ and $|u_{0_i}|$ in Lemmas 1–2)
  are stated explicitly in theorem signatures. All discrepancies and scope boundaries are
  documented with compiling Lean counterexamples and sharp amended forms in `## Formalization Notes`.
- **Section 5 (Numerical Experiments)**: Analytical threshold formulas from Section 5 ($K^* = \lambda^3 /
  (3\omega) = 1/3$, $u^*_{0_i} = (\lambda - \alpha\overline{\sigma}(\boldsymbol{A}_-)) / \omega
  = 1$, and nonpositivity of eigenvalues of $\boldsymbol{A}_- = -\mathbf{1}\mathbf{1}^T$) are
  formally proved; Monte Carlo RK-45 numerical simulations, tables, and trajectory plots are
  empirical experiments outside the formal proof scope.

## Section-to-Module Mapping

| Source section / item | Lean module | Main declarations |
|:--- |:--- |:--- |
| Sec. 2 (physical states) | [CongestionGame.lean](Papers/arxiv_2603_27972/CongestionGame.lean) | `QueueLoc`, `countW`, `countA`, `countB` |
| Sec. 3, Def. 1 & Prop. 1 | [CongestionGame.lean](Papers/arxiv_2603_27972/CongestionGame.lean) | `TwoQueueChoice`, `queuePlayerCost`, `IsQueueNashEquilibrium`, `rosenthalPotential`, `isExactPotential_rosenthalPotential`, `exists_isQueueNashEquilibrium`, `isQueueNashEquilibrium_of_abs_choiceImbalance_le_one`, `isQueueNashEquilibrium_iff_abs_choiceImbalance_le_one`, `prop1_monotone_counterexample` |
| Sec. 4, Def. 2 (Nash band $\mathcal{N}$, $b_\#$) | [CongestionGame.lean](Papers/arxiv_2603_27972/CongestionGame.lean) | `queueImbalance`, `nashImbalanceBound`, `inNashBand`, `two_le_abs_queueImbalance_of_countW_eq_zero_not_inNashBand`, `exists_abs_queueImbalance_eq_two`, `inNashBand_iff_isQueueNashEquilibrium` |
| Sec. 2 (Eq. (1)) & Sec. 5 critical thresholds | [OpinionDynamics.lean](Papers/arxiv_2603_27972/OpinionDynamics.lean) | `matrixLinftyNorm`, `NODParams`, `nodInput`, `nodVectorField`, `nodFlow`, `IsBoxInvariantFor`, `isBoxInvariantFor_of_one_le_damping`, `isBoxInvariantFor_of_abs_tanh_le`, `isBoxInvariantFor_of_tanh_maxInput_le`, `abs_nodFlow_le_one`, `hasDerivAt_nodFlow_coord`, `criticalBasalAttn`, `criticalAttnGain`, `coopMatrix`, `antiCoopMatrix`, `antiCoopMatrix_eigenvalue_le_zero`, `section5_critical_values` |
| Sec. 4, Lemma 1 (input sign alignment) | [OpinionDynamics.lean](Papers/arxiv_2603_27972/OpinionDynamics.lean) | `cheaperQueueDirection`, `alignedInput`, `cheaperQueueInput_ge_of_abs_basalAttn`, `cheaperQueueInput_ge_of_countW_eq_zero`, `lemma1_waitpool_counterexample`, `lemma1_neg_basalAttn_counterexample` |
| Sec. 4, Lemma 2 (uniform magnitude bound) | [OpinionDynamics.lean](Papers/arxiv_2603_27972/OpinionDynamics.lean) | `opinionLowerBound`, `uniformOpinionLowerBound`, `opinionLowerBound_pos_of_dt_gt`, `alignedOpinion_ge_opinionLowerBound`, `opinion_abs_ge_uniformLowerBound`, `lemma2_waitpool_counterexample`, `damping_lt_one_counterexample` |
| Sec. 2 (ABQM Markov chain & explicit Euler scheme) | [ABQMMarkovChain.lean](Papers/arxiv_2603_27972/ABQMMarkovChain.lean) | `ABQMState`, `abqmOpinionBox`, `nodGeneralVectorField`, `nodEulerStep`, `nodEulerIter`, `abqmKernelOf`, `abqmEulerKernel`, `abqmNextOpinion`, `abqmAgentWeight`, `abqmTransitionProb`, `abqmKernel`, `abqmChainLaw`, `markovChainLaw_ae_mem_opinionBox`, `abqmKernel_countW_nonincreasing`, `integral_abqmKernel_countW_sub` |
| Sec. 4, Thm. 1, Parts 1–2 | [FiniteHitting.lean](Papers/arxiv_2603_27972/FiniteHitting.lean) | `waitPoolClearTime`, `nashHitTime`, `nashHitMinProb`, `waitPoolDriftProcess`, `supermartingale_waitPoolDriftProcess`, `lintegral_waitPoolClearTime_le`, `abqmKernel_inNashBand_ge` |
| Sec. 4, Thm. 1, Part 3 & $N=2$ witnesses | [Theorem1.lean](Papers/arxiv_2603_27972/Theorem1.lean) | `prob_nashPostWaitTime_gt_le`, `lintegral_nashPostWaitTime_le`, `finite_expected_nash_hitting_time`, `theorem1_n2_intended_domain_witness`, `theorem1_n2_small_damping_witness` |
