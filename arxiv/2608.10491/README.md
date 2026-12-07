# Opinion Dynamics with Memory Loss and Communication Delays (`arXiv:2608.10491`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the binary opinion-dynamics model with pairwise finitely recent,
time-homogeneous memory sets, delayed belief recursions, finite-order Markov chain analysis,
and persistent bot influence from `arXiv:2608.10491`, proved entirely under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

The notes below record localized mathematical discrepancies observed while formalizing the compiled
LaTeX source `main.tex` (`arXiv:2608.10491`). Each entry cites the
exact compiled location, gives a compiling counterexample on genuine model objects satisfying all
standing assumptions of the preprint (in `Simulations.lean`), and notes the corresponding repaired
statement proved in the formalization.

---

### 1. Memory-Depth Upper Bound and Lag-1 Shift in the Companion Recursion

- **Location**: Section 4, `main.tex` lines 430–463.
- **Discrepancy (a) — memory depth bound $L < T$**: Line 438 states that $L < T$ follows from the
  definition of memory depth $L$. However, for a time-homogeneous memory schedule with
  $1 \le k_{ji}^{(1)} < \dots < k_{ji}^{(M)} \le T$ (line 393), the sharpest bound is $L \le T$,
  and equality $L = T$ occurs whenever $M = T$ — including the preprint's own canonical example
  $\mathcal{M}^{(t, M)} = \{t - 1, \dots, t - M\}$ at $T = M$ (line 393).
- **Discrepancy (b) — lag-1 shift and pre-activation boundary $t = T + 1$**:
  In `\label{eqn:P_eqn}` (line 436), the belief $P_i(t)$ depends on $P_j(t - 1 - n)$ for
  $n \in \{k_{ji}^{(1)}, \dots, k_{ji}^{(M)}\} \subseteq \{1, \dots, L\}$, i.e., on lags
  $2, \dots, L + 1$ (from $P(t - 2)$ through $P(t - 1 - L)$). By contrast, `\label{eqn:X}`
  (line 440) forms an $NL$-dimensional state vector $\widetilde{P}_t^{(L)} = (P(t), \dots, P(t - L + 1))^\top$
  whose top block row in $J_N^{(L)}$ multiplies $S_N \circ \mathbf{M}_N^{(n)}$
  by $P(t - n)$ rather than $P(t - 1 - n)$. In addition, evaluating $X_{ij, t-1}$ post-activation
  requires $t - 1 > T$, i.e., $t \ge T + 2$ rather than $t > T$ (at $t = T + 1$, $\mathcal{M}_{ji}^{(T)}$
  is still in the pre-activation regime $\{1, \dots, T - 1\}$).
- **Counterexamples**:
  - `Papers.arxiv_2608_10491.erratum_memoryDepth_eq_activationTime` (`Simulations.lean`):
    `standardMemorySchedule 2 2 2` satisfies `IsFinitelyRecent` with $T = M = L = 2$, refuting
    $L < T$.
  - `Papers.arxiv_2608_10491.erratum_literalCompanion_mismatch` (`Simulations.lean`): for
    $N = 1$, $T = M = L = 1$, $S_1 = [1]$, $X_0 = 1/2$, $c_1 = 1/4$, $c_2 = 1/2$, the exact
    beliefs satisfy $P(1) = 1/2$, $P(2) = 1/4$, and $P(3) = 1/2$, whereas the literal $L$-block
    recursion `\label{eqn:X}` predicts $c_2 P(2) + c_1 = 3/8 \ne 1/2 = P(3)$.
- **Amended statements**:
  - `IsFinitelyRecent.memoryDepth_le_activationTime` (`Defs.lean`): $L \le T$.
  - `forcedBelief_post` and `beliefBlockVec_recurrence` (`StochasticProcess.lean`): exact delayed
    recursion for $t \ge T + 2$ using the $(L + 1)$-block companion matrix `repairedCompanion`
    with leading zero block $[0, c_{2,M} S_N \circ \mathbf{M}_N^{(1)}, \dots, c_{2,M} S_N \circ \mathbf{M}_N^{(L)}]$.
  - Both the literal $L$-block matrix (`perronRoot_literalCompanion_lt_one`) and the repaired
    $(L + 1)$-block matrix (`perronRoot_repairedCompanion_lt_one`) satisfy $\rho < 1$ and share the
    exact same equilibrium vector.

---

### 2. Swapped Superscripts in the Two-Node Non-Homogeneous Fixed-Point Formula

- **Location**: Section 5, Remark 2,
  `main.tex` lines 705–710.
- **Note**: In the $2 \times 2$ inverse $(I_2 - C_{2,1}^{(2)} \circ S_2)^{-1} \widetilde{c}_{1,1}$,
  the off-diagonal numerators swap the agent superscripts on $c_{2,1}$: line 707 writes
  $c_{2,1}^{(2)} c_{1,1}^{(2)} s_{12}$ instead of $c_{2,1}^{(1)} c_{1,1}^{(2)} s_{12}$, and line 708
  writes $c_{2,1}^{(1)} c_{1,1}^{(1)} s_{21}$ instead of $c_{2,1}^{(2)} c_{1,1}^{(1)} s_{21}$.
- **Counterexample**:
  `Papers.arxiv_2608_10491.erratum_twoNode_nonHomo_swapped_superscripts` (`Simulations.lean`):
  on the connected row-stochastic matrix $S_2 = \frac{1}{2}\mathbf{1}_2 \mathbf{1}_2^\top$ with
  $M = 1$, $c_1 = (1/4, 1/4)$, and $c_2 = (1/4, 1/2)$, the literal formula from line 707 differs
  from the true unique fixed point `nonHomoFixedPt S_mat 1 c₁ c₂ 0`.
- **Amended statements**:
  `nonHomoFixedPt_fin_two_zero`, `nonHomoFixedPt_fin_two_one`,
  `nonHomoFixedPt_fin_two_one_memory_zero`, and `nonHomoFixedPt_fin_two_one_memory_one`
  (`FixedPoint.lean`).

---

### 3. Irreducibility Condition and Marginal Recovery Formula in the Markov Chain Remark

- **Location**: Section 5, Remark 3, `main.tex` lines
  727–736.
- **Discrepancy (a) — strict positivity of $c_{1,M}^{(i)}$ alone does not imply irreducibility**:
  Line 732 states that strictly positive drift factors $c_{1,M}^{(i)} > 0$ make the underlying
  finite-order Markov chain irreducible and aperiodic. However, under `\label{eqn:c_bounds}` with
  $c_{2,M}^{(i)} > 0$, requiring only $c_{1,M}^{(i)} > 0$ still permits the upper boundary
  $c_{1,M}^{(i)} + c_{2,M}^{(i)} M = 1$, at which the all-ones window transitions to itself with
  probability $1$, creating an absorbing state and destroying irreducibility. To rule out boundary
  vanishing of transition probabilities across both signs of $c_{2,M}^{(i)}$ and obtain uniform
  $(L + 1)$-step primitivity, strict interior feasibility
  $0 < c_{1,M}^{(i)} + c_{2,M}^{(i)} K < 1$ for all $K \in \{0, \dots, M\}$ is required.
- **Discrepancy (b) — joint-event vs. single-slot marginal sum (and Markov order)**:
  Line 734 sums $\pi(a_1, \dots, a_L)$ over $\{a_{i, l} = 1, l \in \{1, \dots, L\}\}$. Read
  literally as requiring $a_{i, l} = 1$ across all $L$ time slots simultaneously, this computes
  the joint probability $\mathbb{P}_\Pi(\forall l, Z_{i, l} = 1)$, which is strictly smaller than
  the marginal belief $\widetilde{P}_i^{(*, L)}$ whenever the window has length $\ge 2$ and
  $P_i^{(*)} \in (0, 1)$. (As in Item 1, the exact Markov order of the delay recursion is $L + 1$.)
- **Counterexamples**:
  - `Papers.arxiv_2608_10491.erratum_pos_drift_not_irreducible` (`Simulations.lean`): on a
    2-node connected network with $T = M = 1$, $c_1 = (1/2, 1/2) > 0$, $c_2 = (1/2, 1/2)$, the
    all-ones state is absorbing (`P w_allTrue w_allTrue = 1`), so `¬ P.IsIrreducible`.
  - `Papers.arxiv_2608_10491.erratum_joint_event_lt_marginal` (`Simulations.lean`): for
    $N = 1$, $T = M = 1$ (window length $L + 1 = 2$), $c_1 = 1/4$, $c_2 = 1/2$, the joint
    all-true stationary mass is strictly less than the marginal equilibrium $1/2$.
- **Amended statements**:
  Under strict interior feasibility `IsStrictInterior S.memorySize c₁ c₂`
  ($0 < c_1^{(i)} + c_2^{(i)} K < 1$ for all $K \le M$), `MarkovChain.lean` proves primitivity,
  irreducibility, aperiodicity, existence and uniqueness of a strictly positive stationary
  distribution $\pi$ (`concatTransitionMatrix_isPrimitive`,
  `existsUnique_stationary_concatTransitionMatrix`, `tendsto_windowDist_stationary`), and exact
  single-slot marginal recovery for every fixed slot $l$
  (`stationary_marginal_eq_nonHomoFixedPt`, `tendsto_opinionBelief_eq_stationary_marginal`).

---

### 4. Intermediate Sherman–Morrison Steps and Sign Condition in Example 6.3

- **Location**: Section 6, Example 6.3, `main.tex` lines
  955–1018.
- **Note**: While the final closed-form entry formula `\label{eqn:fixed_pt_i_complete_varying_bots}`
  (line 1007) is exact, intermediate algebraic steps and the sign assumption in its derivation
  contain discrepancies:
  1. `\label{eqn:P_complete_varying_bots}` (line 956) omits the bot-forcing vector
     $+ N \eta_B (\alpha_1, \dots, \alpha_N)^\top$ on the right-hand side.
  2. `\label{eqn:matrix_decom}` (lines 977–984) sets $v = (c_{2,M} M)^{1/2} \mathbf{1}_N$ and
     writes $N I_N + u v^\top$ instead of $N I_N - c_{2,M} M u \mathbf{1}_N^\top$.
  3. The threshold equivalence `\label{eqn:LB_complete_varying_bots_two}` (line 1017) requires
     $c_{2,M} > 0$ (and $M > 0$, $\sum_k \alpha_k > 0$); when $c_{2,M} < 0$ and $\alpha_i = 0$
     with $\sum_{j \ne i} \alpha_j > 0$, the denominator becomes negative and the inequality
     reverses.
  In addition, `\label{eqn:Sherman-Morrison}` (line 993) writes the column vector $N \mathbf{1}_N$
  in place of the matrix inverse $(N I_N)^{-1} = \frac{1}{N} I_N$ (an immediate dimension and
  uninverted-factor mismatch).
- **Counterexample**:
  `Papers.arxiv_2608_10491.erratum_completeVaryingBot_intermediate` (`Simulations.lean`) verifies
  discrepancies (1)–(3) on a 2-node complete symmetric network.
- **Amended statements**:
  `inv_smul_one_sub_completeVaryingBot` (proved via `PaperLib.LinearAlgebra.Matrix.Woodbury`),
  `completeVaryingBot_fixedPt_apply` (recovering line 1007 exactly), and
  `completeVaryingBot_threshold_iff` (`BotExamples.lean`).

---

### 5. Missing Directed Bot-Reachability Hypothesis in Theorem 2

- **Location**: Section 6, Theorem 2,
  `main.tex` lines 1212–1253.
- **Note**: Theorem 2 asserts $(P^{(B,*)} - P^{(*)}) \succ \mathbf{0}_N \iff \eta_B > p^{(*)}$
  assuming only that the augmented network is connected and the bot influences at least one regular
  node. In the proof (line 1252), the conclusion $(I_N - c_{2,M} M \widetilde{S}_N)^{-1} D_N^{(B)} \mathbf{1}_N \succ \mathbf{0}_N$
  requires every regular node $i$ to have a directed influence path from the bot (equivalently, a
  directed walk in $\widetilde{S}_N$ to some node $j$ with $\widetilde{s}_{jB} > 0$). On a weakly
  connected directed network where some node $i$ receives no directed path from the bot, that node's
  fixed point remains $P_i^{(B,*)} = p^{(*)}$ for all $\eta_B$, so strict positivity fails at
  coordinate $i$. (The equality equivalence `\label{eqn:eta_equals_fixedpt}` does hold without
  reachability, under `EveryBotInfluences` alone.)
- **Counterexample**:
  `Papers.arxiv_2608_10491.erratum_oneBot_without_reachability` (`Simulations.lean`): on the
  weakly connected 2-node directed network $1 \to 2 \leftarrow B$ with
  $\widetilde{S}_2 = \begin{pmatrix} 1 & 0 \\ 1/2 & 0 \end{pmatrix}$,
  $\widetilde{S}_B = \begin{pmatrix} 0 \\ 1/2 \end{pmatrix}$, $M = 1$, $c_1 = 1/4$, $c_2 = 1/2$,
  and $\eta_B = 3/4 > 1/2 = p^{(*)}$, node 1 satisfies $P_1^{(B,*)} = 1/2 = p^{(*)}$.
- **Amended statements**:
  `inv_one_sub_smul_regMatrix_mulVec_botCol_pos_iff`, `everyNodeReachesBot_of_isIrreducible`,
  `oneBot_fixedPt_gt_iff`, `oneBot_fixedPt_lt_iff`, `oneBot_fixedPt_ge_and_exists_gt_of_gt`, and
  `oneBot_fixedPt_eq_iff` (`BotDynamics.lean`).

---

### 6. Sign discrepancy in the $2 \times 2$ Determinant Formula of Example 6.6

- **Location**: Section 6, Example 6.6,
  `main.tex` lines 1366–1370.
- **Note**: Because the cancellation matrix equals
  $\mathrm{adj}(I_2 - c_{2,M} M \widetilde{S}_2) \cdot \widetilde{S}_{\mathcal{B}}$, its
  determinant is
  $$(\widetilde{s}_{1B_1} \widetilde{s}_{2B_2} - \widetilde{s}_{1B_2} \widetilde{s}_{2B_1})
    \bigl(1 - c_{2,M} M (\widetilde{s}_{11} + \widetilde{s}_{22})
      + c_{2,M}^2 M^2 (\widetilde{s}_{11}\widetilde{s}_{22} - \widetilde{s}_{12}\widetilde{s}_{21})\bigr).$$
  Line 1369 writes $+ \widetilde{s}_{12}\widetilde{s}_{21}$ instead of
  $- \widetilde{s}_{12}\widetilde{s}_{21}$ in the second factor. (The subsequent zero-determinant
  criterion $\widetilde{s}_{1B_1}\widetilde{s}_{2B_2} = \widetilde{s}_{1B_2}\widetilde{s}_{2B_1}$
  and the three-case ratio classification remain valid because the true second factor is strictly
  positive whenever $|c_{2,M}| M < 1$.)
- **Counterexample**:
  `Papers.arxiv_2608_10491.erratum_twoBots_det_sign` (`Simulations.lean`): on the strongly
  connected 2-node, 2-bot network with $\widetilde{S}_2 = \frac{1}{4}\mathbf{1}_2\mathbf{1}_2^\top$,
  $\widetilde{S}_{\mathcal{B}} = \frac{1}{2} I_2$, $M = 1$, $c_2 = 1/2$, the true determinant is
  $3/16$ whereas the literal `+` formula evaluates to $25/128 \ne 3/16$.
- **Amended statements**:
  `twoBotsCoeffMatrix_eq_adjugate_mul`, `det_twoBotsCoeffMatrix`, and
  `det_twoBotsCoeffMatrix_eq_zero_iff` (`BotExamples.lean`).

## Source & Attribution

- **Title**: *Opinion Dynamics with Memory Loss and Communication Delays*
- **Author(s)**: Somya Singh, Sharayu Moharir, Neeraja Sahasrabudhe
- **Copyright**: Copyright © 2026 Somya Singh, Sharayu Moharir, Neeraja Sahasrabudhe (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2608.10491 (`arXiv:2608.10491v1`); arXiv math.PR (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Highlights

All mathematical results from Sections 3–7 of the compiled preprint `main.tex` (`arXiv:2608.10491`)
are formalized inside `namespace Papers.arxiv_2608_10491` under standard Lean axioms, without
extra axioms or `sorry`:

- **Genuine probabilistic and linear-algebraic carriers**: the binary opinion process is built
  as an Ionescu–Tulcea trajectory measure on `ℕ → (Fin N → Bool)` (`ProbabilityTheory.Kernel.trajMeasure`,
  `PMF`, `MeasureTheory.Filtration.piLE`); interaction networks use Mathlib's `Matrix.rowStochastic`
  and Hadamard product `⊙`; spectral contraction, Neumann series, Sherman–Morrison inversion, and
  primitive Markov ergodicity build on `PaperLib.LinearAlgebra.Matrix.{BlockRecurrence,SmallGain,Substochastic,Woodbury}`
  and `PaperLib.Probability.MarkovChain.FiniteMixing`.
- **Unconditional proof of Conjecture 1**: the preprint states strict
  monotonicity of the non-homogeneous fixed point in memory size $M$ as an open conjecture for
  general $N$ and $M$. We prove it unconditionally for arbitrary $N$ and $M$ in
  `FixedPoint.lean` (`nonHomoFixedPt_strictMono_memorySize`) via the M-matrix / Neumann-series
  resolvent inequality.
- **Formalization notes and statement discrepancies**: six localized discrepancies in the preprint
  (including the lag-$(L + 1)$ shift in the companion recursion, the swapped superscripts in the
  two-node non-homogeneous formula, the strict-interior condition for Markov irreducibility, the
  intermediate Sherman–Morrison steps in Example 6.3, the bot-reachability condition in Theorem 2,
  and a determinant sign in Example 6.6) are documented with compiling counterexamples and sharp
  amended statements in `## Formalization Notes`.
- **Section 7 simulation plots**: empirical Monte Carlo trajectory plots (Figures 1–9) are not
  re-simulated numerically; instead, `Simulations.lean` proves the exact theoretical equilibrium
  values, parameter feasibility, and expected ergodic-sum convergence matching the paper's
  simulation configurations.

## Section-to-Module Mapping

| Source section / labels | Lean module | Main results |
|:--- |:--- |:--- |
| Sec. 3–4 (`sec:preliminaries`, `sec:model`, `eqn:c_bounds`, `eqn:J_matrix`, `eqn:bold_M_matrix`) | [`Defs.lean`](Papers/arxiv_2608_10491/Defs.lean) | `MemorySchedule`, `IsFinitelyRecent`, `delayOffsets`, `memoryDepth`, `indicatorMatrix`, `IsHomogeneousFeasible`, `IsNonHomoFeasible`, `IsStrictInterior`, `blockCompanion`, `literalCompanion`, `repairedCompanion`, `FriedmanUrn`, `BotNetwork`, `IsStochasticBotNetwork`, `EveryBotInfluences`, `EveryNodeReachesBot` |
| Sec. 5 (`lem:spectral_radius`, `eqn:PL_fixed_pt`, `eqn:I-J_inverse`) | [`CompanionSpectral.lean`](Papers/arxiv_2608_10491/CompanionSpectral.lean) | `perronRoot_blockCompanion_lt_one`, `perronRoot_literalCompanion_lt_one`, `perronRoot_repairedCompanion_lt_one`, `inv_one_sub_blockCompanion_eq_fromBlocks`, `tendsto_blockCompanion_affine_from` |
| Sec. 4 (`eqn:draw_S`, `eqn:ratio_X`, `eqn:P_calc`, `eqn:P_eqn`, repaired `eqn:X`) | [`StochasticProcess.lean`](Papers/arxiv_2608_10491/StochasticProcess.lean) | `piBernoulliPMF`, `relBias`, `stepProb`, `opinionStepKernel`, `forcedOpinionMeasure`, `opinionMeasure`, `condExp_forcedOpinion_succ`, `forcedBelief_post`, `beliefBlockVec_recurrence` |
| Sec. 5 (`thm:fixed_pt`, `rem:C1_zero`, `rem:non_homo`, `eqn:fix_pt_nonhomo_twonodes`, `thm:conjecture`, `rem:Friedman`) | [`FixedPoint.lean`](Papers/arxiv_2608_10491/FixedPoint.lean) | `tendsto_opinionBelief_homo`, `tendsto_opinionBelief_nonHomo`, `opinionMeasure_all_false_ge_one`, `opinionMeasure_zero_drift_post_window_pos`, `nonHomoFixedPt_strictMono_memorySize`, `nonHomoFixedPt_fin_two_zero`, `nonHomoFixedPt_fin_two_one`, `homoFixedPtScalar_friedman`, `tendsto_homoFixedPtScalar_friedman`, `homoFixedPtScalar_polya` |
| Sec. 5 & 7 (`rem:Markov`, `eqn:tp`, `eqn:ergodic_sum`) | [`MarkovChain.lean`](Papers/arxiv_2608_10491/MarkovChain.lean) | `concatTransitionMatrix`, `concatTransitionMatrix_mem_rowStochastic`, `windowDist_succ`, `concatTransitionMatrix_isPrimitive`, `existsUnique_stationary_concatTransitionMatrix`, `tendsto_windowDist_stationary`, `stationary_marginal_eq_nonHomoFixedPt`, `tendsto_integral_ergodicSum` |
| Sec. 6 (`eqn:P_calc_bots`, `eqn:ds_N_bots`, `thm:lower_bound_one_bot`, `thm:multi_bots`, `cor:cancellation`, `rem:bot_cancellation`) | [`BotDynamics.lean`](Papers/arxiv_2608_10491/BotDynamics.lean) | `botOpinionMeasure`, `botOpinionBelief_post`, `tendsto_botOpinionBelief`, `botFixedPt_sub_homoFixedPt`, `oneBot_fixedPt_gt_iff`, `oneBot_fixedPt_eq_iff`, `multiBot_fixedPt_eq_iff`, `exists_opposing_bots_of_cancellation`, `exists_nontrivial_cancellation_iff_rank_lt`, `cancellation_trivial_of_isUnit_botMatrix` |
| Sec. 6 (`eg:two_nodes_one_bot`, `eg:general_network_same_bot_weight`, `eg:complete_varying_bot`, `eg:HS_bot_tohub`, `eg:HS_bot_toall`, `eqn:fixed_pt_compare_hubspoke`, `eg:two_nodes_two_bots`) | [`BotExamples.lean`](Papers/arxiv_2608_10491/BotExamples.lean) | `twoNodes_oneBot_fixedPt_zero`, `uniformBot_fixedPt_eq`, `inv_smul_one_sub_completeVaryingBot`, `completeVaryingBot_fixedPt_apply`, `hubSpokeToHub_fixedPt_hub`, `hubSpokeToHub_fixedPt_spoke`, `hubSpokeToAll_fixedPt_spoke`, `hubSpoke_spoke_gt_iff`, `det_twoBotsCoeffMatrix`, `twoBots_det_zero_cases`, `twoBots_ratio_case1`, `twoBots_ratio_case2`, `twoBots_ratio_case3` |
| Sec. 7 & Formalization notes (`sec:simulations`, `eqn:S_bots_simulation`, `## Formalization Notes`) | [`Simulations.lean`](Papers/arxiv_2608_10491/Simulations.lean) | Section 7 parameter verifications, intended-domain non-vacuity instantiations, and compiling counterexamples for all entries in `## Formalization Notes` |
