# Modular and Mobile Capacity Planning for Hyperconnected Supply Chain Networks

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Xiaoyue Liu, Walid Klibi, and Benoit Montreuil**, *Modular and Mobile
Capacity Planning for Hyperconnected Supply Chain Networks*, `arXiv:2601.11107v1` (2026), proved
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

The notes below record two minor mathematical discrepancies identified in the compiled preprint
*Modular and Mobile Capacity Planning for Hyperconnected Supply Chain Networks* by Xiaoyue Liu,
Walid Klibi, and Benoit Montreuil (`arXiv:2601.11107v1`, `arxiv_version.tex`),
together with their compiling Lean 4 counterexamples on genuine DSMMCP instances and repaired
statements.

### 1. Forward-Pass Modified Trajectory Objective Sign (Section 4.2.1 & Appendix B, Algorithm 1)

- **Compiled Source Location (`arXiv:2601.11107v1`)**: Section 4.2.1 (`Forward Pass`, p. 17,
  `arxiv_version.tex` line 842) and Appendix B, Algorithm 1 (`Enhanced SDDiP with Alternating Cut
  Strategy`, p. 27, `arxiv_version.tex` line 1361).
- **Statement in Source**: After solving the stage-$t$ forward subproblem (\ref{eq:20}) along a
  sampled scenario $m$ to obtain optimal objective value $z^k_{t m}$ and cost-to-go surrogate value
  $\hat{\theta}^k_{t m} = \underline{\phi}^k_t(\hat{Y}^k_{t m})$, the trajectory cost over the $T$
  stages is written as
  $$z^k_m := \sum_{t \in \boldsymbol{T}} \left( z^k_{t m} + \hat{\theta}^k_{t m} \right).$$
- **Note**: Because the forward subproblem objective (\ref{eq:20}) minimizes
  the immediate stage-$t$ operational and capacity cost *plus* $\underline{\phi}^k_t(Y_t)$, its
  optimal value $z^k_{t m}$ already equals $\mathrm{immediateCost}_{t m} + \hat{\theta}^k_{t m}$.
  Adding $\hat{\theta}^k_{t m}$ rather than subtracting it evaluates to
  $\sum_{t \in \boldsymbol{T}} \mathrm{immediateCost}_{t m} + 2 \sum_{t \in \boldsymbol{T}}
  \hat{\theta}^k_{t m}$ (`Papers.arxiv_2601_11107.paperModifiedTrajectoryCost_eq`), double-counting
  every positive cost-to-go surrogate term instead of recovering the realized scenario path cost
  used in the SDDiP statistical upper bound (cf. Zou, Ahmed, and Sun 2019, Section 2.2).
- **Lean Counterexample & Amended Statement (`Papers/arxiv_2601_11107/SDDiPForwardPass.lean`)**:
  - **Counterexample**: `Papers.arxiv_2601_11107.twoStageCounterexampleParams` and
    `Papers.arxiv_2601_11107.twoStageCounterexample_trajectory_cost` construct a two-stage DSMMCP
    instance on `deterministicChain 2` satisfying complete service coverage and nonnegative variable
    costs under exact cost-to-go surrogates (`expectedCostToGo` at stage `0` and `0` at stage `1`).
    Its unique optimal forward trajectory has true optimal total cost
    `P.zFixedSchedule (msspSchedule 2) = 3`, whereas `paperModifiedTrajectoryCost zStage thetaHat`
    evaluates to `9 > 3`.
  - **Formalized statement**: `Papers.arxiv_2601_11107.trueTrajectoryCost` defines
    $\sum_{t \in \boldsymbol{T}} (z^k_{t m} - \hat{\theta}^k_{t m})$, and
    `Papers.arxiv_2601_11107.trueTrajectoryCost_eq_sum_immediate` proves that subtracting
    $\hat{\theta}^k_{t m}$ recovers the exact sum of immediate stage costs across all stages.

### 2. Sufficient Condition for Strict Cut Dominance Under Alternative LP Optima (Appendix H.2)

- **Compiled Source Location (`arXiv:2601.11107v1`)**: Appendix H.2 (`Dominance of Strengthened
  Pareto-Optimal Cuts`, Remark `[Strict dominance]`, p. 45, `arxiv_version.tex` lines 2309–2316).
- **Statement in Source**: Remark `[Strict dominance]` states that strict dominance
  $\eta_\nu^k + (\alpha_\nu^k)^\top Y^{\circ k}_n > \rho_\nu^k$ (and hence strict dominance of the
  strengthened Pareto-optimal cut over the classical Pareto-optimal cut at $Y_n = Y^{\circ k}_n$)
  holds whenever the LP relaxation produces fractional values of $Y_\nu$ for at least one child
  node $\nu$.
- **Note**: Excluding one fractional LP-optimal solution from the mixed-integer
  feasible region $\mathcal{F}_{\mathrm{INT}}$ implies strict inequality only when *no* mixed-integer
  feasible solution simultaneously attains the same LP Lagrangian minimum (for instance, when the
  fractional LP optimum is unique). When the LP relaxation has alternative optimal solutions and
  both a fractional state $Y_\nu \notin \{0, 1\}^{\lvert \boldsymbol{J} \rvert \times \lvert
  \boldsymbol{L} \rvert^2}$ and a binary/integer solution in $\mathcal{F}_{\mathrm{INT}}$ attain
  the LP minimum, $\eta_\nu^k + (\alpha_\nu^k)^\top Y^{\circ k}_n = \rho_\nu^k$ and the two cuts
  coincide everywhere. Note that Proposition 4.1 itself (, weak inequality
  $\ge$) holds unconditionally as stated.
- **Lean Counterexample & Amended Statement (`Papers/arxiv_2601_11107/SDDiPCuts.lean`)**:
  - **Counterexample**: `Papers.arxiv_2601_11107.altOptimaDSMMCPParams` and
    `Papers.arxiv_2601_11107.altOptimaDSMMCP_fractional_and_equal_cuts` construct a two-stage
    DSMMCP instance on `deterministicChain 2` satisfying complete service coverage and nonnegative
    variable costs (with positive transition probability `transProb 0 1 = 1` and interior core point
    `yCore ∈ (0, 1)^ι`) whose child LP relaxation admits a fractional LP-Lagrangian minimizer
    (`¬ IsBinaryVec locFrac.Y`) alongside an integer LP-Lagrangian minimizer in
    `embedIntToLP '' P.copyChildFeasibleSet w 1`, yielding equality
    `sddipStrengthenedParetoCut P 0 eta alpha yCore = sddipParetoOptimalCut P 0 rho alpha yCore yCore`
    (see also `Papers.arxiv_2601_11107.strengthenedParetoCut_eq_paretoOptimalCut_of_intOpt` and
    `Optimization.exists_nontrivial_fractional_lpOpt_eq_strengthenedAffineCut`).
  - **Formalized statement**: `Papers.arxiv_2601_11107.paretoOptimalCut_lt_strengthenedParetoCut_iff`
    proves that under the standing dominance premise $\rho_\nu - \alpha_\nu^\top Y^{\circ}_n \le
    \eta_\nu$, strict cut dominance holds if and only if at least one child node $\nu \in
    \mathcal{C}(n)$ with positive transition probability $p_{n, \nu} > 0$ has a strictly positive
    LP-to-MIP Lagrangian gap $\rho_\nu < \eta_\nu + \alpha_\nu^\top Y^{\circ}_n$ (instantiated on
    a concrete DSMMCP child subproblem in
    `Papers.arxiv_2601_11107.strictDominanceDSMMCP_pareto_lt_strengthened`).

## Source & Attribution

- **Title**: *Modular and Mobile Capacity Planning for Hyperconnected Supply Chain Networks*
- **Author(s)**: Xiaoyue Liu, Walid Klibi, Benoit Montreuil
- **Copyright**: Copyright © 2026 Xiaoyue Liu, Walid Klibi, Benoit Montreuil (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2601.11107 (`arXiv:2601.11107v1`); arXiv math.OC (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Formalized Content**: Every mathematical definition, optimization formulation, proposition,
  decomposition identity, cutting-plane family, algorithmic invariant, and analytical value metric
  in `arXiv:2601.11107v1` (Sections 3.2–3.4, 4.1–4.3, 5.3–5.5, and Appendices A, B, C, D.7–D.9, E,
  F.2–F.4, G, H.1, and H.2), together with non-degenerate DSMMCP separation and sharpness
  instances.
- **Empirical Material Not Formalized**: Partner-company geographic site maps and empirical Gurobi
  solver runtime/gap tables (Section 5.1–5.2 Tables 2–4 and Appendix F Tables 7–10) are empirical
  computational benchmarks rather than mathematical theorems; the exact scenario-tree cardinalities
  (`16`, `1024`, `65536`, `4194304`) and all closed-form scenario-generation and economic-metric
  formulas appearing in those sections are formalized.

## Shared `PaperLib` Infrastructure

- `PaperLib/Optimization/Benders/MagnantiWong.lean`: Domain-agnostic copy-constrained Benders
  subproblems (`Optimization.copySubproblemVal`), Lagrangian relaxations
  (`Optimization.copyLagrangianVal`), strengthened affine cuts
  (`Optimization.strengthenedAffineCut`), zero Lagrangian duality gap at binary master states via
  convexification and Meyer's rational mixed-integer hull theorem
  (`Optimization.exists_multiplier_binaryCopy_exact`,
  `Optimization.exists_multiplier_mixedIntCopy_exact`), Papadakos core-point updates
  (`Optimization.corePointUpdate`), copy-linked LP duality and Magnanti–Wong secondary optimality
  (`Optimization.copyLPFeasibleSet`, `Optimization.IsCopyLPDualFeasible`,
  `Optimization.IsMagnantiWongDualOptimal`), and single-block and scenario-weighted strengthened
  cut dominance (`Optimization.coreAffineCut_le_strengthenedAffineCut`,
  `Optimization.weightedRecourse_coreAffineCut_le_strengthenedAffineCut`,
  `Optimization.weightedRecourse_coreAffineCut_lt_strengthenedAffineCut_iff`).

## Paper Module Mapping (`namespace Papers.arxiv_2601_11107`)

| Paper Section | Lean Module | Main Formalized Results |
|:--- |:--- |:--- |
| Section 3.2 & Section 4.1 | `Papers/arxiv_2601_11107/ScenarioTree.lean` | `ScenarioTree`, ancestral history paths (`existsUnique_history_path`), subtree partitions (`sum_subtreeNodes`), stage/leaf probability conservation (`sum_prob_stageNodes`, `sum_prob_leafNodes`), and conditional subtree expectation telescoping (`condSubtreeSum_root`). |
| Appendix D.7, E, F.2, G | `Papers/arxiv_2601_11107/ScenarioGeneration.lean` | `deterministicChain`, `uniformBranchingTree` (`card_leafNodes_uniformBranchingTree = b ^ (T - 1)`, benchmark counts `16`, `1024`, `65536`, `4194304`), quadratic horizon demand variance (`stageDemandVar`), and four-regime disruption severity intervals (`disruptionInterval_strictAnti_regimes`). |
| Section 3.3–3.4, Appendix A, D.9, H.1 | `Papers/arxiv_2601_11107/PAMSSPModel.lean` | `facilityTransitionCost` (eq. 35), `moduleRelocationCost` (eq. 36), `DSMMCPParams`, `DSMMCPDecision`, `IsScheduleFeasible` (eqs. 2–17), `expectedTotalCost` (eq. 1), compressed-block nonanticipativity under $w_t = 0$, complete continuous recourse (`stationaryOutsourcingDecision`), and **Proposition 3.1** (`zMSSP_le_zPAMSSP_le_zTSSP`, `zPAMSSP_sub_succ_nonneg`). |
| Section 4.1–4.2 | `Papers/arxiv_2601_11107/DynamicProgramming.lean` | Binary state reduction (`NodeState`, `modulesFromState`, `isScheduleFeasible_iff_nodewise`), SDDiP structural properties (`rootStepFeasible_nonempty`, `childStepFeasible_nonempty`), Bellman equations (`dpNodeVal_eq`), **DP Equivalence** (`dpRootVal_eq_zFixedSchedule`), and stage-wise independence invariance (`dpNodeVal_eq_of_stagewiseIndependent`, `expectedCostToGo_eq_of_stagewiseIndependent`). |
| Section 4.2.1 & Appendix B | `Papers/arxiv_2601_11107/SDDiPForwardPass.lean` | Cutting-plane surrogate (`cuttingPlaneSurrogate`, eq. 22.5), copy-variable forward subproblems (`copyChildFeasibleSet`, `forwardChildSubproblemVal`, `forwardRootSubproblemVal`), SDDiP lower-bound theorem (`sddipLowerBound_le_dpRootVal`, `sddipLowerBound_le_zFixedSchedule`), uniform-tree stage-wise independence (`IsStagewiseIndependentUniform`, `subtreeIsomorphism_of_sameStageShock`, `expectedCostToGo_eq_of_sameStage`, `exists_nonleaf_subtreeIsomorphism_fourStageIndep`), forward trajectory cost evaluation (`trueTrajectoryCost_eq_sum_immediate`, `twoStageCounterexample_trajectory_cost`), and Monte Carlo statistical upper bound (`statisticalUpperBound`, eqs. 25–26). |
| Section 4.2.2, 4.3.1 & Appendix H.2 | `Papers/arxiv_2601_11107/SDDiPCuts.lean` | Classical Benders (eq. 23), strengthened Benders (eq. 24), integer optimality (`sddipIntegerOptimalityCut_eq_integerOptimalityCut`), and Lagrangian cuts with binary-state tightness (`exists_tight_sddipLagrangianCut`, `exists_tight_sddipLagrangianCut_rationalMIP`); stage–node core-point updates (`updateNodeCorePoint`); Pareto-optimal (eq. 27), independent Magnanti–Wong (eq. 28), strengthened Pareto-optimal (eq. 29), and strengthened independent Magnanti–Wong (eq. 30) cuts; **Proposition 4.1** (`strengthenedParetoCut_ge_paretoOptimalCut`, `strengthenedParetoCut_ge_paretoOptimalCut_magnantiWong`), SIM companion (`strengthenedIndepMWCut_ge_indepMagnantiWongCut`), vertical-shift identity, strict-dominance characterization (`paretoOptimalCut_lt_strengthenedParetoCut_iff`), and 2-stage DSMMCP strict-dominance and alternative-optima witnesses. |
| Section 4.3.2–4.3.3, Appendix B, C, D.8 | `Papers/arxiv_2601_11107/SDDiPEnhancements.lean` | Algorithm 1 alternating-cut state machine (`AlternatingCutMemory`, `alternatingVisitStep`, `maybeResetMemory`, `vInt_subset_vLP_alternatingVisitFold`, `three_visit_cycle_fresh_state`, `sddipLowerBound_le_zFixedSchedule_alternatingCutFold`), Algorithm 2 parallel node partitioning (`balancedNodePartition`, `card_balancedNodePartition_diff_le_one`, `cuttingPlaneSurrogate_parallel_eq_sequential`), and $1\%$ relative optimality gap termination (`sddip_termination_one_percent_sound`). |
| Section 5.3–5.4, Appendix F.3, G | `Papers/arxiv_2601_11107/ValueMetrics.lean` | `vpamsp` (eq. 31) and 3-stage `uniformBranchingTree 3 2` separation witness (`zMSSP_lt_zPAMSSP_lt_zTSSP_strictAdaptivity`: $4 < 13/2 < 10$, `vpamsp = 175/3`, plus stage-wise independence across distinct histories and stage-1 realizations `strictAdaptivity_stagewise_nonvacuous`), deterministic DSMMCP model (eqs. 51–517) and chain equivalence (`zDeterministic_eq_zFixedSchedule`), and multi-stage `EV`/`EEV_t`/`RP`/`VSS_T` nonnegativity, stage monotonicity, and strict positivity (`vssVal_pos_strictAdaptivityInstance`). |
| Section 5.5 & Appendix F.4 | `Papers/arxiv_2601_11107/ModularityMobility.lean` | `modMobFeasibleSet`, `modNonMobFeasibleSet`, `nonModNonMobFeasibleSet`, `vmm` (eq. 32), `vmod` (eq. 33), `vmob` (eq. 34), nonnegativity, additive decomposition (`vmm_eq_vmod_add_vmob`), and 2-facility separation witness (`exists_dsmmcp_pos_vmod_and_pos_vmob`). |
