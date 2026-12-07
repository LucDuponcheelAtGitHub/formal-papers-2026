# Dynamic Congestion Pricing in Distribution Networks via a Convex-Analytic Bilevel Reformulation

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

None. See `## Formalization Notes`.

## Source & Attribution

- **Title**: *Dynamic Congestion Pricing in Distribution Networks via a Convex-Analytic Bilevel Reformulation*
- **Author(s)**: Reza Rahimi Baghbadorani, Ali Nikseresht, Jehum Cho, Yashar Ghiassi-Farrokhfal
- **Copyright**: Copyright © 2026 Reza Rahimi Baghbadorani, Ali Nikseresht, Jehum Cho, Yashar Ghiassi-Farrokhfal (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2607.03359 (`arXiv:2607.03359v1`); arXiv math.OC (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Scope

All mathematical theorems, propositions, definitions, and non-vacuity witnesses in this
formalization are verified in Lean 4 **under standard Lean axioms** (`propext`, `Classical.choice`,
`Quot.sound`) with zero `sorry`s and zero external axioms.

- **Formalized mathematical content (`arXiv:2607.03359v1`)**:
  - **Sections II & III.A–C** (`FenchelYoungBilevel.lean`): convex-analytic bilevel pricing
    architecture, dynamic price box $\mathcal{D}$, follower quadratic-polyhedral extended objective
    $\phi_i$, Standing Assumptions (i)–(iv), the exact Fenchel–Young reformulation (`thm:fy_exact`),
    conjugate QP dual representation, equivalence to KKT complementarity systems, Tikhonov
    regularization, LP non-uniqueness (`Q = 0`), and explicit nonconvexity of the single-level
    Fenchel–Young feasible set.
  - **Section III.D & Appendix A** (`PenalizedDC.lean`, `SequentialConvexApprox.lean`): penalized
    single-level reformulation $\mathcal{P}_\rho$, polarization DC decomposition
    $D_{\phi_i} = h_i - o_i$, affine-linearized majorizer $\widehat D_i^k$, sign-reversal
    counterexample, Algorithm 1 (`alg:fy_sca`) with residual diagnostics and stall-triggered penalty
    updates, SCA subproblem convexity (`prop:convex_subproblem`), and accumulation-point DC
    criticality (`prop:stationarity`).
  - **Sections IV.A–D** (`HubOperationalModel.lean`, `DistributionNetwork.lean`): 9-component
    multi-period energy-hub decision space, PTDF feeder-flow and substation-exchange model bridged
    to `ElectricalNetwork.slackReducedPTDF`, line/substation overload epigraphs and reporting
    metrics, explicit matrix polyhedral equivalence for $\mathcal{X}_i$, flexible-load and battery
    conservation laws, effective import/export tariff affine map, price regularization $R(\delta)$,
    verification of Standing Assumptions and application SCA convexity, flexibility metrics,
    centralized physical lower bound, and a concrete 3-bus, 2-line, 2-hub, 2-period radial-feeder
    non-vacuity witness eliminating unpriced line overload under a broadcast congestion adder.
- **Empirical / numerical scope excluded**: experimental IEEE 13- and 34-node OpenDSS data
  ingestion, parameter tables, heuristic stress profiles, and solver runtime benchmarks in Section V
  and Appendices B–C (`tab:ieee_case_setup`, `tab:case_design`, `tab:app_full_benchmarks`,
  `tab:app_response_metrics`, `tab:app_solver_diagnostics`) are empirical evaluations outside formal
  theorem scope.

## Module Structure & Source Mapping

| Module | Source sections / tags | Key declarations |
|:--- |:--- |:--- |
| [FenchelYoungBilevel.lean](Papers/arxiv_2607_03359/FenchelYoungBilevel.lean) | Sec. II, III.A–C (`subsec:standing_assumptions`, `thm:fy_exact`, `eq:conjugate_qp_dual`, `eq:kkt_system`) | `HubResponseSpace`, `priceBoxSet`, `phiExtended`, `StandingAssumptions`, `tfae_follower_optimality`, `isBilevelFeasible_iff_isSingleLevelFYFeasible`, `isBilevelOpt_iff_isSingleLevelFYOpt`, `conjugate_qp_dual_eq_attained`, `fenchelYoungGap_eq_zero_iff_exists_kkt`, `tikhonov_unique_follower_opt`, `exists_jointlyConvex_leader_nonconvex_fy_feasible_set` |
| [PenalizedDC.lean](Papers/arxiv_2607_03359/PenalizedDC.lean) | Sec. III.D (`eq:penalized_objective`–`eq:majorized_gap_no_constants`), App. A (`app:proofs`) | `SCAVarSpace`, `penalizedObj`, `penalizedExtendedObj`, `dcPlus`, `dcMinus`, `fy_gap_eq_dcPlus_sub_dcMinus`, `majorizedGap`, `majorizedGapNoConst`, `fenchelYoungGap_le_majorizedGap`, `exists_sign_flipped_majorizedGap_violation` |
| [SequentialConvexApprox.lean](Papers/arxiv_2607_03359/SequentialConvexApprox.lean) | Sec. III.D (`alg:fy_sca`, `prop:convex_subproblem`, `prop:stationarity`) | `scaSubproblemObj`, `inGamma0_scaSubproblemObj`, `convexOn_toReal_scaSubproblemObj`, `penalizedG`, `penalizedH`, `dcMajorizer_penalized_eq_scaSubproblemObj`, `fyResidual`, `fyMaxResidual`, `scaNextPenalty`, `IsFYSCASequence`, `prop_stationarity_cluster`, `exists_cluster_critical_of_compact_sublevel` |
| [HubOperationalModel.lean](Papers/arxiv_2607_03359/HubOperationalModel.lean) | Sec. IV.A–B (`eq:net_withdrawal`–`eq:battery_constraints`) | `HubVarKind`, `netWithdrawal`, `ptdfLineFlow`, `substationExchange`, `susceptancePTDF_induced_matrix`, `congestionObj`, `convexOn_congestionObj`, `EnergyHub`, `IsHubOperationalFeasible`, `hubFeasibleSet`, `hubFeasibleSet_eq_qpAffineFeasibleSet`, `sum_flex_deviation_eq_zero`, `battery_terminal_energy_balance` |
| [DistributionNetwork.lean](Papers/arxiv_2607_03359/DistributionNetwork.lean) | Sec. IV.B–D (`eq:effective_prices`–`eq:flex_metrics`, `subsec:benchmark_protocol`) | `effectiveBuyPrice`, `effectiveSellPrice`, `lambdaEnergyAffineMap`, `inner_lambdaEnergyAffineMap_eq_billing`, `broadcastPrice`, `priceRegularization`, `leaderAppObj`, `distributionNetwork_satisfies_standingAssumptions`, `inGamma0_applicationSCA`, `convexOn_applicationSCA`, `centralized_lower_bound_le_bilevel`, `exists_radial_feeder_congestion_pricing_witness` |

Upstream convex-analytic and DC-algorithm foundations used across these modules live in
[PaperLib/Optimization/VariationalAnalysis/FenchelYoung.lean](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Optimization/VariationalAnalysis/FenchelYoung.lean)
and [PaperLib/Optimization/FirstOrder/DifferenceOfConvex.lean](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Optimization/FirstOrder/DifferenceOfConvex.lean),
alongside `PaperLib.Optimization.VariationalAnalysis.ProximalAverage`,
`PaperLib.Optimization.NonlinearProgramming.QuadraticAttainment`, and
`PaperLib.Combinatorics.ElectricalNetwork.SusceptancePTDF`.
