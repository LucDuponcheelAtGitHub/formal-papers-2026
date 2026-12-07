# KAYROS: An Anytime and Exact Solver for the Time-Dependent Vehicle Routing Problem with Time Windows (`arXiv:2609.29597v3`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical theory, piecewise-linear partial-function algebra,
value-axis event-merge composition algorithm, balanced route-evaluation trees, set-partitioning
column-generation pricing duality, local-search and zero-warp squeeze invariants, Dabia2013
preprocessing outer approximation, and anytime primal-integral evaluation metrics of
Rascoussier, Billot, Fahed, and Solnon (`arXiv:2609.29597v3`).

## Source & Attribution

- **Title**: *KAYROS: An Anytime and Exact Solver for the Time-Dependent Vehicle Routing Problem with Time Windows - Extended Version*
- **Author(s)**: Florian Rascoussier, Romain Billot, Lina Fahed, Christine Solnon
- **Copyright**: Copyright © 2026 Florian Rascoussier, Romain Billot, Lina Fahed, Christine Solnon (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.29597 (`arXiv:2609.29597`, formalized manuscript `arXiv:2609.29597v3`, dated Version 3, 19/10/2026); arXiv math.OC (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All formalized definitions, lemmas, propositions, theorems, algorithms, and witnesses are proved
under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) inside
`namespace Papers.arxiv_2609_29597`, with zero custom axioms, zero megatheorems, and zero
external conjecture hypotheses.

- **Formalized mathematical content**:
  - **DM-TDVRPTW formulation and set-partitioning master LP (Sections 3.1–3.2)**: directed
    customer-based graph, arc-departure and planning horizons, FIFO piecewise-linear travel-time
    and arrival-time functions, vertex/arc/path/route ready-time and duration functions, explicit
    recursive path domain characterization, `Duration` and `FleetCostDuration` objectives, binary
    `{0, 1}` set-partitioning master equivalence, and LP relaxation weak duality and
    column-generation pricing optimality on canonical `LinearProgramming` matrices.
  - **Left-continuous piecewise-linear algebra and value-axis event merge (Sections 3.3–3.4,
    Appendix D)**: the classes $\mathcal{F}$ (`IsLCPWL`), $\mathcal{F}_{\mathrm{ND}}$ (`IsNDLCF`),
    and $\mathcal{F}_{\mathrm{ND}}^{\mathrm{c}}$ (`IsNDCPWLF`) on canonical `PFun` partial real
    functions and `Order.IsStrictIntervalSubdivision` interval subdivisions; the selected-function
    operator $\mathsf{s}(\beta)$ (Definition 3.1), canonical breakpoint chains and normalization
    uniqueness (Lemma D.1), chain-invariant duration minimization and earliest optimal dispatch
    time (Lemma D.2), closure under domain hypothesis `(H)` (Theorem 3.1), Algorithm 1
    (`composeChain`) linear event/breakpoint bounds and exactness (Theorem 3.2), temporal
    subclasses and arbitrary binary-tree bracketing associativity (Propositions 3.3–3.4),
    continuous Visser–Spliet and Blauth et al. literature recovery (Proposition D.3), flat/vertical
    deduplication neutrality, double-tie corner exactness, and the exact integer counterexample
    showing failure of merge exactness and bracketing associativity without `(H)`.
  - **Taxonomy complexity, balanced route trees, and solver contracts (Sections 3.3, 4.2–4.4,
    Appendices D.1, E.1–E.3)**: FIFO `-1` slope lower bound, 1/2/3-breakpoint customer vertex-RTF
    case split and `p + 3` arc-RTF bound, Figure 1 route construction, bottom-up
    BBT calculation in $\mathcal{O}(m p \log_2 m)$ time and memory (Theorem 3.5), origin depot
    waiting-clamp vs domain-restriction duration/dispatch invariance, static balanced `LCABST`
    answering contiguous leaf-range queries in at most one composition, Algorithm 3 (`rankSplice`)
    exactness and stepwise ordinate-rounding discrepancy, granular proximity `mindur` breakpoint
    exactness and screen soundness, Algorithm 2 guarded `publish` stream and Burke–Bykov LAHC,
    singleton-donor fleet-cost credit, all-or-nothing ejection-ladder fleet descent, and
    penalty-tolerant time-warp evaluation with zero-warp banking.
  - **Dabia2013 canonical preprocessing and anytime evaluation methodology (Section 5.2,
    Appendices F.1, F.4)**: scaled Solomon Euclidean vs floor-truncated distances, 5-zone
    Ichoua–Gendreau–Potvin (IGP) speed-profile travel-time integration, outer-approximation
    feasibility and objective transfer from full-precision to floor-truncated instances, explicit
    deadline-riding Solomon coordinate counterexample flipping feasibility, bounded signed Möbius
    squeezed gap $\varrho(z, z_{\mathrm{ref}}) \in [-1, 1]$, timestamp clamping and equal-time
    coalescing, normalized primal-integral `anytimeScore` (`intervalIntegral` = finite step sum),
    monotonicity under stream dominance, and panel-equal hierarchical pooling.
- **Outside formalization scope**: empirical Grid'5000 benchmark campaign measurements, runtime and
  best-known-solution tables, Wilcoxon/Holm empirical $p$-value computations, and software
  packaging/engineering descriptions of the C++/Python core and vendored HiGHS/Lera-Romero
  branch-price-and-cut subsystem (Sections 4.1, 4.5, 5.1, 5.3–7 and Appendices A–C, E.4–E.5,
  F.2–F.3, G).

## Section-to-Module Mapping

| Manuscript Section / Item | Lean 4 Module | Key Declarations |
|:--- |:--- |:--- |
| Section 3.1 | `RoutingDefs.lean` | `Vertex`, `RoutingInstance`, `RouteVertices`, `RoutingInstance.pathRTF`, `RoutingInstance.mem_dom_pathRTF_iff`, `RoutingInstance.IsWellPosed`, `RoutingInstance.IsFeasiblePath`, `RoutingInstance.IsFeasibleRoute`, `RoutingInstance.IsFeasibleSolution`, `RoutingInstance.durationObjective`, `RoutingInstance.fleetCostDurationObjective` |
| Section 3.2 (Set-Partitioning Formulation) | `MasterAndDabia.lean` | `routeServes`, `RoutingInstance.routeMasterCost`, `RoutingInstance.reducedCost`, `RoutingInstance.IsBinaryMasterFeasible`, `RoutingInstance.binaryMaster_bijection`, `masterMatrix`, `RoutingInstance.master_weak_duality`, `RoutingInstance.isPrimalOptimal_extendPoolSol_iff_pricing` |
| Section 3.3 (Definition 3.1, NDLCF class, Hypothesis `(H)`) | `Defs.lean` | `IsLCPWL`, `IsNDLCF`, `IsNDCPWLF`, `MeetsDomainHyp`, `IsOuterTemporal`, `IsInnerTemporal`, `IsAnchoredTemporal`, `Bracketing`, `IsBreakpointChain`, `HasNoVerticalRun`, `selectedFun`, `RepresentsChain` |
| Section 3.3 & Appendix D.2 (Theorem 3.1, Propositions 3.3–3.4) | `CompositionClosure.lean`, `BracketingAndSharpness.lean` | `isNDLCF_comp_of_meetsDomainHyp`, `comp_eq_emptyPFun_iff_of_meetsDomainHyp`, `dom_comp_eq_Icc_and_isGreatest_domUpper_of_meetsDomainHyp`, `meetsDomainHyp_comp_left_iff`, `isInnerTemporal_comp_of_isOuterTemporal`, `isAnchoredTemporal_comp`, `temporal_bracketing_spec`, `representsChain_evalChain_routeLeaves`, `meetsDomainHyp_checker_fold_step` |
| Section 3.3, Figure 1 & Appendix D.1 | `ContinuousAndTaxonomy.lean` | `RoutingInstance.neg_one_le_slope_ttf`, `RoutingInstance.vertexRTFChain`, `RoutingInstance.length_vertexRTFChain_cust_eq`, `RoutingInstance.representsChain_composeChain_arcRTF_and_length_le`, `RoutingInstance.isLCPWL_and_nonneg_routeRDF`, `exists_wellPosed_nonTriangle_and_stepwise_arcATF`, `toyRouteInstance`, `toyRouteInstance_spec` |
| Section 3.3 & Appendix D.1 (Theorem 3.5) | `RouteTreesAndSplice.lean` | `bbtLevelStep`, `bbtLevels`, `bbtRoot`, `bbtTotalWork`, `bbtTotalBreakpoints`, `bbtRoot_spec`, `RoutingInstance.bbtRoot_routeLeaves_spec`, `RoutingInstance.bbtRoot_path_spec` |
| Section 3.4 & Appendix D.2 (Algorithm 1, Theorem 3.2) | `EventMergeDefs.lean`, `EventMergeSweep.lean`, `EventMergeCorrectness.lean`, `BracketingAndSharpness.lean` | `emitPoint`, `MergeEvent`, `composeEvents`, `composeChain`, `length_composeChain_le`, `composeEventCount_le`, `isBreakpointChain_composeChain`, `selectedFun_composeChain`, `exact_composition_of_representsChain`, `normalizeChain_composeChain_eq_canonicalChain`, `noHyp_bracketing_non_associative`, `composeChain_doubleTie`, `evalTotal_doubleTie_ne_naive` |
| Appendix D.2–D.3 (Lemmas D.1–D.2, Proposition D.3) | `CanonicalChains.lean`, `DurationMin.lean`, `ChainNormalization.lean`, `ContinuousAndTaxonomy.lean` | `isNDLCF_selectedFun`, `canonicalChain`, `representsChain_canonicalChain`, `minDurationPFun_eq_chainMinDuration`, `dispatchTimePFun_eq_chainDispatchTime`, `dedupFlatVertical`, `chainMinDuration_dedupFlatVertical`, `chainDispatchTime_dedupFlatVertical`, `normalizeChain`, `normalizeChain_eq_canonicalChain`, `selectedFun_eq_iff_normalizeChain_eq`, `continuous_recovery_event_merge`, `IsVisserSpliet`, `IsBlauthATF`, `restrictBlauthATF_comp` |
| Section 4.2 & Appendix E.1 (Algorithm 3) | `RouteTreesAndSplice.lean` | `originDomIdentity`, `originWaitClamp`, `minDurationPFun_comp_originWaitClamp_eq`, `dispatchTimePFun_comp_originWaitClamp_eq`, `LCABST`, `buildLCABST`, `queryLCABST`, `queryLCABST_compositions_le_one`, `representsChain_queryLCABST`, `RoutingInstance.rankSplice`, `RoutingInstance.rankSplice_eq_top_iff`, `RoutingInstance.rankSplice_eq_routeMinDuration`, `stepwise_rounding_nonassociativity_witness` |
| Sections 4.3–4.4 & Appendices E.2–E.3 (Algorithm 2) | `SearchAndSqueeze.lean` | `granularProximity`, `mindur_eq_sInf_breakpoints_and_attained`, `no_feasible_route_of_granular_screen`, `guardedPublishStream`, `guardedPublishStream_pairwise_gt`, `guardedPublishStream_eq_nil_iff`, `lahcStep`, `singleton_donor_fleet_credit_iff`, `RoutingInstance.fleetDescentAttempt_all_or_nothing`, `RoutingInstance.routeTimeWarp_eq_zero_iff`, `RoutingInstance.squeezePhase_isFeasibleSolution`, `RoutingInstance.squeezePhase_eq_or_lt` |
| Section 5.2 & Appendix F.4 | `AnytimeMetrics.lean` | `excessGap`, `squeezedGap`, `clampStream`, `coalesceEqualTimestamps`, `incumbentEnvelope`, `anytimeScore`, `exists_strictSubdivision_anytimeScore_incumbentEnvelope`, `anytimeScore_eq_sum_of_isStrictIntervalSubdivision`, `anytimeScore_mem_Icc`, `anytimeScore_mem_Icc_zero_one_of_postFold`, `anytimeScore_mono`, `finalGap`, `pooledPanelMean`, `pooledEstimator` |
| Appendix F.1 | `MasterAndDabia.lean` | `fullScaledDist`, `dabiaTruncDist`, `dabiaTruncDist_bounds`, `SpeedCategory`, `igpTravelTime`, `dabiaTravelTime`, `RoutingInstance.dom_subset_and_evalTotal_pathRTF_le`, `RoutingInstance.isFeasibleRoute_and_routeMinDuration_le`, `RoutingInstance.isFeasibleSolution_and_objectives_le`, `exists_dabia_floor_truncation_infeasibility_flip` |

## Verification

```bash
lake build
lake exe runLinter --no-build
lake exe module-system Papers.arxiv_2609_29597
lake exe axioms --module Papers.arxiv_2609_29597
```
