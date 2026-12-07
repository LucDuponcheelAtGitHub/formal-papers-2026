# From Product Evidence to Access Rights: Auditing and Routing Non-Firm Grid Connections (`arXiv:2610.15510`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the three-stage evidence-to-access framework and aggregation-aware PTDF province-mapping certificate from Alban Kryeziu, Stuart X. Zhu, and Evrim Ursavas (`arXiv:2610.15510`, compiled from `MAIN.tex`). All Lean declarations live in `namespace Papers.arxiv_2610_15510` and are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

None. See `## Formalization Notes`.

## Source & Attribution

- **Title**: *From Product Evidence to Access Rights: Auditing and Routing Non-Firm Grid Connections*
- **Author(s)**: Alban Kryeziu, Stuart X. Zhu, Evrim Ursavas
- **Copyright**: Copyright © 2026 Alban Kryeziu, Stuart X. Zhu, Evrim Ursavas (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2610.15510 (`arXiv:2610.15510v1`); arXiv math.OC (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every formalizable mathematical definition, optimization problem, structural inequality, and Theorem 1 (, aggregation-aware province-mapping certificate) in `MAIN.tex` is formalized in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero extra axioms.

Empirical testbed evaluations calibrated to Dutch 2025–2035 grid data (`Section 3`) and numerical outputs from external MIP solvers are empirical simulations rather than mathematical theorems; the underlying mathematical optimization, feasibility, routing, backlog, and objective equations are formalized.

## Module Map

- [`Papers/arxiv_2610_15510.lean`](Papers/arxiv_2610_15510/): Umbrella module importing all four formalization leaves.
- [`Defs.lean`](Papers/arxiv_2610_15510/Defs.lean): Canonical domain enumerations (`Direction`, `EvidenceComponent`, `EvidenceState`, `Route`, `AccessMenu`, `Pool`, `ApplicantDirections`, `RepairStatus`), season--hour-of-week policy domain (`CanonicalCell`, `cellOccupancy`, `cellMass`, `liftCalendar`), Stage-A min--max normalization and candidate-calendar optimization (`minMaxNorm`, `residualLoad`, `directionalPressure`, `normalizedPressure`, `constructionScore`, `IsJointCalendarFeasible`, `exists_stageA_optimal`), `PTDFNetwork` bridge to `ElectricalNetwork`, and Stage-C carriers (`GridApplicant`, `StageCEconomics`, `StageCAllocation`).
- [`PTDFCertificate.lean`](Papers/arxiv_2610_15510/PTDFCertificate.lean): Aggregation-aware PTDF reconstruction error (`reconstructedInjection`, `avgProvincePTDF`, `ptdfDispersion`, `hourMappingError`), concrete 1-Lipschitz branch-stress aggregators (`maxBranchStress`, `orderStatBranchStress`, `weightedBranchStress`), Theorem 1 (`province_mapping_certificate`, `province_mapping_certificate_of_totalMass`, `aggregation_robust_of_certificate`), slack-bus invariance on balanced injections (`province_mapping_certificate_slack_invariant`), conditional `2 |X_{nt}|` envelope sufficiency and offsetting counterexample (`isValidUnresolvedEnvelope_two_abs_of_sameSign`, `not_isValidUnresolvedEnvelope_two_abs_offsetting_witness`), and joint non-vacuity witness (`province_mapping_certificate_nonvacuous_witness`).
- [`StageBAudit.lean`](Papers/arxiv_2610_15510/StageBAudit.lean): Stage-B core evidence arrays (`coreEvidenceArray`), directional materiality (`rlMass`, `rlShare`, `IsMaterialDirection`), offered-direction share (`offeredShare`, `IsOfferedDirection`), single-direction knapsack oracle (`singleDirectionOracle`, `exists_singleDirectionOracle_attained`), submitted and repaired scores (`submittedScore`, `repairedScore`), bounded common repair and joint oracle (`repairDistance`, `IsRepairEpigraphFeasible`, `boundedRepairMax`, `jointOracleMax`, `boundedRepairMax_le_jointOracleMax`, `not_repair_pass_of_jointConflict`), and primary directional evidence-state rules (`assignEvidenceState`, `directionalEvidenceState`).
- [`StageCRouting.lean`](Papers/arxiv_2610_15510/StageCRouting.lean): Stage-C access menus and pool partitions (`menuRoutes`, `menuPoolRoutes`), horizon-stable route assignment (`operatingHorizon`, `supportedRoute`, `routedRoute`, `routeGate`), within-province energization-queue strict partial order (`priorityYear`, `energizationQueueLt`), MILP award feasibility, pool linearization, queue precedence, and shared pool constraints (`IsStageCAwardFeasible`, `IsStageCPoolLinearized`, `IsStageCPrecedenceFeasible`, `IsStageCPoolFeasible`, `awardCap_eq_mul_of_feasible`, `award_year_mono_of_precedence`), route deliverability (`routeDeliverability`), operating recourse, objective scalarizations (`policyPackageObjective`, `targetFreeObjective`), pre-energization award-year invariance of backlog (`backlogExposure_eq_sum_accepted`), and joint non-vacuity witnesses (`stageC_feasible_exists`).
