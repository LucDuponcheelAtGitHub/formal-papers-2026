# Prime-Exponent Transition Geometry and Divisor Barriers Between Consecutive Highly Composite Numbers

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Marco Mantovanelli's paper on prime-exponent transition geodesics and maximin divisor barriers between consecutive highly composite numbers (`arXiv:2608.17045`).

## Formalization Notes

See `## Formalization Notes`: `None.`

## Source & Attribution

- **Title**: *Prime-Exponent Transition Geometry and Divisor Barriers Between Consecutive Highly Composite Numbers*
- **Author(s)**: Marco Mantovanelli
- **Copyright**: Copyright © 2026 Marco Mantovanelli (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2608.17045 (`arXiv:2608.17045v1`); arXiv math.NT (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

All declarations live inside `namespace Papers.arxiv_2608_17045` and are verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), building on the canonical highly composite predicate `Nat.IsHighlyComposite` from `PaperLib.NumberTheory.ArithmeticFunction.DivisorOrder` and standard `Mathlib` arithmetic, lattice, and analysis libraries.

- **Formalized results**: Every mathematical definition, lemma, proposition, theorem, corollary, and open conjecture across Sections 1–9 and Appendices A–D of `hcn_transition_geometry.tex` is formalized and proved under standard Lean axioms. This includes the computer-assisted first failure of the static half-gcd bound at the consecutive highly composite transition $48\,886\,437\,600 \to 64\,250\,746\,560$ (certified via the complete profile-minimum record scan through all 83 highly composite numbers up to $64\,250\,746\,560$), its full Appendix A geodesic-capacity anatomy ($\beta^{\mathrm{geo}} = 14/27$), and the certified $B = 10^6$ census row.
- **Computational search boundary**: The paper's external C++/Python large-scale computational search over $723\,533\,871$ profiles through $B = 10^{70}$ (`comp:gcd-stress`, `comp:global-census`, `comp:support-equality`, `comp:greedy`, and the Appendix E certificate-audit table `tab:l2-certificates`) is not re-executed inside the Lean kernel; the underlying completeness theorem (`lem:enumeration-completeness`) and every analytical certificate and scheduling algorithm used by that search are proved in full.
- **Open problems**: The three open conjectures of Section 9 (`conj:geodesic-half`, `conj:equality-classification`, `conj:greedy`) are defined as `Prop` predicates in `OpenProblems.lean` rather than assumed as axioms, accompanied by equivalent formulations, conditional implications, and concrete small-record checks.

## Module Map

Entry point: `Papers/arxiv_2608_17045.lean` (re-exports all 11 modules below).

| Module | Source Sections & Labels | Headline Lean Declarations |
|:--- |:--- |:--- |
| `Papers/arxiv_2608_17045/Basic.lean` | §2 (`sec:framework`: `lem:basic-hcn-shape`, `def:capacity`, `thm:dp`, `prop:gcd-route`, `lem:deletion-overlap`), §3 (`eq:gcd-lcm-identity`) | `IsConsecutiveHCN`, `IsExponentGeodesic`, `IsAdmissibleGeodesic`, `geodesicCap`, `optimalGeodesicCap`, `betaGeo`, `dpCap`, `dpCap_boxDelta_eq_optimalGeodesicCap`, `gcdRouteGeodesic`, `card_divisors_gcd_le_optimalGeodesicCap`, `two_zpow_neg_deletionDist_le_prod`, `card_divisors_gcd_mul_lcm` |
| `Papers/arxiv_2608_17045/Enumeration.lean` | §3 (`prop:first-half-gcd-counterexample`, $B = 10^6$ row of `tab:gcd-stress`), §8.1 (`lem:enumeration-completeness`), Appendix A (`app:first-counterexample`) | `profileMinimumScan`, `profileMinimumScan_complete`, `first_half_gcd_counterexample`, `length_profileMinimumScan_million`, `half_le_gcd_ratio_up_to_million`, `firstGcdFailOptimalPath`, `betaGeo_firstGcdFail` |
| `Papers/arxiv_2608_17045/RecordBox.lean` | §4 (`sec:record-box`: `prop:box-reflection`, `thm:record-box-gap`, `cor:tunnelling`, `prop:mandatory-deletion-upper`, `cor:vanishing-prime-obstruction`), §5.1–5.2 (`thm:one-deletion`, `prop:predecessor-barrier`) | `exponentBox`, `boxComplement`, `card_divisors_mul_boxComplement_ge`, `record_box_gap`, `IsConsecutiveHCN.tunnelling_mixed_endpoints`, `mandatory_deletion_upper_bound`, `vanishing_prime_obstruction`, `not_half_safe_of_two_vanishing_primes`, `zero_deletion_capacity`, `one_deletion_capacity`, `IsConsecutiveHCN.card_divisors_le_of_dvd_of_ne`, `IsConsecutiveHCN.recordJump_le_of_prime_dvd`, `IsConsecutiveHCN.recordJump_le_of_insertion_layer` |
| `Papers/arxiv_2608_17045/TwoDeletion.lean` | §5.3 (`def:target-repair`, `thm:l2-reduction`, `cor:l2-half-criterion`, `lem:hard-l2-patterns`), §6.1 (`thm:prime-crossing`) | `targetRepair`, `betaOrder`, `exact_two_deletion_reduction`, `exists_half_safe_geodesic_iff_targetRepair`, `hard_two_deletion_patterns_distinct`, `hard_two_deletion_patterns_same`, `prime_crossing_half_certificate`, `prime_crossing_support_equality` |
| `Papers/arxiv_2608_17045/PackingCertificate.lean` | §6.2 (`def:left-packing`, `lem:water-filling`, `thm:source-packing`, `cor:coarse-packing`) | `leftPacking`, `waterFillingAlloc`, `water_filling_maximizer`, `source_profile_packing_certificate`, `coarse_packing_support_test`, `coarse_packing_two_two_test` |
| `Papers/arxiv_2608_17045/SupportLoss.lean` | §6.3 (`lem:support-prime-floor`, `thm:small-prime-crossing`) | `support_prime_exponent_floor`, `small_prime_crossing_two`, `small_prime_crossing_three`, `small_prime_support_loss_crossing` |
| `Papers/arxiv_2608_17045/CompensatedMatching.lean` | §6.4 (`thm:compensated-matching`) | `CompensatedMatching`, `CompensatedMatching.schedule`, `CompensatedMatching.fullPath`, `compensated_deletion_matching`, `compensated_deletion_matching_unique_vanishing`, `compensated_deletion_matching_of_lt`, `exampleCompensatedMatching` |
| `Papers/arxiv_2608_17045/Scheduling.lean` | §7 (`prop:layer-decomposition`, `prop:superior-spectrum`, `lem:exchange`, `cor:insertion-eager`, `prop:greedy-counterexample`) | `primeLayers`, `IsExponentGeodesic.layer_decomposition`, `superiorObjective`, `existsUnique_maximizer_superiorObjective`, `IsAdmissibleGeodesic.exchange_del_ins`, `exists_isInsertionEager_optimalGeodesicCap`, `greedyGeodesic`, `greedy_counterexample` |
| `Papers/arxiv_2608_17045/GenericScheduling.lean` | Appendix D (`app:generic-scheduling-counterexample`, `prop:generic-scheduling-counterexample`) | `IsFeasibleItemSchedule`, `generic_scheduling_counterexample` |
| `Papers/arxiv_2608_17045/RepairFrontier.lean` | Appendix C (`sec:repair-frontier`: `def:repair-floor`, `thm:competitive-repair`, `def:frontier`, `lem:plateau-endpoint`, `prop:frontier-catalyst`, `thm:frontier-pinning`, `cor:q2-bounds`) | `repairFloor`, `leftRepairFloor`, `competitive_repair_crossing`, `primeFrontier`, `nextPrime`, `no_crossing_plateau_endpoint`, `frontierCatalystWalk`, `plateau_frontier_catalyst`, `frontier_pinning`, `second_layer_frontier_bounds` |
| `Papers/arxiv_2608_17045/OpenProblems.lean` | §9 (`sec:open`: `conj:geodesic-half`, `conj:equality-classification`, `conj:greedy`) | `GeodesicHalfEntropyConjecture`, `EqualityClassificationConjecture`, `RecordSlopeReleaseSchedulerConjecture`, `geodesicHalfEntropyConjecture_iff_log_entropy`, `betaGeo_eq_one_half_of_primeFactors_card_lt` |
