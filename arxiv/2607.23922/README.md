# Scalable No-Stockout Charging Scheduling for Battery Swapping Under Time-of-Use Prices

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical formulations, exact equivalence theorems, column-generation
pricing equations, rolling-window controller equivalence, and evaluation metrics of Cho, Cho, Lee,
Sim, and Seo (`arXiv:2607.23922v2`), proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Scalable No-Stockout Charging Scheduling for Battery Swapping Under Time-of-Use Prices*
- **Author(s)**: Eunbin Cho, Junki Cho, Hakjin Lee, Jaehoon Sim, Junghoon Seo
- **Copyright**: Copyright © 2026 Eunbin Cho, Junki Cho, Hakjin Lee, Jaehoon Sim, Junghoon Seo (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2607.23922 (`arXiv:2607.23922v2`); arXiv cs.CE (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Scope**: Formalizes all compiled mathematical definitions, optimization models, and theoretical
  results from Sections 3–6 of `arXiv:2607.23922v2`: the discrete-time swapping station model
  (`sec:system-model`), the full MILP formulation Model F (`prob:compact-milp-paper`), the reduced
  MILP formulation Model R (`fig:reduced-milp-box`), exact feasibility and optimal-value
  equivalence (`prop:equivalence`), the set-partitioning path master problem (`prob:path-master-paper`)
  and bidirectional path decomposition (`Section 5.1`–`5.2`), reduced-cost step decomposition and
  exact dynamic-programming pricing (`eq:reduced-cost-paper`–`eq:pricing-dp-paper`), rolling-window
  carry-in equivalence (`sec:controllers`), service-reliability and ex-post optimality-gap metrics
  (`sec:metrics-protocol`, `sec:frontier`), and a concrete non-vacuity witness (`exampleStation`).
  Empirical simulation benchmarks and solver runtime tables in Section 6 are outside scope.

## Module Map

| File | Source Sections | Main Declarations (`Papers.arxiv_2607_23922`) |
|:--- |:--- |:--- |
| `Papers/arxiv-2607.23922.lean` | Umbrella | Publicly re-exports all seven modules below |
| `Papers/arxiv-2607.23922/Model.lean` | Sections 3, 4.1–4.2 (`prob:compact-milp-paper`, `fig:reduced-milp-box`) | `StationInstance`, `returnEpoch`, `stateEpochs`, `opSlots`, `compatBatteries`, `compatChargers`, `feasiblePairs`, `returnJobs`, `feasibleStarts`, `objF`, `objR`, `IsFeasibleF`, `IsFeasibleR`, `dimF`, `dimR`, `dimR_le_dimF` |
| `Papers/arxiv-2607.23922/Reduction.lean` | Sections 3.1, 4.3 (`prop:equivalence`) | `avail_eq_closed_form`, `gHat_eq_sub`, `partition_algebraic_identity`, `feasibleR_to_feasibleF`, `feasibleF_to_feasibleR`, `same_feasible_projection`, `objF_eq_objR_of_isFeasibleF`, `obj_image_eq`, `sInf_obj_eq`, `objR_mono_duration` |
| `Papers/arxiv-2607.23922/RollingHorizon.lean` | Section 5.6 (`sec:controllers`) | `CarryInState`, `RollingWindowModel`, `RollingWindowModel.IsFeasibleF`, `RollingWindowModel.IsFeasibleR`, `RollingWindowModel.rolling_window_equivalence` |
| `Papers/arxiv-2607.23922/PathDecomposition.lean` | Sections 5.1–5.3 forward | `BatteryPath`, `pathDelta`, `pathOcc`, `pathCost`, `IsFeasiblePathMaster`, `pathMasterObj`, `IsFeasibleRestrictedMaster`, `restrictedMasterObj`, `restrictedMaster_to_pathMaster_of_zero_artificial`, `pathToY`, `pathToSigma`, `pathToAvail`, `path_block_disjoint`, `feasiblePathMaster_to_feasibleR`, `pathMasterObj_eq_objR_pathToSigma` |
| `Papers/arxiv-2607.23922/PathEquivalence.lean` | Section 5.2 reverse (`prob:path-master-paper`) | `feasibleR_to_feasiblePathMaster`, `pathMaster_obj_image_eq`, `sInf_pathMaster_obj_eq` |
| `Papers/arxiv-2607.23922/PricingDP.lean` | Sections 5.3–5.4 (`eq:reduced-cost-paper`–`eq:pricing-dp-paper`) | `DualMultipliers`, `adjSlotCost`, `adjPathCost`, `reducedCost`, `stepAdjCost`, `adjPathCost_nonempty_eq`, `transitionCost`, `terminalCost`, `predSet`, `dpCostWithNhd`, `dpCost`, `dpCost_le_dpCostWithNhd`, `bandPredSet`, `bandDpCost`, `dpCost_le_bandDpCost`, `bandDpCost_eq_dpCost_of_card_le`, `PartialBatteryPath`, `dpCost_le_partialAdjCost`, `exists_partialPath_dpCost_eq`, `minDpReducedCost`, `min_reducedCost_eq_dp`, `minDpReducedCost_eq_sInf_reducedCost` |
| `Papers/arxiv-2607.23922/MetricsAndWitness.lean` | Section 6 (`sec:metrics-protocol`, `sec:frontier`) | `dayReliability`, `swapServiceRate`, `dayReliability_eq_one_iff_swapServiceRate_eq_one`, `costPremium`, `costReduction`, `ex_post_optimality_gap_bound`, `exampleStation`, `exampleSolF_isFeasibleF`, `exampleSolR_isFeasibleR`, `exampleStation_objF_eq_objR` |
