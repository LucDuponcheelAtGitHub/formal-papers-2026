# Thread Scaling of Hexaly on the TDVRPTW across Two Model Encodings (`arXiv:2608.10079v3`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical models, time-dependent routing and discretization
semantics, anytime scoring metrics, seed-dispersion statistics, process-tree CPU accounting bounds,
panel pooling laws, and quantitative benchmark table audits of Florian Rascoussier, *"Thread
Scaling of Hexaly on the TDVRPTW across Two Model Encodings. An Experimental Report: Binding
Choice, Slice-Count Choice, and Two Thread Ladders"* (`arXiv:2608.10079v3`, Version 3,
19 October 2026).

## Formalization Notes

No substantive mathematical divergences; all definitions, theorems, and benchmark table audits
follow the compiled LaTeX source (`main.tex`, `arXiv:2608.10079v3`) directly.

## Source & Attribution

- **Title**: *Thread Scaling of Hexaly on the TDVRPTW across Two Model Encodings. An Experimental
  Report: Binding Choice, Slice-Count Choice, and Two Thread Ladders*
- **Author(s)**: Florian Rascoussier
- **Copyright**: Copyright © 2026 Florian Rascoussier (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2608.10079 (`arXiv:2608.10079v3`, Version 3 dated `19/10/2026`;
  `arXiv math.OC`, 2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0)
  (https://creativecommons.org/licenses/by/4.0/, legal code:
  https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY
  4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules (`Papers/arxiv-2608.10079.lean` and
  `Papers/arxiv-2608.10079/*.lean`) and companion `README.md` is an AI-generated
  mathematical formalization adapted from the source preprint. No endorsement by or affiliation with
  the original authors or copyright holders is implied.

## Scope

- **Formalized mathematical content**:
  1. **Exact TDVRPTW travel-time and routing formulations (`TravelTime.lean`, `RoutingModel.lean`)**:
     vertex carrier `Option (Fin n)` of cardinality $n + 1$, piecewise-linear arrival evaluation
     `pwlMinEval` with the duplicate-abscissa minimum convention, continuity, Lipschitz bounds, and
     FIFO slope criteria; continuous Ichoua–Gendreau–Potvin speed-law integration
     `speedIntegralArrival` with strict FIFO preservation, $v_{\max}/v_{\min}$ Lipschitz regularity,
     and exact 4-knot piecewise-linear representation for two-zone piecewise-constant speed laws;
     the Tier-1 external-function schedule model with lexicographic objective
     `(totalScheduleLateness, totalScheduleDuration)` in `ℝ ×ₗ ℝ`; and the authoritative MAMUT
     reference checker `checkerScheduleDuration` with compact attainment of optimal depot departures,
     dominance over zero-lateness Tier-1 schedules, and concrete two-client strict-FIFO witnesses
     demonstrating strict waiting-time elimination and strict Tier-1/checker order inversion.
  2. **Anytime squeezed-gap scoring and seed dispersion (`ScoringMetrics.lean`)**: squeezed gap
     $\varrho(z, z^*) = (z - z^*) / (z + z^*)$ (`squeezedGap`, `finalSqueezedGap` with washout value
     $1$) and classic relative gap $g(z, z^*) = (z - z^*) / z^*$, their exact Möbius order
     isomorphism $(-1, \infty) \simeq_o (-1, 1)$, washout limit versus unboundedness of $g$,
     reciprocal-ratio antisymmetry $\varrho(cz^*, z^*) = -\varrho(z^*/c, z^*)$ versus classic
     asymmetry, and strict convexity of $r \mapsto 2r / (1 - r)$; sampled checker-accepted
     trajectories, antitone best-so-far envelope, and normalized primal integral $\Lambda(\Gamma)$
     (`anytimeScore`), invariance under rejected and non-improving terminal routes, pre-incumbent
     Lebesgue divergence of the classic gap, and strict Jensen convexity gap; and Bessel-unbiased
     (`n - 1`) `unbiasedSampleVar` / `unbiasedSampleStd` versus `seedRange` across 3-seed and
     10-seed grids together with 10-seed nonlinear conversion non-uniqueness.
  3. **Time-sliced TDVRPTW discretization and checker feasibility (`SlicedEncoding.lean`)**:
     equal-period slice geometry (`sliceWidth`, `sliceMidpoint`, `slicedTravelEntry`), exact table
     entry count $|\mathcal{V}| \times |\mathcal{V}| \times \psi = (n + 1)^2 \psi$ scaling linearly
     in $\psi$ and quadratically in $|\mathcal{V}|$, ties-to-even integer departure rounding
     (`FloatingPoint.roundEven`) composed with clamped slice lookup
     $\min\{\psi - 1, \max\{0, \lfloor(t_{\mathrm{dep}} - h_0)/w\rfloor\}\}$, exact internal and
     $h_1$ boundary rules, supported integer-time horizon move rejection, $O(1/\psi)$ Lipschitz
     discretization error bounds, boundary-crossing errors and adjacent-slice strict FIFO inversion
     on a continuous two-zone speed-integral model, coarse-slice ($\psi = 5$) checker washout
     ($\varrho = 1$) versus fine-slice ($\psi = 96$) checker feasibility ($\varrho < 1$), and
     general cumulative Lipschitz soundness theorems.
  4. **CPU accounting, panel pooling laws, and quantitative table audits (`ScalingAnalysis.lean`)**:
     process-tree `cpuOverWall` envelope $[0, \xi]$, single-lock / Global Interpreter Lock
     serialization bound `cpuOverWall ≤ 1` for arbitrary thread width $\xi$ and its positive-measure
     concurrency converse, host-batch co-tenancy mixture bounds on the `89 + 11` two-thread run
     split, setup-delay penalty on `anytimeScore`, two-stage instance-equal panel pooling,
     leave-one-out outlier cancellation and sign-reversal theorems, washout ($\varrho = 1$) mixture
     mean and Bessel variance decomposition, machine-checked rational audits of the published
     Tier-1, slice-study, Tier-2, and head-to-head tables, and an end-to-end joint TDVRPTW witness.
- **Empirical scope boundary**: Proprietary Hexaly Optimizer 15.0 solver executions on Grid'5000
  Intel Xeon Gold 6130 cluster nodes, external MAMUT-routing instance files, and unbundled PDF plot
  files referenced by `\includegraphics` are empirical software runs and external artifacts rather
  than formal mathematical statements; every mathematical definition, formula, statistical property,
  and numerical summary table in the compiled LaTeX source (`main.tex`) is formalized directly.

## Section-to-Module Mapping

All paper-specific declarations reside in `namespace Papers.arxiv_2608_10079` and are re-exported
by [`Papers/arxiv-2608.10079.lean`](Papers/arxiv_2608_10079/).

| Compiled Source (`main.tex`, `arXiv:2608.10079v3`) | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| §2.1–2.2 (Instances and reference values; The two Hexaly model encodings): vertex set, PWL duplicate-abscissa rule, FIFO & speed-profile integration | [`TravelTime.lean`](Papers/arxiv_2608_10079/TravelTime.lean) | `card_vertexSet`, `knotMinOrdinate`, `pwlMinEval`, `pwlMinEval_dupJump_at_one`, `continuous_pwlMinEval`, `lipschitzWith_pwlMinEval`, `monotone_pwlMinEval`, `IsFIFOArrival`, `IsStrictFIFOArrival`, `isFIFOArrival_iff_travelTime_slope`, `speedIntegralArrival`, `strictMono_speedIntegralArrival`, `lipschitzWith_speedIntegralArrival`, `twoZoneSpeed`, `speedIntegralArrival_twoZoneSpeed_eq_pwlMinEval` |
| §2.2 (The two Hexaly model encodings): TDVRPTW instance, Tier-1 lexicographic objective, MAMUT reference checker & non-equivalence | [`RoutingModel.lean`](Papers/arxiv_2608_10079/RoutingModel.lean) | `TDVRPTWInstance`, `IsWellFormedTDVRPTW`, `propagateClients`, `evalRoute`, `routeLateness`, `routeDuration`, `IsClientPartition`, `IsCapacityRespected`, `IsDepotDepartureInDomain`, `IsTier1FeasibleSchedule`, `tier1LexObjective`, `IsCheckerFeasibleRoute`, `checkerRouteDuration`, `IsCheckerFeasibleSchedule`, `checkerScheduleDuration`, `exists_optimal_checkerDeparture`, `checkerScheduleDuration_le_totalScheduleDuration`, `exists_strict_checker_dominance_two_clients`, `exists_tier1_checker_order_inversion_two_clients` |
| §2.4 (Scoring and metrics): squeezed gap $\varrho$ vs. classic gap $g$, primal integral $\Lambda(\Gamma)$, Bessel seed s.d. vs. seed range | [`ScoringMetrics.lean`](Papers/arxiv_2608_10079/ScoringMetrics.lean) | `squeezedGap`, `finalSqueezedGap`, `classicGap`, `gapToSqueezed`, `squeezedToGap`, `classicToSqueezedOrderIso`, `tendsto_squeezedGap_atTop`, `squeezedGap_mul_eq_neg_squeezedGap_div`, `strictConvexOn_squeezedToGap`, `IncumbentSample`, `instantSqueezedGap`, `anytimeScore`, `instantSqueezedGap_append_terminal_nonimproving`, `anytimeScore_append_at_deadline`, `lintegral_extendedClassicGapPlusOne_eq_top`, `squeezedToGap_anytimeScore_lt_avg_classicGap`, `unbiasedSampleVar`, `unbiasedSampleStd`, `integral_unbiasedSampleVar_eq_variance`, `finsetSeedRange_mono`, `bernoulliSeedRange_fin3_lt_fin10_and_unbiasedVar_eq`, `seedRange_squeezedToGap_comp`, `unbiasedSampleStd_squeezedToGap_tenSeedWitness_ne` |
| §2.2 & §4 (The two Hexaly model encodings; Choosing the slice count, §4.1–4.2, Table 8): time-sliced discretization, rounding, non-FIFO & $\psi = 96$ feasibility | [`SlicedEncoding.lean`](Papers/arxiv_2608_10079/SlicedEncoding.lean) | `sliceWidth`, `sliceMidpoint`, `slicedTravelEntry`, `SlicedTableIndex`, `card_slicedTableIndex`, `clampedSliceInt`, `assignedSliceFin`, `clampedSliceInt_internal_boundary`, `clampedSliceInt_horizonEnd`, `InSupportedHorizon`, `slicedArcArrival?`, `evalSlicedRoute?`, `IsTier2AcceptedMove`, `abs_slicedArrival_sub_arrival_le_of_int`, `twoZone_sliced_boundary_and_fifo_inversion`, `coarse_vs_fine_slice_checker_feasibility`, `isCheckerFeasibleSchedule_of_sliced_slack`, `exists_slice_threshold_isCheckerFeasibleSchedule_of_slack` |
| §2.3, §3, §4, §5 & §6 (Execution grid, external-function & time-sliced ladders, head-to-head comparison, conclusion, Tables 2–14): CPU/wall, GIL ceiling, pooling, washout variance & table audits | [`ScalingAnalysis.lean`](Papers/arxiv_2608_10079/ScalingAnalysis.lean) | `totalCpuTime`, `cpuOverWall`, `cpuOverWall_mem_Icc`, `cpuOverWall_le_one_of_serialized`, `volume_concurrent_pos_of_one_lt_cpuOverWall`, `tier1_twoThread_batch_mixture_audit`, `shiftTrajectory`, `anytimeScore_lt_shiftTrajectory`, `anytimeScore_singleton_setup_penalty`, `pooledMean`, `pooledSeedStd`, `pooledMean_eq_flat_sampleMean`, `outlier_cancels_unanimous_gains_iff`, `outlier_sign_reversal_iff`, `washoutMixtureSampleMean`, `washoutMixtureUnbiasedVar`, `washoutMixtureUnbiasedStd_eq_of_const_valid`, `tier1_pooled_and_outlier_audit`, `slice_study_audit`, `tier2_scaling_audit`, `headToHead_audit`, `exists_joint_tdvrptw_scaling_witness` |
