# Shifting Distributions via Poisson Races (`arXiv:2608.26996v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Amir Yehudayoff's note *"A note on shifting distributions via Poisson races"* (`arXiv:2608.26996v1`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *A note on shifting distributions via Poisson races*
- **Author(s)**: Amir Yehudayoff
- **Copyright**: Copyright © 2026 Amir Yehudayoff (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2608.26996 (`arXiv:2608.26996v1`); arXiv math.PR (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` (`## Formalization Notes`) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

All compiled definitions, intermediate constructions, Poisson-process properties, simulator bounds, remarks, main theorem, and coin-biasing separation examples in `Correlation_Expo.tex` are formalized in Lean 4 inside `namespace Papers.arxiv_2608_26996`, built over Mathlib's `PMF`, `Measure`, `HasLaw`, `iIndepFun`, `expMeasure`, `InformationTheory.klDiv`, and `MeasureTheory.tvDist`, together with `TauCeti` and `PaperLib` Poisson random measure and renewal arrival infrastructure.

## Module Map

- `Papers/arxiv-2608.26996.lean`: top-level entry module re-exporting all six submodules.
- `Papers/arxiv-2608.26996/Defs.lean`: base-2 Kullback–Leibler divergence (`klDivBase2`, `klDivBase2ENNReal`), $\ell_1$ distance (`l1Dist`, bridged to `MeasureTheory.tvDist`), simulator predicate (`IsSimulator`), expected logarithmic cost (`simulatorCost`, `simulatorCostENNReal`), rate-1 Poisson arrival sequences (`IsUnitPoissonArrivals`), and the Poisson-race index (`likelihoodRatio`, `scaledArrival`, `poissonRaceIndex`).
- `Papers/arxiv-2608.26996/LowerBounds.lean`: Section 4 lower bounds (`tv_lower_bound_ennreal`, `tv_lower_bound`, `extremal_distribution_log_bound`, `factorial_log2_lower_bound`, `kl_lower_bound_ennreal`, `kl_lower_bound`, `cost_lower_bound_ennreal`, `cost_lower_bound`, and `klDivBase2ENNReal_ne_top_of_isSimulator`).
- `Papers/arxiv-2608.26996/PoissonRace.lean`: Sections 2 and 3.1 Poisson marking (`markedArrivalMeasure`, `isPoissonRandomMeasure_markedArrivalMeasure`, `markedSubprocess`, `markedSubprocess_iIndepFun`, `markedSubprocess_isPoissonRandomMeasure`), dilation (`dilatedSubprocess`, `isPoissonRandomMeasure_dilatedSubprocess`), exponential race (`firstDilatedArrival`, `hasLaw_firstDilatedArrival`, `iIndepFun_firstDilatedArrival`), and distributional correctness (`hasLaw_poissonRace_winner`, `poissonRace_isSimulator`).
- `Papers/arxiv-2608.26996/PoissonCounts.lean`: Section 3.2 conditional arrival counts prior to the winning arrival time on each winner fiber (`measurable_eval_Iio`, `measurable_comp_nat_sub_one`, `lintegral_markedSubprocess_Iio_on_fiber`).
- `Papers/arxiv-2608.26996/UpperBound.lean`: Section 3.2 expected index formula (`lintegral_poissonRaceIndex_on_fiber`), integrability (`integrable_poissonRaceIndex`, `integrable_logb_poissonRaceIndex`), Section 3.2 Remark (`expected_poissonRaceIndex_le`), and expected logarithmic cost upper bounds (`poissonRace_cost_upper_bound_sharp`, `poissonRace_cost_upper_bound`).
- `Papers/arxiv-2608.26996/MainTheorem.lean`: Section 2 dilation and superposition properties (`ae_pos_strictMono_of_isUnitPoissonArrivals`, `isPoissonRandomMeasure_of_isUnitPoissonArrivals`, `isPoissonRandomMeasure_dilate_rate`, `isPoissonRandomMeasure_finsetSum_rates`), canonical product probability space (`poissonRaceMeasure`, `poissonRaceSample`, `poissonRaceArrivals`), Section 1 Main Theorem (`main_upper_bound_sharp`, `main_upper_bound`, `main_lower_bound_ennreal`, `main_lower_bound`, `no_simulator_of_klDiv_eq_top`, `main_theorem`), Section 1 coin-biasing separation examples (`no_universal_kl_upper_bound`, `exists_simulator_cost_lt_klDiv`), and non-vacuity witness (`nonvacuity_poissonRace_nontrivial`).

## Formalization Notes

None.
