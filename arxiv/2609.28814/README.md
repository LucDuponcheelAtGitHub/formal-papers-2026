# Formalization of `arXiv:2609.28814v3`

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete Lean 4 formalization of Víctor J. Maciá, *"Wiman-Valiron inequalities in the unit disk outside sets of finite logarithmic measure"* (`arXiv:2609.28814v3`, `arXiv math.CV`, October 2026), verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Wiman-Valiron inequalities in the unit disk outside sets of finite logarithmic measure*
- **Author(s)**: Víctor J. Maciá
- **Copyright**: Copyright © 2026 Víctor J. Maciá (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.28814 (`arXiv:2609.28814v3`); arXiv math.CV (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every compiled definition, lemma, proposition, theorem, corollary, and mathematical remark in `wiman_valiron_finite_log_measure.tex` (`arXiv:2609.28814v3`) is formalized in full, reusing canonical `Mathlib` probability/measure/analytic infrastructure and `PaperLib` carriers (`Complex.circleMaxNorm` and `Real.iteratedLog`).

## Formalization Notes

None.

## Module Inventory

| Module | Contents |
|:--- |:--- |
| `Papers/arxiv_2609_28814.lean` | Public umbrella re-exporting all seven modules |
| `Papers/arxiv_2609_28814/Defs.lean` | `taylorCoeffAtZero`, `diskMaxModulus`, `maxTerm`, `normGrowthCoeff`, `coeffMajorant`, majorant reduction, `IsAdmissibleAux` |
| `Papers/arxiv_2609_28814/LogMeasure.lean` | `diskLogMeasure`, `HasFiniteLogMeasure`, `logDensity`, density-zero vs finite-measure counterexample, `iteratedLogAux`, general-radius rescaling |
| `Papers/arxiv_2609_28814/Khinchin.lean` | `khinchinPMF`, `khinchinMeasure`, `khinchinMean`, `khinchinVar`, lattice atom lemma, Rosenbloom estimate & geometric-series optimality, `fulcrum`, tilting & rescaled cumulants |
| `Papers/arxiv_2609_28814/GrowthLemma.lean` | Exceptional-set growth lemma (`growthExceptional_measure_le`), double boundary calculus (`boundary_calculus_bound`), coordinate transfer `t = e^{-e^{-x}}` (`hasFiniteLogMeasure_transfer`) |
| `Papers/arxiv_2609_28814/GeneralBound.lean` | Iterated-log admissibility (`isAdmissibleAux_iteratedLogAux`, `K = 2`), `admissibleWeight` bounds, `variance_bound_before_main`, `general_L_bound` |
| `Papers/arxiv_2609_28814/MainResults.lean` | `disk_wiman_valiron` (`C = 64√3`), `disk_wiman_valiron_power`, `disk_wiman_valiron_common_exceptional_set`, `disk_two_auxiliary_functions` (`C = 32/3`), general-radius & bounded-nonzero extensions |
| `Papers/arxiv_2609_28814/Sharpness.lean` | Sharpness via `hardyExample` (`M(f, t) ~ 2√π A(t) √(log A(t))`), impossibility of `β < 1/2`, necessity of `(1 - t)⁻¹` via `geomUnitDisk` |

## Statement Map

- **Section 1**
  - Theorem 1.1 (`thm:disk_wiman_valiron`, `eq:disk_iterated`): `Papers.arxiv_2609_28814.disk_wiman_valiron`, `Papers.arxiv_2609_28814.disk_wiman_valiron_exists_const`
  - Corollary 1.2 (`cor:power`, `eq:disk_power`): `Papers.arxiv_2609_28814.disk_wiman_valiron_power`
  - Logarithmic measure vs. logarithmic density (`eq:log_measure`, L72–81): `Papers.arxiv_2609_28814.tendsto_logDensity_zero`, `Papers.arxiv_2609_28814.counterexampleLogDensitySet_infinite_logMeasure`, `Papers.arxiv_2609_28814.tendsto_logDensity_counterexample`
- **Section 2**
  - Majorant reduction (`L193–203`): `Papers.arxiv_2609_28814.diskMaxModulus_le_coeffMajorant`, `Papers.arxiv_2609_28814.diskMaxModulus_coeffMajorant_eq`, `Papers.arxiv_2609_28814.maxTerm_coeffMajorant_eq`, `Papers.arxiv_2609_28814.tendsto_coeffMajorant_atTop`, `Papers.arxiv_2609_28814.exists_two_ne_zero_taylorCoeffAtZero`
  - Lemma 2.1 (`lem:lattice`, `eq:lattice_atom`): `Papers.arxiv_2609_28814.lattice_atom_bound`
  - Rosenbloom bound & optimality (`eq:maxterm_variance`, L248–252): `Papers.arxiv_2609_28814.diskMaxModulus_le_maxTerm_variance`, `Papers.arxiv_2609_28814.diskMaxModulus_le_sixteen_thirds_maxTerm_variance`, `Papers.arxiv_2609_28814.khinchinVar_geomSeries`, `Papers.arxiv_2609_28814.tendsto_geomSeries_ratio`
  - Fulcrum (`eq:fulcrum_mean`, L255–260): `Papers.arxiv_2609_28814.hasDerivAt_fulcrum`, `Papers.arxiv_2609_28814.hasDerivAt_deriv_fulcrum`, `Papers.arxiv_2609_28814.strictMonoOn_fulcrum`, `Papers.arxiv_2609_28814.strictConvexOn_fulcrum`, `Papers.arxiv_2609_28814.tendsto_fulcrum_atTop`
  - Lemma 2.2 (`lem:exceptional`, `eq:exceptional_lemma`): `Papers.arxiv_2609_28814.growthExceptional_measure_le`, `Papers.arxiv_2609_28814.growthExceptional_deriv_measure_le`
  - Lemma 2.3 (`lem:cumulants`, `eq:tilting_translation`, `eq:rescaled_cumulants`): `Papers.arxiv_2609_28814.khinchinMeasure_tilted`, `Papers.arxiv_2609_28814.tilting_translation_cgf`, `Papers.arxiv_2609_28814.rescaled_expectation_eq`, `Papers.arxiv_2609_28814.rescaled_variance_eq`
  - Proposition 2.4 (`prop:boundary_calculus`, `eq:general_composition`): `Papers.arxiv_2609_28814.boundary_calculus_bound`
  - Coordinate measure transfer (`eq:measure_transfer_density`, L372–377): `Papers.arxiv_2609_28814.mul_neg_log_div_one_sub_le_one`, `Papers.arxiv_2609_28814.inv_neg_log_le_inv_one_sub`, `Papers.arxiv_2609_28814.diskLogMeasure_image_logCoordMap`, `Papers.arxiv_2609_28814.hasFiniteLogMeasure_transfer`
- **Section 3**
  - Definition 3.1 (`def:admissible`, `eq:L_integral`, `eq:L_composition`): `Papers.arxiv_2609_28814.IsAdmissibleAux`, `Papers.arxiv_2609_28814.IsAdmissibleAux.tendsto_atTop`, `Papers.arxiv_2609_28814.IsAdmissibleAux.mono_threshold`
  - Lemma 3.2 (`lem:iterated_admissible`, `eq:auxiliary_logarithms`): `Papers.arxiv_2609_28814.isAdmissibleAux_iteratedLogAux`
  - Lemma 3.3 (`lem:L_growth`, `eq:W_bounds`): `Papers.arxiv_2609_28814.monotoneOn_admissibleWeight`, `Papers.arxiv_2609_28814.admissibleWeight_mul_three_le`, `Papers.arxiv_2609_28814.log_admissibleWeight_isBigO`, `Papers.arxiv_2609_28814.log_admissibleWeight_isLittleO`
  - Lemma 3.4 (`lem:variance_bound_before_main`, `eq:variance_bound_inlemma`): `Papers.arxiv_2609_28814.variance_bound_before_main`
  - Theorem 3.5 (`thm:general_L`, `eq:general_L_result`): `Papers.arxiv_2609_28814.general_L_bound`
- **Section 4**
  - Remark (`A common exceptional set`, L571–598): `Papers.arxiv_2609_28814.disk_wiman_valiron_common_exceptional_set`
  - Corollary 4.1 (`cor:two_auxiliary`, `eq:two_auxiliary_majorant`, `eq:two_auxiliary`): `Papers.arxiv_2609_28814.disk_two_auxiliary_functions`
- **Section 5**
  - Proposition 5.1 (`prop:sharpness`, `eq:sharp_count`, L732–800): `Papers.arxiv_2609_28814.diskMaxModulus_hardyExample_isEquivalent`, `Papers.arxiv_2609_28814.no_disk_power_exponent_lt_half`
  - Necessity of `(1 - t)⁻¹` (`L66–68, L802`) & endpoint remark (`L804–813`): `Papers.arxiv_2609_28814.no_bound_without_inv_one_sub`, `Papers.arxiv_2609_28814.hardyExample_eventually_le_mul_sqrt_log`
  - Section 5.2 (other radii `0 < R < ∞` and bounded nonzero functions, L815–827): `Papers.arxiv_2609_28814.general_L_bound_radius`, `Papers.arxiv_2609_28814.disk_wiman_valiron_radius`, `Papers.arxiv_2609_28814.disk_wiman_valiron_power_radius`, `Papers.arxiv_2609_28814.disk_two_auxiliary_functions_radius`, `Papers.arxiv_2609_28814.disk_wiman_valiron_common_exceptional_set_radius`, `Papers.arxiv_2609_28814.general_L_bound_of_bdd_ne_zero`, `Papers.arxiv_2609_28814.disk_wiman_valiron_of_bdd_ne_zero`, `Papers.arxiv_2609_28814.disk_wiman_valiron_power_of_bdd_ne_zero`, `Papers.arxiv_2609_28814.disk_two_auxiliary_of_bdd_ne_zero`
