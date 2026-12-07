# Formalization of `arXiv:2602.05862v3`

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Distribution-free certificate of similarity between distributions with blurred total variation distance*
- **Author(s)**: Rohan Hore, Rina Foygel Barber
- **Copyright**: Copyright © 2026 Rohan Hore, Rina Foygel Barber (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2602.05862 (`arXiv:2602.05862v3`); arXiv stat.ML (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every compiled mathematical definition, lemma, proposition, theorem, and corollary in `main.tex` (`arXiv:2602.05862v3`) is formalized inside `namespace Papers.arxiv_2602_05862` under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with **no external axiomatized megatheorems** and zero `sorry`s.

- **Empirical / numerical figures & prose discussion**: Sections `sec:simulation` and `sec:simulation_dimension`, numerical simulation plots (`figures/blurred_tv_monotonicity.pdf`, `figures/blurred_tv_confidence_bounds_fixedh.pdf`, `figures/blurred_tv_in_highD.pdf`), schematic diagram `fig:highdim_illustration_tikz` (`highdim_illustration_tikz.tex`, illustrating the regimes of Theorem `thm:hardness_lowdim_highdim` and the large-`h` bound), and prose-only discussion (`sec:discussion`) contain no additional theorem statements beyond the mathematical bounds proved here.
- **Faithful minor convention notes**:
  - Following footnote 1 (`main.tex:386`), sample-splitting lower confidence bounds (`naiveLCB`, `mcLCB`, `uniformLCB`, `adaptiveLCBRaw`, `adaptiveLCB`) default to `0` when `n = 1` or `m = 1`, and `lem_Sigma_concentration` holds trivially for `n < 4` or `m < 4` (`main.tex:1556`).

## Module Map

| Module | Mathematical Content & Source Mapping |
| :--- | :--- |
| [`Papers.arxiv_2602_05862`](Papers/arxiv_2602_05862/) | Root export re-exporting the 16 public modules below (`BennettAux` is an internal helper module imported privately by `AdaptiveConcentration`). |
| [`ProbTV`](Papers/arxiv_2602_05862/ProbTV.lean) | Probability-scale TV extensions on `MeasureTheory.tvDist`, variational duality (`eqn:TV_as_sup`), data-processing, and translation/coupling bounds. |
| [`Defs`](Papers/arxiv_2602_05862/Defs.lean) | Smoothing kernels `IsKernel`, `scaledKernelMeasure`, `gaussianKernel` (`kernel:gaussian`), `blurredTvDist` (`def:blurred_tv`, `eqn:smoothed_TV`), `blurredDensity`, `ratioDensity`, and the Monte Carlo expectation identity. |
| [`Empirical`](Papers/arxiv_2602_05862/Empirical.lean) | Product sampling laws (`iidLaw`, `twoSampleLaw`, `randomizedSampleLaw`), empirical and split-sample measures (`empMeasure`, `splitEmpMeasure1`, `splitEmpMeasure2`), and coordinate-update/measurability lemmas. |
| [`Statistics`](Papers/arxiv_2602_05862/Statistics.lean) | `IsDFUCB`, `IsDFLCB`, `IsUniversalDFUCB`, `IsUniversalDFLCB`, `IsUniformDFUCB`, `IsUniformDFLCB` (`def:DF_confidence_bounds`), concentration constants, `shiftModulus`, `pairUStat`, `empSigma`, `popSigma` (`eqn:hat_sigma`). |
| [`Estimators`](Papers/arxiv_2602_05862/Estimators.lean) | Monotonized envelopes (`monotonizedUp`, `monotonizedLo`, `monotonizedEmpSigma`), deterministic bounds (`naiveUCB`, `naiveLCB`, `uniformUCB`, `uniformLCB`, `adaptiveUCB`, `adaptiveLCBRaw`, `adaptiveLCB`), and `unitInterval`-coded Monte Carlo bounds (`mcUCB`, `mcLCB`, `monotonizedAdaptiveUCB`). |
| [`Hardness`](Papers/arxiv_2602_05862/Hardness.lean) | Impossibility of non-trivial `[0, 1]`-valued `DF-UCB` on classical TV (`thm:hardness`): `thm_hardness_ge`, `thm_hardness`, and non-vacuity witness `thm_hardness_witness`. |
| [`TVProperties`](Papers/arxiv_2602_05862/TVProperties.lean) | Continuous variational TV (`eqn:TV_as_sup_continuous`), kernel translation continuity (`lem:dtv_pointmass`), bandwidth limit/continuity properties (`prop:blurred_tv&tv_properties`), and Gaussian monotonicity (`prop:gaussian_monotonicity`). |
| [`MetricAndApproximation`](Papers/arxiv_2602_05862/MetricAndApproximation.lean) | Pseudometric and dense-characteristic-function metric property (`prop:blurred_TV_metric` with Gaussian witness), smooth density class `IsSmoothDensity`, and quantitative approximation/gap bounds (`thm:blurred_tv_approximation`, `eq:tv_blurred_tv_gap`). |
| [`EmpiricalConvergence`](Papers/arxiv_2602_05862/EmpiricalConvergence.lean) | 1-Wasserstein coupling bound (`lem:dtvh_via_coupling`), quantitative empirical rate (`thm:blurred_TV_convergence_with_rate` + moment corollary), asymptotic convergence (`thm:blurred_TV_convergence_asymptotic`), two-sided sample-splitting bound (`lem:bounding_TV_bw_emp_and_orig`), and expected empirical two-sided inequality (`prop:E_inequality`). |
| [`ConfidenceBounds`](Papers/arxiv_2602_05862/ConfidenceBounds.lean) | Fixed-bandwidth McDiarmid confidence bounds (`thm:naive_confidence_bounds`). |
| [`MonteCarloExpectations`](Papers/arxiv_2602_05862/MonteCarloExpectations.lean) | Measurability, bounded differences, unbiasedness, and Fubini tail bounds for Monte Carlo blurred TV estimators. |
| [`MonteCarloBounds`](Papers/arxiv_2602_05862/MonteCarloBounds.lean) | Fixed-bandwidth Monte Carlo `DF-UCB` and extended `DF-LCB` (`thm:monte_carlo_ucb`). |
| [`BennettAux`](Papers/arxiv_2602_05862/BennettAux.lean) | Self-contained Bennett and Bernstein exponential-moment helper lemmas imported privately by `AdaptiveConcentration`. |
| [`AdaptiveConcentration`](Papers/arxiv_2602_05862/AdaptiveConcentration.lean) | Coordinatewise Bernstein inequality (`lem:Bernstein`) and order-2 U-statistic variance concentration (`lem:Sigma_concentration`). |
| [`UniformAndAdaptiveBounds`](Papers/arxiv_2602_05862/UniformAndAdaptiveBounds.lean) | Finite-grid uniform warm-up, level-crossing bandwidths, uniform-in-bandwidth bounds (`thm:ucb_uniform`), bandwidth-adaptive bounds (`thm:ucb_bandwidth_adaptive`), and combined monotonized adaptive Monte Carlo UCB (`thm:UCB_and_LCB_monotonized_TV`). |
| [`HighDimensional`](Papers/arxiv_2602_05862/HighDimensional.lean) | Sample-to-resample reduction (`lem:apply_sample_resample`), large-`h` Gaussian bound (`sec:curse_of_dimensionality`), and unit-ball curse of dimensionality (`IsBoundedBallDensity`, `thm:hardness_lowdim_highdim`). |
| [`EffectiveDimension`](Papers/arxiv_2602_05862/EffectiveDimension.lean) | Effective-dimension invariance and approximate-support projection residual bound for Gaussian blurred TV (`thm:blurred_tv_depends_on_eff_dimension`). |

## Formalization Notes

None.
