# Formalization of `arXiv:2603.16037`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Stathis Chadjiconstantinidis and Apostolos Bozikas, *"On the
cumulative residual interval entropy of doubly truncated random variables"*
(`arXiv:2603.16037`, `ArXiv.tex`, `fig5.1.png`, `fig5.2.png`).
Compiled manuscript claims that fail under all standing hypotheses (together with strictly
dependent downstream results—specifically Corollary 10 and Corollary 9's global `IsICRIE`
branch) are formally disproved or omitted as detailed in
[Formalization Notes](#formalization-notes).

## Source & Attribution

- **Title**: *On the cumulative residual interval entropy of doubly truncated random variables*
- **Author(s)**: Stathis Chadjiconstantinidis, Apostolos Bozikas
- **Copyright**: Copyright © 2026 Stathis Chadjiconstantinidis, Apostolos Bozikas (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2603.16037 (`arXiv:2603.16037v1`); arXiv math.PR (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
- **Metadata & TeX Note**: `arxiv_metadata.json` is absent and `SOURCE_LICENSE.txt` records `arXiv ID: 2603.16037` (`Publication Date: 2026-03-17`) without an explicit `vN` version suffix; `ArXiv.tex` contains all compiled prose and results in `L1–1458` (with a duplicate `\end{document}` at `L1458, L1460`).

## Scope

- **Formalized scope**: Scoped formalization of all sound results in Sections 1–5 of `arXiv:2603.16037` inside
  `namespace Papers.arxiv_2603_16037`, covering every valid compiled definition, lemma,
  proposition, theorem, corollary, example, remark, Table 1 (all 72 numerical entries and
  row/column monotonicity), Figures 5.1 and 5.2, and `[0, ∞)` joint domain witnesses,
  together with formal counterexamples and repaired statements for every mathematical
  discrepancy identified in the source manuscript (see [Formalization Notes](#formalization-notes)).

## Canonical Upstream Carriers

All statements reuse shared upstream carriers from `Mathlib`, `TauCeti`, and `PaperLib`:

- **Probability, Calculus & Information Theory (`Mathlib`, `TauCeti`)**: `Measure ℝ`,
  `ProbabilityTheory.cdf`, `ProbabilityTheory.cond`, `ProbabilityTheory.variance`,
  `ProbabilityTheory.covariance`, `ProbabilityTheory.HasLaw`,
  `TauCeti.Probability.uniformMeasure`, `ProbabilityTheory.expMeasure`,
  `ProbabilityTheory.betaMeasure`, `ProbabilityTheory.paretoMeasure`,
  `MeasureTheory.Measure.equilibriumExcessLaw`, `Real.negMulLog`, `InformationTheory.klFun`,
  `ConvexOn.slope_le_of_hasDerivWithinAt`.
- **Reliability, Stochastic Orders & Correlation (`PaperLib`)**:
  `ProbabilityTheory.survivalFun`, `ProbabilityTheory.cumHazardFun`,
  `ProbabilityTheory.meanResidualLife`, `IsIFR`, `IsDFR`, `IsIMRL`, `IsDMRL`, `IsNBU`, `IsNWU`,
  `StochOrderLe`, `HazardRateLe`, `MrlOrderLe`, `IsLikelihoodRatioDominated`,
  `IsIncreasingConvexOrder`, `IsStochasticallyDominated`, `thresholdExcessMeasure`, and
  `PaperLib.Statistics.Dependence.Correlation.abs_covariance_le_sqrt_variance_mul`.

## Module Architecture

| Module | Contents |
|---|---|
| [`../arxiv-2603.16037.lean`](Papers/arxiv_2603_16037/) | Root umbrella re-exporting all 20 modules |
| [`Defs.lean`](Papers/arxiv_2603_16037/Defs.lean) | Secs. 1–2: $D_X$, $X_{\tau_1,\tau_2}$, $X_{(\tau_1,\tau_2)}$, CRIE/CRE/DCRE/CPIE, `IsNBUE`/`IsNWUE`, orders, $h_{X,1}, h_{X,2}, m_{X,1}, m_{X,2}, \mu_X$, eqs. (6)–(10) |
| [`GeneralizedHazard.lean`](Papers/arxiv_2603_16037/GeneralizedHazard.lean) | Sec. 2: Lemmas 1–5, Remark 3, eqs. (11)–(15), `equilibriumMeasure` |
| [`Representations.lean`](Papers/arxiv_2603_16037/Representations.lean) | Secs. 3.1–3.2: eqs. (16)–(22), (30), Examples 1–2, Theorems 1–2, Corollary 1 |
| [`Transformations.lean`](Papers/arxiv_2603_16037/Transformations.lean) | Secs. 3.3–3.4: eqs. (23)–(27), Def. 4, `cumHazardFun` bridges, Theorem 3, Remark 4, Theorem 4, Proposition 1 |
| [`Bounds.lean`](Papers/arxiv_2603_16037/Bounds.lean) | Sec. 4 (Part 1): Theorems 5–6, Corollaries 2–5, Propositions 2–5, Remarks 5–6 |
| [`Comparisons.lean`](Papers/arxiv_2603_16037/Comparisons.lean) | Sec. 4 (Part 2A) + Sec. 1/2: Props. 6–7, Cor. 6, Remarks 7–8, Thm. 7, $\tau_2 \to \infty$ limits, Lemma 4 $(\ge)$ |
| [`HazardComparisons.lean`](Papers/arxiv_2603_16037/HazardComparisons.lean) | Sec. 4 (Part 2B): Theorem 8, Proposition 8, Proposition 9, `propOddsMeasure`, Lomax witnesses |
| [`Monotonicity.lean`](Papers/arxiv_2603_16037/Monotonicity.lean) | Sec. 5: Def. 5, eqs. (43)–(49), (51), Theorems 9 and 11, Props. 10–11, Cors. 7–9, Ex. 3 / Figs. 5.1–5.2, Remark 9 |
| [`MonotonicityMaps.lean`](Papers/arxiv_2603_16037/MonotonicityMaps.lean) | Sec. 5: Theorem 10 (eq. (50)) on `[0, ∞)` (`Set.Ici 0`) for increasing concave maps |
| [`Examples.lean`](Papers/arxiv_2603_16037/Examples.lean) | Ex. 1 closed forms & monotonicity, `0 < c < 1` Beta boundary, `[0, ∞)` joint witnesses for Thm. 4 / Prop. 7 / Thm. 10 |
| [`LogBounds.lean`](Papers/arxiv_2603_16037/LogBounds.lean) | Kernel-reducible rational Taylor bounds for `Real.exp` and lookup-table bounds for `Real.negMulLog` |
| [`Quadrature.lean`](Papers/arxiv_2603_16037/Quadrature.lean) | Partition-based secant-tangent quadrature framework (`ConvexOn.slope_le_of_hasDerivWithinAt`) |
| [`QuadratureBeta.lean`](Papers/arxiv_2603_16037/QuadratureBeta.lean) | Pure-`Nat` binary-search 10th-root quadrature certifier `checkBeta03` for `Beta(3/10, 1)` |
| [`QuadratureExp.lean`](Papers/arxiv_2603_16037/QuadratureExp.lean) | Linear-time pure-`Nat` quadrature certifier `checkExp1` for `Exp(1)` |
| [`QuadratureLomax.lean`](Papers/arxiv_2603_16037/QuadratureLomax.lean) | Pure-`Nat` quadrature certifier `checkLomax` for `Lomax(1, α)` |
| [`Table1ClosedForm.lean`](Papers/arxiv_2603_16037/Table1ClosedForm.lean) | Certified values, exact 5-decimal agreement, and grid monotonicity for the 27 closed-form Table 1 cells |
| [`Table1Quadrature.lean`](Papers/arxiv_2603_16037/Table1Quadrature.lean) | Certified enclosures (`≤ 5e-4`), grid monotonicity, and Lomax discrepancy for the 45 quadrature Table 1 cells |
| [`Errata.lean`](Papers/arxiv_2603_16037/Errata.lean) | Counterexamples: endpoint/ICRIE vacuity, Lemma 3(ii), Lemma 4, Def. 4, Thm. 4, Rems. 6(i)/7/8, Prop. 7, Thm. 7 |
| [`ErrataComparisons.lean`](Papers/arxiv_2603_16037/ErrataComparisons.lean) | Sec. 4 comparison counterexamples: Theorem 8(ii), Proposition 8, Proposition 9 / Theorem 8(i) sensitivity |
| [`ErrataMonotonicity.lean`](Papers/arxiv_2603_16037/ErrataMonotonicity.lean) | Sec. 5 counterexamples: Theorem 10 (convex map), Theorem 11, Corollary 10 |

## Source-to-Lean Mapping

| Source Item (`ArXiv.tex`) | Lean Declaration(s) | Module |
|---|---|---|
| Def. 1 (L138), eqs. (2)–(5), limits | `intervalDomain`, `truncIntervalMeasure`, `residualIntervalMeasure`, `cre`, `cre_nonneg`, `dcre`, `dcre_nonneg`, `dcre_zero_eq_cre`, `dcre_eq_cre_cond`, `crie`, `crie_nonneg`, `crie_eq_integral_truncIntervalMeasure`, `crie_eq_cre_truncIntervalMeasure`, `crie_eq_cre_residualIntervalMeasure`, `tendsto_crie_atTop_dcre`, `tendsto_crie_zero_atTop_cre` | `Defs`, `Comparisons` |
| Remark 1 (L163) | `modifiedCrie`, `modifiedCrie_def`, `one_lt_survivalFun_div_of_survivalFun_pos` | `Defs` |
| Remark 2 (L183) | `cumulativePastEntropy`, `dynamicCumulativePastEntropy`, `cumulativePastIntervalEntropy`, `cumulativePastIntervalEntropy_eq_dynamicCumulativePastEntropy` | `Defs` |
| Def. 2 (L230) | `IsNBUE`, `IsNWUE`, `isNBUE_of_isDMRL`, `isNBUE_of_isIFR`, `isNBUE_of_isNBU`, `isNWUE_of_isIMRL`, `isNWUE_of_isDFR`, `isNWUE_of_isNWU` (plus `PaperLib` classes) | `Defs` |
| Def. 3 (L242) | `stochasticOrder_hierarchy_withDensity` (plus `PaperLib` orders) | `Defs` |
| Sec. 2 eqs. (6)–(10) | `hazardRate`, `genFailureRate`, `genFailureRateRight`, `tendsto_genFailureRate_atTop`, `dtMrl`, `dtMpl`, `dtMean`, `dtMrl_eq_integral_ratio`, `dtMrl_eq_integral_survivalFun_sub`, `dtMrl_pos`, `dtMean_eq_add_dtMrl`, `dtMean_eq_sub_dtMpl`, `dtMrl_eq_density_integral`, `dtMrl_add_dtMpl`, `hasDerivAt_dtMrl_left`, `genFailureRate_eq_one_add_deriv_dtMrl_div` | `Defs` |
| Lemma 1 (L309), eqs. (11)–(12) | `genFailureRate_inversion_ratio`, `dtMrl_eq_integral_exp_neg_genFailureRate` | `GeneralizedHazard` |
| Lemma 2 (L331) | `antitoneOn_shift_ratio_of_monotoneOn_genFailureRate`, `monotoneOn_shift_ratio_of_antitoneOn_genFailureRate`, `monotoneOn_genFailureRate_of_antitoneOn_shift_ratio`, `antitoneOn_genFailureRate_of_monotoneOn_shift_ratio`, `antitoneOn_dtMrl_of_monotoneOn_genFailureRate`, `not_monotoneOn_dtMrl_of_continuous`, `not_antitoneOn_genFailureRate_of_continuous` | `GeneralizedHazard`, `Errata` |
| Lemma 3 (L363), eqs. (13)–(14) | `dtExpectation_eq_add_integral_deriv_ratio`, `stochOrderLe_truncIntervalMeasure_of_genFailureRate_le`, `integral_truncIntervalMeasure_le_of_genFailureRate_le`, `integral_truncIntervalMeasure_le_of_genFailureRate_le_antitone`, `integral_truncIntervalMeasure_le_of_genFailureRate_ge_antitone`, `erratum_lemma3_decreasing_false` | `GeneralizedHazard`, `Errata` |
| Remark 3 (L393) | `genFailureRate_le_of_isLikelihoodRatioDominated`, `isLikelihoodRatioDominated_iff_genFailureRate_le`, `isIncreasingConvexOrder_truncIntervalMeasure_of_lr` | `GeneralizedHazard` |
| Lemma 4 (L413), eq. (15) | `gfrRatio`, `monotoneOn_gfrRatio_of_genFailureRate_le`, `genFailureRate_le_of_monotoneOn_gfrRatio`, `antitoneOn_gfrRatio_of_genFailureRate_ge`, `genFailureRate_ge_of_antitoneOn_gfrRatio`, `erratum_lemma4_not_increasing` | `GeneralizedHazard`, `Comparisons`, `Errata` |
| Lemma 5 (L432) | `equilibriumMeasure`, `equilibriumPDFReal`, `equilibriumMeasure_eq_withDensity_ofReal`, `survivalFun_equilibriumMeasure`, `genFailureRate_equilibriumMeasure_le_of_isDFR`, `le_genFailureRate_equilibriumMeasure_of_isIFR` | `GeneralizedHazard`, `Errata` |
| Eq. (16) (L451) | `crie_eq_dtMrl_mul_log_sub` | `Representations` |
| Example 1 (L456) | `powerMeasure`, `survivalFun_powerMeasure`, `survivalFun_betaMeasure_one`, `lomaxMeasure`, `survivalFun_lomaxMeasure`, `crie_powerMeasure`, `crie_betaMeasure_one_scale`, `crie_betaMeasure_one_inv`, `crie_betaMeasure_half`, `crie_betaMeasure_one_fifth`, `crie_betaMeasure_one_fifth_zero_one`, `crie_betaMeasure_one_fifth_thirtytwo_one`, `crie_betaMeasure_one_tenth`, `crie_expMeasure_eq_zero`, `crie_expMeasure_table_eq`, `crie_expMeasure_scale`, `crie_lomaxMeasure_scale`, `monotoneOn_crie_expMeasure_right`, `antitoneOn_crie_expMeasure_left`, `monotoneOn_crie_betaMeasure_one_right`, `dtMrl_betaMeasure_half`, `isDCRIE_betaMeasure_half`, `monotoneOn_crie_betaMeasure_half_right`, `not_antitoneOn_dtMrl_betaMeasure_half`, `isDCRIE_powerMeasure`, `monotoneOn_crie_powerMeasure_right`, `not_isDCRIE_betaMeasure_one_fifth` | `Representations`, `Examples` |
| Table 1 closed forms (L464–474) | `crie_betaMeasure_half_eq_sub`, `checkBetaHalf`, `crie_betaMeasure_half_bounds_of_check`, `betaInvLcm`, `betaInvSums`, `checkBetaInv`, `crie_betaMeasure_one_inv_bounds_of_check`, `table1_beta_half`, `table1_beta_one_fifth`, `table1_power_one_tenth`, `table1_closedForm_grid_monotonicity` | `Table1ClosedForm` |
| Table 1 quadrature & Lomax note (L464–486) | `exp_taylor_bounds_of_nat`, `negMulLog_bounds_of_nat`, `crie_secant_tangent_quadrature`, `crie_convex_deriv_nat_quadrature`, `checkBeta03`, `crie_betaMeasure_three_tenths_bounds_of_check`, `checkExp1`, `crie_expMeasure_one_bounds_of_check`, `checkLomax`, `crie_lomaxMeasure_bounds_of_check`, `table1_power_three_tenths`, `table1_exp_half`, `table1_exp_one`, `table1_lomax_half_two`, `table1_lomax_one_three`, `table1_lomax_param_mismatch`, `table1_quadrature_grid_monotonicity` | `LogBounds`, `Quadrature`, `QuadratureBeta`, `QuadratureExp`, `QuadratureLomax`, `Table1Quadrature` |
| Theorem 1 (L496), eq. (17) | `crie_eq_integral_dtMrl` | `Representations` |
| Example 2 (L521) | `truncIntervalMeasure_uniformMeasure`, `dtMrl_uniformMeasure`, `crie_uniformMeasure`, `antitoneOn_crie_uniformMeasure_left`, `monotoneOn_crie_uniformMeasure_right` | `Representations` |
| Theorem 2 (L528), eqs. (18)–(22), (30) | `hasLaw_trunc_survival_ratio_uniform`, `map_neg_log_uniformMeasure`, `hasLaw_neg_log_trunc_survival_ratio_exp`, `integral_log_survivalFun_sub_truncIntervalMeasure`, `variance_neg_log_survivalFun_sub_truncIntervalMeasure`, `crie_eq_covariance` | `Representations` |
| Corollary 1 (L574) | `dcre_eq_covariance` | `Representations` |
| Def. 4 (L586), eqs. (23)–(26) | `untruncRelevationSurvival`, `untruncRelevationSurvival_eq_of_pos`, `untruncRelevationSurvival_eq_zero`, `dtCumHazard`, `relevationSurvival`, `relevationSurvival_left`, `tendsto_relevationSurvival_nhdsLT`, `relevationSurvival_eq_add_integral_gfr`, `dtCumHazard_eq_neg_log`, `relevationSurvival_eq_one_sub_log_mul`, `dtCumHazard_eq_cumHazardFun_truncIntervalMeasure`, `relevationSurvival_eq_one_add_cumHazardFun_mul`, `untruncRelevationSurvival_eq_one_add_cumHazardFun_mul`, `hasDerivAt_relevationSurvival`, `cre_eq_integral_untruncRelevationSurvival_sub`, `erratum_def4_literal_eq24_ne` | `Transformations`, `Errata` |
| Theorem 3 (L620), eq. (27) | `crie_eq_integral_relevationSurvival_sub` | `Transformations` |
| Remark 4 (L642) | `dcre_eq_integral_relevationSurvival_sub_cond`, `dcre_eq_integral_relevationSurvival_sub_residual`, `integral_untruncRelevationSurvival_residual_eq_mrl_add_integral_mrl` | `Transformations`, `Bounds` |
| Theorem 4 (L656) | `survivalFun_map_strictMonoOn_Ici`, `image_Ioc_strictMonoOn_Ici`, `crie_map_eq_integral_deriv`, `witness_thm4_prop7_sq_uniform`, `erratum_thm4_literal_denom_ne` | `Transformations`, `Examples`, `Errata` |
| Proposition 1 (L676) | `crie_map_affine` | `Transformations` |
| Theorem 5 (L696), eq. (28) | `crie_le_sqrt_variance` | `Bounds` |
| Corollary 2 (L733) | `dcre_le_sqrt_variance` | `Bounds` |
| Theorem 6 (L741), eq. (31) | `crie_le_two_mul_log_add` | `Bounds` |
| Corollary 3 (L770) | `dcre_le_two_mul_log_add` | `Bounds` |
| Proposition 2 (L776) | `crie_le_dtMrl_mul_log` | `Bounds` |
| Proposition 3 (L798) | `integral_ratio_mul_one_sub_le_crie`, `integral_survivalFun_sub_mul_sub_div_sq_le_crie`, `crie_le_dtMpl` | `Bounds` |
| Remark 5 (L806) | `integral_survivalFun_mul_cdf_truncIntervalMeasure_le_crie`, `integral_survivalFun_mul_cdf_le_cre`, `meanResidualLife_sub_inv_sq_mul_integral_sq_le_dcre` | `Bounds` |
| Proposition 4 (L821) | `crie_ge_integral_survivalFun_sub_mul_dtMrl` | `Bounds` |
| Corollary 4 (L847) | `crie_ge_integral_sq_of_one_le_genFailureRate_mul_dtMrl`, `crie_ge_integral_sq_of_monotoneOn_dtMrl` | `Bounds` |
| Corollary 5 (L863) | `dcre_eq_integral_meanResidualLife`, `dcre_ge_meanResidualLife_of_isIMRL`, `dcre_ge_integral_sq_of_isDFR`, `cre_ge_integral_sq_of_isDFR` | `Bounds` |
| Remark 6 (L871) | `crj`, `cre_ge_neg_two_mul_crj`, `survivalFun_sq_ge_survivalFun_mul_cdf_iff`, `survivalFun_sq_le_survivalFun_mul_cdf_iff`, `erratum_remark6_global_comparison` | `Bounds`, `Errata` |
| Proposition 5 (L883) | `intervalEntropy`, `crieLowerConst`, `crieLowerConst_pos`, `crie_pos`, `crieLowerConst_mul_exp_intervalEntropy_le_crie`, `crie_le_dtMrl_mul_log` | `Bounds` |
| Proposition 6 (L919), eqs. (33)–(35) | `crie_le_of_isLikelihoodRatioDominated` | `Comparisons` |
| Remark 7 (L947) | `crie_le_sub_dtMrl_of_isLikelihoodRatioDominated`, `crikl`, `crikl_nonneg`, `crikl_eq_zero_iff`, `erratum_remark7_crikl_eq_zero_not_global` | `Comparisons`, `Errata` |
| Corollary 6 (L968), eq. (36) | `dcre_le_of_hazardRateLe` | `Comparisons` |
| Remark 8 (L986), eq. (37) | `dcre_le_cond_sq_div_two_mul_mrl`, `erratum_remark8_sq_denom` | `Comparisons`, `Errata` |
| Proposition 7 (L1009) | `crie_le_crie_map_of_one_le_deriv`, `crie_map_le_crie_of_deriv_le_one`, `witness_thm4_prop7_sq_uniform`, `erratum_prop7_ge_one`, `erratum_prop7_le_one` | `Comparisons`, `Examples`, `Errata` |
| Theorem 7 (L1017) | `integral_abs_sub_dtMean_le_prod`, `integral_abs_sub_prod_le_two_mul_crie`, `erratum_thm7_uncond_mean` | `Comparisons`, `Errata` |
| Theorem 8 (L1044), eqs. (38)–(41) | `dtMrl_le_of_genFailureRate_le`, `crie_le_integral_dtMrl_of_genFailureRate_le`, `dcre_le_of_hazardRateLe_isIMRL`, `cre_le_of_hazardRateLe_isIMRL`, `dcre_lomaxMeasure_le`, `cre_lomaxMeasure_le`, `erratum_thm8_ii`, `erratum_prop9_and_thm8_i` | `HazardComparisons`, `ErrataComparisons` |
| Proposition 8 (L1078) | `genFailureRate_equilibriumMeasure_eq`, `isDFR_equilibriumMeasure_of_isIMRL`, `hazardRateLe_equilibriumMeasure_of_isIMRL`, `dcre_le_dcre_equilibriumMeasure_of_isIMRL`, `cre_le_cre_equilibriumMeasure_of_isIMRL`, `cre_le_cre_equilibriumMeasure_lomaxMeasure`, `erratum_prop8_missing_mrl_factor`, `erratum_prop8_truncated_and_untruncated` | `HazardComparisons`, `ErrataComparisons` |
| Proposition 9 (L1100), eq. (42) | `propOddsPDFReal`, `propOddsMeasure`, `survivalFun_propOddsMeasure`, `genFailureRate_le_propOddsMeasure`, `isLikelihoodRatioDominated_propOddsMeasure`, `hazardRateLe_propOddsMeasure`, `crie_propOddsMeasure_le_integral_dtMrl`, `dcre_propOddsMeasure_le_of_isIMRL`, `cre_propOddsMeasure_le_of_isIMRL`, `cre_propOddsMeasure_lomaxMeasure_le`, `erratum_prop9_and_thm8_i` | `HazardComparisons`, `ErrataComparisons` |
| Def. 5 (L1113) | `IsICRIEOn`, `IsDCRIEOn`, `IsICRIE`, `IsDCRIE`, `isICRIEOn_of_isICRIE`, `isDCRIEOn_of_isDCRIE`, `not_isICRIE_of_nullSingletonClass`, `not_isICRIE_uniformMeasure`, `not_isICRIE_expMeasure`, `not_isICRIE_lomaxMeasure` | `Monotonicity`, `Errata` |
| Theorem 9 (L1117), eq. (43) | `hasDerivAt_crie_left`, `isDCRIEOn_iff_crie_le_dtMrl`, `isICRIEOn_iff_dtMrl_le_crie`, `isDCRIE_of_Iio_cutoff_and_crie_le`, `isDCRIE_iff_crie_le_dtMrl` | `Monotonicity` |
| Corollary 7 (L1135) | `crie_le_dtMrl_of_antitoneOn_dtMrl`, `isDCRIEOn_of_antitoneOn_dtMrl`, `isDCRIE_of_antitoneOn_dtMrl` | `Monotonicity` |
| Example 3 + Figs. 5.1–5.2 (L1149) | `monotoneOn_genFailureRate_expMeasure`, `antitoneOn_dtMrl_expMeasure`, `isDCRIEOn_expMeasure`, `isDCRIE_expMeasure`, `monotoneOn_genFailureRate_betaMeasure_one`, `antitoneOn_dtMrl_betaMeasure_one`, `isDCRIEOn_betaMeasure_one`, `crie_eq_crie_of_survivalFun_eq_zero`, `isDCRIE_betaMeasure_one`, `fig51_betaMeasure_one`, `fig52_expMeasure` | `Monotonicity` |
| Proposition 10 (L1169) | `integral_sub_sq_truncIntervalMeasure`, `prop10_of_monotoneOn_genFailureRate`, `isDCRIEOn_of_monotoneOn_genFailureRate` | `Monotonicity` |
| Corollary 8 (L1209), eqs. (44)–(45) | `integral_sub_sq_cond_Ioi`, `dcre_le_meanResidualLife_of_isDMRL`, `corollary8_dcre_of_isDFR`, `corollary8_dcre_of_isIFR`, `corollary8_cre_of_isDFR`, `corollary8_cre_of_isIFR` | `Monotonicity` |
| Remark 9 (L1221), eqs. (46)–(47) | `hazardRate_expMeasure`, `integral_sub_sq_cond_expMeasure`, `remark9_expMeasure` | `Monotonicity` |
| Corollary 9 (L1243), eq. (48) | `mem_intervalDomain_map_affine_iff`, `dtMrl_map_affine`, `isDCRIEOn_map_affine`, `isICRIEOn_map_affine`, `isDCRIE_map_affine` | `Monotonicity` |
| Proposition 11 (L1262), eq. (49) | `dtMrl_sub_crie_eq_integral`, `crie_le_dtMrl_iff_integral_nonneg`, `dtMrl_le_crie_iff_integral_nonpos` | `Monotonicity` |
| Theorem 10 (L1279), eq. (50) | `dtMrl_sub_crie_map_eq_integral_deriv`, `crie_map_le_dtMrl_iff_integral_deriv_nonneg`, `crie_map_le_dtMrl_of_concave`, `isDCRIE_map_of_concave`, `witness_thm10_sqrt_exp`, `witness_thm10_bounded_exp`, `erratum_thm10_convex_not_dcrie` | `MonotonicityMaps`, `Examples`, `ErrataMonotonicity` |
| Theorem 11 (L1315), eq. (51) | `crie_le_sub`, `tendsto_crie_nhdsLT_eq_zero`, `dtMrl_le_sub`, `tendsto_dtMrl_nhdsLT_eq_zero`, `erratum_thm11_cor10_dcrie`, `erratum_thm11_cor10_icrie` | `Monotonicity`, `ErrataMonotonicity` |
| Corollary 10 (L1335) | Refuted $1/h_{X,1}$ bounds: `erratum_thm11_cor10_dcrie`, `erratum_thm11_cor10_icrie` | `ErrataMonotonicity` |

## Formalization Notes

This document records mathematical discrepancies identified during the formalization of
Stathis Chadjiconstantinidis and Apostolos Bozikas, *"On the cumulative residual interval
entropy of doubly truncated random variables"* (`arXiv:2603.16037`, source file
`ArXiv.tex`). Compiled claims that fail under all standing and local paper hypotheses are
formally disproved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`)
in `Papers/arxiv-2603.16037/`, and strictly dependent downstream claims are omitted, with
repaired statements proved where noted below.

> **Source metadata & TeX note**: `arxiv_metadata.json` is
> absent and `SOURCE_LICENSE.txt` records `arXiv ID: 2603.16037` (`Publication Date:
> 2026-03-17`) without a `vN` version suffix; `ArXiv.tex` contains all compiled content in
> `L1–1458` with a duplicate `\end{document}` at `L1458, L1460`.

### 1. Global Endpoint Monotonicity to $\tau_2$ and Global `IsICRIE`

- **Locations (`ArXiv.tex`)**: Lemma 2 (L331–336), Lemma 5 (L432–435), Corollary 4
  (L847–850), Theorem 8(i) (L1044–1056), Definition 5 (`ArXiv.tex:1113`), Theorem 9 /
  Corollary 7 / Proposition 10 (L1113–1204), Corollary 9 (`ArXiv.tex:1243`).
- **Issue**: For any probability measure $\mu$ on $\mathbb{R}$ and any
  $(\tau_1, \tau_2) \in D_\mu$, `dtMrl μ x τ₂ > 0` while `dtMrl μ x τ₂ → 0` as
  $x \uparrow \tau_2$ (and `crie μ x τ₂ → 0` as $x \uparrow \tau_2$ with `crie μ x τ₂ > 0`
  for continuous laws). Consequently:
  1. $x \mapsto m_{X,1}(x, \tau_2)$ cannot be increasing on $[\tau_1, \tau_2)$.
  2. For continuous-density laws on $[\tau_1, \tau_2)$, $x \mapsto h_{X,1}(x, \tau_2)$ cannot
     be decreasing on $[\tau_1, \tau_2)$.
  3. No atomless probability measure satisfies global `IsICRIE` across all intervals.
- **Formal counterexamples (`Papers/arxiv-2603.16037/Errata.lean`)**:
  - `Papers.arxiv_2603_16037.not_monotoneOn_dtMrl_of_continuous`
  - `Papers.arxiv_2603_16037.not_antitoneOn_genFailureRate_of_continuous`
  - `Papers.arxiv_2603_16037.not_isICRIE_of_nullSingletonClass` (instantiated by
    `not_isICRIE_uniformMeasure`, `not_isICRIE_expMeasure`, `not_isICRIE_lomaxMeasure`).
- **Repairs**:
  - Lemma 2(i) decreasing-$h_{X,1}$ branch is proved on proper subintervals where $x + t$
    remains inside the subinterval (`monotoneOn_shift_ratio_of_antitoneOn_genFailureRate`,
    `antitoneOn_genFailureRate_of_monotoneOn_shift_ratio` in `GeneralizedHazard.lean`).
  - Lemma 5 is proved in its genuine untruncated aging classes `IsDFR μ` and `IsIFR μ`
    (`GeneralizedHazard.lean`), matching the paper's proof.
  - Corollary 4 is proved on proper subintervals $[\tau_1, b]$ with $b < \tau_2$
    (`Bounds.lean`).
  - `IsICRIEOn μ D τ₂` is modeled locally on subintervals $D$ bounded away from $\tau_2$
    (`Monotonicity.lean`), exemplified by `lomaxMeasure 1 1` on $[0, 1]$ at $\tau_2 = 10^5$.
    Accordingly, Corollary 9's global `IsICRIE` affine-closure branch (`ArXiv.tex:1243`) is
    omitted as strictly dependent on vacuous `IsICRIE`, while the non-vacuous local
    affine-closure theorem `isICRIEOn_map_affine` (and global `isDCRIE_map_affine`) is proved
    in `Monotonicity.lean`.

### 2. Lemma 3(ii) Reversed Sign for Decreasing Transformations (`ArXiv.tex` eq (13))

- **Location**: Lemma 3 (`ArXiv.tex:363`–368, eq (13)).
- **Issue**: When $h_{X,1}(x, \tau_2) \ge h_{Y,1}(x, \tau_2)$ (so $h_{Y,1} \le h_{X,1}$,
  putting $X_{\tau_1,\tau_2} \le_{\mathrm{st}} Y_{\tau_1,\tau_2}$), applying a decreasing
  function $\varphi$ reverses the expectation inequality: $\mathbb{E}[\varphi(Y) \mid
  \tau_1 < Y \le \tau_2] \le \mathbb{E}[\varphi(X) \mid \tau_1 \le X \le \tau_2]$, rather
  than $\ge$; similarly, under $h_{X,1} \le h_{Y,1}$ ($Y_{\tau_1,\tau_2} \le_{\mathrm{st}}
  X_{\tau_1,\tau_2}$) and decreasing $\varphi$, $\mathbb{E}[\varphi(X) \mid \dots] \le
  \mathbb{E}[\varphi(Y) \mid \dots]$.
- **Counterexample (`Errata.lean`)**: `Papers.arxiv_2603_16037.erratum_lemma3_decreasing_false`
  with $X \sim \mathrm{Exp}(2)$, $Y \sim \mathrm{Exp}(1)$ ($h_{Y,1} \le h_{X,1}$), and
  $\varphi(x) = -x$ on $(0, 1)$, giving $\mathbb{E}[\varphi(Y) \mid \dots] <
  \mathbb{E}[\varphi(X) \mid \dots]$.
- **Repair (`GeneralizedHazard.lean`)**:
  `integral_truncIntervalMeasure_le_of_genFailureRate_le_antitone` (same-direction
  $h_{\mu,1} \le h_{\nu,1}$) and
  `integral_truncIntervalMeasure_le_of_genFailureRate_ge_antitone` (reverse-direction
  $h_{\nu,1} \le h_{\mu,1}$).

### 3. Lemma 4 Missing `(decreasing)` Qualification (`ArXiv.tex:413`–415)

- **Location**: Lemma 4 (`ArXiv.tex:413`, L414).
- **Issue**: The second (`\ge`) branch omits the parenthetical `(decreasing)` on the RHS:
  when $h_{X,1}(x, \tau_2) \ge h_{Y,1}(x, \tau_2)$, the survival-difference ratio is
  decreasing, not increasing.
- **Counterexample (`Errata.lean`)**: `Papers.arxiv_2603_16037.erratum_lemma4_not_increasing`
  with $X \sim \mathrm{Exp}(1)$, $Y \sim \mathrm{Exp}(2)$ on $[0, 1)$.
- **Repair (`Comparisons.lean`)**: `antitoneOn_gfrRatio_of_genFailureRate_ge` and
  `genFailureRate_ge_of_antitoneOn_gfrRatio`.

### 4. Definition 4 (`ArXiv.tex` eq (24)) and Theorem 4 (`ArXiv.tex:659`) Typos

- **Locations**: Definition 4 (`ArXiv.tex:589`–590, eq (24)) and Theorem 4
  (`ArXiv.tex:659`).
- **Issue**: Both statements contain typographical self-references / index misprints that
  the paper immediately uses in corrected form in eq (25) and L671: eq (24) prints
  $\overline{F}_{X_{\tau_1,\tau_2}\# X_{\tau_1,\tau_2}}(x)$ in place of
  $\overline{F}_{X_{\tau_1,\tau_2}}(x)$ on the RHS; Theorem 4 prints
  $\overline{F}_X(x) - \overline{F}_X(\varphi^{-1}(\tau_2))$ in the denominator instead of
  $\overline{F}_X(\varphi^{-1}(\tau_1)) - \overline{F}_X(\varphi^{-1}(\tau_2))$.
- **Counterexamples (`Errata.lean`)**: `Papers.arxiv_2603_16037.erratum_def4_literal_eq24_ne`
  and `Papers.arxiv_2603_16037.erratum_thm4_literal_denom_ne` on `uniformMeasure 0 1`.
- **Repairs (`Transformations.lean`)**: `relevationSurvival` and `crie_map_eq_integral_deriv`.

### 5. Remark 6(i) False Global Comparison $L_C \ge (\le) L_R$ (`ArXiv.tex:872`)

- **Location**: Remark 6(i) (`ArXiv.tex:872`).
- **Issue**: For continuous DFR random variables $X$ with median $x_m$, Remark 6(i) claims
  globally that "$L_C \ge (\le) L_R$ if and only if $x \le (\ge) x_m$" and "$L_C$ is better
  than $L_R$ for $x < x_m$", conflating the pointwise integrand inequality
  $\overline{F}_X(x)^2 \ge (\le) \overline{F}_X(x) F_X(x) \iff F_X(x) \le (\ge) 1/2$ with
  the global constant integrals $L_C = \int_0^\infty (\overline{F}_X(x))^2\,dx$ and
  $L_R = \int_0^\infty \overline{F}_X(x) F_X(x)\,dx$.
- **Counterexample (`Errata.lean`)**: `Papers.arxiv_2603_16037.erratum_remark6_global_comparison`
  with $X \sim \mathrm{Lomax}(1, 2)$ (`IsDFR`, supported on $[0, \infty)$), which has unique
  positive median $x_m = \sqrt{2} - 1 > 0$ yet globally satisfies $L_C = 1/3 < 2/3 = L_R$.
- **Repair (`Bounds.lean`)**: `survivalFun_sq_ge_survivalFun_mul_cdf_iff` and
  `survivalFun_sq_le_survivalFun_mul_cdf_iff` isolate the valid pointwise integrand
  equivalences wherever $\overline{F}_X(x) > 0$.

### 6. Remark 7(ii) Identity of Indiscernibles (`ArXiv.tex:964`)

- **Location**: Remark 7(ii) (`ArXiv.tex:964`).
- **Issue**: Vanishing of $\mathrm{CRIKL}(X, Y; \tau_1, \tau_2)$ implies equality of the
  doubly truncated laws $X_{\tau_1,\tau_2}$ and $Y_{\tau_1,\tau_2}$ (hence equality of their
  doubly truncated survival functions on $(\tau_1, \tau_2]$), not global equality
  $\overline{F}_X = \overline{F}_Y$ on all of $\mathbb{R}$.
- **Counterexample (`Errata.lean`)**: `Papers.arxiv_2603_16037.erratum_remark7_crikl_eq_zero_not_global`
  comparing `uniformMeasure 0 1` and `uniformMeasure 0 2` on $(0, 1)$.
- **Repair (`Comparisons.lean`)**: `crikl_eq_zero_iff`.

### 7. Remark 8 Squared MRL Denominator (`ArXiv.tex:1002`)

- **Location**: Remark 8 (`ArXiv.tex:1000`–1003, specifically `ArXiv.tex:1002`).
- **Issue**: `ArXiv.tex:1000` algebraically retains the outer $m_X(t)$ factor multiplying
  $1 - \mathbb{E}[(X - t)^2 \mid X > t] / (2 m_X^2(t))$, whereas `ArXiv.tex:1002` drops the
  cancellation and prints $2 m_X^2(t)$ in the denominator instead of the true $2 m_X(t)$
  (and cites Asadi & Zohrevand (2007), Theorem 4.10).
- **Counterexample (`Errata.lean`)**: `Papers.arxiv_2603_16037.erratum_remark8_sq_denom` on
  `expMeasure (1/2)` at $t = 0$ ($1 < 2$).
- **Repair (`Comparisons.lean`)**: `dcre_le_cond_sq_div_two_mul_mrl`.

### 8. Proposition 7 Reversed Derivative-Threshold Inequalities (`ArXiv.tex:1009`–1012)

- **Location**: Proposition 7 (`ArXiv.tex:1009`, L1010–1011).
- **Issue**: If $\varphi'(x) \ge 1$ (resp. $\le 1$), scaling increases (resp. decreases)
  cumulative residual interval entropy, so $H(X; \varphi^{-1}(\tau_1), \varphi^{-1}(\tau_2))
  \le H(Y; \tau_1, \tau_2)$ (resp. $\ge$), opposite to the signs printed in the paper.
- **Counterexamples (`Errata.lean`)**: `Papers.arxiv_2603_16037.erratum_prop7_ge_one` and
  `Papers.arxiv_2603_16037.erratum_prop7_le_one` on `uniformMeasure 0 1` with
  $\varphi(x) = 2x$ and $\varphi(x) = x/2$.
- **Repairs (`Comparisons.lean`)**: `crie_le_crie_map_of_one_le_deriv` and
  `crie_map_le_crie_of_deriv_le_one`.

### 9. Theorem 7 Unconditional vs Conditional Mean (`ArXiv.tex:1017`–1020)

- **Location**: Theorem 7 (`ArXiv.tex:1017`, L1019).
- **Issue**: Theorem 7 prints $\mathbb{E}(X)$ in place of the doubly truncated conditional
  mean $\mu_X(\tau_1, \tau_2) = \mathbb{E}[X \mid \tau_1 \le X \le \tau_2]$.
- **Counterexample (`Errata.lean`)**: `Papers.arxiv_2603_16037.erratum_thm7_uncond_mean` on
  `expMeasure 1` over $(10, 11)$.
- **Repairs (`Comparisons.lean`)**: `integral_abs_sub_dtMean_le_prod` and
  `integral_abs_sub_prod_le_two_mul_crie`.

### 10. Theorem 8(ii) Reverse Ordering Counterexample (`ArXiv.tex:1052`–1056)

- **Location**: Theorem 8(ii) (`ArXiv.tex:1052`–1056).
- **Issue**: The generalized failure rate comparison $h_{Y,1} \le h_{X,1}$ combined with
  decreasing $m_{X,1}(\cdot, \tau_2)$ does not force $H(X; \tau_1, \tau_2) \le
  H(Y; \tau_1, \tau_2)$ (reversing the integral of $m_{X,1} \ge m_{Y,1}$ against the
  larger truncated law $X_{\tau_1,\tau_2}$ cannot reverse the ordering without an
  additional assumption; the proof at L1065–1070 assumes the opposite direction for
  $m_{X,1}(X, \tau_2)$).
- **Counterexample (`ErrataComparisons.lean`)**: `Papers.arxiv_2603_16037.erratum_thm8_ii`
  with $X \sim \mathrm{Unif}(0, 1) = \mathrm{Beta}(1, 1)$ and $Y \sim \mathrm{Beta}(10, 1)$
  on $(0, 1)$, where $h_{Y,1} \le h_{X,1}$ and $m_{X,1}(\cdot, \tau_2)$ is decreasing,
  yet $H(Y; 0, 1) \le 1/11 < 1/4 = H(X; 0, 1)$.
- **Repair (`HazardComparisons.lean`)**: Theorem 8(i) in both truncated upper-bound form
  (`crie_le_integral_dtMrl_of_genFailureRate_le`) and untruncated `IsIMRL` comparison
  (`dcre_le_of_hazardRateLe_isIMRL`, `cre_le_of_hazardRateLe_isIMRL`).

### 11. Proposition 8 Equilibrium Comparisons (`ArXiv.tex:1078`–1091)

- **Location**: Proposition 8 (`ArXiv.tex:1078`–1091).
- **Issues**:
  1. Line 1087 omits the factor $m_X(\tau_2)$ multiplying $\overline{F}_X(\tau_2) /
     \overline{F}_X(x)$ in $h_{X_e,1}(x, \tau_2)$.
  2. In both the doubly truncated (`crie`) and untruncated (`cre`) settings, $X$ being
     IFR (or having increasing $h_{X,1}$) does **not** imply $H(X_e; \tau_1, \tau_2) \le
     H(X; \tau_1, \tau_2)$ or $\mathcal{E}(X_e) \le \mathcal{E}(X)$.
- **Counterexamples (`ErrataComparisons.lean`)**:
  - `Papers.arxiv_2603_16037.erratum_prop8_missing_mrl_factor`: `expMeasure (1/2)` at $(1, 2)$.
  - `Papers.arxiv_2603_16037.erratum_prop8_truncated_and_untruncated`: `betaMeasure 10 1`
    (`IsIFR`, increasing $h_{X,1}$) has $H(X; 0, 1) = \mathcal{E}(X) \le 1/11 < 50/363 \le
    H(X_e; 0, 1) = \mathcal{E}(X_e)$.
- **Repairs (`HazardComparisons.lean`)**: `genFailureRate_equilibriumMeasure_eq` and the
  valid `IsIMRL` untruncated equilibrium inequalities
  `dcre_le_dcre_equilibriumMeasure_of_isIMRL` and `cre_le_cre_equilibriumMeasure_of_isIMRL`.

### 12. Proposition 9 & Theorem 8(i) Proportional-Odds Sensitivity (`ArXiv.tex:1047`–1050, L1100–1107)

- **Locations**: Theorem 8(i) (`ArXiv.tex:1047`–1050) and Proposition 9 (`ArXiv.tex:1100`–1107).
- **Issue**: Global increasing $m_{X,1}(\cdot, \tau_2)$ on $[\tau_1, \tau_2)$ is vacuous by
  Section 1 (`not_monotoneOn_dtMrl_of_continuous`), so Theorem 8(i) and Proposition 9 as
  stated for finite intervals lack any non-vacuous model satisfying their global
  increasing-MRL hypothesis up to $\tau_2$. Moreover, MRL monotonicity (`IsIMRL` in the
  untruncated $\tau_2 \to \infty$ limit) cannot simply be dropped: for $p \in (0, 1]$ it
  always holds that $h_{X,1} \le h_{X^{(p)},1}$, yet without `IsIMRL` / increasing MRL
  both $H(X; \tau_1, \tau_2) \ge H(X^{(p)}; \tau_1, \tau_2)$ and $\mathcal{E}(X) \ge
  \mathcal{E}(X^{(p)})$ fail.
- **Sensitivity counterexample (`ErrataComparisons.lean`)**:
  `Papers.arxiv_2603_16037.erratum_prop9_and_thm8_i` with $X \sim \mathrm{Beta}(10, 1)$
  (`IsIFR`, decreasing $m_{X,1}$ — disproving the hypothesis-dropped ordering) and
  $p = 1/20$, yielding $H(X; 0, 1) = \mathcal{E}(X) \le 442/7161 < H(X^{(p)}; 0, 1) =
  \mathcal{E}(X^{(p)})$.
- **Repairs (`HazardComparisons.lean`)**: `crie_propOddsMeasure_le_integral_dtMrl`,
  `dcre_propOddsMeasure_le_of_isIMRL`, `cre_propOddsMeasure_le_of_isIMRL`.

### 13. Theorem 10 Concave vs Convex Transformations (`ArXiv.tex:1279`–1312)

- **Location**: Theorem 10 (`ArXiv.tex:1279`–1312).
- **Issue**: Theorem 10 states that if $X$ is DCRIE and $\varphi$ is increasing and
  **convex**, then $\varphi(X)$ is DCRIE. However, the proof on L1292 uses
  $(\varphi^{-1})'$ **increasing** (i.e., $\varphi$ **concave**); convexity fails to
  preserve DCRIE.
- **Counterexample (`ErrataMonotonicity.lean`)**:
  `Papers.arxiv_2603_16037.erratum_thm10_convex_not_dcrie` with $X \sim \mathrm{Unif}(0, 1)$
  (`IsDCRIE`) and $\varphi(x) = x^3 + x/100$ (strictly increasing, $C^1$, convex on
  $[0, \infty)$), giving $m_{\varphi(X),1}(0, 101/100) = 51/200 < 41/150 =
  H(\varphi(X); 0, 101/100)$.
- **Repair (`MonotonicityMaps.lean`)**: `crie_map_le_dtMrl_of_concave`,
  `isDCRIE_map_of_concave` (for strictly increasing concave $\varphi$ on $[0, \infty)$).

### 14. Theorem 11 and Corollary 10 Right-Endpoint Limit and $1/h_{X,1}$ Bounds (`ArXiv.tex:1315`–1338)

- **Locations**: Theorem 11 (`ArXiv.tex:1315`–1331) and Corollary 10 (`ArXiv.tex:1335`–1338).
- **Issue**: Theorem 11 evaluates $\lim_{\tau_1 \to \tau_2^-} H(X; \tau_1, \tau_2) =
  1 / h_{X,1}(\tau_2, \tau_2)$ by applying L'Hôpital's rule under an inverted quotient,
  whereas the actual limit is $0$ (since $0 \le H(X; \tau_1, \tau_2) \le \tau_2 - \tau_1$).
  Consequently, both Corollary 10 bounds ($H \ge 1/h_{X,1}$ for DCRIE and $H \le 1/h_{X,1}$
  for ICRIE) fail; Corollary 10's two-sided $m_{X,1} \le (\ge) H \le (\ge) 1/h_{X,1}$ chain
  depends strictly on Theorem 11 and is omitted beyond the proved Theorem 9 $m_{X,1}$ side
  and the explicit `ErrataMonotonicity.lean` counterexamples.
- **Counterexamples (`ErrataMonotonicity.lean`)**:
  - `Papers.arxiv_2603_16037.erratum_thm11_cor10_dcrie`: `expMeasure 1` at $(0, 1)$.
  - `Papers.arxiv_2603_16037.erratum_thm11_cor10_icrie`: `lomaxMeasure 1 1` is locally
    `IsICRIEOn` on $[0, 1]$ at $\tau_2 = 10^5$, yet $(h_{X,1}(0, 10^5))^{-1} = 10^5 / 100001
    < 2 < H(X; 0, 10^5)$.
- **Repair (`Monotonicity.lean`)**: `crie_le_sub`, `tendsto_crie_nhdsLT_eq_zero`, and
  `tendsto_dtMrl_nhdsLT_eq_zero`.

### 15. Table 1 Lomax Parameterization Discrepancy (`ArXiv.tex:457` vs L476–486)

- **Location**: Example 1 and Table 1 (`ArXiv.tex:457`, L476–486).
- **Issue**: Example 1 (`ArXiv.tex:457`) defines the Lomax (Pareto type II) distribution
  with survival function $\overline{F}(x) = [\lambda / (\lambda + x)]^\alpha$ for $x \ge 0$
  (`lomaxMeasure lam α`). However, the numerical values in Table 1 (`ArXiv.tex:476`–486)
  for Columns 7 and 8 do not correspond to `lomaxMeasure 2 1` ($\lambda = 2, \alpha = 1$)
  and `lomaxMeasure 3 1` ($\lambda = 3, \alpha = 1$):
  - Column 7 (labeled `Lomax(2, 1)`, printed `1.61098` at `(3, 10)`) matches
    `lomaxMeasure (1 / 2) 2` (shape $\alpha = 2$, rate $2$, i.e. scale $\lambda = 1/2$),
    contradicting both `lomaxMeasure 2 1` (`> 1.800`) and `lomaxMeasure 1 2` (`> 1.651`).
  - Column 8 (labeled `Lomax(3, 1)`, printed `1.45535` at `(3, 10)`) matches
    `lomaxMeasure 1 3` (scale $\lambda = 1$, shape $\alpha = 3$), contradicting
    `lomaxMeasure 3 1` (`> 1.807`).
- **Formal verification (`Table1Quadrature.lean`)**: `table1_lomax_half_two`,
  `table1_lomax_one_three`, and `table1_lomax_param_mismatch`.

### 16. Verified Equation and Citation Typos in `ArXiv.tex`

The following minor typographical slips in `ArXiv.tex` were verified during formalization and
replaced with the mathematically intended expressions (without altering the validity of the
associated results):

- **Remark 2 (`ArXiv.tex:198`, L201–225)**: The second displayed equality for
  $\overline{H}(X; \tau_1, \tau_2)$ at L198 prints $(F_X(x) - F_X(\tau_2)) / (F_X(\tau_1) -
  F_X(\tau_2)) = 1 - F_{X_{\tau_1,\tau_2}}(x)$ in place of the true $F_{X_{\tau_1,\tau_2}}(x)
  = (F_X(x) - F_X(\tau_1)) / (F_X(\tau_2) - F_X(\tau_1))$ given at L193, L197, and L210–220.
  In addition, L201–225 write $Y = X - \tau_1$ without conditioning on $X > \tau_1$, whereas
  $\mathscr{CE}(Y; t)$ equals $\overline{H}(X; \tau_1, \tau_2)$ only for the conditional shifted
  law $(X - \tau_1 \mid X > \tau_1)$ (e.g., $\mathrm{Unif}[0, 2]$ at $(1, 2)$ fails without
  conditioning); `cumulativePastIntervalEntropy_eq_dynamicCumulativePastEntropy` (`Defs.lean`)
  formalizes the exact conditional identity.
- **Theorem 4 (`ArXiv.tex:657`, L666)**: L657 prints $(\tau_1, \tau_2) \in D_X$ rather than
  $(\tau_1, \tau_2) \in D_Y$ (and L666 prints $\overline{F}_Y(\tau_1) - \overline{F}_X(\tau_2)$
  in the denominator instead of $\overline{F}_Y(\tau_1) - \overline{F}_Y(\tau_2)$).
- **Theorem 6 (`ArXiv.tex:755`, L759)**: Both lines inside the proof print
  $-\exp(-\sqrt{\ln[\overline{F}_X(X)-\overline{F}_X(\tau_2)]}-1)$ in place of
  $\exp(-\tfrac{1}{2}\ln[\overline{F}_X(X)-\overline{F}_X(\tau_2)]-1) =
  e^{-1}[\overline{F}_X(X)-\overline{F}_X(\tau_2)]^{-1/2}$ (used on L760).
- **Remark 5(iii) (`ArXiv.tex:814`)**: Text cites `Proposition 2` instead of
  `Proposition 3` (`L798–803`).
- **Proposition 5 (`ArXiv.tex:893`, L897, L901)**: The three displayed equations in the
  proof omit `\ln` around the absolute-value factor $|\tfrac{\overline{F}_X(x)-\overline{F}_X(\tau_2)}
  {\overline{F}_X(\tau_1)-\overline{F}_X(\tau_2)}|$ (needed to match $\int_0^1 \ln(u|\ln u|)\,du$
  on L906).
- **Theorem 8(i) proof (`ArXiv.tex:1058`)**: Prints $m_{X,1}(x,\tau_2) \ge
  m_{Y,1}(\tau_1,\tau_2)$ in place of $m_{X,1}(x,\tau_2) \ge m_{Y,1}(x,\tau_2)$ (used on
  L1060–1061).
- **Corollary 9 (`ArXiv.tex:1255`)**: Prints reversed inequality signs $H(aX+b; \tau_1,
  \tau_2) \le (\ge) m_{aX+b,1}(\tau_1, \tau_2)$ relative to eq. (48) on L1250
  ($\ge (\le)$ for ICRIE (DCRIE)).
- **Theorem 10 (`ArXiv.tex:1279`–1280)**: Omits strict monotonicity on $\varphi$ (stating
  only "increasing", whereas $\varphi^{-1}$ and positive-density change of variables are used
  throughout L1285–1308).
- **Metadata & TeX trailing brace (`SOURCE_LICENSE.txt`, `ArXiv.tex`)**: `SOURCE_LICENSE.txt`
  omits the `vN` version suffix (`arxiv_metadata.json` is absent) and `ArXiv.tex` contains
  a duplicate `\end{document}` at `L1458, L1460`.

### 17. Regularity, Integrability, Support & Numerical Precision Notes

The formalization preserves full generality while supplying the exact analytic guards required
for Lean's totalized real integrals and derivatives:

- **Relevation survival & support generality (`Transformations.lean`, `Bounds.lean`)**:
  `untruncRelevationSurvival` is defined piecewise to be `0` outside `{x | 0 < survivalFun μ x}`,
  so eq. (26) (`cre_eq_integral_untruncRelevationSurvival_sub`) holds for both bounded-support
  (e.g., `Uniform`, `Power`, `Beta`) and unbounded-support `[0, ∞)` laws without any support
  positivity assumption; Remark 4(i)–(ii) (`dcre_eq_integral_relevationSurvival_sub_cond`,
  `dcre_eq_integral_relevationSurvival_sub_residual`, and the intermediate identity
  `integral_untruncRelevationSurvival_residual_eq_mrl_add_integral_mrl`) require only the
  paper's single-point conditioning guard `0 < survivalFun μ t`, and
  `tendsto_relevationSurvival_nhdsLT` establishes the right-endpoint limit $\lim_{x \to \tau_2^-}
  (\overline{F}_{X_{\tau_1,\tau_2}} \# \overline{F}_{X_{\tau_1,\tau_2}})(x) = 0$.
- **Moment, integrability, and positivity guards (`Bounds.lean`, `Comparisons.lean`,
  `Monotonicity.lean`, `HazardComparisons.lean`)**:
  - `MemLp id 2` in `dcre_le_sqrt_variance` (Corollary 2) and `dcre_le_two_mul_log_add`
    (Corollary 3), `Integrable id μ` across all `IsIMRL` / `IsDMRL` / `IsNBUE` / `IsNWUE`
    consumers, and `IntegrableOn` CRE / DCRE hypotheses in
    `integral_survivalFun_mul_cdf_le_cre`, `meanResidualLife_sub_inv_sq_mul_integral_sq_le_dcre`,
    `cre_ge_neg_two_mul_crj`, and `crikl_nonneg` / `crikl_eq_zero_iff` rule out divergent Bochner
    integrals evaluating to `0` (`0 < survivalFun ν x` on `(τ₁, τ₂)` in `crikl_*` likewise avoids
    `log (p / 0) = 0`).
  - Theorem 9 (`isDCRIEOn_iff_crie_le_dtMrl`, `isICRIEOn_iff_dtMrl_le_crie`,
    `isDCRIE_iff_crie_le_dtMrl`) uses `0 < f t` in the necessary (`→`) direction so eq. (43)'s
    factor $h_{X,1}(t, \tau_2)$ is strictly positive, whereas `isDCRIE_of_antitoneOn_dtMrl`
    (Corollary 7) requires no boundary differentiability (proved via
    `AbsolutelyContinuousOnInterval`).
- **`0 < c < 1` Beta monotonicity boundary & Table 1 tolerances (`Examples.lean`,
  `Table1ClosedForm.lean`, `Table1Quadrature.lean`)**:
  - `isDCRIE_betaMeasure_half` and `not_antitoneOn_dtMrl_betaMeasure_half` show that
    `Beta(1/2, 1)` is `IsDCRIE` even though $x \mapsto m_{X,1}(x, 1)$ is not decreasing, while
    `not_isDCRIE_betaMeasure_one_fifth` refutes `IsDCRIE` for `Beta(1/5, 1)`.
  - All 27 closed-form cells of Table 1 (`Beta(0.5, 1)`, `Beta(0.2, 1)`, `Power(0.1, 0.9)`) are
    certified to full 5-decimal rounding accuracy (`≤ 1 / 200000`), and all 45 quadrature cells
    (`Power(0.3, 0.9)`, `Exp(0.5)`, `Exp(1)`, `Lomax(1/2, 2)`, `Lomax(1, 3)`) are certified to
    `≤ 1 / 2000`.
