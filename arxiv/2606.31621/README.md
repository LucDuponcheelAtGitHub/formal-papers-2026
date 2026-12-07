# Calibrated Probability Forecast Sequences and Measure-Valued Martingales

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 (`v4.36.0`) of Thomas S. Wilkinson and Christopher A. T. Ferro,
*"Calibrated Probability Forecast Sequences and Measure-Valued Martingales"* (`arXiv:2606.31621v1`,
`math.ST`, 2026). All declarations live in `namespace Papers.arxiv_2606_31621`, exported via
`Papers/arxiv_2606_31621.lean`, and
use canonical `Mathlib` probability, disintegration, conditional expectation, Gaussian, and infinite
product measure carriers.

## Source & Attribution

- **Title**: *Calibrated Probability Forecast Sequences and Measure-Valued Martingales*
- **Author(s)**: Thomas Wilkinson, Christopher Ferro
- **Copyright**: Copyright © 2026 Thomas Wilkinson, Christopher Ferro (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2606.31621 (`arXiv:2606.31621v1`); arXiv math.ST (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` (`## Formalization Notes`) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Notes

None.

## Modules

| Module | Purpose |
| --- | --- |
| `Papers.arxiv_2606_31621.Defs` | Conditional laws, conditional expectations of probability measures, disintegration helpers, filtrations (`tupleSigma`, `prefixSigma`, `strictPrefixSigma`, `rollingSigma`), and uniform-independence characterizations |
| `Papers.arxiv_2606_31621.PITCore` | `CdfFun` (`StieltjesFunction ℝ` subtype), measurable equivalence `phiCdf : ProbabilityMeasure ℝ ≃ᵐ CdfFun`, generalized PIT `pitZ`, quantile endpoints, and transformation CDF `scoreTransformCdf` |
| `Papers.arxiv_2606_31621.RevisionCore` | Generalized quantile `quantileCdf`, `RevisionFun`, identity `revId`, generalized inverse `revInv`, and forecast revision operator `forecastRevision` |
| `Papers.arxiv_2606_31621.GaussianCalc` | Standard normal CDF/quantile calculus, smoothed/overdispersed recurrence identities, and Example 6.3 piecewise cubic/integral formulas |
| `Papers.arxiv_2606_31621.FixedEvent` | §2 fixed-event ideal calibration, auto-calibration, measure-valued martingales, Tsyplakov conditional auto-calibration, and `fixedAutoCalibrated_tfae` |
| `Papers.arxiv_2606_31621.RollingEvent` | §3 conditional CDF versions, CDF martingales, probabilistic calibration, rolling-event auto-calibration, i.i.d. uniform PITs, and real-valued score transformations |
| `Papers.arxiv_2606_31621.SyntheticObservations` | §4 product conditional laws `IsProductCondLaw`, prefix disintegration characterization, and synthetic quantile observations |
| `Papers.arxiv_2606_31621.SyntheticPIT` | §4 synthetic PIT sequences `synPitSeq` on ℝ and general standard Borel spaces, characterizing auto-calibration and measure-valued martingales |
| `Papers.arxiv_2606_31621.Revisions` | §5 expected forecast revisions `IsCondExpectationRevision`, conditional CDF martingale equivalence, and fixed-event auto-calibration equivalence |
| `Papers.arxiv_2606_31621.RevisionQuantiles` | §5 right-continuous revision inverses `revInv` and PIT sequence characterization `fixedAutoCalibrated_revInv_iff` / `fixedAutoCalibrated_revInv_iIndepFun` |
| `Papers.arxiv_2606_31621.Examples` | §6 Examples 6.1 and 6.2 (`smoothedForecast`, `overdispersedForecast`) and all their calibration, PIT, point-efficiency, and martingale properties |
| `Papers.arxiv_2606_31621.Example3Defs` | §6 Example 6.3 explicit forecasts (`ex3F1`, `ex3F2`, `ex3F3`), quantiles, continuity/measurability, and Fubini conditional CDF formulas |
| `Papers.arxiv_2606_31621.Example3` | §6 Example 6.3 uniform conditional laws of `Z₂₃` and `Z₁₂` |
| `Papers.arxiv_2606_31621.Example3Calibration` | §6 Example 6.3 non-uniformity of `F₁(Y)` and `Z₁₃`, and failure of martingale / fixed-event auto-calibration for `(F₁, F₃)` and `(F₁, F₂, F₃)` |
| `Papers.arxiv_2606_31621.Example3Witness` | Joint infinite-product probability space witnesses (`ex3_Z12_Z23_iIndepFun`, `ex3_synPitSeq_iIndepFun`, `ex3_exists_joint_setup`, `gaussian_examples_exists_joint_setup`) |
| `Papers.arxiv_2606_31621.CalibrationWitness` | Joint non-degenerate `n = 2` witness `positive_calibration_exists_witness` for all positive calibration and martingale predicates across §§2–5 |

## Claim Mapping (`main.tex`)

| Paper Section & Item | TeX Location | Lean Declaration(s) |
| --- | --- | --- |
| §2 Definition (Ideal calibration) | `main.tex:87-92` | `IsIdeallyCalibrated`, `IsIdeallyCalibratedSeq` (`FixedEvent.lean`) |
| §2 Definition (`fixed_auto-calibration`) | `main.tex:94-99` | `IsAutoCalibrated`, `IsFixedAutoCalibrated` (`FixedEvent.lean`) |
| §2 Definition (`martingale`) | `main.tex:105-110` | `IsCondExpectationProbMeasure`, `IsMeasureMartingale` (`FixedEvent.lean`) |
| §2 Proposition (`auto-calibration_equivalence`) | `main.tex:114-122` | `fixedAutoCalibrated_tfae` (`FixedEvent.lean`) |
| §2 Remark (Tsyplakov conditional auto-calibration) | `main.tex:128-130` | `IsConditionallyAutoCalibrated`, `isFixedAutoCalibrated_iff_conditionallyAutoCalibrated` (`FixedEvent.lean`) |
| §3 Definition (Randomized PIT `Z(F, y, v)`) | `main.tex:154-159` | `pitZ`, `pitZ_apply` (`PITCore.lean`) |
| §3 Proposition (`distribution_of_Z`) | `main.tex:167-184` | `integral_pitZ_le_eq` (`PITCore.lean`) |
| §3 Lemma (`PIT_is_uniform`) | `main.tex:190-195` | `cdfFun_eq_iff_integral_pitZ_le` (`PITCore.lean`) |
| §3 Proposition (`auto-calibration_PIT`) | `main.tex:203-211` | `IsProbabilisticallyCalibrated`, `ideallyCalibrated_pit_iff` (`RollingEvent.lean`) |
| §3 Definition (`rolling_auto-calibration`) | `main.tex:215-220` | `IsRollingAutoCalibrated`, `IsRollingAutoCalibratedCdf` (`RollingEvent.lean`) |
| §3 Remarks (Conditional / Modeste / Tsyplakov auto-calibration) | `main.tex:223-233` | `rollingSigma`, `strictPrefixSigma` (`Defs.lean`), `IsConditionallyAutoCalibrated` (`FixedEvent.lean`) |
| §3 Proposition (`PIT_values`) & Remark (Modeste Cor. 3.6) | `main.tex:235-248, 273-275` | `rollingAutoCalibrated_pit_iff`, `rollingAutoCalibrated_iIndepFun_uniform` (`RollingEvent.lean`) |
| §3 Definition (Score transformation `g(μ, y)`) | `main.tex:281-287` | `scoreTransformCdf` (`PITCore.lean`) |
| §3 Proposition (`transformation`) | `main.tex:291-295` | `rollingAutoCalibrated_scoreTransform` (`RollingEvent.lean`) |
| §4 Theorem (`Disintegration`) | `main.tex:305-310` | `disintegration_condExp`, `disintegration_setLIntegral` (`Defs.lean`) |
| §4 Proposition (`synthetic_observations`) | `main.tex:313-320` | `IsProductCondLaw`, `isProductCondLaw_condLaw_given_prefix`, `isProductCondLaw_condExp_given_prefix`, `isProductCondLaw_snoc_dirac`, `synthetic_observations_iff` (`SyntheticObservations.lean`) |
| §4 Lemma (`F_inv_U`) | `main.tex:383-389` | `quantileCdf` (`RevisionCore.lean`), `quantile_uniform_product_condLaw`, `quantile_clamped_product_condLaw` (`SyntheticObservations.lean`) |
| §4 Proposition (`syn_PIT_values`) | `main.tex:392-404` | `synPitSeq`, `fixedAutoCalibrated_synPIT_iff`, `fixedAutoCalibrated_synPIT_iIndepFun`, `isMeasureMartingale_synPIT_iff`, `isMeasureMartingale_synPIT_iIndepFun` (`SyntheticPIT.lean`) |
| §4 Proposition (Borel-space synthetic observations) | `main.tex:429-440` | `fixedAutoCalibrated_borel_synPIT` (`SyntheticPIT.lean`) |
| §5 Definition (Forecast revision `R(F, G)`) | `main.tex:461-466` | `RevisionFun`, `revId`, `forecastRevision`, `forecastRevision_eq_pitZ`, `forecastRevision_of_strictMono_continuous`, `forecastRevision_dirac` (`RevisionCore.lean`) |
| §5 Proposition (`R`) | `main.tex:493-500` | `condCdf_quantile_eq_condExpCdf`, `cdfMartingale_iff_condExp_forecastRevision` (`Revisions.lean`) |
| §5 Proposition (`auto-calibrated_revisions`) | `main.tex:522-535` | `IsCondExpectationRevision`, `fixedAutoCalibrated_iff_condExp_revisions` (`Revisions.lean`) |
| §5 Lemma (Right-continuous inverse `R⁻¹`) | `main.tex:556-564` | `revInv`, `revInv_le_iff` (`RevisionCore.lean`), `tendsto_forecastRevision_nhdsGT_zero`, `cdf_pitZ_quantile_eq`, `condExp_forecastRevision_eq_id_iff` (`RevisionQuantiles.lean`) |
| §5 Corollary (Revision-quantile PIT characterization) | `main.tex:577-589` | `revPitSeq`, `fixedAutoCalibrated_revInv_iff`, `fixedAutoCalibrated_revInv_iIndepFun` (`RevisionQuantiles.lean`) |
| §6 Example 6.1 (`normal_identity`, smoothed forecasts) | `main.tex:596-641` | `smoothedForecast`, `smoothedForecast_condExp_pit`, `smoothedForecast_not_fixedAutoCalibrated`, `smoothedForecast_mean_recurrence` (`Examples.lean`), `gaussian_examples_exists_joint_setup` (`Example3Witness.lean`) |
| §6 Example 6.2 (Overdispersed forecasts) | `main.tex:643-678` | `overdispersedForecast`, `overdispersedForecast_pit_not_uniform`, `overdispersedForecast_pit_iIndepFun`, `overdispersedForecast_point_efficient`, `overdispersedForecast_expected_revision_ne_self`, `overdispersedForecast_not_measureMartingale`, `overdispersedForecast_not_fixedAutoCalibrated` (`Examples.lean`), `gaussian_examples_exists_joint_setup` (`Example3Witness.lean`) |
| §6 Example 6.3 (3-step mixture counterexample) | `main.tex:680-851` | `ex3F1`, `ex3F2`, `ex3F3` (`Example3Defs.lean`), `ex3_Z23_hasLaw_uniform`, `ex3_Z12_hasLaw_uniform_and_indep_BX` (`Example3.lean`), `ex3_F1Y_not_uniform`, `ex3_Z13_not_uniform`, `ex3_subseq_not_measureMartingale`, `ex3_subseq_not_fixedAutoCalibrated`, `ex3_not_measureMartingale`, `ex3_not_fixedAutoCalibrated` (`Example3Calibration.lean`), `ex3_Z12_Z23_iIndepFun`, `ex3_synPitSeq_iIndepFun`, `ex3_exists_joint_setup` (`Example3Witness.lean`) |
| §7 Discussion & Appendix Proofs; Non-degeneracy | `main.tex:853-1010` | `integral_measureMartingale_isMartingale` (`FixedEvent.lean`), `positive_calibration_exists_witness` (`CalibrationWitness.lean`) |
