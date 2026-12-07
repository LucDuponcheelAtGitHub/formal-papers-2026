# Exact Noise Limits for Bounded Scalar Stabilization Experiments (`arXiv:2609.39895v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Exact Noise Limits for Bounded Scalar Stabilization Experiments*
- **Author(s)**: Alexey Peregudin, Ngoc Tuan Dinh
- **Copyright**: Copyright © 2026 Alexey Peregudin, Ngoc Tuan Dinh (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.39895 (`arXiv:2609.39895v1`); arXiv eess.SY (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` file are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

Complete Lean 4 formalization of the compiled paper `main.tex` (`arXiv:2609.39895v1`) strictly inside `namespace Papers.arxiv_2609_39895`, verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). All numbered theorems, lemmas, corollaries, and proof constructions—Theorem 1, Theorem 2, Corollary 1, Lemmas 1–3, the Section IV-D drift comparison and common-gain periodic design, and the Appendix binary Markov spectral realization—are formalized without `sorry` and without extra axioms.

Note on Figure 1 (`figures/noise-ceilings.pdf`): the figure illustrates the normalized global ceilings and the individual long-horizon limit proved in Theorems 1 and 2 and paragraph 17; plotting utilities themselves are outside mathematical theorem scope.

## Formalization Notes

None.

## Module Map

- [Defs.lean](Papers/arxiv_2609_39895/Defs.lean): scalar system `scalarTrajectory` (Eq. (1)), `l2NormSq`/`l2Norm`/`innerProd`, consistency set `consistentModels` (Eq. (2)), stabilization requirements `IsIndividuallyStabilizable`, `HasCommonGain`, `HasCommonQuadraticCert`, `CertLevel`, finite-horizon thresholds `noiseThreshold`, global ceilings `globalNoiseCeiling` (Eq. (3)), closed-form ceiling formulas `individualCeilingFormula` and `commonCeilingFormula`, and normalization/sign-alternation symmetries `isSuccessfulInput_norm_iff` and `isSuccessfulInput_neg_drift_iff`.
- [RecordGeometry.lean](Papers/arxiv_2609_39895/RecordGeometry.lean): Lemma 1 (`scalar_separation_test_suff`, `scalar_separation_test_suff_of_nonempty`, `scalar_separation_test_nec`, `scalar_separation_test_iff`, Eq. (8)), Eq. (9) (`common_upper_identity_stable`), Eq. (10) (`endpoint_identity`), all-horizon impossibility bounds (`not_isSuccessfulInput_zero`, `not_isSuccessfulInput_individual_of_ge`, `not_isSuccessfulInput_commonGain_of_ge`, `not_isSuccessfulInput_commonQuadratic_of_ge`, `noiseThreshold_individual_le`, `noiseThreshold_commonGain_le`, `noiseThreshold_commonQuadratic_le`), and non-degenerate witness `scalar_separation_test_nondegenerate_witness`.
- [EnergyCertificate.lean](Papers/arxiv_2609_39895/EnergyCertificate.lean): backward shift `shiftBackward`, one-step difference operators `opF` and `opG`, finite-horizon adjoints `opFAdj` and `opGAdj`, joint energy functional `energyFunctional` (Eq. (11)), sufficient separation certificate `sufficient_energy_certificate` (Eq. (12)), and Lagrangian dual lower bound `dual_energy_lower_bound` (Eq. (13)).
- [PeriodicCertificate.lean](Papers/arxiv_2609_39895/PeriodicCertificate.lean): periodic sequences `IsPeriodicSeq`, discrete Fourier coefficients `dftCoeff`, trigonometric kernel `trigKernel`, and Lemma 2 (`periodic_finite_record_bound`, Eq. (14)).
- [IndividualDesign.lean](Papers/arxiv_2609_39895/IndividualDesign.lean): four-sample pattern `fourSampleSeq`, subcritical achievability (`fourSampleSeq_achieves_subcritical`), single-sample `|a| ≥ 1` achievability (`singleSample_achieves_unstable`), `exists_successfulInput_individual_of_lt`, and `individualCeilingFormula_le_liminf_noiseThreshold`.
- [SpectralDesign.lean](Papers/arxiv_2609_39895/SpectralDesign.lean): Appendix binary Markov correlation sequence `dupCorr`, generating function `genFuncN` (Eq. (19)), balanced two-member mixture `mixCorr` (Eq. (20)), and ratio identity `mixGenFunc_ratio_identity` (Eq. (21)).
- [PeriodicWordRealization.lean](Papers/arxiv_2609_39895/PeriodicWordRealization.lean): periodic empirical correlations `perCorr` and deterministic zero-mean periodic binary word construction `wordSeq` (`wordSeq_isPeriodicSeq`, `wordSeq_zero_mean`, `exists_wordSeq_corr_approx`).
- [BoundedSpectralDesign.lean](Papers/arxiv_2609_39895/BoundedSpectralDesign.lean): uniform net and Lipschitz kernel estimates culminating in Lemma 3 (`bounded_spectral_design`, Eq. (15)) and `bounded_spectral_design_nondegenerate_witness`.
- [MultidimensionalObstruction.lean](Papers/arxiv_2609_39895/MultidimensionalObstruction.lean): multidimensional discrete-time setup (`multiTrajectory`, `recordMatrix`, `multiConsistentModels`, `IsMultiIndividuallyStabilizable`, `HasMultiCommonGain`, `HasMultiCommonQuadraticCert`, `HasMultiPrimalCommonQuadraticCert`, `hasMultiCommonQuadraticCert_iff_primal`, `IsMultiSuccessfulInput`, `multiNoiseThreshold`), Frobenius rank-one norm identity `frobeniusNorm_recordMatrix_smul_unit`, Corollary 1 (`real_mode_obstruction`, Eq. (18)), and non-degenerate `2 × 2` witness `real_mode_obstruction_nondegenerate_witness`.
- [LongHorizon.lean](Papers/arxiv_2609_39895/LongHorizon.lean): two-end closed-trajectory individual converse (`exists_normalized_longHorizon_obstruction`, `not_isSuccessfulInput_individual_eventually`, `noiseThreshold_individual_eventually_le`, `limsup_noiseThreshold_individual_le`).
- [MainTheorems.lean](Papers/arxiv_2609_39895/MainTheorems.lean): Section IV-D drift comparison (`drift_comparison_identity`, `drift_comparison_pos`, Eq. (16)), common-certificate periodic construction (`common_eventually_achieves`), common threshold convergence (`noiseThreshold_commonGain_tendsto`, `noiseThreshold_commonQuadratic_tendsto`, Eq. (6)), Theorem 1 (`globalNoiseCeiling_individual_eq`, `globalNoiseCeiling_commonGain_eq`, `globalNoiseCeiling_commonQuadratic_eq`, `not_isSuccessfulInput_of_ge_globalNoiseCeiling_all`, `exists_singleSample_successfulInput_individual_of_lt`, `exact_scalar_noise_limits`), paragraph 17 ceiling comparisons (both on closed-form formulas and directly on `globalNoiseCeiling`, including `globalNoiseCeiling_ratio_unbounded`), Theorem 2 (`individual_long_horizon_limit`, `individual_long_horizon_limit_lt_globalNoiseCeiling_of_one_lt_abs`, Eq. (17)), and non-degenerate witness `exact_scalar_noise_limits_nondegenerate_witness`.
