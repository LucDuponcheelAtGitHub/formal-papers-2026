# Frequency Structure of AMM Liquidity Pools: A Multiresolution Analysis of Regime Transitions

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 (`v4.36.0`, `module` system) of the mathematical definitions, multiresolution identities, Markov regime-switching filter, causal indicators, and constant-product automated market maker (AMM) pool equations from the preprint *Frequency Structure of AMM Liquidity Pools: A Multiresolution Analysis of Regime Transitions* (`arXiv:2610.29485`) by Dennis N. Páez-Chala and Alfred Peris.

## Formalization Notes

Source file inspected: `AMM_MRA.tex` (*Frequency Structure of AMM Liquidity Pools: A Multiresolution Analysis of Regime Transitions*, Dennis N. Páez-Chala and Alfred Peris, `arXiv:2610.29485`).

None.

## Source & Attribution

- **Title**: *Frequency Structure of AMM Liquidity Pools: A Multiresolution Analysis of Regime Transitions*
- **Author(s)**: Dennis N. Páez-Chala, Alfred Peris (listed in the preprint as Dennis N. Páez Chala and Alfred Peris, Institut Universitari de Matemàtica Pura i Aplicada, Universitat Politècnica de València)
- **Copyright**: Copyright © 2026 Dennis N. Páez-Chala, Alfred Peris (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2610.29485 (`arXiv:2610.29485v1`); arXiv math.DS (2026, posted 2026-10-21)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Namespace**: All paper-specific definitions, theorems, lemmas, and trajectory constructions reside inside `namespace Papers.arxiv_2610_29485`, exported through [Papers/arxiv_2610_29485.lean](Papers/arxiv_2610_29485/).
- **Deductive Scope vs. Empirical Evaluation**: The formalization covers all mathematical definitions, algebraic and analytic identities, causal receptive-field invariance properties, worked 4-point numerical examples, and non-degenerate AMM pool trajectory constructions across Sections 3–7 of AMM_MRA.tex. Empirical dataset tables and historical estimates evaluated on 5-minute blockchain swap logs of 18 Uniswap V2 pools in Section 6.1 and Section 7 (volatility intervals, variance shares, survival log-rank tests, partial rank correlations across 17 pools, event-study band correlations around 146 onsets, and empirical alarm/false-alarm rates) are external empirical data findings rather than formal mathematical theorems and are not formalized.

## Module & Section Correspondence

### Reusable Mathematical Infrastructure

- **Discrete Haar Wavelets and *À Trous* Analysis**:
  - [`PaperLib.Analysis.WaveletMRA.DiscreteHaar.Basic`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Analysis/WaveletMRA/DiscreteHaar/Basic.lean): 2-tap Haar mother wavelet and scaling vector in `EuclideanSpace ℝ (Fin 2)`, orthonormality, dyadic DWT pyramid, piecewise-constant MRA reconstruction (`Analysis.haarMra_decomposition`), and Discrete Parseval's Theorem (`Analysis.haarMra_parseval_energy`).
  - [`PaperLib.Analysis.WaveletMRA.DiscreteHaar.MODWT`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Analysis/WaveletMRA/DiscreteHaar/MODWT.lean): un-decimated periodic Haar MODWT filters, circular shift permutations, exact global energy conservation (`Analysis.modwt_energy_conservation`), and pointwise reconstruction (`Analysis.modwt_reconstruction`).
  - [`PaperLib.Analysis.WaveletMRA.DiscreteHaar.ATrous`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Analysis/WaveletMRA/DiscreteHaar/ATrous.lean): non-decimated causal Haar *à trous* operator, two-scale dyadic recurrences, exact causal reconstruction (`Analysis.atrous_exact_reconstruction`), causal support invariance, interior agreement with periodic MODWT, causal local scale/band energies, sample wavelet variance, and median-normalized fluctuation-to-trend ratio (`Analysis.atrousFluctuationRatio`).
- **Finite-Sample Rank Correlation and Nonparametric Median**:
  - [`PaperLib.Statistics.Dependence.SampleSpearman`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Statistics/Dependence/SampleSpearman.lean): tie-aware midranks (`ProbabilityTheory.sampleMidrank`), finite-sample Spearman rank correlation (`ProbabilityTheory.sampleSpearmanCorr`) via uniform Pearson correlation, `[-1, 1]` bounds, invariance under strictly increasing marginal maps, and the untied `1 - 6 ∑ d_i^2 / (n (n^2 - 1))` formula.
  - [`PaperLib.Statistics.Nonparametric.SampleMedian`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Statistics/Nonparametric/SampleMedian.lean): finite-sample central median (`ProbabilityTheory.centralSampleMedian`), nonnegativity, constant evaluation, and permutation invariance used in worked 4-point indicator examples and 288-slot daily median benchmarks.
- **Two-State Markov Regime-Switching Models**:
  - [`PaperLib.Probability.MarkovChain.HamiltonFilter`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Probability/MarkovChain/HamiltonFilter.lean): two-state Gaussian Markov regime-switching chains (`ProbabilityTheory.RegimeSwitchingChain`), higher-variance turbulent state selection, Bayesian Hamilton filter recursion (`ProbabilityTheory.hamiltonFilteredProb`), simplex preservation, prefix causality, innovation-magnitude monotonicity, stationary distributions, and benchmark chain witnesses.

### Paper Formalization (`Papers.arxiv_2610_29485`)

- [HaarMRA.lean](Papers/arxiv_2610_29485/HaarMRA.lean) — **Section 3**:
  - **Section 3.1**: `haarMotherCoord`, `haarMotherWavelet`, `haarScalingCoord`, `haarScalingVector`, `haarMotherWavelet_sum_eq_zero`, `haarMotherWavelet_norm_sq_eq_one`, `haarScalingVector_norm_sq_eq_one`, `haarScalingVector_inner_mother_eq_zero`, `haarPair_orthonormal`, `haarPair_orthonormal_energy`.
  - **Section 3.2**: `mraApproxCoeff`, `mraDetailCoeff`, `mraApproxSignal`, `mraDetailSignal`, `mra_decomposition`, `mra_parseval_energy`, `mra_parseval_energy_two_pow`, `mra_signal_parseval_energy`.

- [CausalWavelets.lean](Papers/arxiv_2610_29485/CausalWavelets.lean) — **Sections 4.1–4.3**:
  - **Section 4.1**: `modwtScalingFilter`, `modwtDetailFilter`, `modwtApproxCoeff`, `modwtDetailCoeff`, `modwtApproxCoeff_step_sub`, `modwtDetailCoeff_step_sub`, `modwt_energy_conservation`, `modwt_exact_reconstruction`.
  - **Section 4.2**: `atrousApprox`, `atrousDetail`, `atrousApprox_step_of_le`, `atrousDetail_step_of_le`, `atrous_exact_reconstruction`, `atrous_causal_support`, `atrous_eq_modwt_interior`, `transientTestSignal`, `transientSampledSeries`.
  - **Section 4.3**: `causalEnergyWindow`, `localScaleEnergy`, `localBandEnergy`, `waveletVarianceEstimator`, `localScaleEnergy_nonneg`, `localBandEnergy_nonneg`, `localBandEnergy_union_disjoint`, `localBandEnergy_mono`, `localBandEnergy_causal`.

- [BandCorrelation.lean](Papers/arxiv_2610_29485/BandCorrelation.lean) — **Section 4.4 and Section 7.4**:
  - **Section 4.4**: `bandEnergySample`, `bandEnergyCorr`, `bandEnergyCorr_comm`, `abs_bandEnergyCorr_le_one`, `bandEnergyCorr_mem_Icc`, `bandEnergyCorr_comp_strictMono`, `bandEnergyCorr_const_left`, `bandEnergyCorr_const_right`, `bandEnergyCorr_causal`.
  - **Section 7.4**: `undecomposedWindowSample`, `undecomposedCorr`, `undecomposedCorr_comm`, `undecomposedCorr_mem_Icc`, `undecomposedCorr_comp_strictMono`, `undecomposedCorr_causal`.

- [MarkovRegimes.lean](Papers/arxiv_2610_29485/MarkovRegimes.lean) — **Section 4.5 and Section 7.4**:
  - **Section 4.5 & Section 7.4**: `dailyLogReturn`, `dailyLogReturn_eq_log_div`, `standardizedReturn`, `turbulentRegime`, `calmRegime`, `filteredStateProb`, `filteredStateProb_causal`, `isTurbulentDay`, `isTurbulenceOnset`, `isIsolatedTurbulenceOnset`, `isTurbulentDay_mono_of_abs_le`, `benchmarkChain_calm_of_zero_prefix`, `benchmarkChain_turbulent_of_shock_succ`, `exists_isolated_turbulence_onset_witness`.

- [CausalIndicator.lean](Papers/arxiv_2610_29485/CausalIndicator.lean) — **Section 4.6 and Section 7.5**:
  - **Section 4.6**: `causalIndicatorH`, `causalIndicatorH_eq_of_pos`, `causalIndicatorH_nonneg`, `causalIndicatorH_smul_pos`, `causalIndicatorH_causal`, `workedExampleIncreasingWindow`, `workedExampleIncreasingWindow_indicator` (`= 7 / 104`), `workedExampleOscillatingWindow`, `workedExampleOscillatingWindow_indicator` (`= 1 / 201`), `workedExampleOscillatingWindow_lt_one_thirteenth_increasing`, `rollingHistoryWindow`, `rollingQuantile`, `isIndicatorAlarm`, `isEpisodeCaptured`, `episodeLatency`, `isFalseAlarm`, `exists_isIndicatorAlarm_witness`, `exists_captured_isolated_turbulence_onset_witness`, `exists_falseAlarm_witness`.
  - **Section 7.5**: `intradaySlotCount` (`288`), `dailyMedianAbsLogReturn`, `dailyMedianCausalIndicatorH`, `dailyMedianAbsLogReturn_nonneg`, `dailyMedianCausalIndicatorH_nonneg`, `dailyMedianCausalIndicatorH_smul_pos`.

- [ConstantProductPool.lean](Papers/arxiv_2610_29485/ConstantProductPool.lean) — **Section 5**:
  - **Section 5.1**: `ConstantProductPool`, `ConstantProductPool.invariant`, `ConstantProductPool.spotPrice`, `ConstantProductPool.tvlInY`, `ConstantProductPool.tvlInY_eq_two_mul_reserveY`, `ConstantProductPool.invariant_eq_sq_mul_spotPrice`, `IsFeeFreeSwap`, `feeFreeOutput`, `isFeeFreeSwap_iff_eq_feeFreeOutput`, `feeFreeSwapPool`, `feeFreeSwapPool_invariant`, `feeFreeSwapPool_spotPrice`, `feeFreeSwapPool_spotPrice_lt`, `feeFreeSwapPool_onePercent_example`, `feeFreeSwapPool_onePercent_approx`, `intervalFee`, `swapWithFeeInvariant_gt`.
  - **Section 5.2**: `dailyFeeYield`, `dailyFeeYield_eq_mul_div`, `realisedVariance`, `mIndicator`, `mIndicator_eq_turnover_div_rv`, `mIndicator_atrous_reconstruction`, `lvrArbitrageCost`, `arbitrageCoverage_iff_mIndicator_ge`, `operationalThreshold_implies_arbitrageCoverage`.
  - **Section 5.3.2 & Section 7.3**: `forwardReturnToRisk`, `forwardReturnToRisk_eq_riskWeighted_avg`, `le_forwardReturnToRisk_of_forall_le`, `forwardReturnToRisk_le_of_forall_le`.

- [PoolTrajectories.lean](Papers/arxiv_2610_29485/PoolTrajectories.lean) — **Sections 6.2–6.3 and 7.2–7.5**:
  - **Section 6.2 & Section 7.4**: `fastScaleBand`, `mediumScaleBand`, `slowScaleBand`, `localBandEnergy_partition_thirteen`, `fiveMinPeriodMinutes`, `dailyPeriodDays`.
  - **Section 6.3**: `operationalVolumeTheta`, `operationalVolumeAlpha`, `operationalVolumeBeta`, `operationalVolumeCalib`, `shouldCorrectVolume`, `implicitCorrectedVolume`, `dailyFeeYield_implicitCorrectedVolume`, `correctedVolume`, `correctedVolume_lt_theta_mul_of_triggered`.
  - **Section 7.2**: `isUpwardCrossing`, `isSlowOriginCrossing`, `isFastOriginCrossing`, `crossingOrigin_dichotomy`, `fastOriginCrossing_pos_detail_sum`, `consecutiveAboveCount`, `crossingDuration`, `pos_crossingDuration_of_isUpwardCrossing`, `crossingDuration_ge_iff`.
  - **Sections 5–7 Synthesis**: `AmmPoolTrajectory`, `exists_nontrivial_ammPoolTrajectory`.

## Build & Verification

```bash
lake build
lake exe runLinter --no-build
lake exe module-system 'Papers.arxiv_2610_29485'
lake exe axioms --module 'Papers.arxiv_2610_29485'
```
