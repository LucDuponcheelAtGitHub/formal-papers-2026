# Finite-State Counterexamples to Ross's Second Queueing Conjecture

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Yitzchak Shmalo, *"Finite-state counterexamples to Ross's second queueing conjecture"* (`arXiv:2609.25084v1`).

## Source & Attribution

- **Title**: *Finite-state counterexamples to Ross's second queueing conjecture*
- **Author(s)**: Yitzchak Shmalo
- **Copyright**: Copyright © 2026 Yitzchak Shmalo (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.25084 (`arXiv:2609.25084v1`); arXiv math.PR (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, lemmas, propositions, theorems, and corollaries of `arXiv:2609.25084v1` (Sections 1–8 and Appendix A) are formalized in `Papers.arxiv_2609_25084` and exported by `Papers/arxiv-2609.25084.lean` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Module Map

| Source section / label | Lean module | Main declarations |
|:--- |:--- |:--- |
| Section 1 & Section 3 (Theorem 1.1) | `Papers/arxiv-2609.25084/Counterexamples.lean` | `counterexample_64_states` |
| Section 1 & Section 4 (Theorem 1.2) | `Papers/arxiv-2609.25084/Counterexamples.lean` | `counterexample_positive_autocovariance` |
| Section 5 (Theorem 5.1) | `Papers/arxiv-2609.25084/Counterexamples.lean` | `counterexample_many_peaks` |
| Section 2.1 (Lemma 2.2) | `Papers/arxiv-2609.25084/ReichWorkload.lean`, `PoissonDomination.lean`, `ShiftedDyadicApproximation.lean`, `ExponentialDomination.lean`, `WorkloadMoments.lean`, `WorkloadStationarity.lean` | `reichWorkloadENN`, `reichWorkload`, `coxMeasure`, `retainedMarkedConfig`, `retainedWorkload`, `fullWorkload`, `meanWorkload`, `integrable_exp_fullWorkload`, `integrable_retainedWorkload_pow`, `retainedWorkload_identDistrib_shift` |
| Section 2.2 (Lemma 2.3) | `Papers/arxiv-2609.25084/WorkloadExcess.lean` | `parallelWorkloadENN`, `parallelWorkload`, `workloadExcess`, `workloadExcess_nonneg_of_isIntegerValued`, `workloadExcess_thinning_bounds`, `pathwise_workload_balance_finset` |
| Section 2.3 | `Papers/arxiv-2609.25084/WorkloadBalance.lean`, `DominatingQueue.lean` | `preArrivalWorkloadTrunc`, `stationary_workload_balance`, `integral_fullWorkload_eq_pk`, `integral_fullParallelWorkload_eq`, `integral_fullWorkloadExcess_eq` |
| Section 2 & Section 2.4 (Theorem 2.1) | `Papers/arxiv-2609.25084/WorkloadExpansion.lean` | `serviceResidualKernel`, `secondOrderCoeff`, `workloadExpansion_bounded`, `workloadExpansion`, `workloadExpansion_unit` |
| Section 2 (Corollary 2.4) & Section 8 (Proposition 8.1) | `Papers/arxiv-2609.25084/PalmWaiting.lean` | `signTest`, `arrivalMarkedPalmMeasure`, `arrivalPalmLaw`, `palmWaitingMean`, `palmWaitingMean_eq`, `integral_preArrivalWorkload_Ioc_eq`, `palm_waiting_balance`, `palm_sojourn_comparison` |
| Section 3 (Lemma 3.1) | `Papers/arxiv-2609.25084/StationaryMarkovChain.lean`, `CanonicalCTMC.lean`, `CyclicGenerators.lean` | `IsStationaryProcess`, `IsMeanSquareContinuous`, `ctmcPathMeasure`, `ctmcProcess`, `cyclicGenerator`, `cyclicObservable`, `uniformZMod`, `covariance_cyclicObservable`, `integral_mul_cyclicObservable` |
| Section 3 (Lemma 3.2) & Appendix A | `Papers/arxiv-2609.25084/RationalCertificates.lean` | `oscillatoryKernel`, `endpointGap`, `endpointGap_gt_one_div_320`, `cyclicDamping`, `margin_64_gt`, `margin_128_gt`, `manyPeaks_prev_margin_gt`, `manyPeaks_next_margin_gt`, `twoArrivalWorkload`, `twoArrivalParallel`, `integral_Ioi_twoArrivalWorkload_sub_parallel` |
| Section 4 (Lemma 4.1) & Section 7 | `Papers/arxiv-2609.25084/PositiveAndReversibleGenerators.lean` | `positiveCovGenerator`, `positiveCovObservable`, `uniformProd128`, `covariance_positiveCovObservable`, `positiveCovObservable_cov_pos`, `exists_spectral_covariance_of_isReversibleMeasure` |
| Section 3 (Lemma 3.3) & Section 6 (Lemma 6.1, Theorem 6.2) | `Papers/arxiv-2609.25084/ServiceCriterion.lean` | `serviceSpectralMultiplier`, `serviceFilter_cosine_eq`, `perturbing_unit_service`, `serviceFilter_spectral_eq`, `universal_second_order_service_criterion` |
| Section 6 (Corollary 6.3) | `Papers/arxiv-2609.25084/ExponentialMixtures.lean` | `exponential_mixture_service_criterion` |
| Section 7 (Proposition 7.1, Corollary 7.2, Proposition 7.3, Corollary 7.4) | `Papers/arxiv-2609.25084/VarianceCriterion.lean` | `averagedEnv`, `averaged_environment_variance_eq`, `variance_criterion`, `hasDerivAt_variance_averaged`, `reversible_second_order_decreasing` |
