# Low-Pathwidth GRAND: Exact Likelihood-Ordered Enumeration for BPSK Transmission over Correlated Gaussian Noise

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of `arXiv:2607.28363v1` in `namespace Papers.arxiv_2607_28363`.

## Formalization Notes

- **Title**: *Low-Pathwidth GRAND: Exact Likelihood-Ordered Enumeration for BPSK Transmission over Correlated Gaussian Noise*
- **Author**: Behrooz Razeghi
- **Source**: https://arxiv.org/abs/2607.28363 (`arXiv:2607.28363v1`)

None.

## Source & Attribution

- **Title**: *Low-Pathwidth GRAND: Exact Likelihood-Ordered Enumeration for BPSK Transmission over Correlated Gaussian Noise*
- **Author(s)**: Behrooz Razeghi
- **Copyright**: Copyright © 2026 Behrooz Razeghi (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2607.28363 (`arXiv:2607.28363v1`); arXiv cs.IT (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All declarations in `Papers/arxiv_2607_28363.lean` and `Papers/arxiv_2607_28363/*.lean` are proved
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no external
megatheorems and no conditional conjecture or preprint hypotheses.

Every definition, algorithm specification, proposition, theorem, corollary, mathematical remark,
and appendix derivation in `arXiv:2607.28363v1` is formalized, together with the analytical
formulas and evaluation metrics introduced in the numerical sections (nominal SNR variance
parameterization, block-product Gaussian energy and boundary discrepancy, causal two-tap ISI
precision equivalence, top-$K$ overlap and union-restricted inversion rate, normalized
Gauss–Markov coupling asymmetry, Brier score, extended-real binary log loss, and expected
calibration error). Monte Carlo simulation tables, empirical BLER/query curves, bootstrap
intervals, and Python runtime measurements in Section V and Appendices D, F, and H are numerical
experiments rather than mathematical theorems.

## Module Map

| Module | Contents & Source Correspondence (`arXiv:2607.28363v1`) |
|:--- |:--- |
| `Papers/arxiv_2607_28363/ModelMetric.lean` | BPSK modulation (`bpskMod`), coordinatewise hard decision (`hardDecision`), Hadamard noise-effect representation (`bpskNoiseEffect`, `eq:xz_def`), Gaussian negative log-likelihood (`neg_log_multivariateGaussianPDFReal_eq`), equivalence of ML, uniform-prior MAP, and minimum-energy codewords (`isMLCodeword_iff_isMinEnergyCodeword`, `isMAPCodeword_iff_isMLCodeword`), quadratic pseudo-Boolean representation (`candidateEnergy_eq_zero_add_quadMetric`, `prop:quadratic_metric`), precision interaction graph (`precisionGraph`, `rem:precision_graph`), banded expansion (`Matrix.HasBandwidth`, `def:half_bandwidth`, `quadMetric_eq_banded`), and affine order-equivalence (`AreOrderEquivalent`). |
| `Papers/arxiv_2607_28363/DecoderTrellis.lean` | Joint BPSK-Gaussian channel measure and regular conditional posterior bridge (`channelJointMeasure`, `condDistrib_channelJointMeasure_ae_eq`), LP-GRAND decoder (`lpGrandDecode`, `alg:lp_grand`), ML and MAP optimality under complete enumeration (`lpGrand_ml_and_map_optimal`, `thm:ml`), parity-check syndrome test on `TauCeti.LinearCode` (`mem_linearCode_iff_syndrome_eq_zero`, `cor:linear_membership`), banded zero-padded trellis (`BandedTrellisPath`, `bandedTrellisPathEquiv`, `bandedTrellisPathCost_eq_quadMetric`, `thm:trellis`), query-prefix guarantees and state/branch bounds (`cor:exact_trellis_queries`), and non-negative layerwise shifted branch costs (`shiftedBranchCost`, `rem:negative_branch_costs`). |
| `Papers/arxiv_2607_28363/PathDecomposition.lean` | Interval characterization of `SimpleGraph.IsPathDecomposition` (`def:path_decomposition`), active frontiers, frontier bags, and Kinnersley's vertex-separation pathwidth equality (`exists_perm_frontierWidth_eq_pathwidth`, `pathwidth_eq_inf_frontierWidth`), general pairwise graph energy and exact bag-assignment layered DAG representation (`pathDecompPathEquiv`, `pathDecompPathCost_eq_pairwiseGraphEnergy`, `thm:pathwidth`), banded bag path decompositions, and compatible-pair transition counts (`compatiblePairEquiv`, `rem:pathwidth_accounting`). |
| `Papers/arxiv_2607_28363/BestFirstEnumeration.lean` | Backward suffix dynamic programming (`suffixDP`, `suffixDP_eq_min_completion`, `eq:suffix_dp`), partial-path cost and exact cost-to-go A* keys (`astarKey`, `astarKey_eq_min_quadMetric_extending`, `eq:astar_key`), suffix-guided best-first search with insertion-index tie-breaking (`bestFirstSearch`, `bestFirstSeq_isMetricOrderedEnumeration`, `app:k_shortest_paths`), online priority-queue removal/insertion accounting (`online_queue_accounting`), and worst-case $2^n$ query witnesses (`rem:output_sensitive_cost`). |
| `Papers/arxiv_2607_28363/GaussMarkovModel.lean` | Stationary first-order Gauss–Markov covariance and tridiagonal precision matrices (`gmCov`, `gmPrec`, `gmCov_inv`, `ssec:gauss_markov`, `app:gm_precision`), AR(1) innovation quadratic form (`gmPrec_quadForm_eq`) and Gaussian law pushforward (`map_gmInnovationMatrix_multivariateGaussian`), path-graph sparsity and chain metric (`precisionGraph_gmPrec_eq_pathGraph`, `quadMetric_gmPrec_eq_chain`), memoryless AWGN limit (`quadMetric_gmPrec_zero`, `rem:memoryless_case`), nominal SNR variance (`nominalNoiseVariance`, `eq:numerical_noise_variance`), and normalized coupling asymmetry (`gmCoupling_asymmetry`). |
| `Papers/arxiv_2607_28363/WhiteningAndEquivalence.lean` | Sparsification, diagonal loading, relative spectral-norm perturbation, and symmetrization via `Matrix.symPart` (`ssec:exact_contract`), metric/channel whitening, bandwidth preservation, and finite-block `Matrix.IsToeplitz` non-Toeplitz witness for canonical `Matrix.PosDef.choleskyUpper` (`banded_cholesky_whitening_representation`, `prop:whitening_relation`), full-column-rank linear-Gaussian metric equivalence and causal two-tap ISI (`linear_gaussian_metric_equivalence`, `isi_metric_equivalence`), AR(1) vs. causal Toeplitz two-tap boundary non-equivalence (`not_exists_gmPrec_eq_linearChannelPrec_causalTwoTap`, `rem:finite_block_metric_equivalence`), and block-product marginal discrepancy (`blockProductEnergy`, `extractPrincipalBlock_gmCov_inv_ne_of_two_le`). |
| `Papers/arxiv_2607_28363/OrderingStability.lean` | Nearest-integer coefficient quantization (`IsNearestIntRounding`, `FloatingPoint.roundEven`, `round`), banded coefficient count bounds (`coeffCount_le_bandedCoeffBound`), uniform quantization error (`thm:quant`), uniform and pair-specific strict-order certificates (`cor:quant_order`, `cor:pair_specific_quantization`), independent quantization non-realizability (`rem:quantized_metric_interpretation`), Gauss–Markov specialization (`cor:gm_quantization`), spectral-norm precision mismatch bounds and BPSK-Hamming distance (`prop:precision_mismatch`, `prop:pair_specific_precision_mismatch`, `rem:mismatch_bound_comparison`), and top-$K$ overlap and union-restricted inversion rate (`topKOverlap`, `unionInversionRate`, `ssec:ordering_robustness`). |
| `Papers/arxiv_2607_28363/SoftOutputWeights.lean` | Full-space partition function and canonical `Finset.logSumExp` / `Finset.softmax` weights, forward sum-product recursion (`fullSpace_weights_prop`, `prop:fullspace_weights`), complete extended-real (`EReal`, $\log 0 = -\infty$) log-domain evaluation and `expm1` tail identities (`logForwardWeight`, `logCoveredMass_succ`, `one_sub_coveredMass_eq_neg_expm1`, `rem:log_domain_partition`), and auxiliary random-codebook occupancy law and conditional first-hit correctness probability (`occupancyEnsemblePosterior_eq_occupancyMeasure`, `firstHit_correctness_prob`, `thm:single_app`). |
| `Papers/arxiv_2607_28363/SoftOutputAbandonment.lean` | Cumulative full-space mass and excess error probability bounds under abandonment via `ProbabilityTheory.condDistrib` and proper-codebook scope counterexample (`abandonment_tail_loss`, `abandonment_bound_scope_counterexample`, `prop:abandonment_tail_loss`, `rem:abandonment_bound_scope`), and calibration Brier score, extended-real binary log loss, and ECE (`calibrationBrierScore`, `calibrationLogLoss`, `expectedCalibrationError`, `ssec:first_hit_calibration`). |
