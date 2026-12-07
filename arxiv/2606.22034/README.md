# Auditing Combinatorial Randomness from Finite Transcripts (`arXiv:2606.22034v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a Lean 4 formalization of Faruk Alpay and Levent Sarioglu,
*"Auditing Combinatorial Randomness from Finite Transcripts"*, `arXiv:2606.22034v1`
(https://arxiv.org/abs/2606.22034), proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Auditing Combinatorial Randomness from Finite Transcripts*
- **Author(s)**: Faruk Alpay, Levent Sarioglu
- **Copyright**: Copyright © 2026 Faruk Alpay, Levent Sarioglu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2606.22034 (`arXiv:2606.22034v1`); arXiv cs.IT (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope and Mathematical Summary

Public randomness services and lotteries generate finite transcripts of $k$-element draws without
replacement from an $m$-element universe, supported on the combinatorial draw space
$\Omega_{m,k} = \{x \in \{0, 1\}^m : \|x\|_1 = k\}$ of cardinality $\binom{m}{k}$. All mathematical
definitions, theorems, propositions, lemmas, dynamic programming recurrences, controlled
alternatives, and statistical audit functionals from the paper (Sections 1, 3, 4, and 6) are
formalized and proved under standard Lean axioms inside `namespace Papers.arxiv_2606_22034` using
canonical `PMF`, `Measure.pi`, `MeasureTheory.tvDist`, `ProbabilityTheory.uniformSubsetMeasure`,
`ProbabilityTheory.binomial`, `TauCeti.Probability.hypergeometricMeasure`,
`ProbabilityTheory.variance`, `EuclideanSpace`, and `SimpleGraph.SpanningTree` carriers. Empirical
Monte Carlo tables and GPU benchmark figures from Section 5 are experimental measurements rather
than mathematical theorems; the mathematical formulas, null calibrations, benchmark support
cardinalities, separation radii, and controlled alternative distributions underlying those
experiments are proved directly.

## Section-to-Module Mapping

| Paper Section / Item | Lean Module | Key Declarations |
| :--- | :--- | :--- |
| Section 1: Draw space $\Omega_{m,k}$ and support sizes $\binom{m}{k}$, $\binom{50}{5}$, $\binom{90}{6}$ | `Papers/arxiv_2606_22034/AuditModel.lean` | `DrawSpace`, `IncidenceSpace`, `drawSpaceEquivIncidence`, `incidenceVec`, `card_drawSpace`, `card_drawSpace_euromillions_main`, `card_drawSpace_lotto_6_49`, `card_drawSpace_lotto_6_54`, `card_drawSpace_lotto_6_90` |
| Section 3, Definition 1: Transcript auditor, level $\alpha$, and audit advantage $\mathrm{Adv}_A(P)$ | `Papers/arxiv_2606_22034/AuditModel.lean` | `uniformDrawLaw`, `map_subtypeVal_uniformDrawLaw`, `transcriptMeasure`, `drawTvDist`, `TranscriptAuditor`, `rejectionProb`, `IsLevelAuditor`, `auditAdvantage`, `le_auditAdvantage_of_isLevelAuditor` |
| Section 3, Definition 2: Arbitrary-alternative radius $\varepsilon_{\mathrm{arb}}(m, k, n) = (\sqrt{N}/n)^{1/2}$ | `Papers/arxiv_2606_22034/AuditModel.lean` | `arbAltRadius`, `arbAltRadius_sq`, `mul_arbAltRadius_sq`, `sqrt_choose_div_sq_le_iff_arbAltRadius_le` |
| Section 3, Theorem 1 (Lower bound): $n = \Omega_{\alpha,\beta}(\sqrt{\binom{m}{k}}/\varepsilon^2)$ and benchmark scales | `Papers/arxiv_2606_22034/BlackBoxLowerBound.lean` | `separatedAltClass`, `paninskiLaw`, `tvDist_paninskiLaw_uniform`, `auditLowerBoundConst`, `auditLowerBoundConst_pos`, `black_box_audit_lower_bound`, `black_box_audit_lower_bound_of_le_third`, `arbAltRadius_le_of_uniform_audit`, `arbAltRadius_euromillions_1956_bounds`, `arbAltRadius_lotto_6_49_2300_bounds`, `arbAltRadius_lotto_6_90_1000_bounds` |
| Section 3, Theorem 1 (Achievability): collision tester $n = O_{\alpha,\beta}(\sqrt{\binom{m}{k}}/\varepsilon^2)$ and two-sided frontier | `Papers/arxiv_2606_22034/BlackBoxUpperBound.lean` | `coincidenceCount`, `integral_coincidenceCount`, `le_integral_coincidenceCount_sub_uniform`, `variance_coincidenceCount`, `variance_coincidenceCount_uniformDrawLaw`, `sum_cube_sub_sq_sum_sq_le`, `coincidenceAuditor`, `auditUpperBoundConst`, `black_box_audit_upper_bound`, `black_box_audit_frontier`, `exists_euromillions_audit_witness` |
| Section 3, Proposition 1 & Section 4 controlled alternatives: marginal non-identifiability, block-cluster, band-repulsion, pair-injection | `Papers/arxiv_2606_22034/MarginalNonIdentifiability.lean` | `singleMarginal`, `pairMarginal`, `HasUniformSingleMarginals`, `quadPerturbation`, `quadPerturbedLaw`, `marginal_non_identifiability`, `pmfMix`, `blockClusterLaw`, `hasUniformSingleMarginals_blockClusterLaw`, `bandRepulsionLaw`, `hasUniformSingleMarginals_bandRepulsionLaw`, `bandRepulsionLaw_ne_uniformDrawLaw`, `pairInjectionLaw`, `pairMarginal_pairInjectionLaw` |
| Section 4 controlled alternatives (completion): block-cluster non-uniformity, hot-marginal weighted sampling, and serial-stickiness Markov chain | `Papers/arxiv_2606_22034/ControlledAlternatives.lean` | `blockClusterLaw_ne_uniformDrawLaw`, `weightedDrawLaw`, `weightedDrawLaw_const_one`, `hotMarginalWeights`, `hotMarginalLaw`, `hotMarginalLaw_zero`, `singleMarginal_hotMarginalLaw_lt`, `not_hasUniformSingleMarginals_hotMarginalLaw`, `pureStickyKernel`, `stickyKernel`, `stickyKernel_symm`, `stickyKernel_stationary`, `serialStickyTranscriptPMF`, `map_eval_serialStickyTranscriptPMF`, `integral_drawOverlap_stickyKernel`, `integral_serialOverlapMeanTranscript_serialSticky`, `serialOverlapMean_lt_integral_serialSticky` |
| Section 3, Theorem 2 & Section 6: Structured witness audit $D_{\mathcal{F}}$, threshold $\tau_\alpha$, power bound, and sample complexity | `Papers/arxiv_2606_22034/StructuredWitnessAndCalibration.lean` | `witnessNullMean`, `witnessEmpiricalMean`, `structuredWitnessDiscrepancy`, `witnessGap`, `witnessThreshold`, `structuredWitnessAuditorGe`, `structuredWitnessAuditorGt`, `transcriptProb_abs_empiricalMean_sub_ge_le`, `isLevelAuditor_structuredWitnessAuditorGe`, `isLevelAuditor_structuredWitnessAuditorGt`, `le_rejectionProb_structuredWitnessAuditorGe_of_le_witnessGap`, `le_rejectionProb_structuredWitnessAuditorGt_of_le_witnessGap`, `structured_witness_audit`, `structured_witness_sample_complexity`, `exists_structured_witness_audit_witness` |
| Section 3, Lemma 1: Exact Monte Carlo rank $p$-value calibration $\Pr_{H_0}(\hat{p} \le \alpha) \le \alpha$ | `Papers/arxiv_2606_22034/StructuredWitnessAndCalibration.lean` | `mcTupleMeasure`, `mcPairMeasure`, `exactMonteCarloPValue`, `tupleRankPValue`, `card_tupleRankPValue_le_natFloor`, `exact_monte_carlo_calibration_grid`, `exact_monte_carlo_calibration`, `uniformDrawLaw_exact_monte_carlo_calibration` |
| Section 3, Lemma 2: Pair inclusion probability $p_2$, $\mathrm{Binomial}(n, p_2)$ pair counts, and $\mathrm{Hypergeometric}(m, k, k)$ serial overlap moments | `Papers/arxiv_2606_22034/NullMoments.lean` | `pairInclusionProb`, `pairMarginal_uniformDrawLaw`, `pairTranscriptCountNat`, `map_pairTranscriptCountNat_uniformDrawLaw`, `integral_pairTranscriptCount_uniformDrawLaw`, `variance_pairTranscriptCount_uniformDrawLaw`, `drawOverlapNat`, `map_drawOverlapNat_uniformDrawLaw`, `map_transcript_drawOverlapNat_uniformDrawLaw`, `serialOverlapMean`, `serialOverlapVar`, `integral_transcript_drawOverlap_uniformDrawLaw`, `variance_transcript_drawOverlap_uniformDrawLaw`, `serialOverlapMeanTranscript`, `variance_serialOverlapMeanTranscript_uniformDrawLaw` |
| Section 4: Exact-null anchored-box dynamic programming $C(r, a)$ and five audit statistic families (including Euclidean MST / $H_0$ persistence) | `Papers/arxiv_2606_22034/StatisticsAndAnchoredBoxes.lean` | `sortedDraw`, `anchoredBoxNullProb`, `anchoredBoxDP`, `anchoredBoxDP_base`, `anchoredBoxDP_step`, `anchoredBoxDP_zero_eq_card`, `anchoredBoxNullProb_eq_dp_div_choose`, `marginalChiSquare`, `pairMaxZ`, `serialOverlapZ`, `anchoredBoxWitness`, `anchoredBoxDiscrepancy`, `anchoredBoxDiscrepancy_eq_structuredWitnessDiscrepancy`, `isLevelAuditor_anchoredBox`, `centeredIncidenceVec`, `projectedDrawPoint`, `spanningTreeEuclideanWeight`, `euclideanMSTWeight`, `h0TotalPersistence`, `h0TotalPersistence_finTwo` |

## Formalization Notes

None.
