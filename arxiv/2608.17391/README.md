# Scale Partitioning by Incremental Nested Entropy (`arXiv:2608.17391v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical theory in Abd AlRahman R. AlMomani, *"Scale Partitioning by Incremental Nested Entropy: A Measure-Oriented Theory of Multiscale Structure"* (`arXiv:2608.17391v1`).

## Source & Attribution

- **Title**: Scale Partitioning by Incremental Nested Entropy: A Measure-Oriented Theory of Multiscale Structure
- **Author**: Abd AlRahman R. AlMomani (Embry-Riddle Aeronautical University, Prescott, Arizona, USA)
- **Copyright**: Copyright © 2026 Abd AlRahman R. AlMomani, retained under CC BY 4.0
- **Source**: https://arxiv.org/abs/2608.17391 (`arXiv:2608.17391v1`, `math.DS`, 2026-08-18)
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`), https://creativecommons.org/licenses/by/4.0/ (legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: The original work is provided "as-is" and without warranties of any kind, as set forth in Section 5 of CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: The Lean 4 modules under `Papers/arxiv_2608_17391/` (exported by `Papers/arxiv_2608_17391.lean`) together with `README.md` are an AI-generated formalization adapted from the source preprint, translating its mathematical definitions, statements, and proofs into machine-checked Lean 4. No endorsement by or affiliation with the original author or copyright holder is implied.

## Scope

- **Formalized scope**: Covers every analytical definition, theorem, proposition, corollary, and numbered analytical criterion in the compiled main text of `arXiv:2608.17391v1` (`main.tex`), spanning Sections II–V and the Section VI.D finite-horizon logarithmic separation criterion, together with deterministic benchmark witnesses for two-scale and heterogeneous three-scale partitions. Empirical Monte Carlo sweeps, planar nearest-neighbor simulations, numerical double-gyre grid integrations in Sections VI.A–VI.D, and external Supplementary Material notes referenced in prose are outside the formal theorem scope.
- **Formalization notes**: None (see `## Formalization Notes`).

## Section-to-Module Mapping

| Compiled `.tex` section / label | Lean module | Main Lean declarations (`namespace InformationTheory`) |
|:--- |:--- |:--- |
| Sec. II | `Papers/arxiv_2608_17391/NestedEntropy.lean` | `sortedMeasure`, `prefixIndices`, `prefixSum`, `prefixWeight`, `binEntropyBits`, `nestedEntropy`, `entropyIncrement`, `incomingMassFrac`, `appendPrefix`, `nestedEntropy_eq_recurrence`, `entropyIncrement_eq_recurrence`, `entropyIncrement_pos_of_nestedEntropy_pred_eq_zero` |
| Sec. II.A | `Papers/arxiv_2608_17391/NestedEntropy.lean` | `entropyEffectiveSize`, `entropyEffectiveScale`, `entropyDeficit`, `prefixArithmeticMean`, `prefixPosSupport`, `one_le_entropyEffectiveSize`, `entropyEffectiveSize_le`, `entropyEffectiveSize_eq_natCast_iff`, `entropyEffectiveScale_eq_prod_rpow` |
| Sec. III & III.A | `Papers/arxiv_2608_17391/CriticalRatio.lean` | `criticalBalanceFun`, `strictConvexOn_criticalBalanceFun`, `existsUnique_criticalRatio`, `criticalRatio`, `criticalRatio_eq_law`, `criticalRatio_four`, `exp_one_lt_criticalRatio`, `strictAntiOn_criticalRatio`, `tendsto_criticalRatio_atTop`, `isBigO_criticalRatio_sub_first_correction`, `binEntropySlope`, `strictAntiOn_binEntropySlope` |
| Sec. III, III.B & VI.D | `Papers/arxiv_2608_17391/Transition.lean` | `nestedEntropy_appendPrefix_sub_eq`, `nestedEntropy_transition_trichotomy`, `nestedEntropy_appendPrefix_increment_eq_of_effectiveSize_eq`, `nestedEntropy_succ_lt_iff`, `formalCriticalValue`, `formalCriticalValue_div_prefixArithmeticMean`, `ordered_admissibility_dichotomy`, `exists_heterogeneous_prefix_formalCriticalValue_lt`, `lyapunovExponent`, `effectivePrefixExponent`, `effectiveExponentContrast`, `nestedEntropy_appendPrefix_lt_iff_exponent_contrast`, `tendsto_log_criticalRatio_atTop` |
| Sec. II & IV | `Papers/arxiv_2608_17391/Partition.lean` | `IsCandidateBoundary`, `candidateSet`, `lowerObjectSet`, `upperObjectSet`, `boundaryEndpoint`, `rankStratum`, `objectStratum`, `spineStratum`, `objectFinpartition`, `spinePartition`, `spinePartition_of_candidateSet_eq_empty`, `positive_scale_invariance` |
| Sec. V | `Papers/arxiv_2608_17391/Stability.lean` | `boundaryIncomingRatio`, `criticalRatio_lt_boundaryIncomingRatio`, `sortedMeasure_pred_div_effectiveScale_lt_criticalRatio`, `stabilityRadius`, `orderCollisionRadius`, `stabilityRadius_lt_orderCollisionRadius`, `alignedPerturb`, `IsPreservedCandidateSplit`, `isPreservedCandidateSplit_iff_lt_stabilityRadius`, `alignedPerturb_at_stabilityRadius`, `stabilityRadius_of_uniform_lowerPrefix`, `twoScaleBenchmark` |
| Sec. II, III.A, IV & VI.B–C (homogeneous profiles & multiscale benchmarks) | `Papers/arxiv_2608_17391/Multiscale.lean` | `strictMono_nestedEntropy_of_const_pos`, `candidateSet_const_pos`, `superEulerSubcriticalBenchmark`, `threeScaleBenchmark`, `candidateSet_threeScaleBenchmark`, `card_parts_spinePartition_threeScaleBenchmark`, `heterogeneous_second_boundary_threeScaleBenchmark` |
