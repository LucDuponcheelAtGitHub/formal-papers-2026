# The Born Rule as the Unique Refinement-Stable Induced Weight on Robust Record Sectors

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Marko Lela**, *"The Born Rule as the Unique Refinement-Stable Induced Weight on Robust Record Sectors"*, `arXiv:2603.24619v1` (March 2026).

## Source & Attribution

- **Title**: *The Born Rule as the Unique Refinement-Stable Induced Weight on Robust Record Sectors*
- **Author(s)**: Marko Lela (ORCID: `0009-0008-0768-5184`)
- **Copyright**: Copyright © 2026 Marko Lela (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2603.24619 (`arXiv:2603.24619v1`); arXiv quant-ph (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every mathematical definition, assumption, lemma, proposition, theorem, corollary, worked example, and counterexample in `arXiv:2603.24619v1` is formalized in `namespace Papers.arxiv_2603_24619` on canonical `Mathlib` Hilbert-space and measure-theoretic carriers (`ClosedSubmodule 𝕜 H`, `Submodule.starProjection`, `EuclideanSpace ℂ (Fin 2)`, and `Lp ℂ 2`). All declarations depend exclusively on standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`); no external megatheorems or unproved conjecture hypotheses are assumed. Interpretive and literature-comparison prose in Sections 1, 6.1–6.8, 6.11, 7, and 8 contains no additional mathematical claims beyond those formalized below.

## Module & Theorem Map

| Module | Paper Reference | Key Lean Declarations |
|:--- |:--- |:--- |
| `PaperLib/Analysis/FunctionalEquation/QuadraticCauchy.lean` | Reusable functional-equation prerequisites | `Real.exists_nonneg_mul_eq_of_add_on_nonneg`, `Real.exists_nonneg_mul_sq_of_pythagorean_add`, `Real.exists_nonneg_mul_sq_of_dense_pythagorean_add`, `Real.equalSplitOscillation` |
| `Papers/arxiv-2603.24619/Framework.lean` | Section 2 (Definitions 1, 2, 3, and 4; Lemma 1) | `projectedComponent`, `RecordLayer`, `RecordLayer.inducedWeight`, `RecordLayer.IsAdmissibleRefinement`, `RecordLayer.continuation_partition_of_isAdmissibleRefinement`, `RecordLayer.inducedWeight_add_of_isAdmissibleRefinement`, `RecordLayer.isRefinementStable` |
| `Papers/arxiv-2603.24619/ProfileReduction.lean` | Sections 3 & 4 (Definitions 5–6, Proposition 1, Corollary 1, Condition 1, Condition 2, Equation (4.1)) | `RecordLayer.binaryRefinementSet`, `RecordLayer.BinaryRefinementEquiv`, `RecordLayer.HasInternalEquivalence`, `RecordLayer.IsBinarySaturated`, `RecordLayer.binaryRefinementEquiv_iff_norm_eq`, `RecordLayer.exists_normReducedWeight`, `RecordLayer.normReducedWeight_pythagorean` |
| `Papers/arxiv-2603.24619/MainTheorem.lean` | Section 5 (Lemma 2, Theorem 3, Proposition 2, Corollary 2) | `cauchy_nonneg_additive`, `RecordLayer.eq_const_mul_norm_sq_of_refinementStable`, `RecordLayer.inducedWeight_eq_const_mul_norm_sq`, `RecordLayer.const_unique_of_nondegenerate`, `dense_saturation_quadratic`, `RecordLayer.inducedWeight_eq_const_mul_norm_sq_of_dense_saturation`, `RecordLayer.born_rule_of_normalized`, `RecordLayer.born_rule_of_normalized_bundle` |
| `Papers/arxiv-2603.24619/ScopeAndLimits.lean` | Section 6.9 (Proposition 3) & Section 4.2 (Remark 7) | `realizedSplitNorms`, `RecordLayer.dense_realizedSplitNorms`, `RecordLayer.dense_subtype_realizedSplitNorms`, `RecordLayer.inducedWeight_eq_const_mul_norm_sq_of_local_criterion`, `equalSplitWeight`, `exists_equalSplitWeight_counterexample` |
| `Papers/arxiv-2603.24619/Examples.lean` | Section 6.10 (Remark 14) & Section 6.9 (Remark 13) | `RecordLayer.hasInternalEquivalence_of_inducedWeight_eq`, `spinRecordLayer`, `spin_isAdmissibleRefinement`, `spin_inducedWeight_eq_norm_sq`, `spin_normalized_born_weights`, `fourSectorShare`, `fourSectorSubsetSums_eq` |
| `Papers/arxiv-2603.24619/IntervalSectors.lean` | Support-sector algebra on $L^2([0, 1))$ | `unitIntervalMeasure`, `L2Unit`, `indicatorProj`, `sectorOfSet`, `IsFiniteHalfOpenUnion`, `sectorOfSet_le_iff_subset`, `canonicalSupport` |
| `Papers/arxiv-2603.24619/IntervalLayer.lean` | Infinite-dimensional joint non-vacuity witness (Theorem 3, Corollary 2) | `intervalRecordLayer`, `intervalRecordLayer_nondegenerate`, `intervalRecordLayer_hasInternalEquivalence`, `intervalRecordLayer_isBinarySaturated`, `intervalRecordLayer_quadratic_uniqueness`, `intervalRecordLayer_born_rule_of_normalized`, `intervalRecordLayer_born_rule_of_normalized_bundle` |
| `Papers/arxiv-2603.24619/EqualSplitLayer.lean` | Concrete record-layer counterexample (Remark 7) & dyadic dense-saturation witness (Proposition 3) | `dyadicInterval`, `dyadicSector`, `equalSplitRecordLayer`, `equalSplitRecordLayer_hasInternalEquivalence`, `equalSplitRecordLayer_isRefinementStable`, `equalSplitRecordLayer_equalSplit_of_ne_bot`, `equalSplitRecordLayer_not_quadratic`, `equalSplitRecordLayer_not_isBinarySaturated`, `dyadic_dense_realizedSplitNorms` |
| `Papers/arxiv-2603.24619.lean` | Top-level umbrella export | Exports all modules above |
