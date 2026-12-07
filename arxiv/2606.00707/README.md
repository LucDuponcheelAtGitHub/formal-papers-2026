# Small-Scale Magnitude Below One for Cyclic Two-Chunk Finite Metric Spaces (`arXiv:2606.00707v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Small-Scale Magnitude Below One for Cyclic Two-Chunk Finite Metric Spaces*
- **Author(s)**: Tsubasa Kamiyama
- **Copyright**: Copyright © 2026 Tsubasa Kamiyama (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2606.00707 (`arXiv:2606.00707v1`); arXiv math.MG (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This directory contains a complete formalization under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) of Tsubasa Kamiyama's preprint *Small-Scale Magnitude Below One for Cyclic Two-Chunk Finite Metric Spaces* (`arXiv:2606.00707v1`, `small_scale_magnitude_v1.tex`). Every definition, lemma, proposition, corollary, and concrete example in the compiled paper is formalized inside `namespace Papers.arxiv_2606_00707` on top of canonical finite-metric-space magnitude definitions from `PaperLib`:

- `MagnitudeHomology.similarityMatrix`, `MagnitudeHomology.IsWeightingVector`, `MagnitudeHomology.metricMagnitude`, and `MagnitudeHomology.metricMagnitude_eq_sum_of_isWeightingVector` (`PaperLib.AlgebraicTopology.MagnitudeHomology.SimilarityMatrix`)
- `MagnitudeHomology.HasSmallScaleMagnitudeLimit`, `MagnitudeHomology.AdmitsSmallScaleMagnitudeLimit`, `MagnitudeHomology.smallScaleMagnitudeLimit`, and `MagnitudeHomology.distanceMatrix` (`PaperLib.AlgebraicTopology.MagnitudeHomology.SmallScaleLimit`)
- `Metric.HasMetricMagAt`, `Metric.finiteMagAt`, and `Metric.finiteMagAt_eq_sum_of_isWeightingVector` (`PaperLib.Geometry.MetricMagnitude.Basic`)

## Section-to-Module Map

| Source section / statement | Module | Main Lean declarations |
|:--- |:--- |:--- |
| Section 1 (Equations (1.2)–(1.4)) | `ExampleTwelvePoint.lean` | `introMatrix`, `introMatrix_eq_twoChunkMatrix`, `twelvePointSpace`, `hasSmallScaleMagnitudeLimit_twelvePoint`, `smallScaleMagnitudeLimit_twelvePoint_lt_one`, `not_hasSmallScaleMagnitudeLimit_twelvePoint_one` |
| Definition 2.4 | `Defs.lean` | `IsDistanceMatrix` |
| Definition 2.5 | `Defs.lean` | `GeneratedMetricSpace` |
| Definition 2.6 | `Defs.lean` | `cyclicOffset`, `twoChunkMatrix` |
| Definition 2.7 | `Defs.lean` | `TwoChunkSpace`, `card_twoChunkSpace` |
| Lemma 2.8 | `Defs.lean` | `isDistanceMatrix_twoChunkMatrix_iff` |
| Definition 3.1 | `Defs.lean` | `twoChunkA`, `twoChunkB`, `twoChunkC` |
| Proposition 3.2 | `MagnitudeFormula.lean` | `twoChunkBlockWeighting`, `isWeightingVector_twoChunkBlockWeighting`, `finiteMagAt_twoChunkSpace`, `metricMagnitude_twoChunkSpace` |
| Definition 3.3 | `Defs.lean` | `twoChunkNum`, `twoChunkDen` |
| Proposition 3.4 | `MagnitudeFormula.lean` | `twoChunkNum_zero`, `twoChunkDen_zero`, `tendsto_twoChunkNum_nhdsGT_zero`, `tendsto_twoChunkDen_nhdsGT_zero` |
| Definition 4.1 | `Defs.lean` | `IsBalanced` |
| Proposition 4.2 | `MagnitudeFormula.lean` | `twoChunkNumDeriv`, `twoChunkDenDeriv`, `twoChunkNumDeriv_zero_of_isBalanced`, `twoChunkDenDeriv_zero_of_isBalanced` |
| Proposition 4.3 | `MagnitudeFormula.lean` | `twoChunkNumSecondDeriv`, `twoChunkDenSecondDeriv`, `tendsto_twoChunkNum_div_twoChunkDen`, `hasSmallScaleMagnitudeLimit_twoChunkSpace_of_secondDeriv_ne_zero`, `tendsto_finiteMagAt_twoChunkSpace_of_secondDeriv_ne_zero` |
| Corollary 4.4 | `Defs.lean`, `MagnitudeFormula.lean` | `twoChunkOmega`, `twoChunkDenSecondDeriv_zero_of_isBalanced`, `twoChunkNumSecondDeriv_zero_of_isBalanced`, `hasSmallScaleMagnitudeLimit_twoChunkSpace_of_omega_ne_zero`, `tendsto_finiteMagAt_twoChunkSpace_of_omega_ne_zero` |
| Proposition 5.1 | `SmallScaleConsequences.lean` | `twoChunkOmega_nonneg_of_le_five`, `exists_hasSmallScaleMagnitudeLimit_ge_one_of_le_five`, `one_le_of_hasSmallScaleMagnitudeLimit_of_le_five` |
| Proposition 5.2 | `SmallScaleConsequences.lean` | `exists_hasSmallScaleMagnitudeLimit_ge_one_of_six_k_ne_two`, `one_le_of_hasSmallScaleMagnitudeLimit_of_six_k_ne_two`, `exists_twoChunkSpace_six_two_limit_eq`, `exists_twelve_point_metricSpace_smallScaleLimit_lt_one` |
| Proposition 5.3 | `SmallScaleConsequences.lean` | `exists_twoChunkSpace_ge_seven_limit_eq` |
| Example 6.1 | `ExampleTwelvePoint.lean` | `isDistanceMatrix_twelvePoint`, `card_twelvePointSpace`, `isBalanced_twelvePoint`, `twoChunkOmega_twelvePoint`, `hasSmallScaleMagnitudeLimit_twelvePoint`, `smallScaleMagnitudeLimit_twelvePoint_eq` |
