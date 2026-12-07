# Binary Cyclic Gradient Coding: Exact Recovery and Robustness to Compression (`arXiv:2610.20087v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Hassan Ou-azzou, Imad Kissami, and El Houcine Bergou, *"Binary Cyclic
Gradient Coding: Exact Recovery and Robustness to Compression"* (`arXiv:2610.20087v2`).

## Formalization Notes

None.

All mathematical statements, definitions, lemmas, propositions, theorems, corollaries, algorithms,
remarks, and concrete worked examples formalized from `main.tex`
(`arXiv:2610.20087v2`, Sections 2–4) are mathematically sound under the paper's stated hypotheses.

## Source & Attribution

- **Title**: Binary Cyclic Gradient Coding: Exact Recovery and Robustness to Compression
- **Authors**: Hassan Ou-azzou, Imad Kissami, and El Houcine Bergou (College of Computing,
  Mohammed VI Polytechnic University, Ben Guerir, Morocco)
- **Copyright**: Copyright © 2026 Hassan Ou-azzou, Imad Kissami, and El Houcine Bergou (retained
  by the authors under CC BY 4.0)
- **Source**: [https://arxiv.org/abs/2610.20087](https://arxiv.org/abs/2610.20087)
  (`arXiv:2610.20087v2`, `cs.IT` / `math.IT`, submitted `2026-10-25`, updated `2026-10-27`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0),
  [https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/)
  (legal code:
  [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Disclaimer of Warranties**: Both the source work and this adapted work are provided as-is and
  without warranties of any kind (see Section 5 of CC BY 4.0 at
  [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Modifications / Adaptation Notice**: This Lean 4 formalization (`Papers/arxiv_2610_20087.lean`,
  `Papers/arxiv_2610_20087/Framework.lean`, `Papers/arxiv_2610_20087/BCGCEncoding.lean`,
  `Papers/arxiv_2610_20087/ExactRecovery.lean`, `Papers/arxiv_2610_20087/WorkedExamples.lean`,
  `Papers/arxiv_2610_20087/CyclicAndMDS.lean`, `Papers/arxiv_2610_20087/GFRCComparison.lean`,
  `Papers/arxiv_2610_20087/CompressionBounds.lean`,
  `Papers/arxiv_2610_20087/PartitionDiversity.lean`, and `README.md`) is an
  AI-generated adaptation translating the mathematical definitions, constructions, lemmas,
  propositions, theorems, corollaries, algorithms, remarks, and worked examples of the preprint
  into Lean 4. No endorsement by or affiliation with the original authors or copyright holders is
  implied.

## Mathematical Scope

- **Scope**: Every mathematical definition, construction, lemma, proposition, theorem, corollary,
  algorithm, remark, and concrete worked example in Sections 2–4 of
  `main.tex` (`arXiv:2610.20087v2`) is formalized in
  `namespace Papers.arxiv_2610_20087` using canonical shared mathematical structures from
  `Mathlib`, `TauCeti`, and `PaperLib` (`Matrix.rowCirculant`, `Matrix.kronecker`,
  `TauCeti.LinearCode`, `Matrix.generatedBy`, `TauCeti.cyclicShiftPerm`, `TauCeti.IsCyclicCode`,
  `TauCeti.cyclicCodeOfGenPoly`, `hammingNorm`, `TauCeti.IsMDS`,
  `Optimization.IsDetContractiveCompressor`, `Optimization.topKApply`, and
  `TauCeti.HasLipschitzGrad`). Section 5 reports empirical MPI
  wall-time and test-accuracy benchmarks on the Toubkal supercomputer over four datasets (Amazon
  Employee Access, MNIST, EMNIST, and 20 Newsgroups), and Section 6
  summarizes those findings; neither section contains formal mathematical statements.

## Module Map & Source Correspondence

| Source (`main.tex`, `arXiv:2610.20087v2`) | Lean Module | Key Declarations (`Papers.arxiv_2610_20087.*`) |
|:--- |:--- |:--- |
| Section 2 (`\label{Sec_Prelim}`, Definition 2.1 `\label{B-span}`, Proposition 2.3 `\label{prop:partition-sum}`) | `Papers/arxiv_2610_20087/Framework.lean` | `empiricalLoss`, `hasFDerivAt_empiricalLoss`, `partialGrad`, `fullGrad`, `encodedGrad`, `IsDecodingVector`, `decodedGrad_eq_fullGrad`, `CanRecoverAtSize`, `IsExactRecoveryThreshold`, `SatisfiesBSpan`, `IsBinaryMatrix`, `IsFinsetPartition`, `exists_class_subset_and_indicatorVec_vecMul_of_isFinsetPartition`, `frcBlockMatrix_eq_kronecker`, `frcMatrix_eq_kronecker`, `frcPermMatrix_eq_kronecker`, `isPermEquivalent_frcMatrix_frcPermMatrix` |
| Section 3.1 (`\label{Sec_divisible}`, Lemma 3.1 `\label{lem:class-size}`, Proposition 3.2 `\label{Prop_Kshift}`, Definition 3.3 `\label{Def_cyclic-support}`, Proposition 3.4 `\label{partition1}`, Proposition 3.5 `\label{prop:balance}`) | `Papers/arxiv_2610_20087/BCGCEncoding.lean` | `bcgcClass`, `card_bcgcClass_eq_ite`, `isFinsetPartition_bcgcClass`, `cyclicShiftSet`, `bcgcClass_succ_eq_cyclicShiftSet_of_dvd`, `bcgcSupportLen_eq_piecewise`, `bcgcSupport`, `bcgcMatrix`, `bcgcMatrix_row_eq_rowCirculant_of_lt`, `bcgcMatrix_eq_rowCirculant_of_dvd`, `sum_bcgcClass_bcgcMatrix_eq_onesVec`, `satisfiesBSpan_bcgcMatrix`, `nnzr`, `hammingNorm_bcgcMatrix_col`, `nnzr_bcgcMatrix`, `mul_add_one_le_nnzr_of_satisfiesBSpan` |
| Section 3.1 (Theorem 3.6 `\label{thm:char}`, Algorithm 1 `\label{alg:dec}`, Remark 3.9 `\label{rem:cooperation-div}`) | `Papers/arxiv_2610_20087/ExactRecovery.lean` | `binaryRecoveringSets`, `bcgcNextWorker_mem_of_sum_bcgcMatrix_eq_onesVec`, `sum_bcgcMatrix_eq_onesVec_iff_exists_eq_bcgcClass`, `bcgc_exact_recovery_of_card_ge`, `not_exists_decoder_bcgcMatrix_of_card_lt`, `isExactRecoveryThreshold_bcgcMatrix`, `decodeCompleteClass`, `onlineDecodeBCGC`, `onlineDecodeBCGC_eq_some_fullGrad`, `card_binaryRecoveringSets_bcgcMatrix`, `card_binaryRecoveringSets_frcPermMatrix`, `card_binaryRecoveringSets_bcgcMatrix_lt_frcPermMatrix` |
| Section 3.1 (Example 3.7 `\label{example1}`, Example 3.8 `\label{ex:nd}`) | `Papers/arxiv_2610_20087/WorkedExamples.lean` | `example_3_7_bcgcMatrix_eq_rowCirculant`, `example_3_7_bcgcMatrix_eq_explicit`, `example_3_7_partitions_pairwise_ne`, `example_3_7_recovery_stragglers_0_1`, `example_3_8_bcgcMatrix_eq`, `example_3_8_first_eight_rows`, `example_3_8_last_three_rowWeights`, `example_3_8_colWeight`, `example_3_8_recovery_stragglers_0_1`, `example_3_8_threshold` |
| Section 3.2 (Proposition 3.10 `\label{prop:code}`) | `Papers/arxiv_2610_20087/CyclicAndMDS.lean` | `bcgcCode`, `bcgcLeftKernelVec_vecMul`, `linearIndependent_bcgcBasisVec`, `finrank_bcgcCode`, `rank_bcgcMatrix`, `isCyclicCode_bcgcCode_of_dvd`, `bcgcGenPoly`, `X_pow_sub_one_eq_mul_bcgcGenPoly_of_dvd`, `bcgcCode_eq_cyclicCodeOfGenPoly_of_dvd`, `mk_codewordToPoly_bcgcMatrix_of_dvd`, `isMDS_bcgcCode_iff` |
| Section 3.2 (Definition 3.11 `\label{def:gfrc}`, Theorem 3.12 `\label{thm:not-frc}`, Remark 3.13 `\label{rem:loads}`) | `Papers/arxiv_2610_20087/GFRCComparison.lean` | `gfrcSupportLen`, `gfrcSupport`, `gfrcMatrix`, `sum_bcgcClass_gfrcMatrix_eq_onesVec`, `satisfiesBSpan_gfrcMatrix`, `rank_frcPermMatrix`, `rank_frcMatrix`, `rank_gfrcMatrix_le`, `not_isPermEquivalent_bcgcMatrix_frcMatrix`, `not_isPermEquivalent_bcgcMatrix_gfrcMatrix`, `totalLoadDeviation`, `totalLoadDeviation_bcgcMatrix_eq_totalLoadDeviation_gfrcMatrix`, `bcgcSupportLen_mem_Icc_of_mod_pos`, `gfrcSupportLen_mem_floor_ceil`, `gfrc_loadRange_width_lt_bcgc` |
| Section 4 (`\label{Sec_Compression}`, Remark 4.1 `\label{rem:linear}`, Proposition 4.2 `\label{prop:diff}`, Corollary 4.3 `\label{cor:binary-bound}`, Proposition 4.4 `\label{prop:coarsening}`, Definition 4.5 `\label{def:contractive}`, Assumption 4.6 `\label{ass:transfer}`, Proposition 4.7 `\label{prop:transfer}`, Corollary 4.8 `\label{cor:topk}`) | `Papers/arxiv_2610_20087/CompressionBounds.lean` | `codedCompressedGrad`, `codedCompressedGrad_of_linearMap`, `norm_codedCompressedGrad_sub_fullGrad_le_min`, `norm_codedCompressedGrad_indicatorVec_sub_fullGrad_le`, `coarseChunk`, `chunkWeight`, `coarseWeight_chunkWeight`, `isFinsetPartition_coarseChunk`, `codedCompressedGrad_indicatorVec_eq_sum_coarseChunk`, `hasFDerivAt_additiveLoss_coarseChunk`, `fineHeterogeneity`, `coarseHeterogeneity`, `coarseHeterogeneity_le_fineHeterogeneity`, `avg_norm_fullGrad_sq_le_of_fineHeterogeneity_bound`, `avg_norm_fullGrad_sq_le_of_empiricalLoss`, `isDetContractiveCompressor_topKApply`, `avg_norm_fullGrad_sq_le_topKApply_bcgc`, `exists_bcgc_heterogeneous_topK_witness` |
| Section 4 (GFRC Corollary 4.8 `\label{cor:topk}`, Proposition 4.9 `\label{prop:separation}`, Proposition 4.10 `\label{prop:diversity}`) | `Papers/arxiv_2610_20087/PartitionDiversity.lean` | `avg_norm_fullGrad_sq_le_gfrc`, `avg_norm_fullGrad_sq_le_topKApply_gfrc`, `bcgcInducedPartition`, `frcInducedPartition`, `gfrcInducedPartition`, `SeparatesChunks`, `PartitionRefines`, `separatesChunks_bcgcInducedPartition_iff`, `existsUnique_class_separatesChunks_bcgcInducedPartition`, `not_partitionRefines_bcgcInducedPartition`, `card_image_bcgcInducedPartition`, `bcgcInducedPartition_eq_cyclicShiftPartition_of_dvd`, `card_image_frcInducedPartition`, `card_image_gfrcInducedPartition_le_two`, `card_image_gfrcInducedPartition_lt_bcgcInducedPartition` |
| Root umbrella export | `Papers/arxiv_2610_20087.lean` | Re-exports all eight modules above |
