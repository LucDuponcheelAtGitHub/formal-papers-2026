# Formalization of `arxiv-2609.35844`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Tomonori Kouya, *A Branch-Free General Renormalization Scheme for Pair Arithmetic and Its Performance Evaluation* (`arXiv:2609.35844`).

## Scope

All compiled mathematical definitions, algorithmic constructions, lemmas, propositions, structural observations, and explicit IEEE-754 binary64 counterexamples in `renorm_pair_arxiv.tex` are formalized inside `namespace Papers.arxiv_2609_35844` and proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with no external axioms or megatheorems.

All floating-point primitives (`unitRoundoff`, `machineEps`, `binadeExponent`, `binadeUlp`, `roundEven`, `IsBinaryFloat`, `rnBinade`, `twoSum`, `fast2Sum`) are taken directly from the shared floating-point library `PaperLib.NumericalAnalysis.FloatingPoint.Binade` and `PaperLib.NumericalAnalysis.FloatingPoint.CompensatedSum`.

The numerical verification experiments in Section IV (random-trial tables and accumulation-loop statistics) and the CG/BiCGStab/SuiteSparse/CUDA benchmark experiments and empirical observations (Observations 2–4) in Section V are experimental measurements rather than mathematical theorems; the paper's exact definitions of the evaluation metrics (`nonOverlapDegree`, `sumErrorRho`), the exact flop counts from Tables I, II, and IV, the concrete hexadecimal binary64 counterexample of Section IV.D, and the Section V.B non-uniqueness example are formalized directly.

## Module Structure

- `Papers/arxiv_2609_35844.lean`: Umbrella module re-exporting all submodules.
- `Papers/arxiv_2609_35844/Defs.lean`: Multi-word sums (`wordSum`), precision-$p$ float vectors (`IsBinaryFloatVec`), Equation (1) pairwise non-overlap (`IsNonOverlapping`), Algorithm 1 (`vecSumSweep`, `tailFold`, `fastTwoSumChain`, `renormBFPair`) and its unguarded variant (`renormBFPairUnguarded`), Equations (2)–(3) flop cost and round count (`renormBFPairCost`, `recommendedRounds`, `table_flop_costs`), Observation 1 (`vecSumK`, `renormBFPairDegenerate`, `obs_degenerate_to_twoSumChain`), and Section V.B non-uniqueness (`exists_nonUnique_isNonOverlapping_binary64`).
- `Papers/arxiv_2609_35844/SumPreservation.lean`: Lemma 1 (`lemma_twoSum_unconditional`), Lemma 2 (`FastTwoSumExpCond`, `fastTwoSumExpCond_of_abs_le`, `exists_fastTwoSumExpCond_of_abs_lt_binary64`, `lemma_fastTwoSum_expCond`), stage invariants (`wordSum_vecSumSweep`, `tailFoldRun_eq_sum_sub_err`, `wordSum_tailFold`, `wordSum_fastTwoSumChain`), Proposition 1 / Equation (4) (`prop_sum_relation`, `prop_sum_relation_eq`, `prop_sum_relation_nonvacuous`), and Remark 1 (`tailFoldUnguarded_self_doubles_last`, `rem_guard_unguarded_nonOverlapping_wrong_sum`).
- `Papers/arxiv_2609_35844/Counterexamples.lean`: Section IV.A metrics (`pairNonOverlapRatio`, `nonOverlapDegree`, `nonOverlapDegree_le_one_iff_isNonOverlapping`, `sumErrorRho`), Remark 2 binary64 counterexamples (`rem2_not_leading_largest`, `rem2_after_sweep`, `rem2_expCond_violated`, `rem2_fast2Sum_loses_term`, `rem2_renormBFPair_eq`, `rem2_nonOverlapping_but_sum_lost`), and the Section IV.D hexadecimal binary64 $K = 3$ comparison (`sec4d_vecSum3_vs_renormBFPair`).
- `Papers/arxiv_2609_35844/LowestWord.lean`: Equation (5) geometric tail bound (`abs_succ_le_unitRoundoff_mul`, `abs_tail_word_le_geometric`, `abs_tailSum_le_geometric_finite`, `abs_tailSum_le_eq_half`), Remark 3 sharpness witness (`rem3Witness`, `rem3_tail_exceeds_half_ulp`), multi-sweep `RenormBF-pair` and exact `TwoProd` (`multiSweep`, `multiSweepRenormBFPair`, `twoProd`), the Section III $K = 2, n = 10$ hexadecimal binary64 counterexample (`sec3_inputs_valid`, `wordSum_sec3Input`, `multiSweep_sec3Input_of_ge_seven`, `sec3_tail_ratio_bounds`, `sec3_counterexample_multiSweep`, `sec3_counterexample_twoSweep`, `sec3_counterexample_oneSweep`), and Proposition 2 (`prop_not_correctly_rounded`, `sec3_not_correctly_rounded_multiSweep`, `prop_not_correctly_rounded_multiSweep`).

## Result Correspondence

| Source item (`renorm_pair_arxiv.tex`) | Lean declaration(s) in `Papers.arxiv_2609_35844` |
| :--- | :--- |
| Eq. (1) non-overlap (`eq:nonoverlap`, L126–129) | `IsNonOverlapping` |
| Algorithm 1 `RenormBF-pair` (`alg:renormpair`, L201–236) | `vecSumSweep`, `tailFold`, `fastTwoSumChain`, `renormBFPair` |
| Eq. (2) flop cost (`eq:cost`, L239–242) & Tables I/II/IV | `renormBFPairCost`, `renormBFPairCost_eq_stage_sum`, `table_flop_costs` |
| Eq. (3) round selection (`eq:rchoice`, L248–251) | `recommendedRounds` |
| Remark 1 ($n > K$ guard, `rem:guard`, L275–285) | `tailFoldUnguarded_self_doubles_last`, `rem_guard_unguarded_nonOverlapping_wrong_sum` |
| Observation 1 (`obs:degenerate`, L295–300) | `vecSumK`, `renormBFPairDegenerate`, `obs_degenerate_to_twoSumChain`, `obs_degenerate_eq_vecSumK_two` |
| Lemma 1 (`lem:ts`, L318–322) | `lemma_twoSum_unconditional` |
| Lemma 2 (`lem:fts`, L324–330) & exponent vs. magnitude | `FastTwoSumExpCond`, `fastTwoSumExpCond_of_abs_le`, `exists_fastTwoSumExpCond_of_abs_lt_binary64`, `lemma_fastTwoSum_expCond` |
| Proposition 1 / Eq. (4) (`prop:sum`, `eq:sumpres`, L332–360) | `prop_sum_relation`, `prop_sum_relation_eq`, `prop_sum_relation_nonvacuous` |
| Remark 2 (`rem:notorder`, L366–387) | `rem2_not_leading_largest`, `rem2_after_sweep`, `rem2_expCond_violated`, `rem2_fast2Sum_loses_term`, `rem2_renormBFPair_eq`, `rem2_nonOverlapping_but_sum_lost` |
| Eq. (5) geometric tail bound (`eq:half`, L398–406) | `abs_succ_le_unitRoundoff_mul`, `abs_tail_word_le_geometric`, `abs_tailSum_le_geometric_finite`, `abs_tailSum_le_eq_half` |
| Remark 3 sharpness witness (L413–419) | `rem3Witness`, `rem3_tail_exceeds_half_ulp` |
| Section III counterexample (L421–456) | `sec3_inputs_valid`, `wordSum_sec3Input`, `multiSweep_sec3Input_of_ge_seven`, `sec3_tail_ratio_bounds`, `sec3_counterexample_multiSweep`, `sec3_counterexample_twoSweep`, `sec3_counterexample_oneSweep` |
| Proposition 2 (`prop:notcr`, L458–466) | `prop_not_correctly_rounded`, `sec3_not_correctly_rounded_multiSweep`, `prop_not_correctly_rounded_multiSweep` |
| Section IV.A evaluation metrics (L520–524) | `pairNonOverlapRatio`, `nonOverlapDegree`, `nonOverlapDegree_le_one_iff_isNonOverlapping`, `sumErrorRho` |
| Section IV.D $K = 3$ hex counterexample (L650–661) | `sec4d_vecSum3_vs_renormBFPair` |
| Section V.B non-uniqueness (L720–724) | `exists_nonUnique_isNonOverlapping_binary64` |

## Source & Attribution

- **Title**: *A Branch-Free General Renormalization Scheme for Pair Arithmetic and Its Performance Evaluation*
- **Author(s)**: Tomonori Kouya
- **Copyright**: Copyright © 2026 Tomonori Kouya (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.35844 (`arXiv:2609.35844v1`); arXiv math.NA (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Notes

Source: Tomonori Kouya, *A Branch-Free General Renormalization Scheme for Pair Arithmetic and Its Performance Evaluation* (`arXiv:2609.35844`, `renorm_pair_arxiv.tex`).
