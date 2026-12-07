# Weight-Constrained Universal Sequences (`arXiv:2607.22350v4`)

> This formalization is of v4 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Chris J Mitchell and Peter R Wild, *Weight-constrained universal sequences* (`arXiv:2607.22350v4`).

## Source & Attribution

- **Title**: *Weight-constrained universal sequences*
- **Author(s)**: Chris J Mitchell, Peter R Wild (Information Security Group, Royal Holloway, University of London)
- **Copyright**: Copyright © 2026 Chris J Mitchell, Peter R Wild (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2607.22350 (`arXiv:2607.22350v4`); arXiv math.CO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` file are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Verification

All definitions, lemmas, results (Results 1.1, 4.1, 5.1, and 5.2), theorems, and corollaries in Sections 1–5 of `arXiv:2607.22350v4` (`Weight_stratified_v4_261102_w_bbl.tex`, dated 2 November 2026) are formalized and proved in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), built directly on canonical `Mathlib` and `PaperLib` carriers (`deBruijnDigraph`, `DeBruijnVertex`, `Digraph.Subgraph`, `Digraph.IsBalanced`, `Digraph.IsStronglyConnected`, `Digraph.IsEulerianTrail`, `Digraph.arcCount`, `hammingNorm`, `Cycle`).

Standing-hypothesis non-vacuity and concrete edge-count examples are witnessed on non-degenerate parameters by `Papers.arxiv_2607_22350.witness_Sawada_Williams_Wong`, `Papers.arxiv_2607_22350.witness_theorem_P_characteristic_a`, `Papers.arxiv_2607_22350.witness_theorem_P_characteristic_a_clause_iv`, `Papers.arxiv_2607_22350.witness_lemma_old_P_lemma`, `Papers.arxiv_2607_22350.witness_pseudoWeight_cutDownDeBruijnSeq`, `Papers.arxiv_2607_22350.witness_digitSumCounts`, and `Papers.arxiv_2607_22350.witness_edgeCounts`.

## Formalization Notes

None.

## Module Structure

| Module | Paper Section | Main Formalized Results |
| :--- | :--- | :--- |
| [DeBruijnSubgraph.lean](Papers/arxiv_2607_22350/DeBruijnSubgraph.lean) | Section 1 | `KTuple`, `edgeTuple`, `tupleSrc`, `tupleDst`, `weightSubgraph`, `IsEulerianSubgraph`, `IsCutDownDeBruijnSeq.modEq_of_windowTuple_eq`, `exists_cutDownDeBruijnSeq_of_isEulerian` |
| [SawadaWilliamsWong.lean](Papers/arxiv_2607_22350/SawadaWilliamsWong.lean) | Section 1.3 | `IsSawadaWilliamsWongLanguage`, `result_Sawada_Williams_Wong` (Result 1.1), `witness_Sawada_Williams_Wong` |
| [WeightFunctions.lean](Papers/arxiv_2607_22350/WeightFunctions.lean) | Section 2 | `hammingWeight`, `digitSum`, `pseudoWeight`, `IsPermutationAgnostic`, `lemma_one_change` (Lemma 2.1) |
| [HammingSubgraph.lean](Papers/arxiv_2607_22350/HammingSubgraph.lean) | Section 3 | `hammingSubgraph`, `lemma_H_balanced` (Lemma 2.1(ii)), `lemma_H_successor_rule` (Lemma 3.2), `lemma_H_prelims_i`–`iv`, `lemma_H_prelims` (Lemma 3.3), `theorem_Hamming_characterisation` (Theorem 3.4), `corollary_H_characterisation` (Corollary 3.5), `exists_hamming_cutDownDeBruijnSeq` |
| [DigitSumSubgraph.lean](Papers/arxiv_2607_22350/DigitSumSubgraph.lean) | Section 4 | `digitSumSubgraph`, `lemma_S_balanced` (Lemma 2.1(ii)), `lemma_S_successor_rule` (Lemma 4.3), `lemma_S_prelims_i`–`iv`, `lemma_S_prelims` (Lemma 4.4) |
| [DigitSumCharacterization.lean](Papers/arxiv_2607_22350/DigitSumCharacterization.lean) | Section 4 | `theorem_S_characteristic` (Theorem 4.5), `corollary_S_characteristic` (Corollary 4.6), `lemma_old_S_lemma` (Result 4.1), `exists_digitSum_cutDownDeBruijnSeq` |
| [PseudoweightSingleLevelCore.lean](Papers/arxiv_2607_22350/PseudoweightSingleLevelCore.lean) | Section 5 | `pseudoWeightSubgraph`, `lemma_P_balanced` (Lemma 2.1(ii)), `lemma_P_successor_rule` (Lemma 5.3), `necklaceClass`, `IsCyclicShiftOf`, `isCyclicShiftOf_of_isEulerian_odd`, `nonHalfValCount` |
| [PseudoweightPositiveBasic.lean](Papers/arxiv_2607_22350/PseudoweightPositiveBasic.lean) | Section 5 | Positive Eulerian cases (i) and (ii)-low of Theorem 5.4 |
| [PseudoweightPositiveDuality.lean](Papers/arxiv_2607_22350/PseudoweightPositiveDuality.lean) | Section 5 | `mapTuple`, `negTuple`, `pseudoWeightSubgraph_neg_isEulerian`, positive cases (ii)-high, (iii), and (iv) of Theorem 5.4 |
| [PseudoweightSingleLevel.lean](Papers/arxiv_2607_22350/PseudoweightSingleLevel.lean) | Section 5 | `necklaceSet`, `blockTuple3`, `blockTuple4`, re-exporting single-level pseudoweight core and positive cases |
| [PseudoweightConstantEven.lean](Papers/arxiv_2607_22350/PseudoweightConstantEven.lean) | Section 5 | `theorem_P_characteristic_a_even_k` (even-$k$ case of Theorem 5.4) and block-tuple helpers |
| [PseudoweightConstantOddEven.lean](Papers/arxiv_2607_22350/PseudoweightConstantOddEven.lean) | Section 5 | `theorem_P_characteristic_a_odd_lower_even_t` (odd-$k$ integer-$r$ lower-half helper for Theorem 5.4) |
| [PseudoweightConstantOddZero.lean](Papers/arxiv_2607_22350/PseudoweightConstantOddZero.lean) | Section 5 | `exists_threeZeroTuple`, `odd_lower_odd_t_threeZero_false` (odd-$k$ three-zero lower-half helper for Theorem 5.4) |
| [PseudoweightConstantOdd.lean](Papers/arxiv_2607_22350/PseudoweightConstantOdd.lean) | Section 5 | `theorem_P_characteristic_a_odd_lower` (odd-$k$ lower-half necessity for Theorem 5.4) |
| [PseudoweightConstantLevel.lean](Papers/arxiv_2607_22350/PseudoweightConstantLevel.lean) | Section 5 | `theorem_P_characteristic_a` (Theorem 5.4, all $n \ge 2$ and $k \ge 3$), `witness_theorem_P_characteristic_a`, `witness_theorem_P_characteristic_a_clause_iv` |
| [PseudoweightInterval.lean](Papers/arxiv_2607_22350/PseudoweightInterval.lean) | Section 5 | `lemma_change_zeros_to_half_k` (Lemma 5.5), `theorem_P_characteristic_k_even` (Theorem 5.6), `lemma_k_odd_zero_free_path` (Lemma 5.7), `theorem_P_characteristic_k_odd` (Theorem 5.8), `corollary_P_characteristic` (Corollary 5.9), `lemma_old_P_lemma` (Result 5.1), `witness_lemma_old_P_lemma`, `exists_pseudoWeight_cutDownDeBruijnSeq`, `witness_pseudoWeight_cutDownDeBruijnSeq` |
| [EdgeCounts.lean](Papers/arxiv_2607_22350/EdgeCounts.lean) | Section 3 | `weightSubgraph_arcCount_eq_card_filter`, `card_hammingWeight_between`, `lemma_H_numbers` (Lemma 3.1), `witness_hammingCounts` |
| [DigitSumCounts.lean](Papers/arxiv_2607_22350/DigitSumCounts.lean) | Section 4 | `digitSumCount`, `digitSumCount_eq_coeff`, `digitSumCount_eq_sum`, `lemma_S_numbers` (Lemma 4.2), `witness_digitSumCounts` |
| [PseudoweightCounts.lean](Papers/arxiv_2607_22350/PseudoweightCounts.lean) | Section 5 | `pseudoWeightCount`, `pseudoWeightSubgraph_arcCount_eq_pseudoWeightCount`, `result_P_numbers` (Result 5.2), `witness_edgeCounts` |
