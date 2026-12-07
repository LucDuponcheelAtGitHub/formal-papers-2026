# Improved Subexponential Upper Bounds for $3$-Restricted Matching Vector Families

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Sidhant Saraogi, *"Improved Subexponential Upper Bounds for $3$-Restricted Matching Vector Families"* (`arXiv:2608.27859v1`).

## Formalization Notes

All compiled definitions, intermediate lemmas, Theorem 3, and Corollary 4 of Sidhant Saraogi, *"Improved Subexponential Upper Bounds for $3$-Restricted Matching Vector Families"* (`arXiv:2608.27859v1`), hold as stated and have been formalized directly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

Minor Lean-convention clarifications for degenerate boundary cases:
- **Lemma 7 (`isTypicalThreeRestrictedMVF_of_minimal_not_isPrimePow`)** explicitly records the modulus bound `2 ≤ m` (the degenerate `m = 1` case, which is not a prime power in Mathlib, only admits trivial `K ≤ 1` families).
- **Corollary 4 (`three_query_mvc_lower_bound`, `exists_threeQueryMVCode_lower_bound`)** includes the non-degeneracy hypothesis `3 ≤ K`, ensuring `1 < Real.log K` and `0 < Real.log (Real.log K)` cleanly in real arithmetic without division-by-zero or non-positive logarithm totalizations at `K ≤ 2`.

## Source & Attribution

- **Title**: *Improved Subexponential Upper Bounds for $3$-Restricted Matching Vector Families*
- **Author(s)**: Sidhant Saraogi
- **Copyright**: Copyright © 2026 Sidhant Saraogi (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2608.27859 (`arXiv:2608.27859v1`); arXiv cs.CC (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every compiled definition, lemma, theorem, and corollary of `arXiv:2608.27859v1` is formalized inside `namespace Papers.arxiv_2608_27859` on top of reusable `PaperLib` foundations under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Module Map

| Module | Source Reference | Key Declarations |
|:--- |:--- |:--- |
| `Papers/arxiv_2608_27859.lean` | Root module | Re-exports all seven paper modules |
| `Papers/arxiv_2608_27859/Defs.lean` | Definitions 1, 2, 6, 8; Lemmas 5, 7 | `IsSMatchingVectorFamily`, `IsMatchingVectorFamily`, `IsRestrictedMVF`, `maxMVFSize`, `maxRestrictedMVFSize`, `OracleQueryAlg`, `LocallyDecodableDecoder`, `IsLocallyDecodableCode`, `primeFactors_card_le_of_minimal_sMVF`, `IsTypicalThreeRestrictedMVF`, `isTypicalThreeRestrictedMVF_of_minimal_not_isPrimePow`, `IsUniqueElement`, `IsMoonflower`, `IsMoonflowerFamily`, `moonflowerNum` |
| `Papers/arxiv_2608_27859/MatchingVectorCode.lean` | Section 1, Corollary 4 | `mvCodeEncode`, `ThreeQueryMVCode`, `threeQueryMVCode_isLocallyDecodableCode`, `threeQueryMVCode_isLocallyDecodableCode_quarter`, `exists_threeQueryMVCode_of_isRestrictedMVF` |
| `Papers/arxiv_2608_27859/LinearAlgebra.lean` | Section 2.3, Lemma 9 | `tauCoeff`, `IsSmithDiagonal`, `exists_smith_normal_form_zmod_pow`, `rank_tauCoeff_mul_le`, `rank_tauCoeff_mul_le_of_dvd_val` |
| `Papers/arxiv_2608_27859/Multilinear.lean` | Section 2.3, Lemma 10, Section 3 | `IsMultilinear`, `evalMatrix`, `hadamardProd`, `boolCubeVec`, `multilinearInterpolant`, `rank_hadamardProd_le`, `rank_evalMatrix_multilinear_le`, `card_sub_one_le_rank_vecMulVec_sub_one`, `existsUnique_multilinear_on_boolCube` |
| `Papers/arxiv_2608_27859/Moonflower.lean` | Section 3, Lemma 11 | `subsetSum`, `collisionClass`, `sum_card_collisionClass_eq_choose`, `card_le_add_one_sq_of_same_primePow_level`, `equal_sum_moonflower_bound` |
| `Papers/arxiv_2608_27859/CollisionRecurrence.lean` | Section 3 recurrence | `maxCollisionClassCard`, `maxCollisionClassCard_le_mul_of_moonflower_bound`, `maxCollisionClassCard_le_two_sq_pow_mul`, `maxCollisionClassCard_le_pow`, `choose_le_pow_mul_pow_three_sq` |
| `Papers/arxiv_2608_27859/MainResults.lean` | Theorem 3, Corollary 4, witnesses | `pow_card_le_of_isRestrictedMVF_three`, `log_card_le_of_isRestrictedMVF_three`, `mvf_three_restricted_upper_bound`, `mvf_three_restricted_upper_bound_const`, `three_query_mvc_lower_bound`, `exists_threeQueryMVCode_lower_bound`, `exists_nondegenerate_typicalThreeRestrictedMVF`, `exists_not_isTypicalThreeRestrictedMVF_primePow` |

### Shared `PaperLib` Foundations

Reusable paper-independent definitions and textbook results are exported from:
- `PaperLib.InformationTheory.Coding.LocallyDecodable`
- `PaperLib.InformationTheory.Coding.MatchingVectorCode`
- `PaperLib.Algebra.MvPolynomial.BooleanInterpolation`
- `PaperLib.Combinatorics.SetFamily.Moonflower`
- `PaperLib.LinearAlgebra.Matrix.ModularSmithForm`
- `PaperLib.LinearAlgebra.Matrix.MultilinearRank`
