# More inner product bounds with applications (`arXiv:2601.01555`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of *More inner product bounds with applications* (`arXiv:2601.01555v1`) by
Mohammad Sababheh and Hamid Reza Moradi, proved completely under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *More inner product bounds with applications*
- **Author(s)**: Mohammad Sababheh, Hamid Reza Moradi
- **Copyright**: Copyright © 2026 Mohammad Sababheh, Hamid Reza Moradi (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2601.01555 (`arXiv:2601.01555v1`); arXiv math.FA (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All results in Sections 2 and 3 of `Inner_w_Mixed.tex`
(`arXiv:2601.01555v1`) are proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`) using canonical Hilbert-space operator and numerical-range carriers from `Mathlib`,
`TauCeti`, and `PaperLib`, with zero custom axioms.

## Section-to-Module Map

| Source section / result | Lean module | Main declarations |
|:--- |:--- |:--- |
| Section 2, Lemma 2.1 | `InnerProductBounds.lean` | `norm_inner_add_norm_inner_le_sqrt_numericalRadius` |
| Section 2, Remark 2.1 (Eq. (2.2)) | `InnerProductBounds.lean` | `numericalRadius_add_I_smul_le_sqrt_norm_sq`, `lemma21_bound_le_bhunia_bound`, `bhunia_bound_le_add_norm` |
| Section 2, Lemma 2.2 | `InnerProductBounds.lean` | `norm_inner_add_norm_inner_le_sqrt_half_norm_sq` |
| Section 2, Remark 2.2 | `InnerProductBounds.lean` | `exists_finTwo_half_norm_sq_lt_norm_mul`, `exists_finTwo_norm_mul_lt_half_norm_sq`, `exists_finTwo_lemma22_strictly_better_than_lemma21`, `exists_finTwo_lemma21_strictly_better_than_lemma22` |
| Section 3, Theorem 3.1 | `OperatorMatrixBounds.lean` | `opMatrix`, `alphaMatrix`, `numericalRadius_opMatrix_le_alpha` |
| Section 3, Remark 3.1 | `OperatorMatrixBounds.lean` | `alphaEntry_le_abuOmarUpperEntry`, `numericalRadius_abuOmarUpperMatrix_eq_abuOmarMatrix`, `numericalRadius_alphaMatrix_le_abuOmar`, `numericalRadius_abuOmarMatrix_le_opNormMatrix` |
| Section 3, Theorem 3.2 | `OperatorMatrixBounds.lean` | `betaMatrix`, `numericalRadius_opMatrix_le_beta` |
| Section 3, Corollary 3.1 | `BlockOperatorBounds.lean` | `numericalRadius_blockOp_le_cor1` |
| Section 3, Remark 3.2 (Eq. (3.1)) | `ComparisonExamples.lean` | `exists_finTwo_cor1_strictly_better_than_hirzallah` |
| Section 3, Remark 3.3 (Eq. (3.2)) | `BlockOperatorBounds.lean` | `numericalRadius_blockOp_diag_le`, `numericalRadius_blockOp_offDiag_le`, `numericalRadius_blockOp_offDiag_le_half_add_norm` |
| Section 3, Remark 3.4 (Eqs. (3.3)–(3.4)) | `BlockOperatorBounds.lean`, `ComparisonExamples.lean` | `numericalRadius_blockOp_upperRow_le`, `exists_finTwo_upperRow_strictly_better_than_shebrawi`, `exists_finTwo_upperRow_eq` |
| Section 3, Remark 3.5 (Eq. (3.5)) | `ComparisonExamples.lean` | `exists_finTwo_cor1_strictly_better_than_shebrawi` |
| Section 3, Corollary 3.2 | `BlockOperatorBounds.lean` | `numericalRadius_le_cor2` |
| Section 3, Remark 3.6 (Eq. (3.6)) | `BlockOperatorBounds.lean`, `ComparisonExamples.lean` | `cor2_bound_le_opNorm`, `exists_finTwo_cor2_strictly_better_than_kittaneh`, `exists_finTwo_kittaneh_strictly_better_than_cor2` |
| Section 3, Corollary 3.3 | `BlockOperatorBounds.lean` | `numericalRadius_blockOp_le_cor3` |
| Section 3, Remark 3.7 | `ComparisonExamples.lean` | `exists_finTwo_cor3_strictly_better_than_cor1`, `exists_finTwo_cor1_strictly_better_than_cor3` |
| Section 3, Corollary 3.4 & Remark 3.8 | `BlockOperatorBounds.lean` | `numericalRadius_le_cor4`, `cor4_bound_le_cor2_bound` |
| Section 3, Theorem 3.3 | `SpectralRadiusBounds.lean` | `gammaMatrix`, `spectralRadius_sum_comp_le_gamma` |
| Section 3, Corollary 3.5 | `SpectralRadiusBounds.lean` | `spectralRadius_comp_add_comp_le_gamma` |
| Section 3, Theorem 3.4 | `SpectralRadiusBounds.lean` | `lambdaMatrix`, `spectralRadius_sum_comp_le_lambda` |
| Section 3, Corollary 3.6 | `SpectralRadiusBounds.lean` | `spectralRadius_comp_add_comp_le_lambda` |
| `2 × 2` Matrix Helper APIs | `FinTwoOperators.lean` | `matFinTwo`, `vecFinTwo`, `opNorm_toEuclideanCLM_finTwo_of_nonneg`, `opNorm_sq_toEuclideanCLM_finTwo`, `modulus_toEuclideanCLM_finTwo`, `numericalRadius_matFinTwo_upperTri_le`, `finTwoNumRadBound`, `numericalRadius_toEuclideanCLM_finTwo_le` |

## Formalization Notes

- In Theorems 3.3 and 3.4 (`spectralRadius_sum_comp_le_gamma` and `spectralRadius_sum_comp_le_lambda`), the formalization decouples the common Hilbert space `H₀` from `H 0` (covering all `n : ℕ`, including `n = 0`), strictly generalizing the paper's statements where the common space is taken to be `H₁`.
