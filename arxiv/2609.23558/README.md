# Operator-Norm Sudakov Minoration for Gaussian Chaos of Order Two (`arXiv:2609.23558v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of:

- **Title**: *Operator-norm Sudakov minoration for Gaussian chaos of order two*
- **Authors**: Witold Bednorz, Rafał Martynek, Rafał Meller
- **Source**: `arXiv:2609.23558v2` (https://arxiv.org/abs/2609.23558)

## Overview

This package formalizes all definitions, lemmas, propositions, theorems, and corollaries of
`nowy_operator_sudakov_gaussian_chaos.tex` (`arXiv:2609.23558v2`),
including the main operator-norm Sudakov minoration (Theorem 1.1, eqs. `(1.2)`–`(1.3)`),
Talagrand's Hilbert–Schmidt chaos Sudakov minoration (eq. `(6.1)`), and
the equal-rank orthogonal-projection oscillation bound (Corollary 6.3, eq. `(6.8)`). All
declarations reside in `namespace Papers.arxiv_2609_23558` and are exported via
`Papers/arxiv_2609_23558.lean`.

## Module Map

| Module | Paper Reference | Main Declarations |
|:--- |:--- |:--- |
| `Papers/arxiv_2609_23558.lean` | Root export | Re-exports all formalized paper modules |
| `Papers/arxiv_2609_23558/MatrixBilin.lean` | Matrix bilinear & covering utilities | `frobeniusBilin`, `exists_finset_isCover_closedBall_card_le` |
| `Papers/arxiv_2609_23558/Defs.lean` | Section 1, eqs. `(1.1)`–`(1.7)`, Section 4 setup | `stdGaussianPair`, `bilinearForm`, `bilinearGaussianWidth`, `absBilinearGaussianWidth`, `supportSup`, `supportSeminorm`, `IsConvexlySeparated`, `convexPackingNumber`, `integral_supportSup_symConvexHull_eq` |
| `Papers/arxiv_2609_23558/ThinSVD.lean` | SVD & nuclear-norm factorization utilities | `exists_thinSVD_real`, `exists_mul_transpose_frobNorm_le_one`, `exists_polar_factor_trace_eq` |
| `Papers/arxiv_2609_23558/CoisometryEntropy.lean` | Section 2 setup & Lemma 2.2 | `IsSeparatedCoisometryFamily`, `coisometryOpWeight`, `weightedEntropyPotential`, `sourcewise_klDiv_ge`, `toReal_sourcewise_klDiv_ge`, `queryBlockOp` |
| `Papers/arxiv_2609_23558/CoisometryExperiment.lean` | Section 2 adaptive query step | `queryStep_potential_drop`, `queryStep_shannon_drop`, `queryStep_condEnt_drop_le` |
| `Papers/arxiv_2609_23558/CoisometryBlock.lean` | Section 2 direction net & potential charging | `exists_unit_direction_net`, `queryBlockOp_shannon_progress`, `queryBlockOp_ent_potential_submartingale`, `queryBlockOp_var_progress` |
| `Papers/arxiv_2609_23558/CoisometryRound.lean` | Section 2 round submartingale | `roundOp`, `roundOp_iter_submartingale` |
| `Papers/arxiv_2609_23558/CoisometryTheorem.lean` | Section 2, Theorem 2.1 | `coisometry_condEntropyReal_le`, `coisometry_stationary_condEntropy_le`, `coisometry_stationary_matrix_entropy_le` |
| `Papers/arxiv_2609_23558/Pruning.lean` | Section 3, Propositions 3.1 & 3.2 | `perron_variational_eq`, `exists_perron_minimax_weight`, `coisometry_pruning`, `bounded_matrix_pruning` |
| `Papers/arxiv_2609_23558/DualCoverCross.lean` | Section 4, Lemma 4.1 | `integral_supportSup_mul_transpose_le`, `integral_supportSup_mul_transpose_left_le` |
| `Papers/arxiv_2609_23558/DualCover.lean` | Section 4, Lemma 4.2 & Proposition 4.3 | `uniform_gaussian_smallBall_supportSup`, `exists_finset_cover_nuclearNorm_unitBall`, `log_coveringNumber_nuclearNorm_unitBall_le`, `log_convexPackingNumber_le` |
| `Papers/arxiv_2609_23558/CompressionSubspace.lean` | Section 5, eqs. `(5.1)`–`(5.2)` | `jlGaussianMatrixMeasure`, `scaledGaussianMatrix`, `commonBlockCompression`, `gaussianProjectionLinearMap` |
| `Papers/arxiv_2609_23558/Compression.lean` | Section 5, Lemma 5.1 | `integral_absBilinearGaussianWidth_commonBlockCompression_le`, `exists_common_block_compression` |
| `Papers/arxiv_2609_23558/HilbertSchmidtChaos.lean` | Section 6 setup & HS-to-operator ratio bound | `sudakovConst_mul_integral_sqrt_log_separated_le_bilinearGaussianWidth`, `one_div_30_mul_integral_sqrt_log_separated_le_bilinearGaussianWidth`, `stdGaussian_measureReal_norm_toEuclideanLin_lt_le`, `exists_indepSet_card_ge`, `small_opNorm_hilbertSchmidt_sudakov`, `hilbertSchmidt_sudakov_of_op_sudakov_on_subsets` |
| `Papers/arxiv_2609_23558/Localization.lean` | Corollary 4.4, Lemma 6.1, polarization reduction | `bounded_row_log_card_le`, `bounded_row_sqrt_log_card_le`, `finsetOpPackingCard`, `exists_dyadic_op_scale_cluster`, `two_mul_bilinearGaussianWidth_le_integral_symm_oscillation`, `exists_nontrivial_operator_sudakov_witness` |
| `Papers/arxiv_2609_23558/OperatorSudakovClosing.lean` | Section 6 closing ratio bound & projection witness | `op_sudakov_of_hilbertSchmidt_sudakov_on_subsets`, `exists_nontrivial_equal_rank_projections_witness` |
| `Papers/arxiv_2609_23558/MainTheorem.lean` | Theorem 1.1 (operator-norm Sudakov minoration), Talagrand's Hilbert–Schmidt chaos bound (eq. `(6.1)`), and Corollary 6.3 (equal-rank projections) | `operator_sudakov_minoration`, `operator_sudakov_minoration_fin`, `operator_sudakov_coveringNumber`, `hilbertSchmidt_chaos_sudakov`, `hilbertSchmidt_chaos_coveringNumber`, `symm_quadForm_oscillation_ge`, `equal_rank_projections_oscillation` |

## Formalization Notes

None.

## Source & Attribution

- **Title**: *Operator-norm Sudakov minoration for Gaussian chaos of order two*
- **Authors / Creators**: Witold Bednorz, Rafał Martynek, Rafał Meller
- **Copyright**: Copyright © 2026 Witold Bednorz, Rafał Martynek, Rafał Meller
- **Source**: `arXiv:2609.23558v2` — https://arxiv.org/abs/2609.23558
- **License**: Creative Commons Attribution 4.0 International (CC BY 4.0) —
  https://creativecommons.org/licenses/by/4.0/ (legal code:
  https://creativecommons.org/licenses/by/4.0/legalcode)
- **Warranty Disclaimer**: This material is provided on an "as-is" basis without warranties or
  conditions of any kind, either express or implied (see CC BY 4.0 Section 5,
  https://creativecommons.org/licenses/by/4.0/legalcode).
- **Adaptation Notice**: This directory contains an AI-generated Lean 4 formalization and
  accompanying documentation adapted from the original preprint. Mathematical statements and
  proofs were translated and formalized in Lean 4.
- **Non-Endorsement Notice**: Neither the original authors nor the licensors endorse this
  formalization or its adaptation.
