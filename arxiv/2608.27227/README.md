# Rank-Three Projections and Minimal Multiplicity Bipartitions of Path Complements

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Rank-Three Projections and Minimal Multiplicity Bipartitions of Path Complements*
- **Author(s)**: Jintao Fei, Jiangying Luo
- **Copyright**: Copyright © 2026 Jintao Fei, Jiangying Luo (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2608.27227 (`arXiv:2608.27227v1`); arXiv cs.DM (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This directory formalizes `arXiv:2608.27227v1` in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) inside `namespace Papers.arxiv_2608_27227`, using zero external megatheorems. All definitions and theorems are built directly on canonical `Mathlib` and `PaperLib` carriers:
- Graph & spectral carriers: `SimpleGraph.pathGraph`, `SimpleGraph.symmPattern`, `SimpleGraph.minRank`, `SimpleGraph.minDistinctEigenvalues`, `Matrix.IsIrredTridiagonal`, `Module.End.HasSimpleSpectrum`.
- Symmetric-matrix & frame carriers: `Matrix.symmMatrixSubmodule`, `Matrix.finrank_symmMatrixSubmodule`, `Matrix.gram`, `Matrix.frameCol`, `Matrix.IsTightFrameMatrix`, `FiniteFrame.IsParseval`, `FiniteFrame.IsStrictlyScalable`.

Several formalized statements strictly generalize the paper's hypotheses (covering the exact paper hypotheses as special cases):
- **Lemma 2.2** (`exists_pos_weights_sum_vecMulVec_eq_one`, `exists_pos_weights_sum_vecMulVec_eq_one_of_le`): omits the unused hypothesis `∀ i, x i ≠ 0`, since spanning `Matrix.symmMatrixSubmodule (Fin d) ℝ` and strict positivity of the initial Parseval weights suffice.
- **Corollary 3.2** (`exists_faithfulPathChain_extension_le`, `exists_integral_faithfulPathChain_extension_le`): Corollary 3.2 states extension for all `N ≥ k` without restricting `k ≥ 3`, while its informal proof invokes Lemma 3.1 (`k ≥ 3`); `exists_integral_faithfulPathChain_extension_le` matches the compiled statement (handling `k = 0, 1, 2` directly without the informal proof gap), and `exists_faithfulPathChain_extension_le` strictly generalizes Corollary 3.2 by omitting `IsIntegralChain d`.
- **Theorem 1.1 ($n = 3m$ display)** (`minMultiplicityBipartition_compl_pathGraph_three_mul`): covers all `m ≥ 2`, generalizing the paper's display `m ≥ 3`.
- **Section 5 ($n = 4$)** (`minDistinctEigenvalues_pathGraph_direct`): proves `q(P_n) = n` for all `n` directly via symmetric irreducible tridiagonal eigenvector coordinate recursion and `Module.End.HasSimpleSpectrum`.

## Section-to-Module Mapping

| Paper Section / Result | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Section 1 & Section 2: Proposition 2.1 (`prop:projection`) | `Papers/arxiv_2608_27227/BipartitionsAndProjections.lean` | `IsParsevalFrameMatrix`, `IsOrthogonalProjectionRealization`, `IsAchievableBipartition`, `minMultiplicityBipartition`, `minMultiplicityBipartition?`, `isAchievableBipartition_iff_exists_parsevalFrameMatrix`, `isAchievableBipartition_iff_exists_orthogonalProjectionRealization`, `parsevalFrameMatrix_projection_spec` |
| Section 2: Lemma 2.2 (`lem:absorption`) & Remark 2.3 (`rem:absorption`) | `Papers/arxiv_2608_27227/AnchorAbsorption.lean` | `exists_pos_interval_absorption`, `exists_pos_weights_sum_vecMulVec_eq_one`, `exists_pos_weights_sum_vecMulVec_eq_one_of_le`, `card_eq_of_linearIndependent_span_symmMatrixSubmodule`, `existsUnique_correction_sum_vecMulVec_eq_neg`, `exists_pos_weights_sum_vecMulVec_eq_one_iff_isStrictlyScalable`, `isStrictlyScalable_sum_elim_of_span_symmMatrixSubmodule` |
| Section 3: Equation (3.1), Lemma 3.1 (`lem:extension`), Corollary 3.2 (`cor:extend`) | `Papers/arxiv_2608_27227/FaithfulPathChains.lean` | `IsFaithfulPathChain`, `IsFaithfulPathChain.gram_mem_symmPattern`, `IsPairwiseNonparallel`, `IsIntegralChain`, `extVec_newlast_spec`, `prev2_dot_extDir_ne_zero`, `exists_int_extension_param`, `exists_faithfulPathChain_extension`, `exists_integral_faithfulPathChain_extension_le` |
| Section 4: Proposition 4.1 (`prop:anchor`), Equations (4.1)–(4.5) | `Papers/arxiv_2608_27227/SixVectorAnchor.lean` | `seedVector`, `seedWeight`, `gram_seedVector_eq`, `isFaithfulPathChain_seedVector`, `isPairwiseNonparallel_seedVector`, `sum_seedWeight_vecMulVec_seedVector`, `isStrictlyScalable_seedVector`, `veroneseSeedMatrix_det`, `seedOuter_linearIndependent`, `span_seedOuter_eq_symmMatrixSubmodule`, `seedOuterBasis`, `seedAnchor_spec`, `exists_seedVector_extension` |
| Section 1 & Section 4: Theorem 1.1 (`thm:main`), Equations (4.6)–(4.8), Remark 4.2 (`rem:exact`) | `Papers/arxiv_2608_27227/MainTheorem.lean` | `exists_pos_weights_faithfulPathChain`, `isStrictlyScalable_faithfulPathChain_of_six_le`, `exists_rat_pos_weights_interval_faithfulPathChain`, `exists_rat_pos_weights_faithfulPathChain`, `exists_isParsevalFrameMatrix_compl_pathGraph_three`, `exists_isOrthogonalProjectionRealization_compl_pathGraph_three`, `row_dot_succ_eq_zero`, `not_isOrthogonalProjectionRealization_compl_pathGraph_one`, `not_isOrthogonalProjectionRealization_compl_pathGraph_two`, `minMultiplicityBipartition_compl_pathGraph_of_six_le`, `main_theorem_compl_pathGraph`, `minMultiplicityBipartition_compl_pathGraph_three_mul` |
| Section 5: Proposition 5.1 (`prop:small`), Equation (5.1), Equation (5.2) | `Papers/arxiv_2608_27227/SmallOrders.lean` | `p3ComplProjection`, `minDistinctEigenvalues_compl_pathGraph_three`, `minMultiplicityBipartition_compl_pathGraph_three`, `pathComplFourIso`, `mem_symmPattern_pathGraph_iff_isSymm_isIrredTridiagonal`, `finrank_eigenspace_le_one_of_isSymm_of_isIrredTridiagonal`, `hasSimpleSpectrum_of_isSymm_of_isIrredTridiagonal`, `minDistinctEigenvalues_pathGraph_direct`, `minDistinctEigenvalues_compl_pathGraph_four`, `p5ComplMatrix`, `p5ComplMatrix_charpoly`, `spectrum_p5ComplMatrix_mulVecLin`, `p5ComplMatrix_eigenvalues_strictMono`, `ncard_spectrum_p5ComplMatrix_mulVecLin`, `small_orders_compl_pathGraph`, `minMultiplicityBipartition?_compl_pathGraph_of_three_le`, `minMultiplicityBipartition?_compl_pathGraph`, `minDistinctEigenvalues_compl_pathGraph_of_pos` |
