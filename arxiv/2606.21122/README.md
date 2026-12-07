# Negative index, matchings, and nonnegative eigenvalues of tridiagonal stochastic matrices (`arXiv:2606.21122`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

None.

All mathematical definitions, lemmas, propositions, theorems, remarks, and worked matrix examples in `MKI5.tex` (`arXiv:2606.21122`) hold as stated and have been formalized directly under standard Lean axioms.

## Source & Attribution

- **Title**: *Negative index, matchings, and nonnegative eigenvalues of tridiagonal stochastic matrices*
- **Author(s)**: Bassam Mourad, Issam Kaddoura, Hassan Issa
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2606.21122 (`arXiv:2606.21122v2`); arXiv math.PR (2026)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This formalization covers all definitions, lemmas, propositions, theorems, remarks, and worked matrix examples of `arXiv:2606.21122` (`MKI5.tex`, lines 1--1963) inside `namespace Papers.arxiv_2606_21122`, proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). Open questions posed at the end of Sections 1 and 4 (Question 1 for general $n$ answered for $n \ge 3$ by Theorem 1.1, and open extensions to $k$-banded and block-tridiagonal stochastic matrices) are documented as open problems rather than asserted as theorems.

## Module Map

| Module | Source Coverage | Main Declarations |
|:--- |:--- |:--- |
| `Papers/arxiv_2606_21122.lean` | Root export | Imports all six submodules below |
| `Papers/arxiv_2606_21122/SpectralPreliminaries.lean` | Section 2 (lines 250--313), Lemma 2.1, Subsection 2.2 (lines 498--517) | `HasRealSpectrum`, `negEigenvalueCount`, `nonnegEigenvalueCount`, `HasRealSpectrum.sortedEigenvalues`, `blockTriangular_negEigenvalueCount_eq_sum`, `negEigenvalueCount_add_le_of_posSemidef`, `IsPosProbVec`, `IsStationaryVec`, `IsReversibleWith`, `reversibleSymmetrize`, `isSymm_reversibleSymmetrize`, `charpoly_reversibleSymmetrize` |
| `Papers/arxiv_2606_21122/SupportGraphs.lean` | Subsection 2.1 (lines 315--497), Eq. (2.1), Examples 2.2--2.3 | `IsSupportedOnGraph`, `hadamard_allOnes_sub_one_sub_adjMatrix_eq_zero_iff`, `offDiagSupportGraph`, `offDiagSupportGraph_le_pathGraph_of_isTridiagonal`, `isBipartite_pathGraph`, `maxMatchingSize_pathGraph`, `exSupportGraphMatrix`, `bipartiteSupportGraph`, `termRank`, `termRank_eq_maxMatchingSize_bipartiteSupportGraph`, `rank_le_termRank`, `exBipartiteMatrix` |
| `Papers/arxiv_2606_21122/BipartiteInertia.lean` | Theorem 1.2 (line 228), Subsections 3.1--3.2 (lines 518--683), Theorems 3.1 & 3.3, Remark 3.2 | `eigenvalues₀_fromBlocks_zero_offDiag_rev`, `rank_fromBlocks_zero_offDiag`, `negEigenvalueCount_fromBlocks_zero_offDiag`, `negEigenvalueCount_le_maxMatchingSize_of_isBipartite`, `card_sub_maxMatchingSize_le_nonnegEigenvalueCount_of_isBipartite`, `remarkSupportPatternMatrix`, `IsReversibleStationaryWith`, `reversible_bipartite_negEigenvalueCount_le` |
| `Papers/arxiv_2606_21122/TridiagonalReduction.lean` | Subsection 3.3 (lines 698--948, 1298--1385), Lemma 3.4, Proposition 3.5, Theorems 1.1 & 3.8 | `directedSupportGraph`, `IsIrreducibleNonnegMatrix`, `exists_pos_diagonal_isSymm_of_isIrreducibleNonneg_tridiagonal`, `IsSubstochastic`, `tridiagonal_stochastic_blockUpperTriangular`, `tridiagonal_stochastic_negEigenvalueCount_le`, `tridiagonal_stochastic_sortedEigenvalues_mid_nonneg`, `tridiagonal_stochastic_second_eigenvalue_nonneg` |
| `Papers/arxiv_2606_21122/TridiagonalExamples.lean` | Subsection 3.3 (lines 950--1294), Examples 3.6 & 3.7 | `exTridiagonalFive`, `exFivePerm`, `exFiveReducedMatrix_eq`, `exFiveReducedMatrix_blockUpperTriangular`, `exTridiagonalTen`, `exTenPerm`, `exTenReducedMatrix_eq`, `exTenReducedMatrix_blockUpperTriangular` |
| `Papers/arxiv_2606_21122/SharpnessAndExtensions.lean` | Section 4 (lines 1392--1855), Examples 4.1--4.2, Remark 4.3, Subsections 4.2--4.3 | `reflectingWalkMatrix`, `reflectingWalkMatrix_mulVec_eigvec`, `charpoly_reflectingWalkMatrix`, `negEigenvalueCount_reflectingWalkMatrix`, `negEigenvalueCount_reflectingWalkMatrix_four`, `reducibleSharpnessMatrix`, `negEigenvalueCount_reducibleSharpnessMatrix`, `starGraph`, `reversible_starGraph_negEigenvalueCount_le_one`, `triangleWalkMatrix`, `negEigenvalueCount_triangleWalkMatrix`, `negEigenvalueCount_submatrix_compl_ge`, `negEigenvalueCount_le_card_add_maxMatchingSize_of_induce_isBipartite`, `bowtieGraph`, `negEigenvalueCount_bowtieAdjMatrix` |
