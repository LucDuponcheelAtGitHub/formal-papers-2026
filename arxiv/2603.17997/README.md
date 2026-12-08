# The Ferrers Bound for Spanning Trees in Bipartite Graphs

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

No substantive mathematical divergences from the source preprint were required. All definitions, lemmas, propositions, theorems, and the polynomial corollary in `arXiv:2603.17997v1` are formalized faithfully under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). Routine formalization conventions made explicit (such as explicit nonemptiness of the two bipartition parts `X` and `Y` in the main theorem, matching the source paper's denominator $|X||Y|$ and Ferrers threshold convention $m = t_1 \ge t_2 \ge \cdots \ge t_n \ge 1$) are summarized in `## Overview & Formalization Scope` below.

## Source & Attribution

- **Title**: *The Ferrers bound for spanning trees in bipartite graphs*
- **Author(s)**: Boon Suan Ho
- **Copyright**: Copyright © 2026 Boon Suan Ho (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2603.17997v1 (`arXiv:2603.17997v1`); arXiv math.CO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Formalization Scope

This formalization covers all definitions, lemmas, propositions, theorems, and the polynomial corollary in the compiled LaTeX source (`ferrers.tex`, lines 57–1032) of `arXiv:2603.17997v1`. Every result is proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no custom axioms or unproved assumptions. All paper-specific declarations are scoped inside `namespace Papers.arxiv_2603_17997`.

Routine formalization conventions made explicit:
- On `ferrers_bound`, `ferrers_bound_eq_iff_isFerrers`, `ferrers_bound_and_eq_iff`, and `ferrers_bound_prod_degree`, nonemptiness of the two bipartition parts (`X.Nonempty` and `Y.Nonempty`) is stated explicitly, matching the source paper's denominator $|X||Y|$ and Ferrers threshold convention $m = t_1 \ge t_2 \ge \cdots \ge t_n \ge 1$.
- The polynomial corollary (`ferrers_polynomial_corollary`, `ferrers_polynomial_corollary_eval`, `ferrers_polynomial_corollary_neighborFinset`) is proved for every finite bipartite graph $(X, Y)$ with $X \cup Y = V$, including disconnected graphs and graphs with fewer than two vertices.
- Concrete non-degenerate witnesses on `Fin 5` confirm that the main hypotheses are jointly inhabited on non-complete Ferrers graphs (`ferrers32Graph`, attaining equality $\tau = F = 4$), non-Ferrers connected bipartite graphs (`path5Graph`, attaining strict inequality $\tau = 1 < 4/3 = F$), and non-constant nonnegative weight assignments containing zero entries (`witness_polynomial_corollary_path5`).

## Modules & Source Correspondence

| Module | Source sections / results | Main declarations |
|:--- |:--- |:--- |
| [Papers/arxiv_2603_17997.lean](Papers/arxiv_2603_17997/) | Umbrella re-export | Imports and re-exports all six modules below |
| [Papers/arxiv_2603_17997/Basic.lean](Papers/arxiv_2603_17997/Basic.lean) | Sections 1–3 (Lemma 10, Equation (6), Lemma 13) | `spanningTreeCount`, `degProd`, `ferrersInvariant`, `IsFerrers`, `isFerrers_iff_neighborFinset`, `isFerrers_iff_neighbor_linear`, `isFerrers_iff_isNestedBipartition`, `isFerrers_comm`, `projDiff`, `zeroSumSubspace`, `projQ`, `rank_projQ`, `overlapDefect`, `trace_projQ_mul_projQ` |
| [Papers/arxiv_2603_17997/SpectralIngredients.lean](Papers/arxiv_2603_17997/SpectralIngredients.lean) | Section 2 & Appendix A (Theorem 4, Definition 5, Proposition 6, Appendix A) | `IsOrthProjection`, `kyFan_trace_le`, `exists_isOrthProjection_trace_eq`, `kyFan_isGreatest`, `kyFan_sSup_eq`, `Majorizes`, `strict_schur_concave_sum`, `strict_schur_concave_sum_eq_iff`, `prod_le_of_majorizes`, `prod_eq_iff_of_antitone_majorizes` |
| [Papers/arxiv_2603_17997/MatrixTreeBridge.lean](Papers/arxiv_2603_17997/MatrixTreeBridge.lean) | Section 2 (Theorem 2, Proposition 3, Proposition 9) | `weightedLapMatrix_one_eq_lapMatrix`, `adjugate_lapMatrix_eq_card_spanningTree`, `kirchhoff_matrix_tree`, `kirchhoff_matrix_tree_independent`, `schur_complement_det`, `adjugate_fromBlocks_zero`, `det_add_smul_allOnes_eq_of_sum_zero`, `charpoly_add_smul_allOnes_of_sum_zero` |
| [Papers/arxiv_2603_17997/DeterminantReduction.lean](Papers/arxiv_2603_17997/DeterminantReduction.lean) | Section 2 (Equation (1), Lemma 8, Proposition 9, Equations (2)–(3)) | `bipartiteEquiv`, `biadjMatrix`, `degDiag`, `lapMatrix_submatrix_bipartiteEquiv`, `schurLaplacian`, `schurLaplacian_eq_sum_projDiff`, `ker_schurLaplacian_eq_span_ones`, `eigenvalues₀_schurLaplacian_pos`, `reducedMatrix`, `posDef_reducedMatrix`, `spanningTreeCount_eq_det_reducedMatrix` |
| [Papers/arxiv_2603_17997/MainTheorem.lean](Papers/arxiv_2603_17997/MainTheorem.lean) | Sections 1, 3–4 (Lemma 11, Proposition 15, Theorem 1) | `reducedMatrix_eq_sum_projQ`, `initSeg`, `partial_sum_eigenvalues₀_reducedMatrix_ge`, `majorizes_eigenvalues₀_reducedMatrix_deg`, `ferrers_bound`, `ferrers_bound_eq_iff_isFerrers`, `ferrers_bound_and_eq_iff`, `ferrers_bound_prod_degree`, `ferrers32Graph`, `path5Graph` |
| [Papers/arxiv_2603_17997/PolynomialCorollary.lean](Papers/arxiv_2603_17997/PolynomialCorollary.lean) | Section 1 (Corollary) | `spanningTreePoly`, `spanningTreePolyEval`, `neighborWeightSum`, `BlowupVert`, `blowupGraph`, `spanningTreeCount_blowupGraph`, `ferrers_bound_positive_int`, `spanningTreePolyEval_smul`, `ferrers_polynomial_corollary_eval`, `ferrers_polynomial_corollary`, `ferrers_polynomial_corollary_neighborFinset`, `witness_polynomial_corollary_path5` |

## Related formalizations

- **boonsuan/FerrersBound (Lean 4 formalization by Boon Suan Ho)** ([https://github.com/boonsuan/FerrersBound](https://github.com/boonsuan/FerrersBound)) — Author's original Lean 4 / Mathlib formalization accompanying arXiv:2603.17997 (2026); this Lean 4 package is an independent AI-generated formalization from the paper.
