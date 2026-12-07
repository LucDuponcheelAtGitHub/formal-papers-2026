# Five Improved Lower Bounds for Zarankiewicz Numbers $z(m, n; 3, 3)$

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a complete formalization under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) of the preprint `arXiv:2608.26603` by Abhishek Saurabh. Every definition, lemma, theorem, corollary, degree-distribution profile, and explicit witness matrix in the paper is formalized unconditionally with zero custom axioms or external assumptions inside `namespace Papers.arxiv_2608_26603`.

## Source & Attribution

- **Title**: *Five improved lower bounds for Zarankiewicz numbers $z(m,n;3,3)$*
- **Author(s)**: Abhishek Saurabh
- **Copyright**: Copyright © 2026 Abhishek Saurabh (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2608.26603 (`arXiv:2608.26603v1`); arXiv math.CO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Summary

For positive integers $m, n, s, t$, the Zarankiewicz number $z(m, n; s, t)$ is the maximum number of $1$s in an $m \times n$ matrix with entries in $\{0, 1\}$ containing no $s \times t$ all-ones submatrix, or equivalently the maximum number of edges in a bipartite graph with parts of sizes $m$ and $n$ containing no $K_{s, t}$ with its $s$-vertex side in the part of size $m$. When $s = t$, the two part orientations coincide and agree with Mathlib's `SimpleGraph.zarankiewicz m n s s` (`1 ≤ s`).

The paper establishes five lower bounds for $s = t = 3$:
$$
z(13, 19; 3, 3) \ge 118, \qquad
z(14, 19; 3, 3) \ge 126, \qquad
z(16, 18; 3, 3) \ge 136,
$$
$$
z(14, 20; 3, 3) \ge z(14, 19; 3, 3) \ge 126, \qquad
z(16, 19; 3, 3) \ge z(16, 18; 3, 3) \ge 136.
$$
The first three bounds are proved directly from explicit $K_{3, 3}$-free $\{0, 1\}$-matrices printed in Appendix A, verified in Lean's kernel via bitwise row-triple intersection and Kernighan's bit-clearing identity. The remaining two bounds follow by monotone zero-column padding (Lemma 2).

## Section-to-Module Mapping

| Paper Section / Result | Lean Module | Key Declarations (`Papers.arxiv_2608_26603.*`) |
|:--- |:--- |:--- |
| §1 Matrix & bipartite Zarankiewicz definitions, $s = t$ symmetry | `Papers/arxiv_2608_26603/Defs.lean` | `IsZeroOneMatrix`, `onesCount`, `rowSum`, `colSum`, `IsSubmatrixFree`, `zarankiewiczMatrix`, `isGreatest_zarankiewiczMatrix`, `bipartiteGraphOfMatrix`, `matrixOfBipartiteGraph`, `IsLeftBipartiteFree`, `zarankiewiczMatrix_eq_sup_leftBipartiteFree`, `zarankiewiczMatrix_symm_eq_zarankiewicz`, `zarankiewiczMatrix_three_three_eq_zarankiewicz`, `zarankiewiczMatrix_one_two_two_one_ne` |
| §2 Theorem 1: $z(13,19;3,3) \ge 118$, $z(14,19;3,3) \ge 126$, $z(16,18;3,3) \ge 136$ | `Papers/arxiv_2608_26603/Bounds.lean` | `exists_k33Free_zeroOneMatrices_and_bounds`, `main_zarankiewicz_lower_bounds`, `main_zarankiewiczMatrix_lower_bounds`, `zarankiewicz_13_19_ge`, `zarankiewicz_14_19_ge`, `zarankiewicz_16_18_ge`, `submatrix_triple_check_counts` |
| §2 Lemma 2: Monotone padding | `Papers/arxiv_2608_26603/Defs.lean` | `padZeroCol`, `padZeroRow`, `dropLastCol`, `zarankiewiczMatrix_monotone_padding`, `zarankiewicz_monotone_padding`, `zarankiewiczMatrix_le_succ_right`, `zarankiewiczMatrix_le_succ_left`, `zarankiewicz_le_succ_right`, `zarankiewicz_le_succ_left` |
| §2 Corollary 3 & Abstract / Table 1 | `Papers/arxiv_2608_26603/Bounds.lean` | `zarankiewicz_14_20_ge`, `zarankiewicz_16_19_ge`, `padded_zarankiewicz_lower_bounds`, `padded_zarankiewiczMatrix_lower_bounds`, `five_improved_zarankiewicz_lower_bounds`, `five_improved_zarankiewiczMatrix_lower_bounds` |
| §4 Witness row and column degree distributions | `Papers/arxiv_2608_26603/Bounds.lean` | `degreeProfile_witness16x18`, `degreeProfile_witness13x19`, `degreeProfile_witness14x19` |
| Appendix A & Appendix B | `Papers/arxiv_2608_26603/Defs.lean`, `Papers/arxiv_2608_26603/Bounds.lean` | `witness13x19`, `witness14x19`, `witness16x18`, `witness14x20`, `witness16x19`, `witnessGraph13x19`, `witnessGraph14x19`, `witnessGraph16x18`, `witnessGraph14x20`, `witnessGraph16x19`, `dropLastCol_witness14x20`, `dropLastCol_witness16x19`, `isSubmatrixFree_three_three_of_allRowTriplesValid` |
| Paper umbrella | `Papers/arxiv_2608_26603.lean` | Re-exports `Defs` and `Bounds` |
