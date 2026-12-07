# `arxiv-2606.00836` — On gcd-graphs over matrix rings

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`, standard Lean axioms `propext`, `Classical.choice`, `Quot.sound`) formalization of:

> Dung Nguyen and Tung T. Nguyen, *On gcd-graphs over matrix rings*, `arXiv:2606.00836` (`involve-final.tex`).

## Formalization Notes

Source file: `involve-final.tex` (Dung Nguyen and Tung T. Nguyen, *On gcd-graphs over matrix rings*, `arXiv:2606.00836`).

### Standing-Assumption and Routine Formalization Notes

- The standing dimension assumption $n > 1$ (`2 ≤ n`, Section 1), nonemptiness of the generating set $S$ (Section 3.4), rank ordering $k \le m \le n$ (Section 3.3), and distinctness $A \neq B$ in Theorem 3.13 (Section 3.3) are stated or standard conventions of `involve-final.tex` and are recorded explicitly in the corresponding Lean theorem hypotheses.
- For Theorem 3.1 (Section 3.1), `Matrix.isTwoSidedUnitStable_iff_exists_finset_Icc` and `Matrix.isTwoSidedUnitStable_iff_exists_strictMono` formalize the zero-avoiding characterization ($S \subseteq M_n(F) \setminus \{0\}$), while `Matrix.isTwoSidedUnitStable_iff_exists_finset_subset_range` also records the unrestricted generalization over $0 \le k \le n$ (with `{0}` in $M_2(\mathbb{Z}/2\mathbb{Z})$ illustrating why $0 \notin S$ is needed for $1 \le k_1$).

## Source & Attribution

- **Title**: *On gcd-graphs over matrix rings*
- **Author(s)**: Dung Nguyen, Tung T. Nguyen
- **Copyright**: Copyright © 2026 Dung Nguyen, Tung T. Nguyen (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2606.00836 (`arXiv:2606.00836v2`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` form an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers every compiled mathematical definition, theorem, proposition, lemma, corollary, example, and remark in Sections 1–3 of `involve-final.tex` (Definition 1.1 and items 3.1–3.20). Uncompiled `%`-commented draft examples and the authors' companion GitHub repository lie outside the compiled mathematical text and are not formalized. All theorems are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no external theorem axioms or unproven conjectures.

All paper-specific declarations live inside `namespace Papers.arxiv_2606_00836` (sub-namespaces `Ring`, `SimpleGraph`, and `Matrix`), reusing general finite-field fixed-rank matrix enumeration (`Matrix.rankFinset`, `Matrix.card_rankFinset_fin_eq_prod_rat`) and finite abelian Cayley Hamiltonicity (`SimpleGraph.addCayley_isHamiltonian_of_connected`, Marušič's theorem).

## Module Architecture

| Module | Contents |
|:--- |:--- |
| [`Papers/arxiv-2606.00836.lean`](Papers/arxiv_2606_00836/) | Pure re-export umbrella for all six leaf modules. |
| [`Basic.lean`](Papers/arxiv_2606_00836/Basic.lean) | Cayley generating sets (`Ring.IsCayleyGeneratingSet`), two-sided unit stability (`Ring.IsTwoSidedUnitStable`), ring gcd-graphs (`Ring.IsGcdGraph`), matrix rank subsets (`Matrix.rankSet`), matrix gcd-graphs (`Matrix.gcdGraph`), classification of unit-stable subsets and gcd-graphs, exact vertex-degree formulas, and translation / left-right dilation automorphisms. |
| [`RankSum.lean`](Papers/arxiv_2606_00836/RankSum.lean) | Iterated set addition (`Matrix.iteratedSetAdd`), $\mathrm{GL}_n(F)$-reduction to rank normal form, sums of two fixed-rank subsets $V_k + V_m$ ($r \le m$ and $m < r$), iterated sums $V_k + \cdots + V_k$, concrete $\mathbb{Z}/2\mathbb{Z}$ examples, and the Example 3.8 rank check. |
| [`DistanceAndDiameter.lean`](Papers/arxiv_2606_00836/DistanceAndDiameter.lean) | Walk-length rank bounds, exact distance between distinct non-adjacent matrices, connectedness of nonempty matrix gcd-graphs, exact diameter $\max\{2, \lceil n / k_{\max} \rceil\}$, and existence of diameter-attaining matrix pairs. |
| [`GraphProperties.lean`](Papers/arxiv_2606_00836/GraphProperties.lean) | Constructive triangles and $3$-cycles via $A = B + C$, non-bipartiteness of nonempty matrix gcd-graphs for $n \ge 2$, Hamiltonicity over finite fields via $|M_n(F)| \ge 16$ and Marušič's theorem, sharpness counterexamples ($I = \emptyset$ and $M_1(\mathbb{Z}/2\mathbb{Z})$), and joint positive witnesses in $M_3(\mathbb{Z}/2\mathbb{Z})$ and $M_2(\mathbb{Z}/2\mathbb{Z})$. |
| [`RankOneCliques.lean`](Papers/arxiv_2606_00836/RankOneCliques.lean) | Rank-one outer product characterization (`Matrix.vecMulVec`), rank-two difference criterion, column/row-space alignment for rank-one difference sets, and the clique number $|F|^n$ of $\Gamma(M_n(F), [1])$. |
| [`RankSumZero.lean`](Papers/arxiv_2606_00836/RankSumZero.lean) | Vanishing sums of fixed-rank matrices (both via scaling when $|F| > 2$ and via transvections for $n \ge 2$), the $(n, |F|, k) = (1, 2, 1)$ sharpness witness, finite generating finsets `Matrix.gcdGenFinset`, and closed walks traversing all generators once in arbitrary order. |

## Source Correspondence Table

All paper-specific declarations below are inside `namespace Papers.arxiv_2606_00836`.

| Source item (`involve-final.tex`) | Lean declaration(s) | Notes |
|:--- |:--- |:--- |
| Section 1, Def 1.1 | `Ring.IsCayleyGeneratingSet`, `SimpleGraph.addCayley_adj_iff_sub_mem` | Additive Cayley graph over finite/arbitrary rings with $0 \notin S$ and $-S = S$. |
| Section 1 | `Ring.IsTwoSidedUnitStable`, `Ring.isTwoSidedUnitStable_iff_forall_image_eq`, `Ring.IsGcdGraph` | Two-sided $R^\times$-stability and gcd-graph characterization. |
| Section 3 | `Matrix.rankSet`, `Matrix.gcdGenSet`, `Matrix.gcdGraph`, `Matrix.gcdGraph_adj` | Rank subsets $V_k$ and matrix gcd-graphs $\Gamma(M_n(F), S)$. |
| Section 3.1, Thm 3.1 | `Matrix.isTwoSidedUnitStable_iff_exists_finset_subset_range`, `Matrix.isTwoSidedUnitStable_iff_exists_finset_Icc`, `Matrix.isTwoSidedUnitStable_iff_exists_strictMono`, `Matrix.zero_singleton_isTwoSidedUnitStable_fin_two_zmod_two`, `Matrix.not_exists_pos_rankSet_union_zero_singleton_fin_two_zmod_two` | Zero-avoiding characterization over $\{1, \dots, n\}$, unrestricted generalization over $\{0, \dots, n\}$, and $\{0\}$ witness. |
| Section 3.1, Cor 3.2 | `Matrix.isGcdGraph_iff_exists_finset_Icc`, `Matrix.isGcdGraph_iff_exists_strictMono` | Gcd-graph generating sets are unions of $V_{k_i}$ with $1 \le k_1 < \cdots < k_r \le n$. |
| Section 3.1, Cor 3.3 | `Matrix.degree_gcdGraph_eq_natCard`, `Matrix.isRegularOfDegree_gcdGraph`, `Matrix.card_gcdGenFinset_eq_sum_prod_rat`, `Matrix.isRegularOfDegree_gcdGraph_strictMono`, `Matrix.card_sum_rankFinset_eq_sum_prod_rat` | Regularity and exact Migler–Morrison–Ogle degree formula over finite fields. |
| Section 3.2, Prop 3.4 | `Matrix.addCayleyTranslationAut`, `Matrix.gcdGraphTranslationAut`, `Matrix.leftDilationAut`, `Matrix.gcdGraphLeftDilationAut`, `Matrix.rightDilationAut`, `Matrix.gcdGraphRightDilationAut` | Translation and left/right $\mathrm{GL}_n(F)$-dilation graph automorphisms (`≃g`). |
| Section 3.3, Def 3.5 | `Set.add` (Mathlib `Pointwise`), `Matrix.iteratedSetAdd`, `Matrix.mem_iteratedSetAdd_iff_exists_fin`, `Matrix.mem_add_of_rankNormalForm_mem_add` | Pointwise set addition, iterated sums, and $\mathrm{GL}_n(F)$-reduction to rank normal form. |
| Section 3.3, Lem 3.6 | `Matrix.rankNormalForm_mem_rankSet_add_of_le`, `Matrix.exists_rank_eq_add_rank_eq_of_le` | Rank-$r$ decomposition in $V_m + V_k$ for $m - k \le r \le m$ ($2 \le n$, $k \le m \le n$). |
| Section 3.3, Expl 3.7 | `Matrix.rankNormalForm_five_three_mem_rankSet_four_add_two` | $I_5(3) \in V_4 + V_2$ over $\mathbb{Z}/2\mathbb{Z}$. |
| Section 3.3, Expl 3.8 | `Matrix.rankNormalForm_three_two_mem_rankSet_three_add_three`, `Matrix.example_two_printed_xk_rank_ne_three` | $I_3(2) \in V_3 + V_3$ witness over $\mathbb{Z}/2\mathbb{Z}$ and rank-$2$ contrast check. |
| Section 3.3, Lem 3.9 | `Matrix.rankNormalForm_mem_rankSet_add_of_gt`, `Matrix.exists_rank_eq_add_rank_eq_of_gt` | Rank-$r$ decomposition in $V_m + V_k$ for $m < r \le \min(m + k, n)$ ($k \le m$). |
| Section 3.3, Expl 3.10 | `Matrix.rankNormalForm_four_four_mem_rankSet_three_add_two` | $I_4(4) \in V_3 + V_2$ over $\mathbb{Z}/2\mathbb{Z}$. |
| Section 3.3, Thm 3.11 | `Matrix.exists_rank_eq_add_rank_eq_iff`, `Matrix.rankSet_add_rankSet`, `Matrix.rankSet_add_rankSet_comm` | Full characterization $V_k + V_m = \bigsqcup_{i = m - k}^{\min(m + k, n)} V_i$. |
| Section 3.3, Cor 3.12 | `Matrix.iteratedSetAdd_rankSet`, `Matrix.exists_sum_rank_eq_of_le` | $m$-fold iterated sum $V_k + \cdots + V_k = \bigsqcup_{i=0}^{\min(mk, n)} V_i$ for $m \ge 2$. |
| Section 3.3, Thm 3.13 | `Matrix.edist_gcdGraph_eq_of_not_adj`, `Matrix.dist_gcdGraph_eq_of_not_adj`, `Matrix.edist_gcdGraph_strictMono_eq_of_not_adj`, `Matrix.dist_gcdGraph_strictMono_eq_of_not_adj` | Exact distance $\max\{2, \lceil \mathrm{rank}(B - A) / k_{\max} \rceil\}$ for distinct non-adjacent $A, B$. |
| Section 3.3, Thm 3.14 | `Matrix.connected_gcdGraph`, `Matrix.connected_gcdGraph_strictMono`, `Matrix.ediam_gcdGraph_eq`, `Matrix.diam_gcdGraph_eq`, `Matrix.exists_pair_dist_eq_diam_gcdGraph`, `Matrix.diam_gcdGraph_strictMono_eq`, `Matrix.exists_pair_dist_eq_diam_gcdGraph_strictMono` | Connectedness, diameter attainment at $\max(\{1,\dots,n\} \setminus I)$, and $\mathrm{diam}(\Gamma) = \max\{2, \lceil n / k_{\max} \rceil\}$. |
| Section 3.4, Thm 3.15 | `Matrix.exists_rankNormalForm_triangle_adj_gcdGraph`, `Matrix.exists_triangle_gcdGraph`, `Matrix.exists_three_cycle_gcdGraph`, `Matrix.not_isBipartite_gcdGraph_of_mem`, `Matrix.not_isBipartite_gcdGraph`, `Matrix.not_isBipartite_gcdGraph_strictMono`, `Matrix.not_isBipartite_addCayley_of_isGcdGraph`, `Matrix.not_isBipartiteWith_gcdGraph` | Nonempty matrix gcd-graphs with $n \ge 2$ contain triangles and are not bipartite; includes sharpness witnesses. |
| Section 3.4, Thm 3.16 | `Matrix.sixteen_le_card_matrix`, `Matrix.isHamiltonian_gcdGraph`, `Matrix.isHamiltonian_gcdGraph_strictMono`, `Matrix.isHamiltonian_addCayley_of_isGcdGraph`, `Matrix.gcdGraph_fin_three_zmod_two_one_two_witness` | Hamiltonicity over finite fields for $n \ge 2$ and $S \neq \emptyset$ via Marušič's theorem; includes sharpness and joint witnesses. |
| Section 3.5, Lem 3.17 | `Matrix.rank_eq_one_iff_exists_vecMulVec`, `Matrix.rank_sub_vecMulVec_eq_two`, `Matrix.range_mulVecLin_eq_or_transpose_eq_of_rank_one_sub`, `Matrix.exists_common_colSpace_or_rowSpace_of_rank_one_diff`, `Matrix.forall_colSpace_eq_or_rowSpace_eq_of_rank_one_diff`, `Matrix.exists_vecMulVec_left_or_right_of_rank_one_diff` | Rank-one outer products and common column/row-space alignment under rank-one pairwise differences. |
| Section 3.5, Thm 3.18 | `Matrix.card_le_pow_of_isClique_gcdGraph_singleton_one`, `Matrix.cliqueNum_gcdGraph_singleton_one`, `Matrix.cliqueNum_gcdGraph_fin_two_zmod_two_one` | Clique number $\omega(\Gamma(M_n(F), [1])) = |F|^n$ for all finite fields $F$ and $n \in \mathbb{N}$. |
| Section 3.6, Thm 3.19 | `Matrix.sum_rankFinset_eq_zero_of_two_lt_card`, `Matrix.sum_rankFinset_eq_zero`, `Matrix.sum_rankFinset_fin_one_zmod_two_ne_zero` | Vanishing sums $\sum_{A \in V_k} A = 0$ (via scaling for $|F| > 2$ and transvections for $n \ge 2$) plus $(1, 2, 1)$ sharpness witness. |
| Section 3.6, Rem 3.20 | `Matrix.gcdGenFinset`, `Matrix.sum_gcdGenFinset_eq_zero`, `Matrix.gcdGraphWalkOfList`, `Matrix.gcdGraphWalkOfList_closed`, `Matrix.gcdGraphWalkOfList_closed_of_nodup`, `Matrix.gcdGraph_exists_closed_walk_fin_two_zmod_two` | Generating finsets and closed walks visiting every generator exactly once in arbitrary order. |
