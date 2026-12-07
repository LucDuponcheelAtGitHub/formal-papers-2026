# Independence Polynomials of Graphs and Degree of $h$-Polynomials of Edge Ideals (`arXiv:2602.12169v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Ton That Quoc Tan, *Independence Polynomials of graphs and degree of $h$-polynomials of edge ideals* (`arXiv:2602.12169v2`, compiled source `h-polynomialV5.tex` lines `1–1791`, stopping at `\end{document}` and excluding post-`\end{document}` draft notes).

## Source & Attribution

- **Title**: *Independence Polynomials of graphs and degree of $h$-polynomials of edge ideals*
- **Author(s)**: Ton That Quoc Tan
- **Copyright**: Copyright © 2026 Ton That Quoc Tan (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2602.12169 (`arXiv:2602.12169v2`); arXiv math.AC (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- All declarations reside inside `namespace Papers.arxiv_2602_12169` and compile with zero `sorry` under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`).
- Canonical shared carriers are reused from `Mathlib`, `TauCeti`, and `PaperLib` (`SimpleGraph`, `SimpleGraph.IsIsolated`, `SimpleGraph.IsLeaf`, `SimpleGraph.leafSet`, `SimpleGraph.IsSupportVertex`, `SimpleGraph.IsRootedKaryTree`, `G.EdgeRing k`, `G.edgeIdeal k`, `G.indepComplex`, `hPolynomial`, `GradedAlgebra.hilbertSeries`, `SimpleGraph.independencePolynomial`, `SimpleGraph.indepNum`, `SimpleGraph.matchingNumber`, `SimpleGraph.inducedMatchingNumber`, `SimpleGraph.antiregularGraph`, `SimpleGraph.IsTree.children`, `SimpleGraph.pathGraph`, `SimpleGraph.cycleGraph`, `SimpleGraph.starGraph`, `SimpleGraph.completeMultipartiteGraph`, `completeBipartiteGraph`, and `SimpleGraph.subst`).
- Note on standing assumptions and generalizations in Lean:
  - Complete $q$-partite graphs (`h-polynomialV5.tex:808–822`) explicitly require `[Nontrivial ι]` ($q \ge 2$) and nonempty parts, and whiskered bipartite graphs (`h-polynomialV5.tex:1045–1051`) require `V.Nonempty` (ruling out the degenerate 1-vertex edgeless case).
  - Unused hypotheses from the paper's statements are omitted as clean generalizations: connectivity in Theorem 4.9, the $m$-ary arity bound in `natDegree_hPoly_rootedTree_eq_iff` / `aInvariant_rootedTree_eq_zero_iff` (while `natDegree_hPoly_rootedKaryTree_eq_iff` and `aInvariant_rootedKaryTree_eq_zero_iff` specialize directly to `SimpleGraph.IsRootedKaryTree o m`, omitting the unused $m \ge 1$ bound), the minimum-degree $\ge 2$ condition in Theorem 4.17 and Corollary 4.18, and the connectivity/bipartiteness assumptions in Corollary 4.21.
  - In Theorem 4.23 and Corollary 4.25 (`h-polynomialV5.tex:1326–1376, 1565–1574`), connected nontrivial Cameron–Walker graphs (`[Nontrivial V]`, matching the paper's context after Theorem 4.22 and Lemma 3.2 for $n \ge 1$ leaves) are formalized.
  - Antiregular graphs (`h-polynomialV5.tex:1587–1592`) use the canonical textbook property `SimpleGraph.IsAntiregular` (at most one repeated degree pair, equivalently `degreeComplexity = |V| - 1`).
  - In the `K_{4,5}` matching example (`h-polynomialV5.tex:1133–1182`), both the TikZ-drawn graph (`matchingExTikz`, deleting `{(u_2,v_1),(u_1,v_2),(u_4,v_3)}`) and the text-labeled variant (`matchingExText`, deleting `{(u_2,v_1),(u_1,v_2),(u_3,v_3)}`) are formalized and proved.

## Module Architecture

| Module | Source Coverage (`h-polynomialV5.tex`) | Key Contents |
|:--- |:--- |:--- |
| [`Papers.arxiv_2602_12169.Defs`](Papers/arxiv_2602_12169/Defs.lean) | Preliminaries & §1 (`L1–239`) | Vertex & edge deletions, edge-ring grading, `hPoly`, `aInvariant`, `dim R/I(G) = α(G)` (Lemma 1.3), Lemma 1.1, Lemma 1.2 |
| [`Papers.arxiv_2602_12169.HilbertSeries`](Papers/arxiv_2602_12169/HilbertSeries.lean) | §1.2–§2 (`L240–304`) | Herzog–Hibi Hilbert series formula, `eval_one_hPoly_ne_zero`, `deg h ≤ α`, Lemma 2.1, Theorem 2.2 |
| [`Papers.arxiv_2602_12169.Elimination`](Papers/arxiv_2602_12169/Elimination.lean) | §3 (`L305–712`) | Lemma 3.1, Lemma 3.2, Lemma 3.3, Proposition 3.4, Theorem 3.6, 9-vertex elimination Example 3.5 |
| [`Papers.arxiv_2602_12169.PathsCycles`](Papers/arxiv_2602_12169/PathsCycles.lean) | §4.1 (`L715–793`) | Path recurrences & `-1` formulas, Theorem 4.1 + Corollary 4.2, Lemma 4.3, Theorem 4.4 + Corollary 4.5 |
| [`Papers.arxiv_2602_12169.MultipartiteTrees`](Papers/arxiv_2602_12169/MultipartiteTrees.lean) | §4.2a (`L794–996`) | Lemma 4.6, Theorem 4.7 & Corollary 4.8, Theorem 4.9, Examples 4.10–4.12 (`Fin 19`, `Fin 11`, `Fin 9`) with exact degrees |
| [`Papers.arxiv_2602_12169.RootedTrees`](Papers/arxiv_2602_12169/RootedTrees.lean) | §4.2b (`L997–1051`) | Corollary 4.14 + Corollary 4.15 (general & `IsRootedKaryTree` specializations), Corollary 4.16 |
| [`Papers.arxiv_2602_12169.BipartiteEdgeDeletion`](Papers/arxiv_2602_12169/BipartiteEdgeDeletion.lean) | §4.2c (`L1052–1260`) | Iterative edge deletion setup, Theorem 4.17, Corollary 4.18 (matchings `k ≠ 1`, even cycles `k > 4`), `K_{4,5}` Examples 4.19–4.20, Corollary 4.21 |
| [`Papers.arxiv_2602_12169.CameronWalker`](Papers/arxiv_2602_12169/CameronWalker.lean) | §4.3 (`L1261–1578`) | Direct proof of Cameron–Walker classification (Theorem 4.22), Theorem 4.23, Corollary 4.25, 18-vertex Example 4.24 |
| [`Papers.arxiv_2602_12169.Antiregular`](Papers/arxiv_2602_12169/Antiregular.lean) | §4.4 (`L1582–1683`) | Antiregular uniqueness/classification (Theorem 4.28), Merris recurrences, Lemma 4.29, Theorem 4.30 for $A_n$ and $\overline{A}_n$ |

## Detailed Paper-to-Lean Correspondence

- **Preliminaries & Section 1**:
  - Lemma 1.3 (`dim R/I(G) = α(G)`, `L238`): `dim_edgeRing_eq_indepNum`
  - Herzog–Hibi formula (`L241`): `edgeRingHilbertSeries_eq_sum_indepFinsets`, `edgeRingHilbertSeries_mul_one_sub_X_pow`
  - `deg h_{R/I(G)}(t) ≤ α(G)` & Remark 1.4 (`a(R/I(G)) ≤ 0`, `L244–247`): `natDegree_hPoly_le_indepNum`, `aInvariant_nonpos`
  - Lemma 1.1 (i), (ii) (`L213–217`): `independencePolynomial_vertex_deletion`, `independencePolynomial_edge_deletion`
  - Lemma 1.2 (i), (ii) (`L220–224`): `independencePolynomial_disjointSum`, `independencePolynomial_join`
- **Section 2**:
  - Lemma 2.1 (`L252–288`): `hPoly_eq_sum_hasseDeriv`, `edgeRingHilbertSeries_mul_one_sub_X_pow_eq_hasseDeriv`
  - Theorem 2.2 (`L290–293`): `natDegree_hPoly_eq_indepNum_iff`, `natDegree_hPoly_lt_indepNum_iff`, `aInvariant_eq_zero_iff`, `natDegree_hPoly_eq_indepNum_sub_min`
- **Section 3**:
  - Lemma 3.1 (`L309–317`): `natDegree_hPoly_disjointUnion_eq_indepNum_iff`, `natDegree_hPoly_eq_indepNum_iff_forall_connectedComponent`
  - Lemma 3.2 (`L320–333`): `independencePolynomial_eval_neg_one_of_isStarGraph`, `natDegree_hPoly_eq_indepNum_of_isStarGraph`
  - Lemma 3.3 (`L337–353`): `natDegree_hPoly_lt_indepNum_of_isIsolated`, `independencePolynomial_eval_neg_one_of_leaves_dist_three`, `natDegree_hPoly_lt_indepNum_of_leaves_dist_three_or_isolated`
  - Proposition 3.4 (`L356–381`): `elimination_case_one`, `elimination_case_two`, `generalfactor`
  - Example 3.5 (`L435–684`): `elimExampleGraph`, `elimExampleGraph_property`
  - Theorem 3.6 (`L687–711`): `natDegree_hPoly_eq_indepNum_iff_of_elim`, `natDegree_hPoly_eq_indepNum_iff_of_elim_decomp`
- **Section 4.1 (Paths and Cycles)**:
  - Theorem 4.1 (`L719–751`): `natDegree_hPoly_pathGraph_eq_iff`, `natDegree_hPoly_pathGraph_eq_sub_one_iff`, `pathmain`, plus Equations (3)–(4) and `I'(P_{3k+1}, -1)`
  - Corollary 4.2 (`L753–755`): `aInvariant_pathGraph`, `aInvariant_pathGraph_eq`
  - Lemma 4.3 (`L759–781`): `independencePolynomial_eval_neg_one_cycleGraph`
  - Theorem 4.4 & Corollary 4.5 (`L783–793`): `natDegree_hPoly_cycleGraph`, `aInvariant_cycleGraph`
- **Section 4.2 (Multipartite, Bipartite, and Rooted Trees)**:
  - Lemma 4.6 (`L797–804`): `independencePolynomial_subst_top`, `natDegree_hPoly_subst_top_eq_indepNum_iff`
  - Theorem 4.7 and Corollary 4.8 (`L808–822`): `natDegree_hPoly_completeMultipartiteGraph`, `natDegree_hPoly_completeMultipartiteGraph_fin`, `aInvariant_completeMultipartiteGraph`, `natDegree_hPoly_completeBipartiteGraph`, `aInvariant_completeBipartiteGraph`
  - Theorem 4.9 (`L827–836`): `natDegree_hPoly_bipartite_eq_indepNum_iff_of_elim`, `natDegree_hPoly_bipartite_eq_indepNum_iff_of_elim_decomp`
  - Examples 4.10, 4.11, and 4.12 (`L839–995`): `bipartiteEx1_properties`, `natDegree_hPoly_bipartiteEx1` (`= 9`), `bipartiteEx2_properties` (`= 6`), `bipartiteEx3_properties`, `natDegree_hPoly_bipartiteEx3` (`= 4`)
  - Definition 4.13, Corollary 4.14, and Corollary 4.15 (`L999–1043`): `SimpleGraph.IsTree.children`, `SimpleGraph.IsRootedKaryTree`, `natDegree_hPoly_rootedTree_eq_iff`, `natDegree_hPoly_rootedKaryTree_eq_iff`, `aInvariant_rootedTree_eq_zero_iff`, `aInvariant_rootedKaryTree_eq_zero_iff`
  - Corollary 4.16 (`L1045–1051`): `natDegree_hPoly_of_whiskered_bipartite`
  - Theorem 4.17 (`L1068–1091`): `independencePolynomial_graphAfterDeletes`, `natDegree_hPoly_graphAfterDeletes_eq_indepNum_iff`
  - Corollary 4.18 (`L1093–1132`): `natDegree_hPoly_graphAfterDeletes_matching`, `natDegree_hPoly_graphAfterDeletes_evenCycle`, `corollary_degree21`
  - Examples 4.19 and 4.20 (`L1133–1239`): `matchingEx_properties`, `cycleSixEx_properties`
  - Corollary 4.21 (`L1243–1260`): `natDegree_hPoly_bipartite_of_elim_decomp_complete_or_deleted`
- **Section 4.3 (Cameron–Walker Graphs)**:
  - Theorem 4.22 (`L1267–1272`): `cameronWalker_iff`
  - Theorem 4.23 (`L1326–1376`): `natDegree_hPoly_cameronWalker`
  - Example 4.24 (`L1379–1563`): `cameronExampleGraph`, `cameronExampleGraph_isCameronWalker`, `cameronExampleGraph_deleteClosedNeighborhood_has_isolated`, `cameronExampleGraph_deleteU_iso_stars`, `natDegree_hPoly_cameronExampleGraph`
  - Corollary 4.25 (`L1565–1574`): `cameronWalker_avariant`
- **Section 4.4 (Antiregular Graphs)**:
  - Definition 4.27 and Theorem 4.28 (`L1587–1592`): `exists_unique_antiregularGraph`
  - Merris recurrences (`L1595–1597`, `L1647`): `antiregularGraph_succ_iso`, `compl_antiregularGraph_succ_iso`, `antiregularGraph_add_two_iso`
  - Lemma 4.29 (`L1628–1666`): `independencePolynomial_eval_neg_one_antiregularGraph`, `independencePolynomial_eval_neg_one_compl_antiregularGraph`, `derivative_independencePolynomial_eval_neg_one_compl_antiregularGraph`
  - Theorem 4.30 (`L1668–1683`): `natDegree_hPoly_antiregularGraph`, `natDegree_hPoly_compl_antiregularGraph`, `natDegree_hPoly_of_isAntiregular_connected`, `natDegree_hPoly_of_isAntiregular_not_connected`

## Verification

```bash
lake build
lake exe runLinter --no-build
lake exe axioms --module Papers.arxiv_2602_12169
lake exe module-system Papers.arxiv_2602_12169
```
