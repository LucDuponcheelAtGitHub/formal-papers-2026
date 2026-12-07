# Adjacent Vertex Distinguishing Total Chromatic Number of Graph Products (`arXiv:2609.03411`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

- **Authors**: Amitayu Banerjee, J. Geetha, and K. Somasundaram
- **Title**: *Adjacent vertex distinguishing total chromatic number of graph products*
- **Source**: `arXiv:2609.03411v1` (`AVD_total_coloring_of_Product.tex`, CC-BY 4.0)
- **Formalization modules**: [`Papers/arxiv_2609_03411/`](Papers/arxiv_2609_03411/)

## Scope and Foundations

This directory formalizes `arXiv:2609.03411` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with **zero custom axioms and zero imported megatheorems**.

- **Canonical carriers**: Every graph, coloring, matching, vertex cover, and Latin square is modeled directly on Mathlib and `PaperLib` types (`SimpleGraph`, `SimpleGraph.Coloring`, `SimpleGraph.EdgeLabeling`, `SimpleGraph.totalGraph`, `SimpleGraph.lineGraph`, `SimpleGraph.IsBipartite`, `SimpleGraph.Subgraph.IsPerfectMatching`, `SimpleGraph.IsVertexCover`, `SimpleGraph.vertexCoverNum`, and `LatinSquare`).
- **Open conjectures as `Prop` predicates**: The Behzad–Vizing Total Coloring Conjecture (`SimpleGraph.TotalColoringConjecture` and its graph-level predicate `SimpleGraph.SatisfiesTotalColoringConjecture`, $\chi''(G) \le \Delta(G) + 2$) and the Zhang et al. Adjacent-Vertex-Distinguishing Total Coloring Conjecture (`SimpleGraph.AvdTotalColoringConjecture` and `SimpleGraph.SatisfiesAvdTotalColoringConjecture`, $\chi''_a(G) \le \Delta(G) + 3$) are defined as `Prop` predicates in [`PaperLib/Combinatorics/EdgeColoring/AvdTotalColoring.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Combinatorics/EdgeColoring/AvdTotalColoring.lean) and assumed only as explicit theorem hypotheses where the source paper itself assumes a factor graph is total-colorable (Theorems 6.1, 7.1, and 8.1).
- **Statement discrepancy in Section 7 (Claim 6 and Theorem 7.1)**: Claim 6 asserts that maximum-degree vertices of $G$ and $H$ belong to their minimum vertex covers $VC(G)$ and $VC(H)$, from which line 1277 deduces $\Delta(G \circledast H) = \max\{\Delta(G) + k_2,\; \Delta(H) + k_1\}$. In [`CoverProduct.lean`](Papers/arxiv_2609_03411/CoverProduct.lean), we exhibit a compiling counterexample on connected trees ($G = S(K_{1, 3})$ on $7$ vertices and $H = P_{10}$, where $\Delta(G \circledast H) = 7 < 8 = \max\{\Delta(G) + k_2,\; \Delta(H) + k_1\}$), prove the unconditional Claim 7 bound $\chi''_a(G \circledast H) \le \max\{\Delta(G) + k_2,\; \Delta(H) + k_1\} + 3$ under the paper's original hypotheses, and prove the sharp repaired AVD-TCC theorem when the dominant factor's vertex cover contains a maximum-degree vertex. Full details are recorded in `## Formalization Notes`.

## Section-to-Module Mapping

| Paper Section | Source Labels | Module | Main Formalized Results |
|:--- |:--- |:--- |:--- |
| **Section 1 & 4.1** (Introduction, conjectures, Tian–Wang bipartite bound) | `Conjecture 1.1`, `Conjecture 1.2`, `Theorem 4.1` | [`PaperLib/Combinatorics/EdgeColoring/AvdTotalColoring.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Combinatorics/EdgeColoring/AvdTotalColoring.lean) | `SimpleGraph.totalColorSet`, `SimpleGraph.edgeColorSet`, `SimpleGraph.IsAvdTotalColoring`, `SimpleGraph.avdTotalChromaticNumber`, `SimpleGraph.IsClassOne`, `SimpleGraph.IsClassTwo`, `SimpleGraph.IsTotalType`, `SimpleGraph.IsAvdTotalType`, `SimpleGraph.TotalColoringConjecture`, `SimpleGraph.AvdTotalColoringConjecture`, `SimpleGraph.IsBipartite.avdTotalChromaticNumber_le_maxDegree_add_two`, exact witnesses on $K_2$, $P_3$, $K_3$ |
| **Section 1.1 & 2** (Product graphs, anti-circulant Latin squares, Kőnig's theorem) | `Lemma 2.1`, `Lemma 2.2`, `Theorem 2.3` | [`Preliminaries.lean`](Papers/arxiv_2609_03411/Preliminaries.lean) | `Papers.arxiv_2609_03411.antiCirculantLatinSquare`, `Papers.arxiv_2609_03411.submatrixRowSet_ne_of_ne`, `Papers.arxiv_2609_03411.submatrixColSet_ne_of_ne`, `Papers.arxiv_2609_03411.IsBipartite.exists_isProperEdgeColoring_maxDegree`, `Papers.arxiv_2609_03411.IsBipartite.isClassOne`, product graphs `skewProd`, `coverProd`, `combProd`, `induBalaProd` and degree/`maxDegree` formulas |
| **Section 3** (Cartesian product $G \square H$) | `Claim 1`, `Claim 2`, `Theorem 3.1` | [`CartesianProduct.lean`](Papers/arxiv_2609_03411/CartesianProduct.lean) | `Papers.arxiv_2609_03411.boxProdAvdColoring`, `Papers.arxiv_2609_03411.claim1_proper_total_coloring`, `Papers.arxiv_2609_03411.claim2_avd_total_coloring`, `Papers.arxiv_2609_03411.IsBipartite.satisfiesAvdTotalColoringConjecture_boxProd`, witness on $K_2 \square P_3$ |
| **Section 4** (Direct product $G \times H$ & lexicographic product $G \circ H$) | `Theorem 4.1`, `Theorem 4.2`, `Claim 3`, `Theorem 4.3` | [`DirectAndLexProduct.lean`](Papers/arxiv_2609_03411/DirectAndLexProduct.lean) | `Papers.arxiv_2609_03411.IsBipartite.avdTotalChromaticNumber_tensorProd_le`, `Papers.arxiv_2609_03411.avdTotalChromaticNumber_tensorProd_le_of_connected_card_ge_three`, `Papers.arxiv_2609_03411.lexProdAvdColoring`, `Papers.arxiv_2609_03411.isAvdTotalColoring_lexProdAvdColoring`, `Papers.arxiv_2609_03411.satisfiesAvdTotalColoringConjecture_lexProd`, witnesses on $K_2 \times K_3$ and $K_2 \circ P_3$ |
| **Section 5** (Skew product $G \Delta H$) | `Claim 4`, `Theorem 5.1` | [`SkewProduct.lean`](Papers/arxiv_2609_03411/SkewProduct.lean) | `Papers.arxiv_2609_03411.skewProdAvdColoring`, `Papers.arxiv_2609_03411.claim4_skewProd_avd_total_coloring`, `Papers.arxiv_2609_03411.IsClassOne.avdTotalChromaticNumber_skewProd_le_of_mem_one_two_three`, `Papers.arxiv_2609_03411.IsClassOne.isAvdTotalType_one_skewProd`, witness on $K_2 \Delta P_3$ |
| **Section 6** (Comb product $G \triangleright_o H$) | `Claim 5`, `Theorem 6.1`, `Theorem 6.2` | [`CombProduct.lean`](Papers/arxiv_2609_03411/CombProduct.lean) | `Papers.arxiv_2609_03411.combProdColoring`, `Papers.arxiv_2609_03411.claim5_combProd_avd_total_coloring`, `Papers.arxiv_2609_03411.satisfiesAvdTotalColoringConjecture_combProd_of_connected`, `Papers.arxiv_2609_03411.IsAvdTotalType.satisfiesAvdTotalColoringConjecture_combProd`, witnesses on $K_2 \triangleright_0 K_2$ and $C_4 \triangleright_0 K_2$ |
| **Section 7** (Cover product $G \circledast H$) | `Claim 6`, `Claim 7`, `Theorem 7.1` | [`CoverProduct.lean`](Papers/arxiv_2609_03411/CoverProduct.lean) | `Papers.arxiv_2609_03411.claim6_not_maxDegree_outside_cover`, `Papers.arxiv_2609_03411.maxDegree_coverProd_eq_max`, `Papers.arxiv_2609_03411.claim7_coverProd_isAvdTotalColoring`, `Papers.arxiv_2609_03411.avdTotalChromaticNumber_coverProd_le_max_add_three`, `Papers.arxiv_2609_03411.satisfiesAvdTotalColoringConjecture_coverProd`, `Papers.arxiv_2609_03411.isBipartite_coverProd_of_indep`, counterexample on $S(K_{1, 3}) \circledast P_{10}$ (including `Papers.arxiv_2609_03411.satisfiesAvdTotalColoringConjecture_subdividedClawGraph_coverProd_pathGraph_ten`), positive witness on $K_{1, 3} \circledast P_6$ |
| **Section 8** (Indu–Bala product $G_1 \blacktriangledown G_2$) | `Claim 8`, `Claim 9`, `Claim 10`, `Theorem 8.1` | [`InduBalaProduct.lean`](Papers/arxiv_2609_03411/InduBalaProduct.lean) | `Papers.arxiv_2609_03411.induBalaProdColoring`, `Papers.arxiv_2609_03411.claim8_bipartite_subcoloring_properties`, `Papers.arxiv_2609_03411.claim9_cross_copy_edgeColorSet_ne`, `Papers.arxiv_2609_03411.claim10_induBalaProd_avd_total_coloring`, `Papers.arxiv_2609_03411.satisfiesAvdTotalColoringConjecture_induBalaProd`, witness on $P_5 \blacktriangledown P_3$ |

## Formalization Notes

The notes below record verified statement discrepancies encountered while formalizing Amitayu Banerjee, J. Geetha, and K. Somasundaram, *Adjacent vertex distinguishing total chromatic number of graph products* (`arXiv:2609.03411v1`, staged in `AVD_total_coloring_of_Product.tex`).

---

### 1. Minimum Vertex Covers Omitting Maximum-Degree Vertices in Cover Products (Claim 6 and Theorem 7.1)

#### Source Location
- `AVD_total_coloring_of_Product.tex`, Section 7 (Theorem 7.1, lines 1191–1199; Claim 6, lines 1264–1276; maximum-degree deduction, line 1277; final AVD-TCC deduction, lines 1349–1350), and Section 1.2 item 6 (lines 215–221) of `arXiv:2609.03411v1`.

#### Discrepancy Analysis
In the proof of Theorem 7.1, Claim 6 (line 1265) states:
> *The vertices of maximum degree of $G$ and $H$ are in $VC(G)$ and $VC(H)$.*

From Claim 6, line 1277 deduces the exact maximum-degree formula
\[
  \Delta(G \circledast H) = \max\{\Delta(G) + k_2,\; \Delta(H) + k_1\},
\]
where $k_1 = \lvert VC(G) \rvert$ and $k_2 = \lvert VC(H) \rvert$ are the vertex covering numbers of $G$ and $H$. Assuming without loss of generality that $\Delta(H) \le \Delta(G)$ and $k_1 + 1 < k_2$, Claim 7 (lines 1308–1348) constructs an adjacent-vertex-distinguishing total coloring $f : V(G \circledast H) \cup E(G \circledast H) \to C \cup D$ using $\lvert C \cup D \rvert = \Delta(G) + k_2 + 3$ colors, and line 1349 concludes $\chi''_a(G \circledast H) \le \Delta(G \circledast H) + 3$.

The argument in lines 1268–1275 shows that for any $x \in V(G) \setminus VC(G)$ and any $v \in VC(H)$ with $\deg_H(v) > 0$,
\[
  \deg_{G \circledast H}(x) = \deg_G(x) \le k_1 < k_1 + \deg_H(v) = \deg_{G \circledast H}(v).
\]
This inequality validly proves that no vertex outside $VC(G) \cup VC(H)$ can attain the maximum degree of the cover product $G \circledast H$ (formalized as `Papers.arxiv_2609_03411.claim6_degree_outside_cover_lt` and `Papers.arxiv_2609_03411.claim6_not_maxDegree_outside_cover`), which implies the upper bound
\[
  \Delta(G \circledast H) \le \max\{\Delta(G) + k_2,\; \Delta(H) + k_1\}
\]
(`Papers.arxiv_2609_03411.maxDegree_coverProd_le`). However, it does not imply that a vertex attaining $\Delta(G)$ in $G$ must belong to the minimum vertex cover $VC(G)$ (when $\deg_G(x) = \Delta(G) \le k_1$, the inequality $\deg_G(x) \le k_1$ holds without contradiction). When every vertex of maximum degree in the dominant factor $G$ lies outside $VC(G)$, every vertex in $VC(G)$ has degree at most $\Delta(G) - 1$ in $G$, so $\Delta(G \circledast H)$ can be strictly smaller than $\Delta(G) + k_2$, and the $(\Delta(G) + k_2 + 3)$-coloring from Claim 7 uses strictly more than $\Delta(G \circledast H) + 3$ colors.

#### Compiling Lean Counterexample on Genuine Carriers
In [`CoverProduct.lean`](Papers/arxiv_2609_03411/CoverProduct.lean), we construct the $7$-vertex subdivided claw $G = S(K_{1, 3})$ on `Fin 7` (`Papers.arxiv_2609_03411.subdividedClawGraph`, center `0` adjacent to `{1, 2, 3}` with pendant leaves `1–4`, `2–5`, `3–6`) paired with the $10$-vertex path $H = P_{10}$ (`pathGraph 10`):
- Both $G$ and $H$ are finite, simple, connected trees (`Papers.arxiv_2609_03411.isTree_subdividedClawGraph`, `SimpleGraph.isTree_pathGraph_add_one`), hence satisfy all standing assumptions of `arXiv:2609.03411v1` as well as the Total Coloring Conjecture (`χ'' ≤ Δ + 2`).
- $\Delta(G) = 3$ is attained uniquely at vertex `0`, and $G$ has vertex covering number $k_1 = 3$ with *unique* minimum vertex cover $VC(G) = \{1, 2, 3\}$, so `0 ∉ VC(G)` (`Papers.arxiv_2609_03411.eq_of_isMinimumVertexCover_subdividedClawGraph`, `Papers.arxiv_2609_03411.claim6_counterexample_subdividedClawGraph`).
- $\Delta(H) = 2 \le 3 = \Delta(G)$ and $H$ has vertex covering number $k_2 = 5 > 4 = k_1 + 1$, with minimum vertex cover $VC(H) = \{1, 3, 5, 7, 9\}$.
- Every hypothesis of Theorem 7.1 holds simultaneously on $(G, H)$, yet
  \[
    \Delta(G \circledast H) = 7 < 8 = \max\{\Delta(G) + k_2,\; \Delta(H) + k_1\}
  \]
  (`Papers.arxiv_2609_03411.maxDegree_coverProd_subdividedClawGraph_pathGraph_ten_lt`), so the palette $C \cup D$ of Claim 7 has size $\Delta(G) + k_2 + 3 = 11 = \Delta(G \circledast H) + 4$. (Note that $S(K_{1, 3}) \circledast P_{10}$ itself still satisfies the AVD-TCC because its minimum vertex covers are independent sets, making the cover product bipartite; see `Papers.arxiv_2609_03411.satisfiesAvdTotalColoringConjecture_subdividedClawGraph_coverProd_pathGraph_ten`.)

#### Sharp Amended Statements Formalized
In [`CoverProduct.lean`](Papers/arxiv_2609_03411/CoverProduct.lean), we formalize the unconditional chromatic bound proved by the paper's construction, the sharp repaired AVD-TCC theorem, and the independent-cover bipartite case:
1. **Unconditional Claim 7 construction and chromatic bound**: Claim 7 holds without modification (`Papers.arxiv_2609_03411.claim7_coverProd_isAvdTotalColoring`) and yields the unconditional upper bound
   \[
     \chi''_a(G \circledast H) \le \max\{\Delta(G) + k_2,\; \Delta(H) + k_1\} + 3
   \]
   under Theorem 7.1's original hypotheses (`Papers.arxiv_2609_03411.avdTotalChromaticNumber_coverProd_le_max_add_three` and `Papers.arxiv_2609_03411.avdTotalChromaticNumber_coverProd_le_of_minVertexCover`).
2. **Amended maximum-degree identity and Theorem 7.1**: When the dominant factor's vertex cover contains at least one vertex achieving its maximum degree ($\exists v \in VC(G),\; \deg_G(v) = \Delta(G)$ in the $\Delta(H) \le \Delta(G),\; k_1 + 1 < k_2$ branch, or symmetrically for $H$—which is both necessary and sufficient for Claim 7's palette size to be at most $\Delta(G \circledast H) + 3$), equality $\Delta(G \circledast H) = \max\{\Delta(G) + k_2,\; \Delta(H) + k_1\}$ holds (`Papers.arxiv_2609_03411.maxDegree_coverProd_eq_max`) and $G \circledast H$ satisfies the AVD Total Coloring Conjecture (`Papers.arxiv_2609_03411.satisfiesAvdTotalColoringConjecture_coverProd` and `Papers.arxiv_2609_03411.satisfiesAvdTotalColoringConjecture_coverProd_of_minVertexCover`), verified on the non-degenerate tree witness $K_{1, 3} \circledast P_6$ (`Papers.arxiv_2609_03411.satisfiesAvdTotalColoringConjecture_starGraph_four_coverProd_pathGraph_six`).
3. **Independent vertex covers**: When $VC(G)$ and $VC(H)$ are independent sets in $G$ and $H$, $G \circledast H$ is bipartite (`Papers.arxiv_2609_03411.isBipartite_coverProd_of_indep`) and therefore satisfies the AVD Total Coloring Conjecture via the Tian–Wang bound regardless of whether maximum-degree vertices lie in the covers.

---

### 2. Minor Proof-Display Notes (Non-Blocking)

For completeness, two minor display-level conventions inside proof bodies do not affect the truth of their enclosing theorems and are handled directly in the formalization:
- **Comb product maximum-degree display (Section 6, line 979)**: The proof of Theorem 6.1 writes $\Delta(G \triangleright_o H) = \max\{\Delta(G) + \Delta(H),\; \Delta(G) + \deg_H(o),\; \Delta(H)\}$. Whenever $\deg_H(o) < \Delta(H)$ and $\Delta(G) > 0$, no vertex of $G \triangleright_o H$ has degree $\Delta(G) + \Delta(H)$: spine vertices $(g, o)$ have degree $\deg_G(g) + \deg_H(o)$ and off-spine vertices $(g, h)$ ($h \ne o$) have degree $\deg_H(h)$. Both Case (I) and Case (II) of the paper's proof actually use only the true maximum degree $\Delta(G \triangleright_o H) = \max\{\Delta(G) + \deg_H(o),\; \Delta(H)\}$ (`Papers.arxiv_2609_03411.maxDegree_combProd` in [`Preliminaries.lean`](Papers/arxiv_2609_03411/Preliminaries.lean)), so Theorems 6.1 and 6.2 hold exactly as stated (`Papers.arxiv_2609_03411.satisfiesAvdTotalColoringConjecture_combProd_of_connected` and `Papers.arxiv_2609_03411.IsAvdTotalType.satisfiesAvdTotalColoringConjecture_combProd` in [`CombProduct.lean`](Papers/arxiv_2609_03411/CombProduct.lean)).
- **Single-vertex spine in comb products (Section 6, line 1088)**: Step 2 of Theorem 6.1 picks an incident spine edge $v_i r_1^i$ in $G$, tacitly assuming $\deg_G(v_i) \ge 1$ (i.e., $\lvert V(G) \rvert \ge 2$ since $G$ is connected); when $\lvert V(G) \rvert = 1$, $G \triangleright_o H \cong H$ (`Papers.arxiv_2609_03411.combProdUniqueLeftIso`) and Theorem 6.1 holds directly from $\chi''_a(H) = \Delta(H) + 2 \le \Delta(H) + 3$.

## Source & Attribution

- **Title**: *Adjacent vertex distinguishing total chromatic number of graph products*
- **Author(s)**: Amitayu Banerjee, Jayabalan Geetha, Kanagasabapathi Somasundaram
- **Copyright**: Copyright © 2026 Amitayu Banerjee, Jayabalan Geetha, Kanagasabapathi Somasundaram (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.03411v1 (`arXiv:2609.03411v1`); arXiv math.CO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
