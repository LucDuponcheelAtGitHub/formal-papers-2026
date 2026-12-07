# On the Greedoid Tutte Polynomial for Simple Rooted Graphs

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Jianxuan Luo, Tingzeng Wu, and Hong-Jian Lai, *"On the Greedoid Tutte Polynomial for simple rooted graphs"* (`arXiv:2608.20843`), verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

Source: Jianxuan Luo, Tingzeng Wu, and Hong-Jian Lai, *"On the Greedoid Tutte Polynomial for simple rooted graphs"*, `arXiv:2608.20843` (`On_the_Greedoid_Tutte_polynomial_for_simple_rooted_graphs.tex`).

### 1. Standing Hypotheses in Lemma 2.10

- **Compiled location**: Section 2, Lemma 2.10 (, lines 712–721 of `On_the_Greedoid_Tutte_polynomial_for_simple_rooted_graphs.tex`).
- **Note**: Lemma 2.10 cites X. Guan, X. Jin, and T. Kálmán (*Int. Math. Res. Not. IMRN* 2025 (19), 1–16) and writes:
  > For a graph $G = (V(G), E(G))$ and an integer $k \ge 0$, the equality $[y^j] T(G; 1, y) = \binom{|E(G)| - j - 1}{|V(G)| - 2}$ holds for all $j$ with $|E(G)| - |V(G)| + 1 - k \le j \le |E(G)| - |V(G)| + 1$ if and only if $G$ is $(k + 1)$-edge-connected.

  Under the paper's standing graph convention (Section 1, lines 230–231, where graphs may be disconnected and have multiple edges), the equivalence requires the two standing assumptions of the cited theorem of Guan, Jin, and Kálmán: that $G$ is **connected** and satisfies **$|V(G)| \ge 2$**.
  1. **When $G$ is disconnected**: let $G$ be the 3-vertex loopless multigraph consisting of two parallel edges between vertices $0$ and $1$ together with an isolated vertex $2$ ($|V(G)| = 3 \ge 2$, $|E(G)| = 2$). Then $\rho_G(E(G)) = 1$ and $T(G; 1, y) = 1 + y$. For $k = 0$, the index range $|E(G)| - |V(G)| + 1 - k \le j \le |E(G)| - |V(G)| + 1$ reduces to $j = 0$, where $[y^0] T(G; 1, y) = 1 = \binom{2 - 0 - 1}{3 - 2}$, yet $G$ is disconnected and therefore not $1$-edge-connected (`Papers.arxiv_2608_20843.disconnected_counterexample_guan_coefficients` in `GraphTutte.lean`).
  2. **When $|V(G)| = 1$**: for the single-vertex connected simple graph $K_1$ ($|V(K_1)| = 1$, $|E(K_1)| = 0$), $T(K_1; 1, y) = 1$ has $[y^0] T(K_1; 1, y) = 1$, whereas the lower index $|V(K_1)| - 2 = -1$ of $\binom{|E(G)| - j - 1}{|V(G)| - 2}$ is negative (and for $k = 1$, $K_1$ is vacuously $2$-edge-connected while at $j = -1$ the coefficient of $y^{-1}$ vanishes; see `Papers.arxiv_2608_20843.single_vertex_counterexample_guan_coefficients` in `GraphTutte.lean`).
- **Resolution and downstream impact**: `Papers.arxiv_2608_20843.guan_coefficients_iff` and `Papers.arxiv_2608_20843.guan_coefficients_sub_iff` include `G.Connected` and `2 ≤ V(G).ncard`. None of the paper's subsequent results are affected: the proof of Corollary 2.11 (, lines 740–745) explicitly handles the case $n = |V(G)| = 1$ directly before assuming $n \ge 2$ and connectedness of $G$, so Corollary 2.11 (`degree_evalXOne_graphTuttePoly`, `coeff_top_evalXOne_graphTuttePoly`, `coeff_sub_one_evalXOne_graphTuttePoly_of_bridgeless`), Theorem 3.1, and Theorem 1.4 hold unconditionally as stated.

## Source & Attribution

- **Title**: *On the Greedoid Tutte Polynomial for simple rooted graphs*
- **Author(s)**: Jianxuan Luo, Tingzeng Wu, Hong-Jian Lai
- **Copyright**: Copyright © 2026 Jianxuan Luo, Tingzeng Wu, Hong-Jian Lai (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2608.20843 (`arXiv:2608.20843v1`); arXiv math.CO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Summary

Every definition, example, lemma, corollary, and theorem of `arXiv:2608.20843` is formalized in `namespace Papers.arxiv_2608_20843` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with general finite greedoid rank, loop factorization, direct sums, and the Gordon–McMahon greedoid Tutte polynomial developed in `PaperLib/Combinatorics/Greedoid/TuttePolynomial.lean`:

1. **Multigraph Counterexamples (Section 1)**:
   - Explicit formalization and multigraph refutation of the Gordon–McMahon root-leaf $x$-order identity $\mathrm{ord}_x T(\Gamma(G); x, y) = \ell_r(G)$ (`RootedGraph.RootLeafOrderIdentity`, `not_forall_rootLeafOrderIdentity`).
   - Full parametric constructions and proofs for the star-with-loops multigraph family (`starLoopRootedGraph`, Example 1.2) and the path-plus-star-with-loops multigraph family (`pathLoopRootedGraph`, Example 1.3), establishing $T(\Gamma(G); x, y) = x^q y^t$, $T(\Gamma(G); x, y) = x^q y^t R_{n-2}(x, y)$, $\mathrm{ord}_x T(\Gamma(G); x, y) = q$, and $\ell_r(G) = q - |I| < q$.
2. **Branching Greedoid Reductions, Expansion Formula, and Graph Tutte Coefficients (Section 2)**:
   - Branching greedoid $\Gamma(G) = (E(G), \mathcal{F}(G))$ on `Graph α β` (`RootedGraph.isGreedoid`), rank formula $\rho_{\Gamma(G)}(A) = |V(C_G(A))| - 1$ (`RootedGraph.greedoidRank_eq_ncard_vertexSet_rootComp_sub_one`), path characterization of greedoid loops (`RootedGraph.isGreedoidLoop_iff_not_exists_isPath`), and factorization $T(\Gamma(G); x, y) = y^q T(\Gamma(G_r); x, y)$ reducing to the root connected component $G_r$ (`RootedGraph.greedoidTuttePoly_eq_mul_rootComponent`).
   - Root-branch direct-sum product formula $T(\Gamma(G); x, y) = \prod_C T(\Gamma(G_C); x, y)$ (`RootedGraph.greedoidTuttePoly_eq_prod_rootBranch`) and bijection between $K_2$ root branches and root-adjacent leaves $L_r(G)$ (`RootedGraph.card_filter_isIsoK2_rootBranch_eq_rootLeafCount`).
   - Fiberwise expansion of $T(\Gamma(G); 0, y)$ over root-connected subsets $U \in \mathcal{A}(G)$ (`RootedGraph.evalXZero_greedoidTuttePoly_eq_sum_rootConnectedFinsets`).
   - Repaired Guan–Jin–Kálmán edge-connectivity characterization for the top coefficients of $T(G; 1, Y)$ (`guan_coefficients_iff`, `guan_coefficients_sub_iff`, with formalization notes and counterexamples documented in `## Formalization Notes`) and Corollary 2.11 (`degree_evalXOne_graphTuttePoly`, `coeff_top_evalXOne_graphTuttePoly`, `coeff_sub_one_evalXOne_graphTuttePoly_of_bridgeless`).
3. **Nonvanishing at $x = 0$ and Main Simple-Graph Theorem (Section 3)**:
   - Theorem 3.1 (`RootedGraph.evalXZero_greedoidTuttePoly_eq_zero_iff_isIsoK2`, `RootedGraph.not_isIsoK2_iff_not_X_zero_dvd_greedoidTuttePoly`): for a finite connected simple rooted graph $G$ whose root-deleted subgraph $G - r(G)$ is connected, $T(\Gamma(G); 0, y) = 0 \iff G \cong K_2$, proved across all three root-degree and parity regimes.
   - Theorem 1.4 (`RootedGraph.ordX_greedoidTuttePoly_eq_rootLeafCount`, `ordX_greedoidTuttePoly_ofSimpleGraph`): for every finite simple rooted graph $G$, $\mathrm{ord}_x T(\Gamma(G); x, y) = \ell_r(G)$.

## Module Map

| File | Contents |
|:--- |:--- |
| `Papers/arxiv_2608_20843.lean` | Top-level umbrella exporting all formalization modules |
| `Papers/arxiv_2608_20843/GraphTutte.lean` | Bivariate $x$-order `ordX`, multigraph Tutte polynomial `graphTuttePoly`, Guan–Jin–Kálmán coefficient equivalence, and Corollary 2.11 |
| `Papers/arxiv_2608_20843/RootedGraph.lean` | Rooted multigraphs, branching greedoid $\Gamma(G)$, Lemma 2.1, Lemma 2.5, Lemma 2.3 root-component reduction, and `deleteRoot` |
| `Papers/arxiv_2608_20843/RootBranches.lean` | Root branches $G_C$, Lemma 2.7 direct-sum product formula, $K_2$ evaluation, and bijection with $L_r(G)$ |
| `Papers/arxiv_2608_20843/Expansion.lean` | Root degree bounds, $J_U$, $\mathcal{A}(G)$, `Graph.edgeCut` decompositions, and Lemma 2.9 expansion at $x = 0$ |
| `Papers/arxiv_2608_20843/Counterexamples.lean` | Conjecture 1 refutation and parametric looped-multigraph families of Examples 1.2 and 1.3 |
| `Papers/arxiv_2608_20843/MainTheorem.lean` | Summand degree formula $D(U)$, Theorem 3.1, Theorem 1.4 (on `RootedGraph` and `SimpleGraph`), and concrete benchmarks |
| `PaperLib/Combinatorics/Greedoid/TuttePolynomial.lean` | Finite greedoid rank, Knapp–Noble rank-union lemma, loops, direct sums, and Gordon–McMahon greedoid Tutte polynomial |
