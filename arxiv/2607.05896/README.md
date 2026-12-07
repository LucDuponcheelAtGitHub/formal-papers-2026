# On the Maximal Anti-Ramsey Problem of Burr, Erdős, Graham, and Sós for $P_4$

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Zixuan Yang, *On the maximal anti-Ramsey problem of Burr, Erdős, Graham, and Sós for $P_4$* (`arXiv:2607.05896v1`). Every definition, intermediate claim, lemma, and theorem in the preprint is formalized inside `namespace Papers.arxiv_2607_05896` on canonical `Mathlib` and `PaperLib` simple-graph carriers and verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with no external megatheorems or conditional hypotheses.

## Formalization Notes

Formalization notes for Zixuan Yang, *On the maximal anti-Ramsey problem of Burr, Erdős, Graham, and Sós for $P_4$* (`arXiv:2607.05896v1`, `p4_quadratic_lower_bound.tex`). All main results (Lemma 1 and Theorem 1) and all intermediate claims in Section 2 hold as stated.

### 1. Introductory Induced-Matching Phrasing (Section 1, lines 145–149)

- **Source location**: `p4_quadratic_lower_bound.tex`, Section 1, lines 145–149 (`arXiv:2607.05896v1`).
- **Source phrasing**: After defining a matching on line 145, lines 146–149 write: *"An edge set $M \subseteq E(G)$ is an induced matching if the subgraph of $G$ induced by the endpoints of the edges in $M$ has edge set exactly $M$. In particular, no two edges of $M$ are adjacent, and there is no edge of $G$ joining endpoints of two different edges of $M$."*
- **Formalization note & counterexample**: For an arbitrary edge set $M \subseteq E(G)$ not already required to be a matching, the condition $E(G[V(M)]) = M$ alone does not prevent two distinct edges of $M$ from sharing an endpoint: on the $3$-vertex path $G = P_3$ (`SimpleGraph.pathGraph 3`) with $M = E(P_3) = \{\{0, 1\}, \{1, 2\}\}$, the vertex support is $V(M) = \{0, 1, 2\}$ and $P_3[V(M)] = P_3$ has edge set $M$, yet $\{0, 1\}$ and $\{1, 2\}$ share vertex $1$ (`Papers.arxiv_2607_05896.pathGraph_three_induce_not_matching_counterexample` in `Papers/arxiv_2607_05896/Defs.lean`).
- **Resolution**: Requiring $M$ to be a matching (`SimpleGraph.IsMatchingSet`) whose endpoint-induced subgraph has edge set $M$ recovers the standard definition (`SimpleGraph.IsInducedMatching`) used throughout Section 2 of the paper (lines 302–303 and 325–326), verified as an exact equivalence in `Papers.arxiv_2607_05896.isInducedMatching_iff_isMatchingSet_and_induce`.

## Source & Attribution

- **Title**: *On the maximal anti-Ramsey problem of Burr, Erdős, Graham, and Sós for $P_4$*
- **Author(s)**: Zixuan Yang (School of Mathematics, Northwest University, Xi'an, Shaanxi, P.R. China)
- **Copyright**: Copyright © 2026 Zixuan Yang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2607.05896 (`arXiv:2607.05896v1`, `arXiv:2607.05896v1`, 2026-07-07); arXiv `math.CO` (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. Mathematical statements and proofs have been translated and formalized in Lean 4; no endorsement by or affiliation with the original author or copyright holder is implied.

## Mathematical Overview & Scope

Given a target simple graph $L$, the strong anti-Ramsey number $\chi_S(G, L)$ (`SimpleGraph.strongAntiRamseyNumber`) of a finite simple graph $G$ is the minimum number of colors $k$ in an edge coloring of $G$ under which every copy of $L$ in $G$ is rainbow, and the maximal anti-Ramsey function $\chi_S(n, e, L)$ (`SimpleGraph.maxAntiRamseyNumber`) is the minimum of $\chi_S(G, L)$ over all $n$-vertex simple graphs with at least $e$ edges.

In 1989, Burr, Erdős, Graham, and Sós asked whether for every $\epsilon > 0$ there exists $c(\epsilon) > 0$ such that
$$\chi_S\!\left(n, \binom{n}{2} - \lfloor n^{2 - \epsilon} \rfloor, P_4\right) > c(\epsilon) n^2$$
for all sufficiently large $n$. Complementing the negative resolution for $0 < \epsilon < 1/2$ by Li, Ning, and Xie, Yang proves that for every $\epsilon \ge 1/2$ and all sufficiently large $n$ (explicitly $n \ge 1089$),
$$\chi_S\!\left(n, \binom{n}{2} - \lfloor n^{2 - \epsilon} \rfloor, P_4\right) > \frac{n^2}{72}.$$

All proofs hold unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Module Map & Source Correspondence

### Reusable Library Prerequisites (`PaperLib`)

- `PaperLib/Combinatorics/Ramsey/AntiRamsey.lean`: matching vertex support `SimpleGraph.matchingSupport`, induced-matching cardinality and induced-subgraph characterization (`SimpleGraph.isInducedMatching_iff_induce_matchingSupport`), rainbow copies and colorings (`SimpleGraph.EdgeLabeling.IsRainbowCopy`, `SimpleGraph.IsRainbowCopyColoring`), induced-matching sufficiency for rainbow $P_4$ copies (`SimpleGraph.isRainbowCopyColoring_pathGraph_four_of_forall_isInducedMatching`), strong and maximal anti-Ramsey parameters (`SimpleGraph.strongAntiRamseyNumber`, `SimpleGraph.maxAntiRamseyNumber`), Turán threshold equivalence $\chi_S(n, e, L) = 1 \iff e \le \mathrm{ex}(n, L)$ (`SimpleGraph.maxAntiRamseyNumber_eq_one_iff`), and exact evaluations on $P_4$, $K_4$, and $P_5$.

### Paper Modules (`Papers/arxiv_2607_05896/`)

- `Papers/arxiv_2607_05896/Defs.lean`:
  - Section 1 induced-matching characterization (`isInducedMatching_iff_isMatchingSet_and_induce`) and `pathGraph 3` counterexample (`pathGraph_three_induce_not_matching_counterexample`; see `## Formalization Notes`).
  - Problem 1: `HasQuadraticP4AntiRamseyBound`.
  - Section 2 dense-core setup (`denseCoreBadSet`, `denseCoreVerts`, `denseCoreGraph`, `compl_denseCoreGraph_eq_induce_compl`) and Claim 1 (`\label{c4}`, `\label{eq1}`: `ncard_denseCoreBadSet_lt_div_four`, `three_mul_div_four_lt_ncard_denseCoreVerts`, `ncard_denseCoreVerts_choose_two_sub_le_ncard_edgeSet_denseCoreGraph`, `sq_div_four_lt_ncard_edgeSet_denseCoreGraph`).
- `Papers/arxiv_2607_05896/DenseCoreCount.lean`:
  - Double-counting triple set `denseCoreTriples` and exact matching-side count (`\label{eq:T-lower}`: `ncard_denseCoreTriples_eq`).
  - Claim 4 vertex-fiber upper bound (`\label{c3}`: `ncard_denseCoreTriples_fiber_le`) and summed double-counting inequality (`\label{eq:key-count}`: `sum_two_mul_ncard_mul_sub_one_le_sum_choose_two`).
  - Complement-degree and second-moment bounds (`\label{eq0}`, `\label{eq:square-sum}`: `ncard_neighborSet_compl_denseCoreGraph_le`, `sum_ncard_neighborSet_compl_denseCoreGraph_le`, `sum_choose_two_compl_denseCoreGraph_le`, `sum_ncard_mul_sub_one_le`, `sum_sq_ncard_lt`).
  - Lemma 1(ii) (`\label{lem:dense-core}`: `sq_div_72_lt_of_isInducedMatching_partition`, `sq_div_72_lt_card_parts_of_finpartition_isInducedMatching`).
- `Papers/arxiv_2607_05896/MainTheorem.lean`:
  - Dense-core restricted edge coloring (`denseCoreEmbedding`, `denseCoreColoring`, `edgeSet_labelGraph_denseCoreColoring_eq_preimage`, `activeDenseCoreColors`).
  - Claim 2 (`\label{c1}`: `two_lt_ncard_neighborSet_of_mem_denseCoreVerts`, `denseCore_adjacent_edges_ne_color`, `isMatchingSet_edgeSet_labelGraph_denseCoreColoring`) and Claim 3 (`\label{c2}`: `denseCore_disjoint_same_color_not_adj`).
  - Lemma 1(i) and combined Lemma 1 (`\label{lem:dense-core}`: `isInducedMatching_edgeSet_labelGraph_denseCoreColoring`, `dense_core_lemma`).
  - Active-color and strong anti-Ramsey lower bounds (`sq_div_72_lt_card_activeDenseCoreColors`, `sq_div_72_lt_card_palette_of_isRainbowCopyColoring`, `sq_div_72_lt_strongAntiRamseyNumber_of_ncard_compl_le`), floor/subtraction agreement (`floor_rpow_two_sub_le_choose_two`, `cast_choose_two_sub_floor_eq_int_floor`), and complement edge bound (`ncard_compl_edgeSet_le_rpow_three_div_two`).
  - Theorem 1 (`\label{thm:main}`: `sq_div_72_lt_maxAntiRamseyNumber_pathGraph_four_of_le`, `exists_sq_div_72_lt_maxAntiRamseyNumber_pathGraph_four`), positive resolution of Problem 1 for $\epsilon \ge 1/2$ (`hasQuadraticP4AntiRamseyBound_of_one_half_le`), and concrete non-complete $1089$-vertex witness at $\epsilon = 1/2$ (`exists_noncomplete_graph_denseCore_witness`).
- `Papers/arxiv_2607_05896.lean`: top-level module exporting the full formalization.
