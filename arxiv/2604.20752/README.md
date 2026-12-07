# Majority C-Coloring of Graphs (`arXiv:2604.20752`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

All line references below refer to the compiled portion (lines `1–1303`, ending at `\end{document}`) of `majority.tex` for Csilla Bujtás, Magda Dettlaff, Hanna Furmańczyk, and Aleksandra Laskowska, *"Majority C-coloring of graphs"* (`arXiv:2604.20752`).

---

### 1. Section 5.2 (`sec:tree`, lines 1052–1053): Preorder cut-edge reconstruction rule

#### Source location & statement

In Section 5.2 (`sec:tree`), after computing the dynamic-programming values $f(x)$, $g(x)$, and $h(x)$ bottom-up and ordering each vertex's non-leaf children $x_1, \dots, x_d$ so that $h(x_1) \ge h(x_2) \ge \cdots \ge h(x_d)$, lines `1051–1054` state the preorder selection rules for the cut subgraph $S$ as:
1. "If $x = v$ or $p(x)x \in S$ then $xx_i \in S$ if and only if $i \le \frac{1}{2}\deg_T(x)$."
2. "If $p(x)x \in S$ then $xx_i \in S$ if and only if $i \le \frac{1}{2}\deg_T(x) - 1$."

#### Note

Rule (1) duplicates the condition $p(x)x \in S$ from rule (2) rather than writing $p(x)x \notin S$, which simultaneously leaves the case $p(x)x \notin S$ unspecified for non-root vertices and gives conflicting specifications when $p(x)x \in S$ (allowing either $\lfloor \deg_T(x)/2 \rfloor$ or $\lfloor \deg_T(x)/2 \rfloor - 1$ child edges, so choosing the rule-(1) threshold when $p(x)x \in S$ exceeds the total cut-degree budget $\lfloor \deg_T(x)/2 \rfloor$ at $x$). In addition, when $x$ has fewer than $\lfloor \deg_T(x)/2 \rfloor$ non-leaf children, the cutoff index $i$ applies only up to $d$ (clamped by the non-leaf child count).

(As a minor related indexing note on lines `1038–1040` and `1044–1045`, the summation bounds $c = \lfloor (\deg_{T(x)}(x)+1)/2 \rfloor$ and $c' = \lfloor \deg_T(v)/2 \rfloor$ are bounded by $\min(d, c)$ and $\min(d, c')$ when $x$ or $v$ has adjacent leaves so that $d < c$ or $d < c'$.)

#### Formalized counterexamples (`CutAndTreeAlgorithm.lean`)

- [`erratum_line1052_path7_degree_violation`](Papers/arxiv_2604_20752/CutAndTreeAlgorithm.lean): Formalizing the literal rules (`DPTree.literalPaperPreorderEdges`, `literalPaperPreorderCut`) on the $7$-vertex path `pathGraph 7` rooted at vertex `3` (`isTree_pathGraph 6`), vertex `2` has parent edge `s(3, 2)` placed in $S$ and also cuts `s(2, 1)`, giving cut-degree $2 > 1 = \lfloor \deg(2)/2 \rfloor$ and violating `IsCutSLeSubgraph (pathGraph 7) s` for every `s`.
- [`erratum_line1052_path6_missed_cut`](Papers/arxiv_2604_20752/CutAndTreeAlgorithm.lean): On the $6$-vertex path `pathGraph 6` rooted at leaf `0` (`isTree_pathGraph 5`), the literal rule selects `∅`, yielding $1$ connected component instead of $\overline{\chi}_{\geqslant}(P_6) = 3$ (`¬ IsCutSubgraph` and `¬ IsCutSLeSubgraph`).

#### Amended statement (`CutAndTreeAlgorithm.lean`, `TreeCutDP.lean`)

Replacing $p(x)x \in S$ in rule (1) by $p(x)x \notin S$ (clamping the non-leaf child prefix at `d` and using the clamped `min d ...` thresholds in `treeCutF_eq_dp`, `treeCutG_eq_dp`, and `treeCutRoot_eq_dp`) yields `reconstructTreeCut` and `treeMajorityCColoring`, proven optimal and linear-time in [`linear_time_tree_algorithm`](Papers/arxiv_2604_20752/CutAndTreeAlgorithm.lean) (`treeRootVal_eq_majorityCChromaticNum`, `reconstructTreeCut_isCutSLeSubgraph`, `treeMajorityCColoring_isMax`, and `treeAlgorithmOps_le_linear`).

---

### 2. Section 7.2 (lines 1153–1154): Path edge-stability $es_{\overline{\chi}_{\geqslant}}(P_n)$

#### Source location & statement

In Section 7.2 (`\paragraph{$\mc$-edge-stabilty.}`), lines `1153–1154` state for the path $P_n$:
- Line `1153`: "If $n$ is odd, then $es_{\mc}(P_n)=1$, since deleting a single pendant edge decreases the value of $\mc(P_n)$."
- Line `1154`: "On the other hand, if $n$ is even, then the removal of any single edge does not change $\mc(P_n)$, and hence $es_{\mc}(P_n)=2$."

#### Note

1. **Odd $n$ (line 1153)**: For odd $n \ge 3$, deleting a pendant edge of $P_n$ decomposes $P_n$ into $P_1 \sqcup P_{n-1}$, so $\overline{\chi}_{\geqslant}(P_n - e) = \overline{\chi}_{\geqslant}(P_1) + \overline{\chi}_{\geqslant}(P_{n-1}) = 1 + \frac{n-1}{2} = \lfloor \frac{n}{2} \rfloor + 1 = \overline{\chi}_{\geqslant}(P_n) + 1$. Thus deleting a pendant edge **increases** $\overline{\chi}_{\geqslant}(P_n)$ by $1$ rather than decreasing it, although $es_{\overline{\chi}_{\geqslant}}(P_n) = 1$ remains true for all odd $n \ge 3$. For $n = 1$, $P_1$ has no edges at all.
2. **Even $n$ (line 1154)**: The value $es_{\overline{\chi}_{\geqslant}}(P_n) = 2$ holds for $n = 4$ (every single-edge deletion yields $P_1 \sqcup P_3$ or $P_2 \sqcup P_2$ with $\overline{\chi}_{\geqslant} = 2$, while deleting both pendant edges gives $P_1 \sqcup P_2 \sqcup P_1$ with $\overline{\chi}_{\geqslant} = 3$). However, it does not hold for $n = 2$ or for any even $n \ge 6$:
   - For $n = 2$, deleting the unique edge of $P_2 = K_2$ leaves $P_1 \sqcup P_1$, increasing $\overline{\chi}_{\geqslant}$ from $1$ to $2$ and giving $es_{\overline{\chi}_{\geqslant}}(P_2) = 1$.
   - For every even $n \ge 6$, deleting the third edge (connecting vertices $2$ and $3$ in `0`-indexed `Fin n`) decomposes $P_n$ into $P_3 \sqcup P_{n-3}$ with $n - 3 \ge 3$ odd, lowering $\overline{\chi}_{\geqslant}$ from $\frac{n}{2}$ to $1 + \frac{n-4}{2} = \frac{n}{2} - 1$ and giving $es_{\overline{\chi}_{\geqslant}}(P_n) = 1$.

#### Formalized counterexamples & exact classification (`SufficientAndCritical.lean`)

- [`edgeStabilityMC_pathGraph_one`](Papers/arxiv_2604_20752/SufficientAndCritical.lean): $es_{\overline{\chi}_{\geqslant}}(P_1) = 0$ ($P_1$ has no edges).
- [`majorityCChromaticNum_pathGraph_odd_delete_pendant`](Papers/arxiv_2604_20752/SufficientAndCritical.lean) and [`edgeStabilityMC_pathGraph_odd`](Papers/arxiv_2604_20752/SufficientAndCritical.lean): for odd $n \ge 3$, deleting the pendant edge `s(0, 1)` raises $\overline{\chi}_{\geqslant}$ from $\lfloor n/2 \rfloor$ to $\lfloor n/2 \rfloor + 1$, giving $es_{\overline{\chi}_{\geqslant}}(P_n) = 1$.
- [`edgeStabilityMC_pathGraph_two`](Papers/arxiv_2604_20752/SufficientAndCritical.lean): $es_{\overline{\chi}_{\geqslant}}(P_2) = 1$.
- [`edgeStabilityMC_pathGraph_four`](Papers/arxiv_2604_20752/SufficientAndCritical.lean): $es_{\overline{\chi}_{\geqslant}}(P_4) = 2$.
- [`majorityCChromaticNum_pathGraph_six_deleteEdge`](Papers/arxiv_2604_20752/SufficientAndCritical.lean), [`edgeStabilityMC_pathGraph_six`](Papers/arxiv_2604_20752/SufficientAndCritical.lean), [`edgeStabilityMC_pathGraph_even_ge_six`](Papers/arxiv_2604_20752/SufficientAndCritical.lean), and [`edgeStabilityMC_pathGraph_ge_five`](Papers/arxiv_2604_20752/SufficientAndCritical.lean): for every even $n \ge 6$ (explicitly verified at $P_6$ via edge `s(2, 3)`), deleting the third edge lowers $\overline{\chi}_{\geqslant}$ by $1$, yielding $es_{\overline{\chi}_{\geqslant}}(P_n) = 1$ (hence $es_{\overline{\chi}_{\geqslant}}(P_n) = 1$ for every $n \ge 5$).

## Source & Attribution

- **Title**: *Majority C-coloring of graphs*
- **Author(s)**: Csilla Bujtas, Magda Dettlaff, Hanna Furmanczyk, Aleksandra Laskowska
- **Copyright**: Copyright © 2026 Csilla Bujtas, Magda Dettlaff, Hanna Furmanczyk, Aleksandra Laskowska (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2604.20752 (`arXiv:2604.20752v1`); arXiv math.CO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This directory contains a complete Lean 4 formalization of Csilla Bujtás, Magda Dettlaff, Hanna Furmańczyk, and Aleksandra Laskowska, *"Majority C-coloring of graphs"* (`arXiv:2604.20752`, 2026-04-22; compiled portion lines `1–1303` of `majority.tex`, stopping at `\end{document}`).

- **Axioms and completeness**: Every formalizable definition, observation, proposition, theorem, corollary, sharpness family, complexity reduction, and tree dynamic-programming / preorder reconstruction theorem across Sections 1.1–7.2 is proved **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`). Section 7.1 (`applications`) consists of informal modeling commentary (urban service coordination and Schelling segregation) and contains no formal theorems.
- **Open conjecture status**: Conjecture `conj:criticality` (Section 7.2) is formalized as an explicit `Prop` predicate (`CriticalityConjecture` and per-graph `CriticalityConjectureAt`), with unconditional proofs for the two supporting families mentioned in the paper (`criticalityConjectureAt_subdividedStar_odd` for odd subdivided stars $S(S_n)$ and `criticalityConjectureAt_cycleGraph` for cycles $C_n$, $n \ge 3$).
- **NP-completeness**: Proposition `prop:NP-c` is proved unconditionally as `IsNPComplete` on `SimpleGraph.FinGraph` (`majorityCColorableFinGraphLanguage`) for every fixed $k \ge 2$ (`isNPComplete_majorityCColorableFinGraphLanguage`), reducing from `3-SAT` via `MNAE3-SAT` and adding isolated vertices, alongside polynomial-time decidability for $k \le 1$ (`inP_majorityCColorableFinGraphLanguage_le_one`).

## Source-to-Module Mapping

All paper definitions, lemmas, and theorems live in `namespace Papers.arxiv_2604_20752` and are re-exported by [`Papers/arxiv_2604_20752.lean`](Papers/arxiv_2604_20752/).

| Paper section / label | Mathematical content | Lean module | Key declarations |
|:--- |:--- |:--- |:--- |
| Sec. 1.1 & 2 (`def:cg`, `(1)`–`(2)`) | Majority $C$-coloring, $\overline{\chi}_{\geqslant}(G)$, satisfactory-partition equivalence | [`Basic.lean`](Papers/arxiv_2604_20752/Basic.lean) | `IsMajorityCColoring`, `IsMajorityCKColoring`, `majorityCChromaticNum`, `IsMaxMajorityCColoring`, `hasInternalPartition_iff_two_le_majorityCChromaticNum` |
| Sec. 2 (`obs:basic` (i)–(iv)) | Leaf color forcing, merging/spectrum, connected classes, component additivity | [`Basic.lean`](Papers/arxiv_2604_20752/Basic.lean) | `obs_basic_leaf`, `obs_basic_merge`, `obs_basic_spectrum`, `obs_basic_colorClass_connected`, `majorityCChromaticNum_sum`, `majorityCChromaticNum_eq_sum_components` |
| Sec. 2 (`obs:simple_graph_classes` (i)–(v)) | Exact values for $K_n$, $C_n$, $P_n$, $S_n$, $S(S_n)$, $W_n$, $K_{m,n}$ | [`BasicGraphClasses.lean`](Papers/arxiv_2604_20752/BasicGraphClasses.lean) | `majorityCChromaticNum_top`, `majorityCChromaticNum_cycleGraph`, `majorityCChromaticNum_pathGraph`, `majorityCChromaticNum_starGraph_gen`, `subdividedStar`, `majorityCChromaticNum_subdividedStar`, `majorityCChromaticNum_wheelGraph`, `majorityCChromaticNum_completeBipartiteGraph` |
| Sec. 2 (`prop:NP-c`) | $\mathrm{NP}$-completeness of deciding $\overline{\chi}_{\geqslant}(G) \ge k$ for fixed $k \ge 2$; $\mathrm{P}$ for $k \le 1$ | [`Complexity.lean`](Papers/arxiv_2604_20752/Complexity.lean) | `majorityCColorableFinGraphLanguage`, `majorityCColorableFinGraphLanguage_inNP`, `isNPHard_mnae3SATLanguage`, `isNPHard_majorityCColorableFinGraphLanguage`, `isNPComplete_majorityCColorableFinGraphLanguage`, `inP_majorityCColorableFinGraphLanguage_iff_eq` |
| Sec. 2.1 (`prop:upperboundDelta`, `col:upperbounddelta`) | General degree upper bounds in terms of $n$, $\Delta(G)$, and $\delta(G)$ | [`BoundsAndEdgeDeletion.lean`](Papers/arxiv_2604_20752/BoundsAndEdgeDeletion.lean) | `majorityCChromaticNum_le_maxDegree_minDegree`, `majorityCChromaticNum_le_maxDegree_minDegree_rat`, `majorityCChromaticNum_le_minDegree`, `majorityCChromaticNum_le_minDegree_rat` |
| Sec. 2.2 (`prop:G-e`) | Single-edge deletion bounds $\overline{\chi}_{\geqslant}(G) - 2 \le \overline{\chi}_{\geqslant}(G - e) \le \overline{\chi}_{\geqslant}(G) + 1$ | [`BoundsAndEdgeDeletion.lean`](Papers/arxiv_2604_20752/BoundsAndEdgeDeletion.lean) | `majorityCChromaticNum_deleteEdge_le`, `le_majorityCChromaticNum_deleteEdge` |
| Sec. 2.2 (`prop:G-e` lower sharpness, spanning subgraphs) | Sharpness family $\mathcal{H}$, Dutch windmill $D_{3,m}$ (`friendshipGraph`), spanning non-monotonicity | [`SharpnessAndSpanning.lean`](Papers/arxiv_2604_20752/SharpnessAndSpanning.lean) | `cyclePendantP5Graph`, `majorityCChromaticNum_cyclePendantP5Graph`, `majorityCChromaticNum_cyclePendantP5Graph_deleteEdge`, `majorityCChromaticNum_friendshipGraph`, `majorityCChromaticNum_windmillGraph`, `friendshipGraph_spanning_star_drop`, `cycle_spanning_complete_rise` |
| Sec. 2.2 (`prop:G-e` upper sharpness) | Sharpness family $\mathcal{F}$ (two bridged odd cycles $C_{2k+1}$) | [`FamilyFSharpness.lean`](Papers/arxiv_2604_20752/FamilyFSharpness.lean) | `doubleOddCycleBridgeGraph`, `majorityCChromaticNum_doubleOddCycleBridgeGraph_sharpness` |
| Sec. 3.1 (`thm:power-paths`, `claim:0`, `cor:Kn-e`, `prop:cycle-k`) | Distance powers $P_n^k$ and $C_n^k$, endpoint agreement, $K_n - e$ | [`PowerOfPathsAndCycles.lean`](Papers/arxiv_2604_20752/PowerOfPathsAndCycles.lean) | `pathGraph_graphPower_color_eq_succ`, `majorityCChromaticNum_pathGraph_graphPower`, `majorityCChromaticNum_top_deleteEdge`, `majorityCChromaticNum_cycleGraph_graphPower`, `majorityCChromaticNum_cycleGraph_graphPower_of_ge` |
| Sec. 3.2 (Petersen, `prop:cubic`, $\mathcal{G}$, Corollary) | Petersen graph ($\overline{\chi}_{\geqslant}(P) = 2$), cubic diamond bound, $(\mathrm{claw}, K_4)$-free equality, diamond-ring family $\mathcal{G}$ | [`CubicGraphs.lean`](Papers/arxiv_2604_20752/CubicGraphs.lean) | `majorityCChromaticNum_petersenGraph`, `diamondCount`, `three_mul_majorityCChromaticNum_le_card_sub_diamondCount`, `majorityCChromaticNum_of_cubic_clawFree_cliqueFree`, `diamondRingGraph`, `majorityCChromaticNum_diamondRingGraph`, `exists_connected_cubic_majorityCChromaticNum_eq` |
| Sec. 4.1 (`thm:M(n,2)`, `thm:M(n,k)`, `prop:m(n,k)`) | Maximum and minimum edge counts $M(n, 1)$, $M(n, 2)$, $M(n, k)$, $m(n, k)$ | [`ExtremalAndChromatic.lean`](Papers/arxiv_2604_20752/ExtremalAndChromatic.lean) | `edgeCountsWithMC`, `isGreatest_edgeCountsWithMC_one`, `isGreatest_edgeCountsWithMC_two`, `maxEdgesWithMCFormula`, `isGreatest_edgeCountsWithMC`, `isLeast_edgeCountsWithMC` |
| Sec. 4.2 (`prop:chi-mc`, `thm:chi-mc-n`) | Independence of $(\chi(G), \overline{\chi}_{\geqslant}(G))$ and sharp bound $\chi(G) + \overline{\chi}_{\geqslant}(G) \le n + 1$ | [`ExtremalAndChromatic.lean`](Papers/arxiv_2604_20752/ExtremalAndChromatic.lean) | `exists_chromaticNumber_and_majorityCChromaticNum_eq`, `exists_majorityCChromaticNum_sub_chromaticNumber_eq`, `chromaticNumber_add_majorityCChromaticNum_le`, `chromaticNumber_add_majorityCChromaticNum_sharpness` |
| Sec. 5.1 (`def:cut`, `prop:cutdeg`) | Cut-$s$ and cut-$(s, \leqslant)$ subgraphs and equivalence with $\overline{\chi}_{\geqslant}(G) \ge s$ | [`CutSubgraphs.lean`](Papers/arxiv_2604_20752/CutSubgraphs.lean) | `cutEdgeSubgraph`, `IsCutSubgraph`, `IsCutSLeSubgraph`, `le_majorityCChromaticNum_iff_exists_isCutSLeSubgraph`, `majorityCChromaticNum_eq_sSup_isCutSLeSubgraph` |
| Sec. 5.2 (`sec:tree`, postorder DP semantics) | Semantic tree DP states $f(x)$, $g(x)$, $h(x) \in \{0, 1\}$, root value, and recurrences | [`TreeCutDP.lean`](Papers/arxiv_2604_20752/TreeCutDP.lean) | `IsSubtreeFCut`, `IsSubtreeGCut`, `treeCutF`, `treeCutG`, `treeCutH`, `treeCutRoot`, `treeCutRoot_eq_majorityCChromaticNum`, `treeCutH_eq_zero_or_one`, `treeCutF_eq_dp`, `treeCutG_eq_dp`, `treeCutRoot_eq_dp` |
| Sec. 5.2 (`sec:tree`, linear-time algorithm) | Linear-time computable postorder DP, repaired preorder cut/coloring reconstruction, work bound | [`CutAndTreeAlgorithm.lean`](Papers/arxiv_2604_20752/CutAndTreeAlgorithm.lean) | `DPTree`, `buildDPTree`, `treeRootVal`, `reconstructTreeCut`, `treeMajorityCColoring`, `linear_time_tree_algorithm`, `erratum_line1052_path7_degree_violation`, `erratum_line1052_path6_missed_cut` |
| Sec. 6 (`thm:partitionable` / `thm:girth`, `cor:4reg`) | Sufficient conditions for $\overline{\chi}_{\geqslant}(G) \ge 2$ via $\omega(G)$ or girth $g(G)$ | [`SufficientAndCritical.lean`](Papers/arxiv_2604_20752/SufficientAndCritical.lean) | `two_le_majorityCChromaticNum_of_cliqueNum`, `two_le_majorityCChromaticNum_of_girth`, `two_le_majorityCChromaticNum_of_egirth`, `two_le_majorityCChromaticNum_of_four_regular_girth`, `two_le_majorityCChromaticNum_of_four_regular_egirth` |
| Sec. 7.2 (`prop:critical`, `conj:criticality`) | Edge-stability $es_{\overline{\chi}_{\geqslant}}(G)$, path evaluations, edge-criticality, `conj:criticality` | [`SufficientAndCritical.lean`](Papers/arxiv_2604_20752/SufficientAndCritical.lean) | `edgeStabilityMC`, `edgeStabilityMC_pathGraph_one`, `edgeStabilityMC_pathGraph_two`, `majorityCChromaticNum_pathGraph_odd_delete_pendant`, `edgeStabilityMC_pathGraph_odd`, `edgeStabilityMC_pathGraph_four`, `edgeStabilityMC_pathGraph_six`, `edgeStabilityMC_pathGraph_even_ge_six`, `IsMCEdgeCritical`, `isMCEdgeCritical_subdividedStar_odd`, `not_isMCEdgeCritical_subdividedStar_even`, `exists_deleteEdge_ge_majorityCChromaticNum`, `CriticalityConjectureAt`, `CriticalityConjecture`, `criticalityConjectureAt_subdividedStar_odd`, `criticalityConjectureAt_cycleGraph` |
