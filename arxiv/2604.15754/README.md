# Urban Transit Network Design Using Spanning Tree (`arXiv:2604.15754`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical optimization models, graph-theoretic spanning-tree swap
theorems, objective decompositions, Tabu Search invariants, and greedy link-addition relaxations of:

> Satoshi Suguira, Kam-Fung Cheung, Michael G. H. Bell, Hitomi Nakanishi, Fumitaka Kurauchi,
> Supun Perera, and Yogi Vidyattama, *"Urban transit network design using spanning tree: A case
> study of Canberra transit network"*, `arXiv:2604.15754` (`math.OC`, 2026).

## Formalization Notes

Source paper: Satoshi Suguira, Kam-Fung Cheung, Michael G. H. Bell, Hitomi Nakanishi, Fumitaka
Kurauchi, Supun Perera, and Yogi Vidyattama, *"Urban transit network design using spanning tree:
A case study of Canberra transit network"*, `arXiv:2604.15754` (`math.OC`, 2026),
https://arxiv.org/abs/2604.15754.

While formalizing `spt_tabu_search.tex` in Lean 4, five mathematical statement discrepancies in the
compiled source were identified, documented with explicit genuine-carrier counterexamples, and
formalized in their intended sharp mathematical form:

1. **Connectedness hypothesis in Lemma 2 (`\label{lem:subgraph_of_tree_is_tree}`,
   `spt_tabu_search.tex` lines 314–320)**
   - *Source statement*: "Any subgraph of a spanning tree is a tree." The accompanying edge-addition
     counting proof (`|\dot{E}| = |\dot{V}| - 1`) implicitly assumes that the subgraph is connected.
   - *Discrepancy*: Every subgraph of a tree is acyclic (`subgraph_of_isTree_isAcyclic`), whereas a
     disconnected subgraph (such as the spanning edgeless subgraph of `pathGraph 3`) is not a tree.
   - *Lean formalization (`Papers/arxiv_2604_15754/TreeSwap.lean`)*:
     - Counterexample: `disconnected_subgraph_not_isTree_counterexample` exhibits a spanning
       subgraph of `pathGraph 3` that is not a tree.
     - Amended statements: `connected_subgraph_isSubtree_of_isTree`,
       `card_edgeFinset_connected_subgraph_of_isTree`, and `connected_induce_isTree_of_isTree`
       (which directly applies to the two bridge-cut components `${}^1 T_{-a}$` and `${}^2 T_{-a}$`
       used in Lemmas 3–4 and Proposition 1).

2. **Intra-subnetwork factor of `2` in Equation (15) (`\label{eq:objective_function_rewritten}`,
   `spt_tabu_search.tex` lines 396–400)**
   - *Source statement*: Rewrites $Z(a, b \mid {}_n T) = \boldsymbol{c}({}_n T_{-a}^{+b})^T \boldsymbol{d}$
     with intra-component sums
     $\sum_{i, j \in N({}_n^1 T_{-a}),\, i \neq j} c_{(ij)}(d_{(ij)} + d_{(ji)})$ and
     $\sum_{i, j \in N({}_n^2 T_{-a}),\, i \neq j} c_{(ij)}(d_{(ij)} + d_{(ji)})$.
   - *Discrepancy*: Summing $c_{(ij)}(d_{(ij)} + d_{(ji)})$ over all ordered pairs $i \neq j$ inside
     each subnetwork counts every unordered pair $\{i, j\}$ twice, exceeding $Z({}_n T_{-a}^{+b})$
     by a factor of `2` on the intra-subnetwork terms (while leaving the crossing-cut comparison
     between candidate links $b$ for a fixed deleted link $a$ unaffected).
   - *Lean formalization (`Papers/arxiv_2604_15754/SwapObjective.lean`)*:
     - Counterexample: `eq15_intra_double_count_counterexample` evaluates `eq15LiteralPassengerKm`
       against `passengerKmObj` on `pathGraph 3` (`eq15Literal = passengerKmObj + 2`).
     - Amended statements: `passengerKmObj_swapEdgeGraph_eq`,
       `passengerKmObj_swapEdgeGraph_eq_asymmetric`, and
       `passengerKmObj_swapEdgeGraph_le_iff_crossing_le`.

3. **Unique active path in Equations (3) and (5) (`\label{eq:tnd_sta_distance}`, `spt_tabu_search.tex` lines 241–243)**
   - *Source statement*: Defines $c_w = \sum_{(ij)\in E}\sum_{p\in \mathcal{P}_w} b_{wp} q_{(ij)p} t_{(ij)}$
     and asserts the identity $\sum_{w\in W}\sum_{p\in \mathcal{P}_w} c_w b_{wp} h_p = \sum_{(ij)\in E} t_{(ij)} x_{(ij)}$.
   - *Discrepancy*: On a spanning tree each OD pair $w$ has a single simple path ($|\mathcal{P}_w| = 1$),
     where the identity holds (`travel_budget_eq_tndStaObj_of_unique_path`). When an OD pair has two
     or more active paths ($b_{wp} = 1, h_p > 0$), $c_w$ sums the lengths of all paths in
     $\mathcal{P}_w$ rather than weighting each path by $h_p / d_w$, causing the left-hand side of
     Equation (5) to exceed $\sum_{(ij)\in E} t_{(ij)} x_{(ij)}$.
   - *Lean formalization (`Papers/arxiv_2604_15754/ModelFormulation.lean`)*:
     - Counterexample: `not_budget_eq_of_multi_path` (`4 ≠ 2` on `Fin 3`).
     - Amended identity and feasibility witness: `travel_budget_eq_tndStaObj_of_unique_path` and
       `exists_tndStaFeasible_fin3`.

4. **Unordered vs. ordered edge indexing in Equations (6)–(7) (`\label{eq:tnd_sta_num_links}`, `spt_tabu_search.tex` lines 227, 244–245)**
   - *Source statement*: Table 1 introduces $\boldsymbol{y} \in \{0, 1\}^{|N|^2}$ and Equations
     (6)–(7) write $\sum_{i,j \in N} y_{(ij)} \le |N| - 1$ and $\sum_{i,j \in V} y_{(ij)} \le |V| - 1$.
   - *Discrepancy*: For an undirected spanning tree where symmetric direct service sets
     $y_{(ij)} = y_{(ji)} = 1$, summing over all ordered pairs $(i, j)$ yields $2(|N| - 1) > |N| - 1$
     for $|N| \ge 2$. Indexing links by unordered pairs `Sym2 V` (equivalently $\{i < j\}$) restores
     the standard subtour-elimination characterization of forests and spanning trees.
   - *Lean formalization (`Papers/arxiv_2604_15754/ModelFormulation.lean`)*:
     - Counterexample: `ordered_subtour_double_count_counterexample` on `pathGraph 2` (`2 > 1`).
     - Repaired characterizations: `subtour_elimination_iff_isAcyclic` and
       `subtour_elimination_and_card_iff_isTree`.

5. **Sign convention in Equation (17) (`\label{eq:maximum_demand_spanning_tree}`,
   `spt_tabu_search.tex` lines 534–537)**
   - *Source statement*: States the Maximum Demand Spanning Tree (MDST) problem as
     $\max_{\boldsymbol{y}} \sum_{i,j \in N,\, i \neq j} -d_{(ij)} y_{(ij)}$ for non-negative
     demands $d_{(ij)} \in \mathbb{R}^+$.
   - *Discrepancy*: Maximizing $\sum -d_{(ij)} y_{(ij)}$ minimizes $\sum d_{(ij)} y_{(ij)}$,
     selecting a minimum-demand spanning tree rather than a maximum-demand spanning tree; Kruskal's
     MDST formulation corresponds to $\max \sum d_e y_e$ (equivalently $\min \sum (-d_e) y_e$).
   - *Lean formalization (`Papers/arxiv_2604_15754/ModelFormulation.lean`)*:
     - Counterexample: `mdst_eq17_sign_typo_counterexample` on $K_3$ with edge demands $(1, 2, 4)$.
     - Repaired optimality theorem: `mdst_kruskal_optimal` proves Kruskal optimality for
       $\max \sum_{e \in T} d_e$ (equivalently $\min \sum_{e \in T} (-d_e)$).

## Source & Attribution

- **Title**: *Urban transit network design using spanning tree: A case study of Canberra transit network*
- **Author(s)**: Satoshi Suguira, Kam-Fung Cheung, Michael G. H. Bell, Hitomi Nakanishi, Fumitaka Kurauchi, Supun Perera, Yogi Vidyattama
- **Copyright**: Copyright © 2026 Satoshi Suguira, Kam-Fung Cheung, Michael G. H. Bell, Hitomi Nakanishi, Fumitaka Kurauchi, Supun Perera, Yogi Vidyattama (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2604.15754 (`arXiv:2604.15754v1`); arXiv math.OC (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All mathematical theorems, lemmas, propositions, definitions, and algorithmic invariants in
`Papers/arxiv_2604_15754/` are formalized inside `namespace Papers.arxiv_2604_15754` on canonical
`SimpleGraph`, `SimpleGraph.IsTree`, `SimpleGraph.SpanningTree`, `SimpleGraph.IsSpanningTree`,
`SimpleGraph.kruskalFinset`, and `SimpleGraph.weightedDist` carriers, proved under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero custom axioms, zero `megatheorem`
imports, and zero unproved conjecture hypotheses.

Empirical smart-card bus trip aggregations (1,207,494 Canberra ACTION tap-on/tap-off records across
111 suburbs), MATLAB wall-clock runtime comparisons (Table 3, Figures 2–3), geographic Canberra map
overlays (Figures 4–7), and empirical convergence plots (Figures 8–9) in Section 3 are empirical
case-study evaluations rather than mathematical theorems; their underlying mathematical definitions
(MST Eq. 16, MDST Eq. 17, detour ratios $c_{(ij)} / t_{(ij)}$ and cumulative demand / OD-pair
distributions, greedy link-addition Eq. 18, and the unconstrained lower bound $\mathbf{td}$) are
all formalized and proved in full generality.

## Module Map

- **`Papers/arxiv_2604_15754.lean`**: Top-level umbrella re-exporting all five modules.
- **`Papers/arxiv_2604_15754/ModelFormulation.lean`** (Section 2.1, Eq. 1–11; Section 3.2, Eq. 16–17):
  - TND-STA mixed-integer formulation (`tndStaObj`, `TndStaFeasible`), redundant link-flow
    nonnegativity (`link_flow_nonneg_of_tndStaFeasible`), and unique-path travel budget equivalence
    (`travel_budget_eq_tndStaObj_of_unique_path`, `exists_tndStaFeasible_fin3`).
  - Exact equivalence between subtour-elimination constraints (`eq:tnd_sta_num_links`,
    `eq:tnd_sta_no_cycles`) and acyclicity / spanning trees (`subtour_elimination_iff_isAcyclic`,
    `subtour_elimination_and_card_iff_isTree`, `spanningTree_subtour_elimination`).
  - Bell's passenger-utility log-sum-exp objective (`bellLogSumExp`, `bellEntropyObj`), exact
    proportionality on trees (`bellEntropyObj_eq_neg_mul_tndStaObj_of_unique_path`), and
    zero-temperature convergence as $\lambda \to \infty$ (`tendsto_neg_div_bellEntropyObj_atTop`).
  - Kruskal optimality for MST (`mst_kruskal_optimal`) and MDST (`mdst_kruskal_optimal`).
- **`Papers/arxiv_2604_15754/TreeSwap.lean`** (Section 2.2, Lemmas 1–5, Proposition 1, Eq. 12–13):
  - Bridge-cut vertex and edge partition upon deleting a tree link (`tree_deleteEdge_not_connected`,
    `tree_deleteEdge_partition`, `equivBool_connectedComponent_deleteEdge`,
    `card_connectedComponent_deleteEdge_eq_two`).
  - Acyclicity of arbitrary tree subgraphs and tree structure of connected subgraphs
    (`subgraph_of_isTree_isAcyclic`, `connected_subgraph_isSubtree_of_isTree`,
    `card_edgeFinset_connected_subgraph_of_isTree`, `connected_induce_isTree_of_isTree`).
  - Tree preservation under edge swapping (`swapEdgeGraph`, `isTree_swapEdgeGraph`,
    `swapSpanningTree`, `isSpanningTree_swap_finset`, `swapping_procedure_prop`).
  - Candidate reconnecting link counts and sharp $\lfloor n/2 \rfloor \lceil n/2 \rceil$ quadratic
    maximum (`choose_one_mul_choose_one_le_floor_ceil`, `choose_one_mul_choose_one_eq_iff`,
    `card_cut_pairs_eq`, `card_cut_pairs_le_max`, `totalSwapPairsCount_le`).
- **`Papers/arxiv_2604_15754/SwapObjective.lean`** (Section 2.3, Eq. 14–15; Section 4 lower bound):
  - Expected passenger-kilometers `passengerKmObj`, edge-addition monotonicity
    (`passengerKmObj_le_of_le`), and direct demand-distance lower bound `tdLowerBound` under
    triangle-inequality link distances (`tdLowerBound_le_passengerKmObj`,
    `passengerKmObj_top_eq_tdLowerBound`).
  - Invariance of intra-subnetwork unique paths and weighted distances
    (`weightedDist_swapEdgeGraph_of_mem_left`, `weightedDist_swapEdgeGraph_of_mem_right`,
    `weightedDist_induce_bridgeReachSet_left`) and crossing-cut shortest-path decomposition
    (`weightedDist_swapEdgeGraph_of_mem_cross`).
  - Exact decomposition of $Z(a, b \mid T)$ into intra-subnetwork and crossing terms for both
    symmetric and asymmetric link distances (`passengerKmObj_swapEdgeGraph_eq`,
    `passengerKmObj_swapEdgeGraph_eq_asymmetric`) and crossing-term equivalence for candidate link
    selection (`passengerKmObj_swapEdgeGraph_le_iff_crossing_le`).
- **`Papers/arxiv_2604_15754/TabuAndGreedy.lean`** (Sections 2.4–2.5, Algorithm 1; Section 4, Eq. 18):
  - Chronological FIFO tabu queue (`tabuEnqueue`, `tabuEnqueue_length_le`,
    `tabuEnqueue_evicts_oldest`, `tabuCapDefault_le_half`).
  - Link Swapping with Tabu Search (`SwapStep`, `TabuIterate`, `initTabuFromKruskal`, `tabuStep`,
    `tabuRun`), invariant preservation (`tabuStep_invariant`, `tabuRun_invariant`), global
    aspiration (`tabuStep_aspiration`), non-improving non-tabu transitions
    (`tabuStep_non_improving_selects_nonTabu`), and antitone incumbent objective values
    (`tabuRun_bestObj_antitone`).
  - Sequential greedy link-addition relaxation (`greedyAddStep`, `greedyAddChain`), subgraph
    monotonicity and connectivity, exact edge-count progression (`greedyAddChain_ncard_edgeSet`),
    one-step `argmin` optimality (`greedyAddChain_one_step_optimal`), antitone passenger-kilometers
    (`passengerKmObj_greedyAddChain_antitone`), and `tdLowerBound` bounds.
- **`Papers/arxiv_2604_15754/NetworkExamples.lean`** (Section 1 Cayley's formula, Section 3.2 detour
  distributions, and end-to-end `Fin 4` instantiation):
  - Cayley's formula `Fintype.card (⊤ : SimpleGraph V).SpanningTree = (Fintype.card V) ^ (Fintype.card V - 2)`
    proved via Kirchhoff's Matrix-Tree Theorem (`card_spanningTree_top_eq_cayley`,
    `card_spanningTree_le_cayley`).
  - Detour ratio `detourRatio` and cumulative demand / OD-pair distributions (`cumDemandByDetour`,
    `cumOdPairsByDetour`, `cumDemandByDetour_greedyAddChain_monotone`).
  - Joint `Fin 4` transit network theorem (`fin4_star_strictly_beats_path_and_tabu_greedy_witness`)
    demonstrating MST (`100`) vs. hub-connected MPKST (`82`), aspiration-driven Tabu Search
    improvement (`100 → 82`), and strictly improving greedy link addition (`≤ 70`, bounded below by
    `tdLowerBound = 62`).

See `## Formalization Notes` for formalization notes on five statement discrepancies in the source
preprint together with their compiling counterexamples and amended formulations.
