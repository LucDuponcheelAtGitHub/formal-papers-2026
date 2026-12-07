# Optimal Transport on Graphs and Stochastically Evolving Trees

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The following two statement discrepancies in `arXiv:2608.14839v1`
(`version_05.tex`) were identified during formalization, verified
with machine-checked finite-graph counterexamples in [Counterexamples.lean](Papers/arxiv_2608_14839/Counterexamples.lean),
and paired with sharp repaired theorems in [StateGraph.lean](Papers/arxiv_2608_14839/StateGraph.lean),
[EdgeLifting.lean](Papers/arxiv_2608_14839/EdgeLifting.lean), [SteepestDescent.lean](Papers/arxiv_2608_14839/SteepestDescent.lean), and
[OllivierRicci.lean](Papers/arxiv_2608_14839/OllivierRicci.lean).

All other main results of `arXiv:2608.14839v1` — including Proposition 1.1 / 2.6,
Proposition 1.2 / 3.1, Theorem 1.3 / 3.3, Lemma 4.1, **Theorem 1.5**, **Theorem 4.2**,
**Theorem 4.3**, Lemma 5.3, and the Section 6 local-tree, LCM-gap, cycle-exchange, and median
theorems — hold unconditionally as stated in the paper.

---

### 1. Edge-Lifting from the Tree Polytope to the State Graph (Lemma 3.2)

- **Source location**: Section 3, Lemma 3.2 (lines 677–713 of `version_05.tex` in
  `arXiv:2608.14839v1`).
- **Statement discrepancy**: Lemma 3.2 states that if $\{K_1, K_2\}$ is an edge ($1$-face) of the
  tree polytope $\mathcal{K}(\mu, \nu)$ and $T \in \mathcal{T}(G)$ satisfies $\mathsf{k}[T] = K_1$,
  then there exists a spanning tree $T' \in \mathcal{T}(G)$ with $\mathsf{k}[T'] = K_2$ that is
  directly adjacent to $T$ in the state graph $\mathbb{T}(G)$. Two phenomena obstruct this claim as
  stated:
  1. *Opposing $2$-cycles on general polytope $1$-faces*: In line 690, the proof argues that if the
     undirected support union $F = F_1 \cup F_2$ contains two distinct simple cycles, then
     $\dim\ker(B_{F^+}) \ge 2$ on the positive dart support $F^+$ of
     $\overline{K} = \frac{1}{2}(K_1 + K_2)$. However, when $K_1$ and $K_2$ send positive flow in
     opposite orientations $(x, y)$ and $(y, x)$ of the same undirected edge $\{x, y\}$, the
     opposing $2$-cycle $\{(x, y), (y, x)\} \subseteq F^+$ already spans the $1$-dimensional kernel
     of $B_{F^+}$ while $F_1 \cup F_2$ forms a $\Theta$-graph with two undirected cycles; in that
     case, the fibers $\mathsf{k}^{-1}[K_1]$ and $\mathsf{k}^{-1}[K_2]$ need not contain any
     adjacent pair of spanning trees in $\mathbb{T}(G)$ at all.
  2. *Neutral fiber traversal from an arbitrary representative $T \in \mathsf{k}^{-1}[K_1]$*: Even
     when $K_1 + K_2$ contains no opposing $2$-cycles or directed cycles, a fixed tree
     $T \in \mathsf{k}^{-1}[K_1]$ can omit two or more edges of $F_2 \setminus F_1$ along the
     unique cycle of $F_1 \cup F_2$ and therefore have no direct neighbor in
     $\mathsf{k}^{-1}[K_2]$; instead, one first walks inside the constant-flow fiber
     $\mathsf{k}^{-1}[K_1]$ to a tree $S_1 \in \mathsf{k}^{-1}[K_1]$ adjacent in $\mathbb{T}(G)$ to
     some $S_2 \in \mathsf{k}^{-1}[K_2]$.

  *Why Theorems 1.3, 3.3, 1.5, 4.2, and 4.3 remain unconditionally valid*: Along the optimal face
  $\mathcal{K}_\star$, optimal flows have no opposing $2$-cycles or directed cycles, and fibers are
  connected in $\mathbb{T}(G)$ (Theorem 3.3). For suboptimal trees (Theorems 1.5, 4.2, and 4.3),
  linear edge descent on the truncated feasible-flow polytope
  $\mathcal{P} = \{J \ge 0 \mid B J = \mu - \nu,\; \mathbf{1}^\top J \le |V|\}$ — inside which
  every $K \in \mathcal{K}(\mu, \nu)$ has strict slack $\mathbf{1}^\top K \le |V| - 1 < |V|$ —
  unconditionally produces an improving adjacent vertex $K_1 \in \mathcal{K}(\mu, \nu)$ such that
  $K_0 + K_1$ is free of opposing $2$-cycles and directed cycles
  (`Papers.arxiv_2608_14839.exists_cycleFree_isAdjacentVertex_lt_sum_flowPolytope`). Walking
  along the constant-cost fiber $\mathsf{k}^{-1}[K_0]$ and then taking the single cost-reducing
  edge $S_1 \sim S_2$ exits any putative suboptimal basin $X$ at level $\le c$, contradicting
  $f > c$ on $\partial X$.
- **Counterexample** (`Papers.arxiv_2608_14839.counterexample_adjacency_in_K` in
  [Counterexamples.lean](Papers/arxiv_2608_14839/Counterexamples.lean)): Let $G = D_4$ be the $4$-vertex diamond graph on
  `Fin 4` ($K_4$ minus $\{0, 3\}$) with probability distributions $\mu = (1/2, 0, 0, 1/2)$ and
  $\nu = (0, 1/2, 1/2, 0)$. The spanning trees $T_3 = \{\{0, 2\}, \{1, 2\}, \{2, 3\}\}$ and
  $T_4 = \{\{0, 1\}, \{1, 2\}, \{1, 3\}\}$ have canonical flows $K_3 = \mathsf{k}[T_3]$ and
  $K_4 = \mathsf{k}[T_4]$ spanning a $1$-face of $\mathcal{K}(D_4, \mu, \nu)$ (cut out by
  $K(2, 1) + K(1, 2) = 1/2$), with singleton fibers $\mathsf{k}^{-1}[K_3] = \{T_3\}$ and
  $\mathsf{k}^{-1}[K_4] = \{T_4\}$ satisfying $|T_3 \cap T_4| = 1 < 2$, so no tree in
  $\mathsf{k}^{-1}[K_4]$ is adjacent to $T_3$ in $\mathbb{T}(D_4)$.
- **Repaired statements** ([StateGraph.lean](Papers/arxiv_2608_14839/StateGraph.lean) and
  [EdgeLifting.lean](Papers/arxiv_2608_14839/EdgeLifting.lean)):
  - `Papers.arxiv_2608_14839.exists_stateGraph_adj_of_isAdjacentVertex`: For any $1$-face
    $\{K_1, K_2\}$ of $\mathcal{K}(\mu, \nu)$ whose sum $K_1 + K_2$ contains no opposing $2$-cycles
    and no positive directed cycles, there exist spanning trees $S_1 \in \mathsf{k}^{-1}[K_1]$ and
    $S_2 \in \mathsf{k}^{-1}[K_2]$ with $S_1 \sim S_2$ in $\mathbb{T}(G)$.
  - `Papers.arxiv_2608_14839.exists_fiber_walk_then_adj_of_isAdjacentVertex` (together with
    `Papers.arxiv_2608_14839.exists_walk_stateGraph_induce_treesContaining`): Under the same
    cycle-free condition on $K_1 + K_2$, for every $T \in \mathsf{k}^{-1}[K_1]$ there exist
    $S_1 \in \mathsf{k}^{-1}[K_1]$, $S_2 \in \mathsf{k}^{-1}[K_2]$ with $S_1 \sim S_2$ in
    $\mathbb{T}(G)$, and a walk from $T$ to $S_1$ inside $\mathsf{k}^{-1}[K_1]$ of length
    $|T \setminus S_1| \le |V| - 1$.

---

### 2. Strict Every-Step Steepest Descent vs. Plateau-Plus-Descent Walks (Lemma 5.1, Theorem 5.2, Theorem 1.6, and Section 6)

- **Source location**: Section 1 (Theorem 1.6, lines 510–512), Section 5 (Lemma 5.1 and
  Theorem 5.2, lines 840–884), and the strict-every-step descent phrasing in Section 6
  (lines 949–1000) of `version_05.tex` in `arXiv:2608.14839v1`.
- **Statement discrepancy**: Lemma 5.1 states that every suboptimal spanning tree $T$ with
  $\mathcal{W}_T(\mu, \nu) > \mathcal{W}(\mu, \nu)$ admits a direct neighbor $T' \sim T$ in
  $\mathbb{T}(G)$ with strictly smaller cost $\mathcal{W}_{T'}(\mu, \nu) < \mathcal{W}_T(\mu, \nu)$,
  and Theorems 1.6 and 5.2 (as well as Section 6) conclude that from any initial tree $T_0$ there
  exists a walk in $\mathbb{T}(G)$ whose transport cost strictly decreases at every single step.
  Because Lemma 5.1 invokes Lemma 3.2 at $T$, reaching a tree $S_1 \in \mathsf{k}^{-1}[\mathsf{k}[T]]$
  adjacent to a lower-cost fiber can require up to $|V| - 1$ constant-cost edge exchanges inside
  $\mathsf{k}^{-1}[\mathsf{k}[T]]$; thus a suboptimal tree $T_0$ can have
  $\mathcal{W}_S(\mu, \nu) \ge \mathcal{W}_{T_0}(\mu, \nu)$ for every immediate neighbor
  $S \sim T_0$.
- **Counterexample** (`Papers.arxiv_2608_14839.counterexample_descent_step_and_empirical` in
  [Counterexamples.lean](Papers/arxiv_2608_14839/Counterexamples.lean)): Let $G_5$ be the $5$-vertex graph on `Fin 5`
  formed by the $5$-cycle `0 - 1 - 2 - 3 - 4 - 0` plus the chord $\{1, 4\}$, with Dirac measures
  $\mu = \delta_0$ and $\nu = \delta_3$ ($\mu - \nu \in \mathbb{Z}^5$, so $\delta = 1$). The
  spanning tree $T_0 = \{\{0, 1\}, \{1, 2\}, \{2, 3\}, \{1, 4\}\}$ has cost
  $\mathcal{W}_{T_0}(\delta_0, \delta_3) = 3 > 2 = \mathcal{W}_{G_5}(\delta_0, \delta_3)$
  (attained on $T_\star = \{\{0, 4\}, \{4, 3\}, \{1, 2\}, \{2, 3\}\}$), yet every neighbor
  $S \sim T_0$ in $\mathbb{T}(G_5)$ satisfies $\mathcal{W}_S(\delta_0, \delta_3) \ge 3$. Hence no
  strictly cost-decreasing walk (`IsStrictDescentWalk`) from $T_0$ in $\mathbb{T}(G_5)$ can reach
  $\mathcal{W}_{G_5}(\delta_0, \delta_3)$.
- **Repaired unconditional statements** ([SteepestDescent.lean](Papers/arxiv_2608_14839/SteepestDescent.lean) and
  [OllivierRicci.lean](Papers/arxiv_2608_14839/OllivierRicci.lean)):
  - `Papers.arxiv_2608_14839.exists_plateau_descent_step`: Unconditionally, for any suboptimal
    spanning tree $T$, there exist $S_1, S_2 \in \mathcal{T}(G)$ and a constant-cost walk $w$ in
    $\mathbb{T}(G)$ from $T$ to $S_1$ of length at most $|V| - 1$ followed by a single edge
    exchange $S_1 \sim S_2$ with $\mathcal{W}_{S_2}(\mu, \nu) < \mathcal{W}_T(\mu, \nu)$.
  - `Papers.arxiv_2608_14839.exists_monotone_descent_walk_convergence` and
    `Papers.arxiv_2608_14839.exists_monotone_descent_walk_discrete`: Unconditionally, from any
    initial spanning tree $T$, there exists a monotone non-increasing walk $p$
    (`IsMonotoneDescentWalk`) in $\mathbb{T}(G)$ reaching $\mathcal{W}_G(\mu, \nu)$ in $k$ strict
    descent moves and total walk length $p.\mathrm{length} \le |V| \cdot k$, with
    $k \le (|V| - 1)/\delta(\mu, \nu)$ in general and $k \le (|V| - 1)/\alpha$ whenever
    $\mu - \nu \in \alpha\mathbb{Z}^V$ ($\alpha > 0$).
  - `Papers.arxiv_2608_14839.exists_ollivierRicci_descent_walk_bound`: Unconditionally, across
    any edge $\{x, y\} \in E$, starting from a local spanning tree $T_0 \supseteq H_{xy}$
    ($\mathcal{W}_{T_0}(m_x, m_y) \le 3$), there exists a monotone non-increasing walk $p$ in
    $\mathbb{T}(G)$ computing $\kappa_G(x, y) = 1 - \mathcal{W}_{T_m}(m_x, m_y)$ in
    $k \le 3\,\mathrm{lcm}(\deg x, \deg y) \le 3\Delta^2$ strict descent moves and total walk
    length $p.\mathrm{length} \le |V| \cdot k$.

## Source & Attribution

- **Title**: *Optimal Transport on Graphs and Stochastically Evolving Trees*
- **Author(s)**: Fan Chung, Sawyer Jack Robertson
- **Copyright**: Copyright © 2026 Fan Chung, Sawyer Jack Robertson (retained under CC BY 4.0).
- **Source**: <https://arxiv.org/abs/2608.14839> (`arXiv:2608.14839v1`); arXiv math.CO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0)
  (<https://creativecommons.org/licenses/by/4.0/>, legal code:
  <https://creativecommons.org/licenses/by/4.0/legalcode>)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY
  4.0; see <https://creativecommons.org/licenses/by/4.0/legalcode>).
- **Modifications / Adaptation Notice**: These Lean 4 modules and this companion `README.md`
  (including the Formalization Notes above) are an AI-generated mathematical formalization adapted
  from the source preprint. No endorsement by or affiliation with the original authors or copyright
  holders is implied.
- **Lean Namespace**: `Papers.arxiv_2608_14839`

## Scope

This formalization covers the mathematical definitions, lemmas, propositions, and theorems of
Sections 1–6 of `arXiv:2608.14839v1` on finite connected simple graphs `G : SimpleGraph V`
(`[Fintype V] [DecidableEq V] [DecidableRel G.Adj]`) and probability weight vectors
`μ ν : V → ℝ` (`MeasureTheory.IsWeightVec`), under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

All geometrically valid results of `arXiv:2608.14839v1` are proved unconditionally as stated in the
paper — including the bi-oriented minimum-cost flow formulation, vertex and fiber characterizations
of the tree polytope $\mathcal{K}(\mu, \nu)$, bounded-length connectedness of constant-flow fibers
$\mathcal{T}[F]$, connectedness of the subgraph of optimal spanning trees in $\mathbb{T}(G)$,
**absence of suboptimal basins and strict local minimizers (Theorems 1.5, 4.2, and 4.3)**, the
discrete-measure improvement gap bound (Lemma 5.3), and Section 6's Ollivier–Ricci curvature
local-tree bound ($\mathcal{W}_{T_{xy}}(m_x, m_y) \le 3$), LCM degree step bounds,
fundamental-cycle exchange identity, and median optimality.

Two statement discrepancies in `arXiv:2608.14839v1` — direct single-step edge lifting on arbitrary
polytope $1$-faces (Lemma 3.2) and strict cost decrease at *every* individual walk step in steepest
descent (Lemma 5.1, Theorem 5.2, Theorem 1.6, and the strict-step phrasing in Section 6) — are
documented in [Formalization Notes](#formalization-notes) with machine-checked finite-graph
counterexamples in [Counterexamples.lean](Papers/arxiv_2608_14839/Counterexamples.lean) (`counterexample_adjacency_in_K` on
$D_4$ and `counterexample_descent_step_and_empirical` on $G_5$) alongside unconditional
bounded-length plateau-plus-descent theorems (`p.length ≤ |V| * k` with `k ≤ (|V| - 1) / δ`) in
[SteepestDescent.lean](Papers/arxiv_2608_14839/SteepestDescent.lean) and [OllivierRicci.lean](Papers/arxiv_2608_14839/OllivierRicci.lean).

## Section-to-Module Mapping

| Paper Section / Results | Lean Module | Key Declarations (`Papers.arxiv_2608_14839`) |
| :--- | :--- | :--- |
| §1 (Eq. (1)) & §2 (Lemma 2.1, Lemma 2.2, Definition 2.3, Remark 2.4) | [TreeFlow.lean](Papers/arxiv_2608_14839/TreeFlow.lean) | `biOrientedIncidence`, `IsFeasibleFlow`, `exists_isFeasibleFlow_graphTransportDist_eq`, `treeTransportDist`, `canonicalTreeFlow`, `isFeasibleFlow_tree_cost_ge_and_unique` |
| §1 (Proposition 1.1) & §2 (Definition 2.5, Proposition 2.6) | [FlowPolytope.lean](Papers/arxiv_2608_14839/FlowPolytope.lean) | `flowPolytope`, `isPolytope_flowPolytope`, `canonicalTreeFlow_mem_extremePoints`, `extremePoints_flowPolytope_eq_range`, `fiber_canonicalTreeFlow_eq` |
| §1 (Proposition 1.2) & §3 (Proposition 3.1) | [StateGraph.lean](Papers/arxiv_2608_14839/StateGraph.lean) | `stateGraph`, `treesContaining`, `exists_walk_stateGraph_induce_treesContaining`, `connected_stateGraph_induce_treesContaining`, `posDartFlow_mem_flowPolytope_of_no_directedCycle` |
| §3 (Lemma 3.2, Eq. (7)) | [EdgeLifting.lean](Papers/arxiv_2608_14839/EdgeLifting.lean) | `mem_flowPolytope_of_isFeasibleFlow_of_no_directedCycle`, `exists_stateGraph_adj_of_isAdjacentVertex`, `exists_fiber_walk_then_adj_of_isAdjacentVertex` |
| §1 (Eq. (2), Theorem 1.3) & §3 (Theorem 3.3) | [Connectivity.lean](Papers/arxiv_2608_14839/Connectivity.lean) | `optimalTrees`, `graphTransportDist_eq_iInf_treeTransportDist`, `connected_stateGraph_induce_optimalTrees` |
| §1 (Definition 1.4, Theorem 1.5, Theorem 1.6) & §4–5 (Lemma 4.1, Theorem 4.2, Theorem 4.3, Lemma 5.1, Theorem 5.2, Lemma 5.3) | [SteepestDescent.lean](Papers/arxiv_2608_14839/SteepestDescent.lean) | `IsBasin`, `exists_isAdjacentVertex_lt_sum_flowPolytope`, `exists_cycleFree_isAdjacentVertex_lt_sum_flowPolytope`, `exists_plateau_descent_step`, `eq_graphTransportDist_of_isBasin`, `treeTransportDist_eq_of_forall_adj_lt`, `minImprovementGap`, `exists_monotone_descent_walk_convergence`, `le_minImprovementGap_of_int_sub`, `exists_monotone_descent_walk_discrete` |
| §6 (Ollivier–Ricci curvature) | [OllivierRicci.lean](Papers/arxiv_2608_14839/OllivierRicci.lean) | `neighborWeight`, `ollivierRicci_eq_one_sub_graphTransportDist_neighborWeight`, `exists_local_spanningTree_treeTransportDist_le_three`, `le_minImprovementGap_neighborWeight`, `exists_ollivierRicci_descent_walk_bound`, `sum_lcm_degree_le_card_edgeFinset_mul_maxDegree_sq`, `treeTransportDist_sdiff_insert_eq_cycle_exchange`, `median_minimizes_sum_abs_sub` |
| Concrete $C_3$ witness | [Examples.lean](Papers/arxiv_2608_14839/Examples.lean) | `triangleGraph`, `graphTransportDist_triangle_eq_half`, `ollivierRicci_triangle_eq_half`, `isBasin_optimalTrees_triangle` |
| Counterexamples to unguarded §3 / §5 statements | [Counterexamples.lean](Papers/arxiv_2608_14839/Counterexamples.lean) | `diamondGraph`, `counterexample_adjacency_in_K`, `fiveVertexTrapGraph`, `counterexample_descent_step_and_empirical` |
