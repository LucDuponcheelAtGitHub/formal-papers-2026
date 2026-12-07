# Formalization of Salazar–Duarte–Resende–Colmenar (`arXiv:2602.16170v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization (under standard Lean axioms `propext`, `Classical.choice`, `Quot.sound`) of
the mathematical formulations, optimization decompositions, combinatorial algorithms, structural
search space theorems, and worked example from:

> Sergio Salazar, Abraham Duarte, Mauricio G. C. Resende, and J. Manuel Colmenar,
> *Metaheuristic algorithms for the induced P-median problem with upgrades*,
> *Knowledge-Based Systems* **339** (2026), 115579, `arXiv:2602.16170v1`
> (staged source `IpMU.tex`).

## Source & Attribution

- **Title**: *Metaheuristic algorithms for the induced P-median problem with upgrades*
- **Author(s)**: Sergio Salazar, Abraham Duarte, Mauricio G. C. Resende, J. Manuel Colmenar
- **Copyright**: Copyright © 2026 Sergio Salazar, Abraham Duarte, Mauricio G. C. Resende, J. Manuel Colmenar (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2602.16170 (`arXiv:2602.16170v1`); DOI: https://doi.org/10.1016/j.knosys.2026.115579; *Knowledge-Based Systems* Volume 339, 22 April 2026, 115579
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source paper. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Formalized**: All mathematical definitions, optimization formulations, algorithms, structural
  theorems, and the worked example in **Sections 3, 4, and 5.3** of `IpMU.tex`, building on the
  general bounded fractional knapsack theory in `PaperLib.Optimization.FractionalKnapsack.Basic`.
- **Empirical / prose sections**: Sections 1–2 (literature review), Sections 5.1–5.2
  (computational experiments with Gurobi 11.0 / Java / MORK 0.20, `irace` parameter tuning, and
  Plackett–Luce Bayesian empirical rankings, Figures 3–4), the empirical benchmark SSG plots and
  box plots of Section 5.3 (Figures 5–7; while `ipmuSSG_fin4_two_opt_witness` and
  `fig1_ssg_unique_localOpt` verify both multi-tree and single-tree IpMU search space graphs),
  and Section 6 (conclusions) contain expository and empirical benchmark evaluations rather than
  formal mathematical claims.

## Reusable Optimization Infrastructure (`PaperLib.Optimization.FractionalKnapsack.Basic`)

- `PaperLib/Optimization/FractionalKnapsack/Basic.lean`:
  - Bounded fractional knapsack feasibility (`Optimization.IsFracKnapsackFeasible`), unit-weight
    reduction, and existence criterion (`Optimization.exists_isFracKnapsackFeasible_iff`).
  - Greedy budget-depleting scan (`Optimization.greedyBudgetAlloc`) with nonnegativity, capacity
    upper bounds, consumed weight `min B (∑ a, w a * u a)`, and feasibility.
  - Value-guarded greedy fractional knapsack scan (`Optimization.greedyKnapsackAlloc`),
    critical-threshold complementary slackness (`Optimization.exists_threshold_greedyKnapsackAlloc`),
    and Dantzig's greedy optimality theorem (`Optimization.sum_mul_le_greedyKnapsackAlloc`).
  - Canonical `List.mergeSort` operator `Optimization.greedyFractionalKnapsack`, unit-weight
    nonnegative-profit optimality (`Optimization.sum_mul_le_greedyBudgetAlloc`), and duality bridge
    to `Optimization.boxMinCost` (`Optimization.sum_mul_greedyBudgetAlloc_eq_neg_boxMinCost`).

## Section-to-Module Mapping (`Papers.arxiv_2602_16170`)

| Source section / item | Lean module | Main Lean declarations |
| :--- | :--- | :--- |
| Section 3 (`\label{sec:problem}`, Eqs. (1)–(1.9)) | `Papers/arxiv_2602_16170/Instance.lean` | `Arc`, `pathArcList`, `pathArcFinset`, `IsStronglyConnected`, `timeDist`, `fastestPath`, `fastestTime`, `fastestCost`, `fastestArcs`, `ipmuObjective`, `IsIpMULiteralFeasible`, `IsIpMUMilpFeasible`, `IsIpMUSolFeasible`, `isIpMUMilpFeasible_iff_sol`, `exists_fin2_literalMinlp_selfAssign_counterexample` |
| Section 4.1 (`\label{sub:upgradingsubproblem}`, Eqs. (2)–(5), Algs. 1–2) | `Papers/arxiv_2602_16170/Subproblem.lean` | `serveMedian`, `literalAlgEvalAssign`, `servedClients`, `edgeUpgradeWeight`, `sum_upgradeSaving_eq_subproblemObj`, `ipmuSolObjective_serveMedian_eq_sub`, `relaxEdges`, `relaxEdges_feasible`, `relaxEdges_optimal`, `evalMedians`, `evalMedians_le_serveMedian`, `evalMedians_eq_add_boxMinCost`, `evalMedians_le_ipmuObjective_of_unique_c1`, `exists_fin3_algEvaluate_tie_violates_sum_one`, `exists_fin3_minlp_lt_evalMedians_of_c1_tie` |
| Section 4.3.2 (Eq. (6)) | `Papers/arxiv_2602_16170/SwapNeighborhood.lean` | `MedianConfig`, `card_medianConfig`, `medianHammingDist`, `medianHammingDistReal`, `medianHammingDist_eq_one_iff`, `swapNeighborhood`, `card_swapNeighborhood`, `IsSwapLocalMinimum`, `bestImprovingSwap` |
| Sections 4.2–4.3.1 (Algs. 3–4: `KH`, `Build`) | `Papers/arxiv_2602_16170/ConstructiveHeuristics.lean` | `khStepLiteral`, `khStep`, `khHeuristic`, `khHeuristic_card_eq`, `rclThreshold`, `rclSet`, `rclSet_nonempty`, `rclSet_antitone_alpha`, `rclSet_zero`, `mem_rclSet_one_iff`, `buildStep`, `buildRun`, `buildRun_card_eq` |
| Sections 4.3.2–4.3.3 (Algs. 5–6: `LocalSearch`, `GRASP` & IpMU bridge) | `Papers/arxiv_2602_16170/Heuristics.lean` | `localSearchStepLiteral`, `localSearchStep`, `localSearch`, `localSearch_eq_vndLoop`, `localSearch_isSwapLocalMinimum`, `graspRunLiteral`, `graspUpdate`, `graspIterState`, `graspLoop`, `graspRun`, `grasp`, `grasp_isIpMUSolFeasible`, `grasp_isIpMUMilpFeasible` |
| Sections 4.2–4.3 (Algs. 3, 5, 6 discrepancy witnesses) | `Papers/arxiv_2602_16170/HeuristicWitnesses.lean` | `exists_fin3_khLiteral_loops_on_singleton`, `exists_fin3_localSearch_argmax_stops_at_non_localMin`, `exists_fin2_grasp_empty_init_stuck`, `exists_fin2_graspLiteral_runs_one_iter_at_zero_maxIters` |
| Section 5.3 (`\label{sub:hard}`, Eqs. (7)–(8)) | `Papers/arxiv_2602_16170/SearchSpaceGraph.lean` | `ssg`, `ipmuSSG`, `ssg_isAcyclic`, `ssg_reverse_isOutForest`, `ssg_reverse_isRootedForest`, `localOptCount`, `ssg_arcCount_add_localOptCount`, `wccEquivLocalOpt`, `ssg_wcc_card_eq_localOptCount`, `ssg_existsUnique_localOpt_arrowWalk`, `globalMin_of_localOptCount_eq_one` |
| Section 3 (Figures 1–2) | `Papers/arxiv_2602_16170/Example.lean` | `fig1Quiver`, `fig1StronglyConnected`, `fig1_fastestTime_values`, `fig1_fastestCost_values`, `fig1_fastestArcs_values`, `fig1_relaxEdges_01`, `fig1_evalMedians_01`, `fig1_sol01_feasible`, `fig1_evalMedians_all_pairs`, `fig1_milp_lower_bound`, `fig1_milp_unique_opt`, `fig1_ssg_unique_localOpt`, `fig1_localSearch_eq`, `fig1_grasp_eq` |

## Formalization Notes

Six statement discrepancies in `IpMU.tex` (`arXiv:2602.16170v1`)
and several minor notational conventions are documented below alongside compiling counterexamples on
strongly connected positive-weight instances and proved repaired statements in
`Papers.arxiv_2602_16170`.

### Note 1 — Constraint (1.1) Diagonal Restriction (`i ≠ j` vs. `∀ i, j`)

- **Source location**: `IpMU.tex`, Section 3, line 320, Eq. `\label{eq:objR1}`
  (Constraint (1.1)): $x_{ij} \le y_j, \;\forall i \neq j \in V$.
- **Observation**: Restricting Constraint (1.1) to $i \neq j$ leaves the diagonal $x_{ii} \le y_i$
  unconstrained. Because $C^1_{ii} = 0 \le C^1_{ij}$ under $c^1 \ge 0$, Constraint (1.4) never
  rules out $x_{ii} = 1$, allowing a non-median node $i$ ($y_i = 0$) to self-assign ($x_{ii} = 1$)
  at objective $0$.
- **Lean witness & repair**: `Papers.arxiv_2602_16170.exists_fin2_literalMinlp_selfAssign_counterexample`
  (`Papers/arxiv_2602_16170/Instance.lean`) constructs the strongly connected 2-cycle quiver on
  `Fin 2` ($p = 1 < 2$, $c^1 = 1 > 0$, $c^2 = 5 > 0$, $u = c^2$, $\omega = 1$, $B = 0$) where
  literal `IsIpMULiteralFeasible` admits objective $0 < 5$ while every repaired
  `IsIpMUMilpFeasible` solution (enforcing `∀ i j, x i j ≤ y j`) has objective $\ge 5$ and
  restores exact equivalence with combinatorial IpMU feasibility (`isIpMUMilpFeasible_iff_sol`).

### Note 2 — Tie-Breaking in Algorithm 2

- **Source location**: `IpMU.tex`, Section 4.1, lines 457–459,
  Algorithm 2 (`\label{alg:evaluate}`, Step 5):
  $x_{ij} \gets 1 \;\forall i \in \{i \in V : C^1_{i,j} \le C^1_{i,k} \;\forall k \in S\}$.
- **Observation**: When two distinct medians $j_1 \neq j_2 \in S$ tie for minimum $C^1$ at client
  $i$, Step 5 assigns both $x_{i, j_1} = 1$ and $x_{i, j_2} = 1$, violating Eq. (1.2)
  ($\sum_{j \in V} x_{ij} = 1$) and omitting the secondary $C^2$ tie-breaker from lines 291 and
  403.
- **Lean witness & repair**: `Papers.arxiv_2602_16170.exists_fin3_algEvaluate_tie_violates_sum_one`
  (`Papers/arxiv_2602_16170/Subproblem.lean`) exhibits a strongly connected complete loopless quiver
  on `Fin 3` ($c^1 = 1 > 0$, $c^2 = 1 > 0$, $\omega = 1$, $u = c^2$, $S = \{0, 1\}$) with
  `∑ j, literalAlgEvalAssign C1 S 2 j = 2 ≠ 1`. The deterministic tie-broken selector
  `Papers.arxiv_2602_16170.serveMedian` resolves $C^1$-ties by minimum $C^2$ (`serveMedian_mem`,
  `serveMedian_time_le`, `serveMedian_cost_le`).

### Note 3 — MINLP vs. Two-Phase Objective Under $C^1$-Ties and Positive Budget

- **Source location**: `IpMU.tex`, Section 3 (`\label{sec:problem}`, lines 291, 317–329) and
  Section 4.1 (`\label{sub:upgradingsubproblem}`, lines 403, 468).
- **Observation**: In the MINLP (with Eq. (1.1) repaired to `∀ i, j`), Constraint (1.4) permits
  assigning client $i$ to any $C^1$-closest median in $S$, whereas the two-phase evaluator
  $\mathcal{F}(S)$ breaks $C^1$-ties using pre-upgrade costs $C^2_{i,j}$ before optimizing $b$.
  When $B > 0$ and medians tie in $C^1$, assigning $i$ to a higher-$C^2$ median whose path has
  larger upgrade capacity $u$ can achieve a strictly lower MINLP objective than
  $\min_{|S|=p} \mathcal{F}(S)$.
- **Lean witness & sufficiency**: `Papers.arxiv_2602_16170.exists_fin3_minlp_lt_evalMedians_of_c1_tie`
  (`Papers/arxiv_2602_16170/Subproblem.lean`) constructs a strongly connected `Fin 3` instance
  ($p = 2 < 3$, $B = 2$, $c^1 = 1 > 0$, $c^2 > 0$, $0 < u \le c^2$, $\omega = 1$) where repaired
  `IsIpMUMilpFeasible` achieves objective $2$ while $2 < \mathrm{evalMedians}(S)$ for every
  2-element subset $S$. Conversely, `evalMedians` lower-bounds `ipmuObjective` whenever every
  client has a unique $C^1$-closest median in $S$ (`evalMedians_le_ipmuObjective_of_unique_c1`) or
  when $B = 0$ (`evalMedians_le_ipmuObjective_of_budget_zero`).

### Note 4 — Candidate Domain in Kuehn–Hamburger Heuristic (Algorithm 3)

- **Source location**: `IpMU.tex`, Section 4.2, line 483, Algorithm 3
  (`\label{alg:KH}`, Step 3): $s \gets \arg\min_{i \in V} \mathcal{F}(S \cup \{i\})$.
- **Observation**: In IpMU, adding a new median $j \notin S$ with smaller $c^1$ and larger $c^2$
  can strictly increase $\mathcal{F}(S \cup \{j\}) > \mathcal{F}(S)$, so minimizing over all
  $i \in V$ rather than $i \in V \setminus S$ allows re-selecting an existing $i \in S$ and stalling
  `while |S| < p`.
- **Lean witness & repair**: `Papers.arxiv_2602_16170.exists_fin3_khLiteral_loops_on_singleton`
  (`Papers/arxiv_2602_16170/HeuristicWitnesses.lean`) gives a strongly connected `Fin 3` instance
  ($c^1 > 0$, $c^2 > 0$, $\omega = 1$, $u = c^2$, $B = 0$, $p = 2$) where `khStepLiteral` stalls at
  `{0}`. Restricting to `Finset.univ \ S` (`khStep`, `khHeuristic` in
  `Papers/arxiv_2602_16170/ConstructiveHeuristics.lean`) guarantees cardinality `p` whenever
  `p ≤ Fintype.card V` (`khHeuristic_card_eq`).

### Note 5 — Optimization Direction in Best-Improvement Local Search (Algorithm 5)

- **Source location**: `IpMU.tex`, Section 4.3.2, line 552, Algorithm 5 (`\label{alg:SWAP_LS}`,
  Step 6): $S' \gets \arg\max_{S \in \Omega} \mathcal{F}(S)$.
- **Observation**: Since IpMU minimizes $\mathcal{F}$ (Eq. (1), Algorithm 5 Step 7, and Eq. (8)),
  Step 6 intends $\arg\min_{S \in \Omega} \mathcal{F}(S)$ rather than $\arg\max$; literal
  $\arg\max$ stalls immediately whenever a non-local-minimum has a worsening neighbor.
- **Lean witness & repair**:
  `Papers.arxiv_2602_16170.exists_fin3_localSearch_argmax_stops_at_non_localMin`
  (`Papers/arxiv_2602_16170/HeuristicWitnesses.lean`) constructs a strongly connected `Fin 3`
  instance ($p = 1$, $B = 0$, $c^1 = 1 > 0$, $c^2 > 0$, $\omega = 1$, $u = c^2$) where
  `localSearchStepLiteral` stalls at `{0}` despite improving neighbor `{1}`, while repaired
  `bestImprovingSwap` and `localSearch` reach a swap local minimum (`localSearch_isSwapLocalMinimum`).

### Note 6 — Empty Incumbent Initialization and Iteration Bound in GRASP (Algorithm 6)

- **Source location**: `IpMU.tex`, Section 4.3.3, lines 571, 574, and 579, Algorithm 6
  (`\label{alg:GRASP}`, Steps 1, 4, and 9): $S^\star \gets \emptyset$,
  $\mathbf{while}\; iters \le maxIters \land iters_{wi} \le maxIters_{wi}$,
  $\mathbf{if}\; \mathcal{F}(S) < \mathcal{F}(S^\star)$.
- **Observation**: Under Algorithm 2, $\mathcal{F}(\emptyset) = 0$, so whenever $\mathcal{F}(S) \ge 0$
  (e.g., when $u_a \le c^2_a$ and $\omega_i \ge 0$), $\mathcal{F}(S) < \mathcal{F}(\emptyset)$ never
  fires and $S^\star$ remains $\emptyset$. Additionally, starting `iters ← 0` with `iters ≤ maxIters`
  runs `maxIters + 1` iterations rather than `maxIters`.
- **Lean witnesses & repair**:
  - `Papers.arxiv_2602_16170.exists_fin2_grasp_empty_init_stuck`
    (`Papers/arxiv_2602_16170/HeuristicWitnesses.lean`) gives a strongly connected 2-vertex
    instance ($p = 1$, $B = 0$, $c^1 = 1$, $c^2 = 5$, $u = c^2$, $\omega = 1$) where literal
    `graspRunLiteral` always returns `∅`.
  - `Papers.arxiv_2602_16170.exists_fin2_graspLiteral_runs_one_iter_at_zero_maxIters` verifies
    that at `maxIters = 0`, `maxItersWi = 0`, `graspRunLiteral` executes `maxIters + 1 = 1`
    iteration and returns `{0}` (using $c^2 = 1$, $u = 2$ as permitted by Eqs. (1.6)–(1.7), since
    $u_a \le c^2_a$ is only specified for Figure 1 at line 332), whereas `graspLoop` executes `0`
    iterations and returns `none`.
  - Modeling the incumbent via `Option (Finset V)` initialized to `none` with strict `<` guards
    (`graspUpdate`, `graspLoop`, `graspRun`, `grasp`) guarantees cardinality `p`, swap local
    optimality, and repaired IpMU feasibility (`grasp_card`, `grasp_isSwapLocalMinimum`,
    `grasp_isIpMUMilpFeasible`).

### Note 7 — Minor Notational Clarifications

- **Client-first vs. median-first indexing (`IpMU.tex:291`)**: Prose at line 291 writes
  $C^1_{s^\star, i}$ and $C^2_{s^\star, i}$, whereas $\mathit{FP}(i, j)$ (defined there as the
  shortest path from $j$ to $i$), Figure 2 (`\mathit{FP}(D, A)`, `\mathit{FP}(E, A)`), Eqs. (1)
  and (1.4), and Algorithm 2 consistently write client $i$ first and median $j$ second. The
  formalization uses client-first indexing `(i, j)` throughout.
- **Unused quantifier index in Eq. (1.9) (`IpMU.tex:328`)**: `y_j ∈ {0, 1}, ∀ i, j ∈ V` has an
  unused index `i` and is formalized equivalently as `∀ j : V, y j = 0 ∨ y j = 1`.
- **Cross-reference typo (`IpMU.tex:809`)**: Line 809 writes `\eqref{eq:visual-v} and \eqref{eq:visual-v}`
  where the second reference denotes `\eqref{eq:visual-e}` (Eq. (8)).
