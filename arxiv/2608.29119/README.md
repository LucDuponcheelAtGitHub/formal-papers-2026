# Formalization of *The Stochastic Team Orienteering Problem* (`arXiv:2608.29119`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

All references below refer to the compiled LaTeX source in `main.tex` (`arXiv:2608.29119`). Each item identifies a missing boundary hypothesis, indexing discrepancy, or reversed inequality surfaced during formalization, cites a compiling Lean 4 counterexample satisfying all standing assumptions of the paper, and notes the proven repair formalized in `Papers/arxiv_2608_29119/`.

### 1. Formulation $\mathscr{F}$: Depot-Boundary Conditions and Subtour Elimination

- **Source location**: `main.tex:264–278` (Section 3, constraints (2b)–(2l)).
- **Note**: Constraints (2b)–(2l) omit explicit variable-fixing conditions $x_{v,1} = 0$, $x_{n,v} = 0$, and $x_{v,v} = 0$ (no arcs entering source $1$, leaving sink $n$, or self-loops), as well as the generalized subtour elimination constraints (which are only introduced later for dynamic separation in Section 4.8, `main.tex:993–996`). Under the literal constraints alone, depot-adjacent flow can re-enter $1$ or circulate through $n$, and even when depot-boundary conditions are added, Gavish–Graves constraints (2d) and (2f) do not prevent disconnected customer subtours when customer arc expectations $\mu_{ij}$ are permitted to equal $0$.
- **Lean counterexamples**:
  - `Papers.arxiv_2608_29119.exists_literalRelaxedFirstStage_not_satisfiesDepotBoundary` (`EuclideanWitnesses.lean`): an injective `Fin 4` Euclidean instance with strictly positive arc expectations admits a literal solution (`IsLiteralRelaxedFirstStage`) traversing $(3,1)$ and $(1,0)$ and violating `SatisfiesDepotBoundary`.
  - `Papers.arxiv_2608_29119.exists_literalRelaxedFirstStage_not_satisfiesSubtourElim` (`EuclideanWitnesses.lean`): a `Fin 4` Euclidean instance with $\mu_{12} = \mu_{21} = 0$ admits a solution satisfying `IsLiteralRelaxedFirstStage ∧ SatisfiesDepotBoundary` with a disconnected customer cycle $1 \to 2 \to 1$, violating `SatisfiesSubtourElim`.
- **Formalization**: Formalize `IsRelaxedFirstStage` (`Formulation.lean`) with explicit `SatisfiesDepotBoundary` and `SatisfiesSubtourElim`. Moreover, `StopInstance.satisfiesSubtourElim_of_pos_customer_mean` (`Formulation.lean`) proves that strict positivity $0 < \mu_{ij}$ on all customer arcs together with `SatisfiesDepotBoundary` automatically implies `SatisfiesSubtourElim`.

### 2. Solution-Based Optimality Cut (3) with Empty Routes ($|\mathcal{R}(x^\nu)| < m$)

- **Source location**: `main.tex:287, 483–487` (Section 4.1, Eq. (3)).
- **Note**: `main.tex:287` defines $\mathcal{R}(x^\nu)$ as the set of **non-empty** active routes in $x^\nu$, excluding empty routes $(1,n)$. Consequently, if $x^\nu$ leaves at least one vehicle unused ($|\mathcal{R}(x^\nu)| < m$), any feasible solution $x$ that contains every route in $\mathcal{R}(x^\nu)$ plus one or more additional non-empty routes activates every arc $(i,j) \in A(r)$ for all $r \in \mathcal{R}(x^\nu)$. This yields $t_1 = 1$ and $t_2 = 0$ in (3), forcing $\theta \le \mathcal{Q}(x^\nu) < \mathcal{Q}(x)$ and cutting off strictly better feasible solutions.
- **Lean counterexample**:
  - `Papers.arxiv_2608_29119.StopInstance.exists_solutionOptCut_violated_of_lt_fleetSize` (`OptimalityCuts.lean`): a `Fin 4` instance with $m = 2$, both triangle inequalities, $\alpha = 1/2$, valid global bound $P^m_{\mathrm{UB}} = 2$, and two feasible solutions $x^\nu$ (`|[0,1,3]| = 1 < 2`) and $x$ (`{[0,1,3], [0,2,3]}`) where (3) gives $t_1 = 1$, $t_2 = 0$, and right-hand side $1 < 2 = \mathcal{Q}(x)$.
- **Formalization**: Either restrict (3) to full-fleet solutions $|\mathcal{R}(x^\nu)| = m$ (`StopInstance.solutionOptCut_valid_of_full_fleet`, `OptimalityCuts.lean`), or augment the penalty multiplier $t_2$ with $\sum_{k \in \hat{N} : x^\nu_{1k} = 0} x_{1k}$ (`repairedSolutionOptCutRHS`, proved valid for all integer route flows in `StopInstance.repairedSolutionOptCut_valid`, `OptimalityCuts.lean`, and exact in `StopInstance.twoILM_exactness_repairedSolutionScheme`, `Algorithm.lean`).

### 3. Route Recourse Superadditivity and Set Upper Bound $P_S$: Threshold $\alpha \ge 1/2$ and Set Inclusion

- **Source location**: `main.tex:610–658` (Section 4.3, Property 1, Lemma 4.3, Lemma 4.4), `main.tex:747–768` (Section 4.5, Lemma 4.5).
- **Discrepancies**:
  1. Lemma 4.3 deduces $\delta_r \le \delta_{r_q}$ and $\delta_r \le \delta_{r_h}$ from $\mu_{r_q} \le \mu_r$, $\sigma^2_{r_q} \le \sigma^2_r$ via triangle inequalities (note also a minor typographical occurrence of $\mu$ in the $\sigma^2$ inequality display at `main.tex:644`). For a Normal distribution $\mathcal{N}(\mu, \sigma^2)$, $\mathbb{P}(\xi \le T_{\max}) = \Phi((T_{\max} - \mu)/\sigma)$ is antitone in $\sigma^2$ only when $\mu \le T_{\max}$ (equivalently $\delta_r \ge 1/2$). When $0 < \alpha < 1/2$, a route with $\mu_r > T_{\max}$ can be feasible ($\delta_r \ge \alpha$) and strictly exceed $\mathcal{Q}(r_q) + \mathcal{Q}(r_h)$.
  2. `main.tex:747, 758` states that $P_S = \sum_{k \in S} p_k \mathbb{P}(\xi_{1k} + \xi_{kn} \le T_{\max})$ upper-bounds $\mathcal{Q}(r)$ for "any arbitrary route that visits all customers in $S$" ($S \subseteq \hat{N}(r)$). If $S \subsetneq \hat{N}(r)$ is a strict subset, customers in $\hat{N}(r) \setminus S$ can contribute profit omitted from $P_S$, so the bound requires $\hat{N}(r) \subseteq S$ (in particular $\hat{N}(r) = S$) in addition to $\delta_r \ge 1/2$.
- **Lean counterexamples**:
  - `Papers.arxiv_2608_29119.StopInstance.exists_not_superadditive_of_alpha_lt_half` and `exists_not_isSuperadditive_of_alpha_lt_half` (`Superadditivity.lean`): a `Fin 4` instance satisfying `MeanTriangleIneq` and `VarTriangleIneq` with $0 < \alpha < 1/2$ and a feasible route `[0, 1, 2, 3]` violating $\mathcal{Q}(r) \le \mathcal{Q}(r_q) + \mathcal{Q}(r_h)$.
  - `Papers.arxiv_2608_29119.StopInstance.exists_setRecourseUB_lt_routeRecourse_of_strict_subset` (`Superadditivity.lean`): a `Fin 4` instance with $\alpha = 1/2$, both triangle inequalities, feasible route `[0, 1, 2, 3]`, and strict subset $S = \{1\} \subset \{1, 2\}$ where $P_S = 1/2 < 11/2 = \mathcal{Q}(r)$.
- **Formalization**: `StopInstance.isSuperadditive_of_triangle` (`1 / 2 ≤ I.α`), `StopInstance.isSuperadditiveOn_of_relaxedFirstStage` (`1 / 2 ≤ δ_r` via Lemma 3.1), `StopInstance.routeRecourse_le_setRecourseUB`, and `StopInstance.routeRecourse_le_setRecourseUB_of_subset` (`I.customerFinset r ⊆ S`) in `Superadditivity.lean`.

### 4. Upper-Bounding Functionals: Inactive Cap $Q_{\mathrm{UB}}(S) \le P_S$ and Reliability Bounds

- **Source location**: `main.tex:700–731` (Section 4.4, UBF inequality).
- **Discrepancies**:
  1. When the UBF inequality is inactive ($t_2 \ge 1$, $t_1 = 1 - t_2$), the right-hand side equals $P_S + (P_S - Q_{\mathrm{UB}}(S))(t_2 - 1)$. Validity for solutions not visiting all of $S$ along one path requires $Q_{\mathrm{UB}}(S) \le P_S$. When $Q_{\mathrm{UB}}(S)$ is computed from subgraph 1-tree lower bounds $H^\mu_{\mathrm{LB}}$ and $H^{\sigma^2}_{\mathrm{LB}}$ (`main.tex:716–729`), it is possible that $P_S < Q_{\mathrm{UB}}(S)$ and $t_2 = 2$, making the right-hand side strictly smaller than $P_S$ and cutting off feasible solutions.
  2. The Gaussian reliability bound $\delta_r \le \delta_{\mathrm{UB}}$ from $L_\mu \le \mu_r$ and $L_{\sigma^2} \le \sigma^2_r$ requires $\delta_r \ge 1/2$ ($\mu_r \le T_{\max}$). Also, when $|S| = 1$, $t_1 = 1$ and $t_2 = 0$ hold identically because $x_{kk} = 0$, so `0 ≤ Q_UB({k})` is needed when $k$ is unvisited.
- **Lean counterexamples**:
  - `Papers.arxiv_2608_29119.StopInstance.exists_ubf_violated_of_setRecourseUB_lt_qUB` (`UpperBoundingFunctionals.lean`): a non-degenerate `Fin 5` Euclidean instance with $S = \{1, 2, 3\}$ and valid contracted symmetric 1-tree costs where $P_S = 3/2 < Q_{\mathrm{UB}}(S)$ and a feasible 3-route solution violates the UBF inequality.
  - `Papers.arxiv_2608_29119.StopInstance.exists_routeReliability_gt_ubfReliability_of_mean_gt_Tmax` (`UpperBoundingFunctionals.lean`): a `Fin 3` instance with $T_{\max} < \mu_r$ where $L_\mu \le \mu_r$ and $L_{\sigma^2} < \sigma^2_r$ satisfy $\delta_{\mathrm{UB}} < \delta_r$.
- **Formalization**: Cap the active bound by $\min(Q_{\mathrm{UB}}(S), P_S)$ (`StopInstance.ubf_valid_min_setRecourseUB`, `StopInstance.ubf_valid_heldKarp`, `UpperBoundingFunctionals.lean`), and require `1 / 2 ≤ δ_r` (automatic on relaxed first-stage solutions) and `0 ≤ qUB` when `|S| = 1` (`ubf_valid`, `ubf_valid_of_two_le_card`).

### 5. Time-Budget Lifting: `RVLB` Constraint Direction, Threshold $1/2 \le \alpha < 1$, and Empty-Route Arc $(1, n)$

- **Source location**: `main.tex:271, 803–871` (constraint (2f), Section 4.7, Algorithm 1, Lemma 4.6).
- **Discrepancies**:
  1. `main.tex:803` states that `RVLB` minimizes route variance $\sum_{(i,j)\in A} \sigma^2_{ij} x_{ij}$ subject to "route expectation must be greater than or equal to $\mu_{\mathrm{UB}}$". Minimizing variance over routes with $\mu_r \ge \mu_{\mathrm{UB}}$ can sample infeasible high-mean routes with large variance $\sigma^2_{\mathrm{LB}}$, causing the $(1 - \alpha)$-quantile of $\mathcal{N}(T_{\max}, \sigma^2_{\mathrm{LB}})$ to drop below the expectation of optimal feasible routes ($\mu_r \le \mu_{\mathrm{UB}}$). Sound tightening requires $\sigma^2_{\mathrm{LB}}$ to lower-bound the variance over **feasible** routes (which satisfy $\mu_r \le \mu_{\mathrm{UB}}$).
  2. Lemma 4.6 (`main.tex:832–871`) shows $\mu_r \le \mu_{\mathrm{UB}}$ at fixed variance $\sigma^2_{\mathrm{LB}}$, but concluding $\mu_r \le \mu_{\mathrm{UB}}$ for all feasible routes with variance $\sigma^2_r \ge \sigma^2_{\mathrm{LB}}$ requires monotonicity of the $(1-\alpha)$-quantile in variance, which holds iff $1/2 \le \alpha < 1$.
  3. `main.tex:271, 801–806` tightens $T_{\max}$ to $\mu_{\mathrm{UB}}$ in (2f) across all arcs $(i, j) \in A$, including the empty-route arc $(1, n)$. On any feasible solution leaving unused vehicles ($0 < x_{1n}$), formulation $\mathscr{F}$ allows $z_{1n}$ up to $T_{\max} x_{1n}$, which violates the lifted (2f) at fixed $z$ whenever $\mu_{\mathrm{UB}} < T_{\max}$ and $z_{1n} > (\mu_{\mathrm{UB}} - \mu_{nn}) x_{1n}$. Even if arrival-time flow $z_{1n}$ is re-chosen, an empty solution ($x_{1n} \ge 1$) cannot satisfy both (2d) ($\mu_{1n} x_{1n} \le z_{1n}$) and lifted (2f) ($z_{1n} \le \mu_{\mathrm{UB}} x_{1n}$) when an instance has no feasible non-empty routes and `RVLB` yields $\mu_{\mathrm{UB}} < \mu_{1n}$.
- **Lean counterexamples**:
  - `Papers.arxiv_2608_29119.StopInstance.exists_algo1_rvlb_ge_cuts_off_feasible_route` (`TimeBudgetLifting.lean`): a `Fin 4` instance satisfying both triangle inequalities and $1/2 < \alpha < 1$ where any variance lower bound over $\mu_r \ge \mu_{\mathrm{UB}}$ gives $\sigma^2_{\mathrm{LB}} \ge 100$ and produces `timeBudgetLiftIter < routeMean r_opt` for the optimal feasible route `r_opt = [0, 1, 3]`.
  - `Papers.arxiv_2608_29119.StopInstance.exists_not_routeMean_le_timeBudgetLiftStep_of_alpha_lt_half` (`TimeBudgetLifting.lean`): a `Fin 3` instance with $0 < \alpha < 1/2$ and a feasible route with $\sigma^2_{\mathrm{LB}} \le \sigma^2_r$ whose mean strictly exceeds `timeBudgetLiftStep`.
  - `Papers.arxiv_2608_29119.StopInstance.exists_liftedFlowUB_violated_on_empty_arc` (`TimeBudgetLifting.lean`): a `Fin 4` instance satisfying both triangle inequalities and $1/2 < \alpha < 1$ with a feasible positive-recourse solution having `0 < sol.x (I.source, I.sink)` and `sol.z (I.source, I.sink) = Tmax` that violates lifted (2f) on `(I.source, I.sink)`.
  - `Papers.arxiv_2608_29119.StopInstance.exists_empty_instance_no_z_lifted_isRelaxedFirstStage` (`TimeBudgetLifting.lean`): a `Fin 3` instance with no non-empty feasible routes where `timeBudgetLiftIter < I.μ I.source I.sink` and no `z` restores lifted `IsRelaxedFirstStage` on `varsOfRouteSet ∅`.
- **Formalization**: Require `1 / 2 ≤ I.α` and `I.α < 1` (`StopInstance.routeMean_le_timeBudgetLiftStep`) and use a valid variance lower bound over feasible routes (`StopInstance.timeBudgetLiftIter_valid`). On all arcs other than `(I.source, I.sink)`, lifted (2f) holds unconditionally (`StopInstance.liftedFlowUB_of_routeMean_le`); across all arcs `A`, lifted `SatisfiesFlowUB` holds when empty-route flow vanishes or respects the bound (`StopInstance.satisfiesFlowUB_of_routeMean_le`, `StopInstance.satisfiesFlowUB_timeBudgetLiftIter`), and re-choosing `z` on `(I.source, I.sink)` satisfies lifted `IsRelaxedFirstStage` whenever `0 ≤ μUB ∧ I.μ I.source I.sink ≤ μUB` or at least one non-empty feasible route exists (`StopInstance.exists_z_lifted_isRelaxedFirstStage_of_routeMean_le`, `StopInstance.exists_z_lifted_isRelaxedFirstStage_timeBudgetLiftIter`, `StopInstance.exists_z_lifted_isRelaxedFirstStage_timeBudgetLiftIter_of_exists_feasibleRoute` in `TimeBudgetLifting.lean`).

### 6. Sedrakyan Lifting: Arc Set $A$ vs. Customer Arc Set $\hat{A}$

- **Source location**: `main.tex:918–923` (Section 4.7).
- **Note**: Unlike the base formulation (2d)–(2f) (`main.tex:269–272`), which sums and quantifies over all arcs $A$, the displayed lifted constraints at `main.tex:919–921` sum and quantify strictly over $\hat{A}$ (arcs between customer nodes, excluding depot arcs $(1,k)$ and $(k,n)$). At the final customer $k_2$ of any multi-customer route $(1, \dots, k_1, k_2, n)$, its outgoing arc is $(k_2, n) \notin \hat{A}$, so restricting the flow-balance equation (`main.tex:919`) to $\hat{A}$ gives $0 - \sum_{(i,k_2) \in \hat{A}} z_{i k_2} = 0$, forcing $z_{k_1 k_2} = 0$ and contradicting the lower bound (`main.tex:921`) whenever the lifted mean on $(1, k_1)$ or $(k_1, k_2)$ is strictly positive.
- **Lean counterexamples**:
  - `Papers.arxiv_2608_29119.StopInstance.not_literalCustomerArcSedrakyan_feasible_of_path_two` and `not_literalCustomerArcSedrakyan_feasible_of_two_le_customerFinset` (`SedrakyanLifting.lean`): general impossibility for any integer route flow visiting $\ge 2$ customers under positive lifted customer-arc lower bounds.
  - `Papers.arxiv_2608_29119.exists_sedrakyanLift_feasible_A_infeasible_Ahat` (`SedrakyanLifting.lean`): concrete `Fin 4` witness where the full-$A$ Sedrakyan lifting `(I.sedrakyanLift C1UB).IsRelaxedFirstStage` is feasible with positive recourse while the literal $\hat{A}$ system admits no integer route flow visiting both customers.
- **Formalization**: Apply the lifted mean coefficients across the full arc set $A$ of (2d)–(2h) (`StopInstance.sedrakyanLift`, proved valid in `IsValidRouteSet.isRelaxedFirstStage_sedrakyanLift_varsOfRouteSet` and `exists_z_sedrakyanLift_isRelaxedFirstStage_of_isFeasibleFirstStage`, `SedrakyanLifting.lean`).

### 7. Set and Route Feasibility Cuts for $|\hat{N}(r)| = 1$

- **Source location**: `main.tex:936–948, 1023–1029` (Section 4.8, Algorithm 2).
- **Note**: In Algorithm 2 (`main.tex:1023–1029`), when an active route $r$ is infeasible ($\delta_r < \alpha$) and visits only a single customer ($\hat{N}(r) = \{k\}$, $|\hat{N}(r)| = 1$):
  - If $\delta_{\mathrm{UB}} < \alpha$, the set feasibility cut evaluates to $\sum_{i \in \{k\}} \sum_{j \in \{k\}} x_{ij} = x_{kk} = 0 \le 1 - 2 = -1$, which is globally unsatisfiable and eliminates all feasible solutions (even those not visiting $k$).
  - Otherwise, the route feasibility cut evaluates over $\hat{A}(r) = \emptyset$ and $\hat{N}(r) \setminus \{i_1, i_k\} = \emptyset$ to $0 \le 0$, which fails to cut off the infeasible single-customer route $r = (1, k, n)$.
- **Lean counterexample**:
  - `Papers.arxiv_2608_29119.StopInstance.exists_setFeasCut_invalid_of_card_one` (`Algorithm.lean`): a genuine `Fin 4` Euclidean instance where route `r = [0, 1, 3]` has $|\hat{N}(r)| = 1$ and is infeasible, a distinct feasible solution visiting customer `2` violates the set feasibility cut, `varsOfRouteSet {r}` trivially satisfies the route feasibility cut, and $y_1 \le 0$ is both globally valid for feasible solutions and cuts off `varsOfRouteSet {r}`.
- **Formalization**: Enforce the set and route feasibility cuts only for $|\hat{N}(r)| \ge 2$ (`satisfiesSetFeasCut_valid`, `not_satisfiesRouteFeasCut_of_mem_activeRoutes`), and eliminate infeasible single-customer routes $(1, k, n)$ via $y_k \le 0$ (`y_le_zero_of_not_isFeasibleRoute_singleton`, `not_y_le_zero_of_varsOfRouteSet_singleton`, and `isFeasibleFirstStage_of_no_violated_feasCuts` in `Algorithm.lean`).

### 8. Customer-Based Optimality Cut (7) and Lemma 4.4: Threshold $1/2 \le \delta_{r_w}$

- **Source location**: `main.tex:589–609, 662–691, 981–984` (Section 4.3, Eq. (7), Lemma 4.4; Section 4.8, Algorithm 2).
- **Note**: The preprint states (7) and Lemma 4.4 for arbitrary customer paths $w = (i_1, \dots, i_k)$ without requiring $\delta_{r_w} \ge 1/2$ on the associated route $r_w = (1, i_1, \dots, i_k, n)$. When $t_2 \ge 2$ (`|A(w)| ≥ 2`), the right-hand side of (7) equals $\mathcal{Q}(r_w)(1 - t_2) + P_{N(w)} t_2 = P_{N(w)} + (P_{N(w)} - \mathcal{Q}(r_w))(t_2 - 1)$. Using Lemma 4.5 to deduce $P_{N(w)} \ge \mathcal{Q}(r_w)$ requires $\delta_{r_w} \ge 1/2$. When $0 < \delta_{r_w} < 1/2$, we can have $P_{N(w)} = 0 < \mathcal{Q}(r_w)$, making `customerOptCutRHS w sol < 0` on an optimal feasible solution visiting other customers (cutting off optimal solutions even under `MeanTriangleIneq`, `VarTriangleIneq`, $1/2 \le \alpha$, and (8)).
- **Lean counterexample**:
  - `Papers.arxiv_2608_29119.StopInstance.exists_customerOptCut_violated_of_reliability_lt_half` (`OptimalityCuts.lean`): a `Fin 6` instance satisfying `MeanTriangleIneq`, `VarTriangleIneq`, and $\alpha = 1/2$, with an optimal feasible solution `sol` visiting customer `4` (`0 < I.firstStageRecourse sol`) and a customer path `w = [1, 2, 3]` with `0 < δ_{r_w} < 1/2`, where `customerOptCutRHS w sol < 0`, `canonicalCustomerVars sol` violates (7), and no vector $\lambda$ satisfying (8) and (7) at `w` can achieve $\sum_{k \in \hat{N}} \lambda_k \ge \mathcal{Q}(\mathrm{sol})$.
- **Formalization**: Restrict (7) to customer paths `w` with `1 / 2 ≤ I.routeReliability (I.routeOfCustomerPath w)` in `StopInstance.canonicalCustomerVars_satisfiesCustomerOptCut` (together with `_of_relaxedFirstStage` and `_of_chanceConstraints`) and `StopInstance.sum_lambda_eq_firstStageRecourse_of_max` (`OptimalityCuts.lean`), `StopInstance.cstopBoundStep_sound` (`UpperBoundsAndValidIneqs.lean`), and `StopInstance.twoILM_exactness_customerScheme` / `twoILM_exactness_customerScheme_with_ubf` (`Algorithm.lean`). Because every path realized by an active route of a relaxed solution already satisfies `1 / 2 ≤ δ_{r_w}` by Lemma 3.1, the restricted cut family remains exact.

## Source & Attribution

- **Title**: *The Stochastic Team Orienteering Problem*
- **Author(s)**: Alberto Guastalla, Jean-François Côté, Roberto Aringhieri
- **Copyright**: Copyright © 2026 Alberto Guastalla, Jean-François Côté, Roberto Aringhieri (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2608.29119 (`arXiv:2608.29119v2`; arXiv `math.OC`, 2026-09-09)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope & Verification Status

All mathematical definitions, lemmas, optimality cuts, valid inequalities, constraint liftings, feasibility cuts, algorithmic exactness theorems, and sharpness counterexamples in this formalization compile cleanly and are proved under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with no custom axioms and no `sorry`.

Specifically, the formalization covers the compiled mathematical content of `main.tex`:

- **Section 3**: Complete directed network, independent Gaussian arc travel times, normal closure under route sums, route reliability $\delta_r$, recourse $\mathcal{Q}(r)$, two-index formulation $\mathscr{F}$, reliability lower bound (Lemma 3.1), automatic subtour elimination under positive arc expectations, combinatorial decomposition of integer route flows, and route-set flow reconstruction.
- **Section 4**:
  - Solution-, route-, and customer-based optimality cuts and exact-recourse lemmas (Lemma 4.1, Lemma 4.2, Lemma 4.4).
  - Route recourse superadditivity (Property 1, Lemma 4.3) and set-based recourse upper bounds (Section 4.5, Lemma 4.5).
  - Upper-Bounding Functionals (Section 4.4) backed by Held–Karp 1-tree Lagrangian lower bounds (`PaperLib.Optimization.Combinatorial.OneTree`).
  - Continuous STOP (CSTOP) relaxations, profit and customer upper bounds, valid inequalities (Sections 4.5–4.6), and iterative bound-update soundness.
  - Time-budget lifting (Algorithm 1, Lemma 4.6) and Sedrakyan lifting (Section 4.7).
  - Set, route, and subpath feasibility cuts, subtour-elimination cycle exclusion, and exactness of the two-index Integer L-shaped Method (Section 4.8, Algorithm 2).
- **Section 5**: The Euclidean travel-time specification ($\mu_{ij} = t_{ij}$, $\sigma^2_{ij} = \sqrt{t_{ij}}$), proofs of the mean and variance triangle inequalities, and concrete Euclidean witnesses. Empirical CPLEX 22.1.1 solver runtime, node-count, and optimality-gap benchmarks on the 387 Chao et al. (1996) instances are computational evaluations rather than mathematical theorems, and the supplementary-material three-index formulation referenced in prose is absent from the main compiled article.

Several statements in the preprint require additional hypotheses or slight boundary adjustments surfaced during formalization (depot-boundary exclusions, full-fleet/empty-route handling in solution-based optimality cuts, `1 / 2 ≤ δ_{r_w}` in customer-based optimality cuts, `1 / 2 ≤ α` for superadditivity and time-budget lifting, `N̂(r) ⊆ S` for `P_S`, `Q_UB(S) ≤ P_S` for inactive UBFs, `RVLB` constraint direction and the empty-route arc `(1, n)` boundary in lifted (2f), full-arc indexing `A` vs `Â` in Sedrakyan lifting, and single-customer handling in feasibility cuts). Each discrepancy is documented with compiling counterexamples and proven repairs in [Formalization Notes](#formalization-notes).

## Module Map

All paper-specific declarations live inside `namespace Papers.arxiv_2608_29119` and are exported via `Papers/arxiv_2608_29119.lean`:

| Module | Mathematical Content |
|:--- |:--- |
| [Papers/arxiv_2608_29119.lean](Papers/arxiv_2608_29119/) | Top-level module export importing all 12 paper submodules |
| [Defs.lean](Papers/arxiv_2608_29119/Defs.lean) | Complete digraph `stopDigraph`, `StopInstance`, customer paths, routes, independent Gaussian travel-time law, reliability, recourse, `setRecourseUB`, triangle inequalities |
| [Formulation.lean](Papers/arxiv_2608_29119/Formulation.lean) | `FirstStageVars`, two-index formulation $\mathscr{F}$, `SatisfiesDepotBoundary`, `SatisfiesSubtourElim`, Lemma 3.1, automatic subtour elimination |
| [RouteDecomposition.lean](Papers/arxiv_2608_29119/RouteDecomposition.lean) | Decomposition of `IsIntegerRouteFlow` into disjoint active routes, fleet cardinality identity, subsquare arc characterizations |
| [RouteReconstruction.lean](Papers/arxiv_2608_29119/RouteReconstruction.lean) | `IsValidRouteSet`, `varsOfRouteSet`, flow reconstruction preserving $\mathscr{F}$ and chance-constrained feasibility |
| [Superadditivity.lean](Papers/arxiv_2608_29119/Superadditivity.lean) | Recourse superadditivity, partition bounds, `routeRecourse_le_setRecourseUB` (Lemma 4.5), `Fin 4` sharpness counterexamples |
| [EuclideanWitnesses.lean](Papers/arxiv_2608_29119/EuclideanWitnesses.lean) | Planar Euclidean STOP instances, triangle-inequality proofs, positive-recourse benchmark witness, depot/subtour counterexamples |
| [OptimalityCuts.lean](Papers/arxiv_2608_29119/OptimalityCuts.lean) | Solution-, route-, and customer-based optimality cuts, tightness lemmas, `Fin 4` empty-route and `Fin 6` unreliable-path counterexamples, repaired solution cut |
| [UpperBoundingFunctionals.lean](Papers/arxiv_2608_29119/UpperBoundingFunctionals.lean) | UBFs, Held–Karp 1-tree reliability and profit bounds, `min qUB (setRecourseUB S)` repair, sharpness and improvement witnesses |
| [UpperBoundsAndValidIneqs.lean](Papers/arxiv_2608_29119/UpperBoundsAndValidIneqs.lean) | CSTOP relaxations, single-/multi-route bounds, all five valid inequalities, non-redundancy witness, iterative `cstopBoundStep_sound` |
| [TimeBudgetLifting.lean](Papers/arxiv_2608_29119/TimeBudgetLifting.lean) | Gaussian quantile API, `timeBudgetLiftStep`, `timeBudgetLiftIter`, validity (Lemma 4.6), `exists_z_lifted_isRelaxedFirstStage_*`, `Fin 3`/`Fin 4` counterexamples |
| [SedrakyanLifting.lean](Papers/arxiv_2608_29119/SedrakyanLifting.lean) | Sedrakyan's inequality, nonlinear chance constraint equivalence, $A$-domain flow lifting, literal $\hat{A}$-domain impossibility witness |
| [Algorithm.lean](Papers/arxiv_2608_29119/Algorithm.lean) | Active digraph $\mathcal{G}(\bar{x})$, set/route/subpath feasibility cuts, SEC cycle exclusion, 2ILM exactness theorems |

Reusable Held–Karp 1-tree Lagrangian duality and subgradient infrastructure built for the UBF bounds lives in `PaperLib.Optimization.Combinatorial.OneTree`.

## Verification

```bash
lake build PaperLib.Optimization.Combinatorial.OneTree
lake exe runLinter --no-build PaperLib.Optimization.Combinatorial.OneTree
lake exe module-system Papers.arxiv_2608_29119 PaperLib.Optimization.Combinatorial.OneTree
lake exe axioms --module Papers.arxiv_2608_29119
lake exe axioms --module PaperLib.Optimization.Combinatorial.OneTree
```
