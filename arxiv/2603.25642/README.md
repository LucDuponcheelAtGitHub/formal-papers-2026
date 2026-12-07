# Advances in Exact and Approximate Group Closeness Centrality Maximization (`arXiv:2603.25642`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Christian Schulz, Jakob Ternes, and Henning Woydt,
*Advances in Exact and Approximate Group Closeness Centrality Maximization* (`arXiv:2603.25642`),
covering all mathematical definitions, reductions, exact ILP correctness and termination results,
local-search approximation guarantees, greedy inapproximability theorems, and submodularity-ratio
corollaries under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Advances in Exact and Approximate Group Closeness Centrality Maximization*
- **Author(s)**: Christian Schulz, Jakob Ternes, Henning Woydt
- **Copyright**: Copyright © 2026 Christian Schulz, Jakob Ternes and Henning Woydt
- **Source**: https://arxiv.org/abs/2603.25642 (`arXiv:2603.25642`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Structure

All declarations live in `namespace Papers.arxiv_2603_25642` and build on canonical upstream
carriers from `Mathlib` (`SimpleGraph`, `SimpleGraph.dist`, `SimpleGraph.Connected`,
`SimpleGraph.eccent`), `TauCeti` (`SimpleGraph.IsCutVertex`), and `CslibFrontier`
(`Cslib.Algorithms.Lean.Submodular.{IsSubmodular, marginalGain, submodularGreedy}`).

| Module | Contents |
| --- | --- |
| `Papers/arxiv_2603_25642.lean` | Root re-export umbrella for all submodules. |
| `Papers/arxiv_2603_25642/Defs.lean` | Graph farness, vertex and group closeness centrality (Eqs. (1)–(2) and constant-numerator $c_x(S) = x / f(S)$), supermodularity of `groupFarness`, and the dominating-vertex reduction (`exists_optimalGCCM_subset_compl`). |
| `Papers/arxiv_2603_25642/GroverILP.lean` | Cut-vertex absorption (`IsAbsorbedComponent`, `ValidAbsorption`), self-contained `ILPind` correctness, Grover's reduced ILP (`ReducedILPFeasible`, `reducedILPObj`), Eqs. (12)–(15), **Theorem 1** (`grover_reduced_ilp_correct`), Algorithm 1 (`grover_loop_terminates_and_optimal`), and exactness of `Greedy` for $k = 1$ (`greedy_exact_k_one`). |
| `Papers/arxiv_2603_25642/LocalSearch.lean` | Restricted swap local search on $V \setminus D$ (Section 5.1) and a self-contained proof of its 5-approximation guarantee (`restricted_local_opt_farness_le_five_mul`, `restricted_local_opt_closeness_ge_one_fifth`, `restrictedLocalSearch_farness_le_five_mul`). |
| `Papers/arxiv_2603_25642/GreedyLowerBound.lean` | Greedy trajectories (`IsGreedyRun`) bridged to `CslibFrontier`'s `submodularGreedy`, (generic) submodularity ratio (`HasSubmodularityRatio`, `HasGenericSubmodularityRatio`), self-contained proof of Gong et al. (2021)'s $(1 - e^{-\gamma})$ guarantee, **Theorem 2** (`greedy_no_approximation_guarantee`, `submodularGreedy_no_approximation_guarantee`), and **Corollary 1** (`groupCloseness_submodularityRatio_arbitrarily_small`, `groupCloseness_norm_submodularityRatio_arbitrarily_small`). |
| `Papers/arxiv_2603_25642/FlowerLowerBound.lean` | General-$k$ ($k \ge 2$) flower-graph family $F_{k, r}$ (`flowerGraph`), pigeonhole farness lower bound (`flower_farness_ge_of_center_mem`), endpoint upper bound (`flower_opt_farness_le`), and general-$k$ inapproximability (`greedy_no_approximation_guarantee_general_k`, `submodularGreedy_no_approximation_guarantee_general_k`). |
| `Papers/arxiv_2603_25642/Witnesses.lean` | Non-vacuity witness on Figure 1(a) (`fig1a_grover_and_localSearch_nonvacuity`) and compiling counterexamples for the two formalization notes (`literal_eq6_counterexample`, `groupCloseness_not_monotone`). |

## Formalized Results

Every mathematical definition and theorem in the compiled source `main.tex` (`arXiv:2603.25642`)
is formalized unconditionally under standard Lean axioms:

| Paper Item (`main.tex`) | Lean Declaration (`Papers.arxiv_2603_25642.*`) |
| --- | --- |
| Eq. (1) Vertex closeness (`main.tex:143`) | `vertexCloseness` |
| Group farness $f(S)$ (`main.tex:146-148`) | `groupFarness`, `distToSet` |
| Eq. (2) Group closeness $c(S)$ & constant-numerator $c_x(S)$ (`main.tex:149-154, 808`) | `groupCloseness`, `groupClosenessConst`, `groupCloseness_singleton_eq_vertexCloseness`, `groupCloseness_le_iff_groupFarness_ge`, `groupClosenessConst_monotone` |
| Supermodularity of group farness (`main.tex:165`) | `groupFarness_supermodular` |
| Dominating-vertex reduction (`main.tex:216-220, 675`) | `Dominates`, `IsDominatedSet`, `exists_subset_compl_farness_le`, `exists_optimalGCCM_subset_compl` |
| `ILPind` correctness (`main.tex:222-254, 600`) | `ILPIndFeasible`, `ilpIndObj`, `ILPIndSufficient`, `ilpInd_sufficient_optimal_isOptimalGCCM` |
| Cut-vertex / degree-1 absorption (`main.tex:371-407, 456-530`) | `IsAbsorbedComponent`, `cutVertex_component_isAbsorbedComponent`, `degree_one_isAbsorbedComponent`, `ValidAbsorption`, `absorbCount` |
| Grover's reduced ILP, Eqs. (6)–(11) (`main.tex:542-555`) | `ReducedILPFeasible`, `reducedILPObj`, `ReducedILPSufficient`, `ReducedILPOptimal` |
| Eqs. (12)–(15) lifting & objective identity (`main.tex:611-664`) | `liftedBound`, `liftedAssignment`, `absorbed_cost_identity`, `reducedILPObj_eq_ilpIndObj_lifted`, `liftedAssignment_optimal` |
| **Theorem 1**: Grover reduced ILP correctness (`main.tex:603-606`) | `grover_reduced_ilp_correct` |
| **Algorithm 1 (`grover`)** termination, optimality & $k=1$ shortcut (`main.tex:330, 563-595`) | `groverInitBound`, `groverUpdateBound`, `grover_opt_one_iteration_sufficient`, `grover_loop_terminates_and_optimal`, `greedy_exact_k_one` |
| Restricted swap local search 5-approximation (`main.tex:673-685`) | `IsSwapLocalOpt`, `restricted_local_opt_farness_le_five_mul`, `restricted_local_opt_closeness_ge_one_fifth`, `restricted_local_opt_closenessConst_ge_one_fifth`, `restrictedLocalSearch_farness_le_five_mul` |
| Gong et al. (2021) $(1 - e^{-\gamma})$ greedy guarantee (`main.tex:813-820`) | `HasSubmodularityRatio`, `HasGenericSubmodularityRatio`, `hasGenericSubmodularityRatio_one_iff_isSubmodular`, `greedy_approx_of_submodularityRatio`, `submodularGreedy_approx_of_genericSubmodularityRatio` |
| **Theorem 2 (`greedy_theorem`)**: `Greedy` has no approximation guarantee (`main.tex:697-808`) | `greedyCounterGraph`, `counter_step1_unique_min`, `counter_step2_strict_min`, `counter_greedy_run_eq`, `counter_farness_ratio`, `greedy_no_approximation_guarantee`, `submodularGreedy_no_approximation_guarantee` |
| General-$k$ ($k \ge 2$) flower-graph extension (`main.tex:809-811`) | `flowerGraph`, `flower_step1_unique_min`, `flower_farness_ge_of_center_mem`, `flower_opt_farness_le`, `greedy_no_approximation_guarantee_general_k`, `submodularGreedy_no_approximation_guarantee_general_k` |
| **Corollary 1**: arbitrarily small submodularity ratio (`main.tex:815-821`) | `groupCloseness_submodularityRatio_arbitrarily_small`, `groupCloseness_norm_submodularityRatio_arbitrarily_small` |
| Figure 1(a) non-vacuity witness (`main.tex:371-407`) | `fig1aGraph`, `fig1a_grover_and_localSearch_nonvacuity` |

## Formalization Notes

1. **Index range of the valid-distance constraint Eq. (11) (`main.tex:546` vs. `main.tex:241-242`, `arXiv:2603.25642`)**:
   In the reduced ILP display, Eq. (11) (`main.tex:546`) writes
   $x_{v, i} \le \sum_{w \in V \setminus D, \mathrm{dist}(v, w) = i} x_{w, 0}$ for all
   $i \in \{0, \dots, \widetilde{d}(v)\}$, whereas the paper's semantic specification
   (`main.tex:241-242`) defines $x_{v, \widetilde{d}(v)} = 1$ to represent the overflow bin
   $\mathrm{dist}(v, S^*) \ge \widetilde{d}(v)$ (so the equality-distance upper bound applies only
   for $i < \widetilde{d}(v)$). Enforcing Eq. (11) literally at $i = \widetilde{d}(v)$ excludes
   globally optimal solutions and falsifies Theorem 1, as verified by the 9-vertex connected
   counterexample `Papers.arxiv_2603_25642.literal_eq6_counterexample` ($k = 1$,
   $D = A = \emptyset$, exact Grover initialization
   $\widetilde{d}(v) = \max\{2, \mathrm{dist}(v, \{1\}) + 1\}$, where `{1}` is feasible, optimal,
   and sufficient with $f(\{1\}) = 13$, while $f(\{6\}) = 11$). Restricting `valid_distance` to
   $i < \widetilde{d}(v)$ (along with $1 \le \widetilde{d}(v)$ for $v \notin A$, which holds
   automatically for Grover's $\widetilde{d}(v) \ge 2$) matches `main.tex:241-242` and makes
   Theorem 1 (`grover_reduced_ilp_correct`) and Algorithm 1 (`grover_loop_terminates_and_optimal`)
   hold without exception.

2. **Monotonicity of group closeness in Corollary 1 (`main.tex:149, 154, 808, 813-821`, `arXiv:2603.25642`)**:
   The proof of Corollary 1 (`main.tex:818-821`) invokes Gong et al. (2021)'s $(1 - e^{-\gamma})$
   guarantee for non-negative monotone set functions. With the variable numerator $|V| - |S|$ in
   Eq. (2) (`main.tex:149`), $c(S) = \frac{|V| - |S|}{f(S)}$ is not monotone on $2^V$: on the
   4-vertex path $P_4$, $\{1\} \subseteq \{0, 1\}$ satisfies $c(\{0, 1\}) = 2/3 < 3/4 = c(\{1\})$
   (`Papers.arxiv_2603_25642.groupCloseness_not_monotone`). By contrast, the constant-numerator
   form $c_x(S) = x / f(S)$ ($x > 0$, noted at `main.tex:154, 808`, extended by $c_x(\emptyset) = 0$
   and $c_x(V) = x$) is non-negative and monotone on all of $2^V$ (`groupClosenessConst_monotone`),
   so Gong et al. (2021)'s $(1 - e^{-\gamma})$ theorem applies directly to prove
   `groupCloseness_submodularityRatio_arbitrarily_small`. For completeness,
   `groupCloseness_norm_submodularityRatio_arbitrarily_small` additionally shows directly (via
   $S = \emptyset, T = \{e_1, e_2\}$ on $G_r$) that any $\gamma$ satisfying the submodularity-ratio
   inequality for the variable-numerator function `groupCloseness` also vanishes as $O(1/r)$.
