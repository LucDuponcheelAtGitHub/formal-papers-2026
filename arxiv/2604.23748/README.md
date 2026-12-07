# Enforcing TSP-Optimality in Fair Vehicle Routing by Cutting Planes (`arXiv:2604.23748v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete Lean 4 (`v4.36.0`) formalization of the mathematical formulations, cutting-plane validity theorems, and illustrative examples in Bart van Rossum, Rui Chen, and Andrea Lodi, *Enforcing TSP-Optimality in Fair Vehicle Routing by Cutting Planes* (`arXiv:2604.23748v1`, submitted `2026-04-26`).

All definitions and theorems are proved **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero external axioms or megatheorems.

## Formalization Notes

The notes below record formalization notes and minor statement clarifications identified while formalizing Bart van Rossum, Rui Chen, and Andrea Lodi, *Enforcing TSP-Optimality in Fair Vehicle Routing by Cutting Planes* (`arXiv:2604.23748v1`, compiled source `main.tex`). No mathematical discrepancies were found in the compiled theorems or proofs of the paper.

### 1. Big-$M$ Lower-Bound Threshold in Constraint `(1f)` (Section 3.1, `\eqref{eq:fcvrp_customer_min}`)

- **Compiled source (`main.tex:119-120`)**: Constraint `(1f)` is stated as
  $$M\Bigl(1 - \sum_{r \in R} b_{ir} x_r\Bigr) + \sum_{r \in R} l_r b_{ir} x_r \ge \gamma \quad \forall i \in N$$
  without specifying a quantitative lower bound on the constant $M$.
- **Clarification**:
  1. In the forward direction, every binary MILP-feasible point $(\eta, \gamma, x)$ satisfies $\gamma \le l_r \le \eta$ for all selected routes $r$ (`IsMILPFeasible.length_mem_Icc`) and therefore $\mathrm{range}(S) \le \eta - \gamma$ (`IsMILPFeasible.solutionRange_le`) unconditionally for every $M \in \mathbb{R}$.
  2. In the reverse direction, when some customer $i \in N$ is not the last customer of any selected route ($\sum_{r \in R} b_{ir} x_r = 0$, which occurs whenever $|N| > K$), `(1f)` reduces to $M \ge \gamma$ (`IsFeasibleSolution.le_bigM_of_exists_not_last`). Thus, embedding every feasible solution $S$ at $\gamma = \min_{r \in S} l_r$ requires $M \ge \min_{r \in S} l_r$ (which holds uniformly across all feasible solutions whenever $M \ge \max_{r \in R} l_r$, e.g., $M = L$). Both directions are formalized explicitly in `Papers.arxiv_2604_23748.Formulation`.

### 2. Separate Validity of Forward and Backward Lifted Cuts (Section 4.3, `\eqref{eq:lifted_cut}` and `\eqref{eq:backward_lifted_cut}`)

- **Compiled source (`main.tex:202, 249-251`)**: The paper states the forward-lifted inequality `\eqref{eq:lifted_cut}` and the backward-lifted inequality `\eqref{eq:backward_lifted_cut}` separately and remarks at `main.tex:251`: *"In our implementation, we apply both forward and backward lifting to each cut."*
- **Clarification**: Applying both lifting procedures produces **two** valid inequalities—`\eqref{eq:lifted_cut}` and `\eqref{eq:backward_lifted_cut}`—rather than a single inequality combining $\bigcup_{h=1}^{p-1} \Delta^+_h(P)$ and $\bigcup_{h=2}^{p} \Delta^-_h(P)$ on the same left-hand side with right-hand side $|A(P)| - 1$. Indeed, for a path $P = (v_1, v_2, v_3)$ with $|A(P)| = 2$, a TSP-optimal route $(0, v_3, v_2, v_1, 0)$ uses both $(v_3, v_2) \in \Delta^{E,-}_2(P)$ and $(v_2, v_1) \in \Delta^{E,+}_2(P)$, giving $x(A(P)) + x(\Delta^+ \cup \Delta^-) = 0 + 2 = 2 > 1$. Formalizing `\eqref{eq:lifted_cut}` (`IsForwardLiftedCutSatisfied`) and `\eqref{eq:backward_lifted_cut}` (`IsBackwardLiftedCutSatisfied`) as separate valid cuts in `Papers.arxiv_2604_23748.Lifting` captures the paper's construction faithfully.

## Source & Attribution

- **Title**: *Enforcing TSP-Optimality in Fair Vehicle Routing by Cutting Planes*
- **Author(s)**: Bart van Rossum, Rui Chen, Andrea Lodi
- **Copyright**: Copyright © 2026 Bart van Rossum, Rui Chen, Andrea Lodi (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2604.23748 (`arXiv:2604.23748v1`); arXiv math.OC (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Limitations

- **Formalized under standard Lean axioms**:
  - **Section 2**: Capacitated vehicle routing instances (`CVRPInstance`), admissibility, elementary routes (`Route`, `FeasibleRoute`), feasible F-CVRP solutions (`IsFeasibleSolution`), the range objective (`solutionRange`), TSP-optimality and TSP-violation (`IsTSPOptimalRoute`, `IsTSPViolatingRoute`, `IsFVRPTSPSolution`), exact dynamic-programming characterization via the general Held–Karp subset dynamic program (`PaperLib.Optimization.Combinatorial.HeldKarp`), and route infix surgery (`not_isTSPOptimalRoute_of_infix_isTSPViolatingPath`).
  - **Section 3**: Route-based MILP formulation `(1a)–(1g)` (`IsMILPFeasible`, `IsTSPMILPFeasible`) and exact bijections with F-CVRP and F-CVRP-TSP solutions; master LP dual variables (`DualVars`), reduced cost `\eqref{eq:reduced_cost}` (`reducedCost_eq_of_lastCustomer`), arc-weight decomposition (`reducedCost_eq_pathWeight`), cut robustness (`reducedCost_minus_tspCutDuals_eq_pathWeight`), and acyclicity of the load-expanded graph (`loadExpanded_acyclic`); range, last-customer, and arc branching rules with triangle-inequality completion lower bounds (`not_isWithinLengthBounds_of_prefix_tri_gt`); and Held–Karp postprocessing soundness and lower-bound transfer (`IsFeasibleSolution.isFVRPTSPSolution_postprocessSolution`, `le_solutionRange_of_isFVRPTSPSolution`).
  - **Section 4**: Base TSP-optimality cuts `\eqref{eq:tsp_cut}` (`IsTSPCutSatisfied`), customer degree conservation, sufficiency of all TSP-optimality cuts for integer F-CVRP-TSP feasibility (`isTSPMILPFeasible_iff_forall_tspCut`), BFS separation pruning monotonicity (`cutViolationDeficit_append_singleton_le`) and Held–Karp separation test (`violates_tsp_cut_and_violating_iff_heldKarp`), forward lifting (`forwardElemLift`, `forwardTSPLift`, `forwardCapLift`) and **Proposition 1** (`forward_lifted_cut_valid_of_isTSPMILPFeasible`, `forward_lifted_cut_valid_of_isFVRPTSPSolution`), backward lifting (`backward_lifted_cut_valid_of_isTSPMILPFeasible`, `backward_lifted_cut_valid_of_isFVRPTSPSolution`), and restricted master primal heuristic pool soundness (`isTSPMILPFeasible_of_support_subset_tspOptimalPool`).
  - **Figures 1–2**: Concrete 8-node instance demonstrating range non-monotonicity (`227` vs. `87`) and joint MILP non-vacuity (`example_range_nonmonotone`, `exampleInst_exists_isTSPMILPFeasible`), and concrete 5-node instance computing the exact forward-lifted arc set and strict dominance over the base TSP-optimality cut (`liftingInst_forwardLiftSet_eq`, `liftingInst_forwardLiftedCut_strictly_stronger`).
- **Outside formal scope**: Section 5 (`\label{sec:experiments}`, `tables/resultsTable.tex`) reports empirical Java/CPLEX computational benchmarks and CPU runtimes on 180 instances, and Section 3.3 mentions a heuristic separation routine for rounded capacity inequalities from Lysgaard et al. (2004); these empirical benchmarks and external heuristic subroutines are not formalized.

## Module Architecture

| Module | Role |
|:--- |:--- |
| `PaperLib.Optimization.Combinatorial.HeldKarp` | Reusable Held–Karp subset dynamic program `Optimization.heldKarpDP`, path-weight infix replacement algebra, and exact shortest-path/closed-tour optimality theorems over arbitrary linearly ordered commutative monoids. |
| `Papers.arxiv_2604_23748.Defs` | Core F-CVRP and F-CVRP-TSP definitions (`CVRPInstance`, `Route`, `FeasibleRoute`, `IsFeasibleSolution`, `solutionRange`, `IsTSPOptimalRoute`, `IsFVRPTSPSolution`, `IsRouteSubpath`, `IsTSPViolatingPath`), Held–Karp equivalence, and infix surgery. |
| `Papers.arxiv_2604_23748.Formulation` | Route-based MILP `(1a)–(1g)` (`IsMILPFeasible`, `IsTSPMILPFeasible`), solution bijections, range/last-customer/arc branching, completion lower bounds, and Held–Karp postprocessing heuristic. |
| `Papers.arxiv_2604_23748.Pricing` | Master LP duals (`DualVars`), reduced cost `\eqref{eq:reduced_cost}`, arc decomposition per last customer, cut robustness, and acyclicity of the load-expanded pricing DAG. |
| `Papers.arxiv_2604_23748.CutsAndSeparation` | Arc flows (`arcFlow`, `arcSetFlow`), customer degree conservation, base TSP-optimality cuts `\eqref{eq:tsp_cut}`, BFS separation pruning monotonicity, and TSP-optimal restricted master heuristic pool. |
| `Papers.arxiv_2604_23748.Lifting` | Forward lifting sets, Proposition 1 (`\eqref{eq:lifted_cut}` validity by induction), backward lifting sets, and `\eqref{eq:backward_lifted_cut}` validity by reverse induction. |
| `Papers.arxiv_2604_23748.Examples` | Concrete Figure 1 instance (`227` vs. `87` range non-monotonicity and joint non-vacuity) and Figure 2 5-vertex instance. |
| `Papers.arxiv_2604_23748.LiftingWitness` | Exact forward-lifted arc set evaluation and strict dominance witness for `\eqref{eq:lifted_cut}` over `\eqref{eq:tsp_cut}` on the Figure 2 instance. |
| `Papers.arxiv_2604_23748` | Root re-export module importing all seven paper modules. |

## Paper-to-Lean Correspondence

| Paper Reference (`arXiv:2604.23748v1`) | Lean Declaration(s) |
|:--- |:--- |
| Section 2: CVRP instance, routes, range, TSP-optimality | `CVRPInstance`, `CVRPInstance.IsAdmissible`, `Route`, `FeasibleRoute`, `IsFeasibleSolution`, `solutionRange`, `IsTSPOptimalRoute`, `IsFVRPTSPSolution` |
| Section 3.1 (`\label{subsec:formulation}`, `\eqref{eq:formulation}` `(1a)–(1g)`) | `IsMILPFeasible`, `IsTSPMILPFeasible`, `isFeasibleSolution_iff_exists_isMILPFeasible`, `isFVRPTSPSolution_iff_exists_isTSPMILPFeasible` |
| Section 3.2 (`\label{subsec:colgen}`, `\eqref{eq:reduced_cost}`, load-expanded DAG) | `DualVars`, `reducedCost`, `reducedCost_eq_of_lastCustomer`, `reducedCost_eq_pathWeight`, `LoadNode`, `IsLoadArc`, `loadExpanded_acyclic` |
| Section 3.3: branching & completion bounds | `IsWithinLengthBounds`, `IsBranchRestrictedRoute`, `IsMILPFeasible.isWithinLengthBounds_of_bounds`, `not_isWithinLengthBounds_of_prefix_completion_gt`, `not_isWithinLengthBounds_of_prefix_tri_gt` |
| Section 3.4: Held–Karp postprocessing | `Optimization.heldKarpDP`, `postprocessRoute`, `postprocessSolution`, `IsFeasibleSolution.isFVRPTSPSolution_postprocessSolution`, `le_solutionRange_of_isFVRPTSPSolution` |
| Section 4.1 (`\label{subsec:cuts}`, `\eqref{eq:tsp_cut}`, robustness) | `arcFlow`, `IsTSPCutSatisfied`, `tsp_cut_valid_of_isFVRPTSPSolution`, `isTSPMILPFeasible_iff_forall_tspCut`, `reducedCost_minus_tspCutDuals_eq_pathWeight` |
| Section 4.2: BFS pruning & separation | `cutViolationDeficit`, `cutViolationDeficit_append_singleton_le`, `not_isTSPViolatingPath_of_length_le_two`, `violates_tsp_cut_and_violating_iff_heldKarp` |
| Section 4.3: forward lifting & **Proposition 1** (`\eqref{eq:lifted_cut}`) | `forwardElemLift`, `forwardTSPLift`, `forwardCapLift`, `forwardLiftStep`, `forwardLiftSet`, `IsForwardLiftedCutSatisfied`, `forward_lifted_cut_lhs_eq_sum`, `forward_lifted_cut_valid_of_isTSPMILPFeasible`, `forward_lifted_cut_valid_of_isFVRPTSPSolution` |
| Section 4.3 (`\eqref{eq:backward_lifted_cut}`): backward lifting | `backwardElemLift`, `backwardTSPLift`, `backwardCapLift`, `backwardLiftStep`, `backwardLiftSet`, `IsBackwardLiftedCutSatisfied`, `backward_lifted_cut_valid_of_isTSPMILPFeasible`, `backward_lifted_cut_valid_of_isFVRPTSPSolution` |
| Section 4.4: RMH TSP-optimal pool | `tspOptimalPool`, `isTSPMILPFeasible_of_support_subset_tspOptimalPool` |
| Figure 1 (`\label{fig:tsp_suboptimality}`, `figures/example.tex`) | `exampleInst`, `exampleTSPOptSol_isFVRPTSPSolution`, `exampleTSPOptSol_range`, `exampleTSPViolSol_range`, `example_range_nonmonotone` |
| Figure 2 (`\label{fig:lifting}`, `figures/lifting.tex`) | `liftingInst`, `liftingInst_isTSPViolating_P`, `liftingInst_isTSPViolating_ext`, `liftingInst_forwardLiftSet_eq`, `liftingInst_forwardLiftedCut_strictly_stronger` |
