# Linear-Time Transformations Between Connectivity Maintenance and Points Spreading on Linear and Cyclic Domains (`arXiv:2608.22219`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Linear-Time Transformations Between Connectivity Maintenance and Points Spreading on Linear and Cyclic Domains* by Nicolás Honorato-Droguett (`arXiv:2608.22219`), verified unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero custom axioms.

## Source & Attribution

- **Title**: *Linear-Time Transformations Between Connectivity Maintenance and Points Spreading on Linear and Cyclic Domains*
- **Author(s)**: Nicolás Honorato-Droguett
- **Copyright**: \Copyright{Nicolás Honorato-Droguett}
- **Source**: https://arxiv.org/abs/2608.22219 (`arXiv:2608.22219v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Mathematical Carriers

All declarations live in `namespace Papers.arxiv_2608_22219` and build directly on canonical upstream carriers:

- **Closed cycle domain**: `AddCircle L` (`Mathlib.Analysis.Normed.Group.AddCircle`), with the paper's clockwise/counterclockwise arc distance `min (cwArc L hL p q) (cwArc L hL q p)` proved equal to Mathlib's `NormedAddCommGroup` metric `dist p q` (`min_cwArc_eq_dist`).
- **Linear domain & order preservation**: `Fin n → ℝ` with `Tuple.sort` / `Tuple.monotone_sort` / `Tuple.unique_monotone` (`Mathlib.Data.Fin.Tuple.Sort`), proving order-preservation rearrangement inequalities for both `cost₁` (min-sum) and `cost∞` (min-max).
- **Real-RAM operation complexity**: `Cslib.FreeM RealRAMOp` (`Cslib.Algorithms.Lean.Query.FreeM`), counting exact Real-RAM arithmetic and comparison queries via `FreeM.countQueries` under the honest oracle `RealRAMOp.honest`.
- **Unconditional $O(n \log n)$ algorithmic corollaries**: Both Corollary 1 (cyclic min-sum Connectivity-Maintenance) and Corollary 2 (linear min-sum Connectivity-Maintenance) are proved unconditionally under standard Lean axioms by constructing an explicit `O(n log n)` leftist-heap slope-trick solver (`linearIsoM`) for linear $L_1$ isotonic regression and proving a tripled-array reduction (`tripled_cyclic_iso_optimal`) solving cyclic $L_1$ isotonic regression in $O(n \log n)$ Real-RAM operations.

## Paper-to-Lean Correspondence

| Paper item (`main.tex`) | Lean declaration(s) in `Papers.arxiv_2608_22219` | Module |
| :--- | :--- | :--- |
| Section 2: Cyclic metric, linear/cyclic gaps, costs, feasibility, `OPT` | `min_cwArc_eq_dist`, `lineGap`, `lineCost`, `IsLineConnFeasible`, `IsLineSpreadFeasible`, `optLineConn`, `optLineSpread`, `cyclicGap`, `cyclicCost`, `IsCyclicConnFeasible`, `IsCyclicSpreadFeasible`, `optCyclicConn`, `optCyclicSpread` | `Defs` |
| Section 2: Order preservation & existence of optimal solutions | `line_rearrangement`, `optLineConn_eq_ordered`, `optLineSpread_eq_ordered`, `exists_optimal_cyclicConn`, `exists_optimal_cyclicSpread`, `cyclicConn_feasible_iff_length_le`, `cyclicSpread_feasible_iff_length_ge` | `BasicLemmas` |
| **Claim 1** (`\label{claim:not_crossing_origin}`, L294–296) | `claim_not_crossing_origin_conn`, `claim_not_crossing_origin_spread` | `CyclicUnwrap` |
| **Theorem 1** (`\label{thm:conn-edg-cyclic}`, L246–248) | `thm_conn_edg_cyclic`, `thm_conn_edg_cyclic_conn_to_spread`, `thm_conn_edg_cyclic_spread_to_conn`, `cyclicTransformM`, `count_cyclicTransformM`, `cyclicRecoverM`, `count_cyclicRecoverM` | `Cyclic` |
| **Corollary 1** (L409–411) | `cor_cyclic_min_sum_connectivity_nlogn`, `cyclicMinSumConnectivityM`, `count_cyclicMinSumConnectivityM`, `cyclicMinSumSpreadingM` | `Algorithms` (`CyclicIso`, `IsotonicAlgo`) |
| **Lemma 1** (`\label{lem:bounded_gap_line}`, L438–440) | `lem_bounded_gap_line`, `indLineSpread_gap_le_of_minCostOne` | `Linear` |
| **Theorem 2** (`\label{thm:conn-edg-line}`, L481–484) | `thm_conn_edg_line`, `lineTransformM`, `count_lineTransformM`, `lineRecoverM`, `count_lineRecoverM` | `Linear` |
| **Corollary 2** (L526–528) | `cor_linear_min_sum_connectivity_nlogn`, `linearMinSumConnectivityM`, `count_linearMinSumConnectivityM`, `linearMinSumSpreadingM` | `Algorithms` (`IsotonicAlgo`) |
| **Equation (1)** (`\label{eq:bounded_gap_line-individual}`, L561–564) | `lem_bounded_gap_line_individual` | `Linear` |
| **Theorem 3** (`\label{thm:conn-edg-line-individual}`, L568–571) | `thm_conn_edg_line_individual`, `thm_conn_edg_line_individual_conn_to_spread`, `thm_conn_edg_line_individual_spread_to_conn`, `indLineTransformM`, `count_indLineTransformM`, `indLineRecoverM`, `count_indLineRecoverM` | `Linear` |
| Figures 1 & 4 worked examples and joint non-vacuity witnesses | `fig1_cyclic_transform_eq`, `fig1_cyclic_witness`, `cyclic_spread_to_conn_witness`, `fig4_linear_transform_eq`, `fig4_linear_witness`, `ind_linear_witness` | `Witnesses` |

## Module Structure

- [`Papers/arxiv_2608_22219.lean`](Papers/arxiv_2608_22219/): top-level umbrella importing all modules below.
- [`Defs.lean`](Papers/arxiv_2608_22219/Defs.lean): core linear, individual-threshold linear, and cyclic (`AddCircle L`) definitions and the `Cslib.FreeM RealRAMOp` operation model.
- [`BasicLemmas.lean`](Papers/arxiv_2608_22219/BasicLemmas.lean): line rearrangement inequalities, compactness existence of optimal solutions, and cyclic gap/feasibility equivalences.
- [`CyclicUnwrap.lean`](Papers/arxiv_2608_22219/CyclicUnwrap.lean): **Claim 1** (uncrossed point for optimal cyclic solutions) and unwrapped optimal lifts.
- [`Cyclic.lean`](Papers/arxiv_2608_22219/Cyclic.lean): **Theorem 1** (bidirectional cyclic reduction) and `O(n)` Real-RAM transformation and recovery programs.
- [`Linear.lean`](Papers/arxiv_2608_22219/Linear.lean): **Lemma 1**, **Equation (1)**, **Theorem 2**, **Theorem 3**, and `O(n)` Real-RAM programs for uniform and individual-threshold linear instances.
- [`IsotonicAlgo.lean`](Papers/arxiv_2608_22219/IsotonicAlgo.lean): finite threshold-decomposition optimality criterion, leftist max-heap in `Cslib.FreeM RealRAMOp`, and `O(n log n)` slope-trick linear $L_1$ isotonic regression (`linearIsoM`).
- [`CyclicIso.lean`](Papers/arxiv_2608_22219/CyclicIso.lean): tripled-array theorem (`tripled_cyclic_iso_optimal`) solving cyclic $L_1$ isotonic regression via `linearIsoM` on `(a - W, a, a + W)`.
- [`Algorithms.lean`](Papers/arxiv_2608_22219/Algorithms.lean): **Corollary 1** and **Corollary 2** (`O(n log n)` min-sum Connectivity-Maintenance solvers on cycles and lines).
- [`Witnesses.lean`](Papers/arxiv_2608_22219/Witnesses.lean): exact verification of Figures 1 and 4 and non-degenerate joint-hypothesis witnesses for all main results.
