# Integrated Packing, Placement, Scheduling, and Routing of Personalized Production (`arXiv:2604.21029v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical models, complexity theorem, makespan lower bound,
worked placement/MIS examples, and deterministic routing/DAG properties from Korladinov, Novák,
Hanzálek, Sonntag, and Štěpánek, *Integrated packing, placement, scheduling, and routing of
personalized production: a pharmaceutical Industry 4.0 use-case with a planar transport system*
(`arXiv:2604.21029v1`).

## Formalization Notes

The notes below record mathematical discrepancies identified during the formalization of
Viktor Emil Korladinov, Antonín Novák, Zdeněk Hanzálek, Erik Sonntag, and František Štěpánek,
*Integrated packing, placement, scheduling, and routing of personalized production: a pharmaceutical
Industry 4.0 use-case with a planar transport system* (`arXiv:2604.21029v1`,
https://arxiv.org/abs/2604.21029).

All line numbers and labels refer to the compiled LaTeX source
`main_arxiv.tex` (`arXiv:2604.21029v1`).

---

### 1. Proposition 1 (Section 5.1): Off-by-one step threshold (`q` vs. `q + 1`) and `q = 1` same-interface route

- **Source location**: `main_arxiv.tex`, Section 5.1 (`Complexity of the Placement problem`),
  Proposition 1 and its proof (lines 680–758, `arXiv:2604.21029v1`).
- **Note**:
  1. In the reduction from Exact 3-Cover (`|U| = 3q`, `|F| = k`, each `|S_i| = 3`) to
     `Placement` on a line layout of `k + 2` tiles with 2 interfaces and a single order requiring
     all drugs `U`, line 703 claims that X3C has a solution if and only if there is a placement
     with cost `q` mover steps, and lines 707–749 place the two interfaces at `(1, 1)` and
     `(1, q + 2)` with the `q` cover tiles between them and state that the path from `(1, 1)` to
     `(1, q + 2)` has cost `q`. Under the Manhattan step metric of Eq. (5.1) (`main_arxiv.tex:615`),
     the distance from `(1, 1)` to `(1, q + 2)` is `(q + 2) - 1 = q + 1`, and more generally any
     route starting at an interface, visiting at least `q` distinct dispensing tiles, and ending
     at an interface takes at least `q + 1` steps whenever `q ≥ 1`. Consequently, every positive
     X3C instance with `q ≥ 1` maps to a negative instance under the literal threshold `q`.
  2. Line 755 states that no optimal placement route can start and finish at the same interface
     location. This holds for every `q ≥ 2` (since any closed line-layout route visiting at least
     `q` distinct dispensing tiles has length at least `2q > q + 1`), whereas at `q = 1` a closed
     route starting and ending at `(1, 1)` and visiting the single cover tile at `(1, 2)` achieves
     the exact optimal cost `2 = q + 1`.
  3. Line 709 also contains a minor coordinate typo `(2, q+2)` for `(1, q+3)` on the line layout
     `{(1, 1), ..., (1, k+2)}`.
- **Lean counterexample & witness**:
  - `Papers.arxiv_2604_21029.x3c_literal_threshold_q_not_mem` and
    `Papers.arxiv_2604_21029.x3c_literal_threshold_q_counterexample`
    (`Papers/arxiv_2604_21029/PlacementComplexity.lean`): prove that every well-formed X3C
    instance with `0 < I.numElts` fails the literal threshold-`q` placement decision predicate,
    exhibited concretely on `Computability.yesWitnessExactThreeCover` (`|U| = 3`, `q = 1`).
  - `Papers.arxiv_2604_21029.exists_x3c_q_one_same_iface_optimal`
    (`Papers/arxiv_2604_21029/PlacementComplexity.lean`): exhibits a placement on `lineLayout 3`
    for `q = 1` whose optimal SHPPN cost `2 = q + 1` is attained by a route starting and ending at
    the same interface.
- **Formalized statement**: Using the exact threshold `q + 1` in `exactThreeCoverToPlacement`
  restores full equivalence (`exactThreeCoverToPlacement_mem_iff`,
  `exactThreeCoverToPlacement_mem_line_iff`), with same-interface routes ruled out for `q ≥ 2`
  (`x3c_same_iface_impossible_of_two_le`), and yields an unconditional proof of Proposition 1
  (`isNPHard_placementDecision`, `isNPHard_linePlacementDecision`).

---

### 2. Appendix B Eq. (B.4): Tile-load index bound `n_tiles - n_inter` vs. `n_tiles`

- **Source location**: `main_arxiv.tex`, Appendix B,
  Eq. (B.4) (line 1330, `arXiv:2604.21029v1`).
- **Note**: Throughout Section 4 (Eqs. 4.2–4.10, `main_arxiv.tex:332–350`) and Appendix B
  Eqs. (B.1)–(B.3) and (B.5) (`main_arxiv.tex:1324–1334`), `n_tiles` already denotes the number of
  dispensing tiles excluding the `n_inter` interface tiles. However, Eq. (B.4) restricts the
  tile-load cap `\sum_{g \in \mathcal{G}} \hat{\pi}_g y_{k,g} \le \hat{\mu}_{\max}` to
  `k \in \{1, \dots, n_{\text{tiles}} - n_{\text{inter}}\}`. Whenever `n_inter ≥ 1`, this leaves
  dispensing tiles `k > n_tiles - n_inter` without a load cap, allowing Phase-2 solutions whose
  maximum tile utilization strictly exceeds the Phase-1 bound `\hat{\mu}_{\max}` despite the
  prose statement (lines 1309, 1342) that Phase 2 preserves `\hat{\mu}_{\max}`.
- **Lean counterexample**:
  - `Papers.arxiv_2604_21029.exists_literalB4_exceeds_hatMaxLoad`
    (`Papers/arxiv_2604_21029/Packing.lean`): constructs a Phase-1 feasible 3-drug, 2-tile
    packing instance (`nTiles = 2`, `nInter = 1`, `\hat{\mu}_{\max} = 2`) together with a Phase-2
    assignment satisfying `CorrelationFeasibleLiteralB4` whose load on tile `k = 1` equals `3 > 2`.
- **Formalized statement**: Enforcing the tile-load cap over all dispensing tiles `k : Fin nTiles`
  (`CorrelationFeasible`) preserves Phase-1 feasibility and `\hat{\mu}_{\max}` exactly
  (`PackingFeasible.toCorrelationFeasible`, `CorrelationFeasible.toPackingFeasible`).

## Source & Attribution

- **Title**: *Integrated packing, placement, scheduling, and routing of personalized production: a pharmaceutical Industry 4.0 use-case with a planar transport system*
- **Author(s)**: Viktor Emil Korladinov, Antonín Novák, Zdeněk Hanzálek, Erik Sonntag, František Štěpánek
- **Copyright**: Copyright © 2026 Viktor Emil Korladinov, Antonín Novák, Zdeněk Hanzálek, Erik Sonntag, František Štěpánek (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2604.21029 (`arXiv:2604.21029v1`); arXiv math.OC (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Formalized coverage**:
  - Section 2 (`Problem Statement`): 2D lattice layouts (`line`, `doubleline`, `ring`, `square`),
    Manhattan metric, bijective tile/interface placements, and order feasibility.
  - Section 4 & Appendix B (`Packing Problem` & `Maximization of Pairwise Correlations`):
    Phase-1 MIQP (`Eqs. 4.1–4.11`), load conservation, average-demand lower bound, dispenser
    budget monotonicity, Phase-2 correlation MIQP (`Eqs. B.1–B.5`), exact preservation of Phase-1
    optimality under the repaired tile-load range, and a concrete counterexample for literal
    Eq. (B.4).
  - Section 5 (`Placement Problem`, Figure 6, `Proposition 1`): SHPPN and one-dispenser-per-drug
    permutation route equivalence (`Eqs. 5.1–5.2`), exact verification of the $4 \times 4 \sim 2$
    worked placement example (`shppnCost = 3, 6, 3`, `placementObj = 4`), and polynomial-time
    Karp reduction from Exact 3-Cover (`Computability.exactThreeCoverLanguage`) establishing
    `Computability.IsNPHard` for both general and line-layout `Placement` (using the corrected
    step-count threshold `q + 1`, with counterexample for literal threshold `q` and same-interface
    boundary analysis at `q = 1` vs. `q ≥ 2`).
  - Section 6 (`Scheduling Problem`, `Proposition 2`): Operational CP model (`Eqs. 6.1–6.8`),
    equivalence between sequence-based and pairwise CP feasibility, and Proposition 2
    (`SHPPN lower bound`, `Eqs. 6.9–6.10`) stated directly against canonical parallel-machine
    scheduling (`Scheduling.optimalUniformMakespan`), together with tightness and dispenser-contention
    strict-gap witnesses.
  - Section 7 (`Routing Problem`): Geometric rotation clearance (Figure 10), resting-site
    Maximum Independent Set graph (`SimpleGraph.indepNum`, double-counting upper bound, and exact
    `indepNum = 9` verification of Figure 11), resting-site assignment ILP equivalence for
    site-dependent resting-window overlaps (Section 7.2, Figure 12), weighted conflict-resolution
    DAG longest-path optimality, monotonicity, fixed-point invariance, and bounded finite-step
    stabilization (Section 7.3, Figure 13), and forward DAG-based batch schedule merging
    (Section 7.4).
- **Out of scope**: Randomized metaheuristic components (genetic algorithm and Algorithm 1
  inverse-distance stochastic sampling in Section 5.2) and empirical Gurobi/CPLEX benchmark tables
  (Section 8 and Appendix C) are not formalized.
- **Formalization notes**: Two mathematical discrepancies in `arXiv:2604.21029v1` are documented with
  Lean counterexamples and amended theorems in `## Formalization Notes`.

## Module Map

| Paper Section | Lean Module | Key Declarations |
| --- | --- | --- |
| Sections 2, 5 (`Eqs. 5.1–5.2`) | `Papers/arxiv_2604_21029/Basic.lean` | `manhattanDist`, `lineLayout`, `doubleLineLayout`, `squareLayout`, `ringLayout`, `Placement`, `SHPPNRoute`, `DispenserPermRoute`, `shppnCost`, `shppnCost_eq_sInf_dispenserPermRoute`, `placementObj` |
| Section 4, Appendix B (`Eqs. 4.1–4.11`, `B.1–B.5`) | `Papers/arxiv_2604_21029/Packing.lean` | `PackingProblem`, `PackingSolution`, `PackingFeasible`, `PackingFeasible.sum_tileLoad_eq_sum_demand`, `PackingFeasible.avg_demand_le_maxTileLoad`, `correlationObj`, `CorrelationFeasible`, `CorrelationFeasible.toPackingFeasible`, `exists_literalB4_exceeds_hatMaxLoad`, `exists_packing_correlation_improvement` |
| Section 5 (Figure 6) | `Papers/arxiv_2604_21029/PlacementExample.lean` | `examplePacking`, `examplePlacement`, `exampleOrders`, `example_shppnCost_order1`, `example_shppnCost_order2`, `example_shppnCost_order3`, `example_placementObj_eq_four` |
| Section 5.1 (`Proposition 1`) | `Papers/arxiv_2604_21029/PlacementComplexity.lean` | `PlacementDecisionInstance`, `placementDecisionLanguage`, `linePlacementDecisionLanguage`, `encodePlacementDecision`, `exactThreeCoverToPlacement`, `x3c_literal_threshold_q_counterexample`, `exists_x3c_q_one_same_iface_optimal`, `exactThreeCoverToPlacement_mem_line_iff`, `computableInPolyTime_exactThreeCoverToPlacement`, `isNPHard_placementDecision`, `isNPHard_linePlacementDecision` |
| Section 6 (`Eqs. 6.1–6.10`, `Proposition 2`) | `Papers/arxiv_2604_21029/Scheduling.lean` | `OrderOp`, `SchedulingInstance`, `FeasibleSchedule`, `PairwiseCPFeasible`, `scheduleMakespan`, `optimalScheduleMakespan`, `orderPathTime`, `shppn_lower_bound`, `shppn_lower_bound_le_optimalMakespan`, `exists_feasibleSchedule_tight`, `exists_feasibleSchedule_strict_gap` |
| Section 7 (Figures 10–13) | `Papers/arxiv_2604_21029/Routing.lean` | `mover_rotation_clearance`, `restingSiteConflictGraph`, `restingSiteConflictGraph_indepNum_le`, `figMis_indepNum_eq_nine`, `RestingSiteILPFeasible`, `restingSiteILPFeasible_iff_exists_assign`, `dagLongestPath`, `scheduleConflictDag`, `scheduleDag_makespan_minimal`, `scheduleDagStart_interruptions_fixed_point`, `scheduleDag_interruptions_fixed_point`, `exists_scheduleDag_interruptions_stabilizes`, `mergedScheduleDag`, `mergedScheduleDag_isAcyclic`, `dagLongestPath_merged_minimal` |
| Umbrella export | `Papers/arxiv_2604_21029.lean` | Re-exports all six modules under `Papers.arxiv_2604_21029` |
