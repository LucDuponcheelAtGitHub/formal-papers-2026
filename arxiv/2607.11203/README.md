# Randomization Helps in Online Graph Exploration: Breaking the Deterministic Lower Bound on Cycles

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of `arXiv:2607.11203` (*Randomization Helps in Online Graph
Exploration: Breaking the Deterministic Lower Bound on Cycles* by Júlia Baligács, Jan Hązła, and
Lena Volk). All 15 compiled definitions, observations, lemmas, claims, corollaries, and theorems in
`main.tex` are formalized and proved unconditionally with zero
`sorry` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Randomization Helps in Online Graph Exploration: Breaking the Deterministic Lower Bound on Cycles*
- **Author(s)**: Júlia Baligács, Jan Hązła, Lena Volk
- **Copyright**: Copyright © 2026 Júlia Baligács, Jan Hązła, Lena Volk (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2607.11203 (`arXiv:2607.11203v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Architecture & Module Overview

All declarations reside in `namespace Papers.arxiv_2607_11203` and are exported through the root
module [`Papers/arxiv_2607_11203.lean`](Papers/arxiv_2607_11203/Umbrella.lean).

| Module | Contents |
| :--- | :--- |
| [`Cycle.lean`](Papers/arxiv_2607_11203/Cycle.lean) | `WeightedCycle` on `SimpleGraph.cycleGraph n` (`3 ≤ n`), `IsSpanningClosedWalk`, genuine `opt := sInf { walkLength ... }`, `opt_eq_min`, `IsHeavyEdge`, `HasHeavyEdge`, `IsNontrivial`. |
| [`Model.lean`](Papers/arxiv_2607_11203/Model.lean) | Step-by-step online exploration model (`LocalView`, `Action`, `ExecState`, `DetCycleAlg`, `RandCycleAlg`), `expectedCost`, `IsCompetitive`, `competitiveRatio`, and `IsForwardGreedy`. |
| [`Boundary.lean`](Papers/arxiv_2607_11203/Boundary.lean) | Phase-indexed boundary representation (`BoundaryDetAlg`, `BoundaryRandAlg`, `PhaseState`), `HeavyTest` (`heavyTest`), and `RandHeavyTest_α` (`pDir`, `CoinSpace`, `coinMeasure`, `randHeavyTest`). |
| [`BoundaryBridge.lean`](Papers/arxiv_2607_11203/BoundaryBridge.lean) | Step-by-step embedding `BoundaryDetAlg.toDetCycleAlg` and `BoundaryRandAlg.toRandCycleAlg`, cost-preservation theorems, and `heavyTestAlg` / `randHeavyTestAlg`. |
| [`Deterministic.lean`](Papers/arxiv_2607_11203/Deterministic.lean) | `cstar_bound_gen` (`lem:cstar-bound-gen`), `det_bound_competitive_ratio` (`thm:det-bound-comp-rat`), Section 5 Corollary, and exact competitive ratio `(√3 + 1) / 2` of `HeavyTest` (`thm:simpledet`). |
| [`Filtration.lean`](Papers/arxiv_2607_11203/Filtration.lean) | History filtration `historyFiltration`, stopping time `tStop` (`isStoppingTime_tStop`), `forwardGreedy_deterministic_after_tStop` (`obs:tstop`), and the optional-stopping roadmap `potential_function_bound` (`lem:potential_function`). |
| [`Potential.lean`](Papers/arxiv_2607_11203/Potential.lean) | Potential `phiPot` (`rParam`, `gPot`), `potential_start_nonpos` (`obs:potential-start-non-positive`), `last_step_bound` (`lem:last_step`), `stopped_potential_supermartingale` (`lem:supermartingale`), Theorem 2 (`randHeavyTest_half_isCompetitive`, `randHeavyTest_half_competitiveRatio_le`), and strict separation `randHeavyTest_beats_deterministic`. |
| [`WalkCut.lean`](Papers/arxiv_2607_11203/WalkCut.lean) | Edge traversal multiplicities `walkEdgeCount`, cut-crossing parity and lower bounds (`walkCutCrossings`), walk splitting (`det_walk_split`), and prefix execution indistinguishability (`SameExec`). |
| [`YaoLowerBound.lean`](Papers/arxiv_2607_11203/YaoLowerBound.lean) | Yao's minimax lower bound on 4-cycles proving Theorem 3 (`randomized_lower_bound`, `randomized_lower_bound_isCompetitive`). |
| [`LowerBounds.lean`](Papers/arxiv_2607_11203/LowerBounds.lean) | Forward-greedy lower bound construction proving Claim `cl:v-visited-before-u` (`prob_v_visited_before_u`) and Theorem 4 (`forwardGreedy_lower_bound`, `forwardGreedy_lower_bound_isCompetitive`). |

## Upstream Libraries Reused

- **Mathlib**: `SimpleGraph.cycleGraph`, `SimpleGraph.Walk`, `SimpleGraph.walkLength`,
  `MeasureTheory.Filtration`, `MeasureTheory.IsStoppingTime`, `MeasureTheory.condExp`,
  `MeasureTheory.Measure.infinitePi`, `ProbabilityTheory.iIndepFun_infinitePi`,
  `unitInterval.volume_Iio`.
- **TauCeti**: `TauCeti.MeasureTheory.ae_eq_condExp_of_forall_setIntegral_fiber_eq`
  (`TauCeti.MeasureTheory.Function.ConditionalExpectation`).

## Mapping of Paper Claims

| Paper Item (`main.tex`) | Lean Declaration (`Papers.arxiv_2607_11203.*`) | Module |
| :--- | :--- | :--- |
| Theorem 1 (`thm:simpledet`, L178–181) | `heavyTest_competitiveRatio_eq`, `heavyTest_isLeast_competitive` | `Deterministic.lean` |
| Theorem 2 (`thm:distrand`, L186–190) | `randHeavyTest_half_isCompetitive`, `randHeavyTest_half_competitiveRatio_le`, `randHeavyTest_beats_deterministic` | `Potential.lean` |
| Theorem 3 (`thm:lowerbound`, L200–203) | `randomized_lower_bound`, `randomized_lower_bound_isCompetitive` | `YaoLowerBound.lean` |
| Theorem 4 (`thm:lowerbound-specific`, L207–210) | `forwardGreedy_lower_bound`, `forwardGreedy_lower_bound_isCompetitive` | `LowerBounds.lean` |
| Definition (`def:simpledet`, L332–335) | `heavyTest`, `heavyTestAlg` | `Boundary.lean`, `BoundaryBridge.lean` |
| Definition (`def:distrand`, L341–350) | `pDir`, `randHeavyTest`, `randHeavyTestAlg` | `Boundary.lean`, `BoundaryBridge.lean` |
| Observation (`obs:tstop`, L392–395) | `forwardGreedy_deterministic_after_tStop` | `Filtration.lean` |
| Lemma (`lem:potential_function`, L410–428) | `potential_function_integral_bound`, `potential_function_bound` | `Filtration.lean` |
| Observation (`obs:potential-start-non-positive`, L529–532) | `potential_start_nonpos` | `Potential.lean` |
| Lemma (`lem:last_step`, L541–544) | `last_step_bound` | `Potential.lean` |
| Lemma (`lem:supermartingale`, L607–614) | `stopped_potential_supermartingale` | `Potential.lean` |
| Claim (`cl:v-visited-before-u`, L812–816) | `prob_v_visited_before_u` | `LowerBounds.lean` |
| Theorem (`thm:det-bound-comp-rat`, L863–874) | `det_bound_competitive_ratio_det`, `det_bound_competitive_ratio` | `Deterministic.lean` |
| Corollary (Section 5, L878–880) | `heavyTest_isCompetitive`, `heavyTest_competitiveRatio_le`, `heavyTest_competitiveRatio_eq` | `Deterministic.lean` |
| Lemma (`lem:cstar-bound-gen`, L890–893) | `cstar_bound_gen` | `Deterministic.lean` |
