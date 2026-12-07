# An Efficient MaxSAT-DDD Approach for Train Rescheduling via Precedence Propagation and Hybrid AMO Encodings

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of the mathematical model, propositional encodings, exactness
preservation theorems, refinement soundness properties, Algorithm 1 optimality certificates,
and worked examples from Kieu, Nguyen, and To (`arXiv:2606.16814`). All theorems are proved
unconditionally under standard Lean axioms with zero `sorry`.

## Source & Attribution

- **Title**: *An Efficient MaxSAT-DDD Approach for Train Rescheduling via Precedence Propagation and Hybrid AMO Encodings*
- **Author(s)**: Tuyen Van Kieu, Tan Huu Nguyen, Khanh Van To
- **Copyright**: Copyright © 2026 Tuyen Van Kieu, Tan Huu Nguyen, Khanh Van To (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2606.16814 (`arXiv:2606.16814v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization proves every mathematical definition, encoding property, exactness claim,
clause-count crossing bound, refinement cut-off lemma, Algorithm 1 loop invariant and
optimality certificate, optimality-gap characterization, and worked example (Figures 1 and 3)
from `main.tex` under standard Lean axioms. Section 5's
empirical benchmark runtimes, solver comparison tables (Tables 2–7), and log-scale runtime
plots (Figure 4) are computational measurements rather than mathematical theorems and are
outside the scope of proof formalization (the relative optimality gap definition at
`main.tex:1016` is formalized).

## Upstream Reuse

The propositional CNF and pairwise at-most-one layers directly reuse canonical upstream
declarations rather than redefining them:

- `CslibFrontier.Logics.Propositional.CNF`: `Cslib.Logic.PL.{Literal, Clause, CNF}`,
  `Clause.eval`, `CNF.eval`, `CNF.Satisfiable`, `CNF.relabel`, `CNF.vars`, `CNF.eval_congr`,
  `CNF.eval_append`, `CNF.eval_map_eq_true_iff`, `CNF.eval_flatMap_eq_true_iff`.
- `CslibFrontier.Logics.Propositional.CNF.Eval`: `Clause.eval_congr`.
- `CslibFrontier.Logics.Propositional.CNF.ExactOne`:
  `Cslib.Logic.PL.Clause.atMostOneOccurrences` and `Clause.eval_atMostOneOccurrences` (used
  directly to define `pairwiseAMO` and establish its $\binom{n}{2}$ clause count and semantics).
- `Mathlib`: `Nat.choose_two_right`, `Int.ceil`, `IsOrderedAddMonoid`, `Finset`, and `List`.

## Module Structure

- `Papers/arxiv_2606_16814.lean`: Umbrella module re-exporting the entire formalization.
- `Papers/arxiv_2606_16814/Defs.lean`: Fixed-route Train Rescheduling Problem (`TRPInstance`,
  equations (1)–(3)), delay-cost objectives (*Step*, *Round*, *Cont*), Weighted Partial MaxSAT
  (`SoftClause`, `WPMaxSAT`) on `Cslib.Logic.PL.CNF`, existence of optimal solutions on
  satisfiable formulas, and projection-equivalence (`ProjEquiv`) optimality transfer.
- `Papers/arxiv_2606_16814/PrecedencePropagation.lean`: Train-path precedence propagation
  (Section 4.2, equations (4)–(5)), linear-time forward pass (`effectiveEarliestList`),
  least-fixed-point soundness, idempotence, exact feasibility and optimality preservation,
  and linear step count $\sum_i (|R_i| - 1) \le \sum_i |R_i|$.
- `Papers/arxiv_2606_16814/HybridAMO.lean`: Pairwise AMO ($\binom{n}{2}$ clauses), Sinz
  sequential-counter AMO (equation (8), $3n - 4$ clauses, $n - 1$ auxiliary variables,
  equisatisfiability, and unit-propagation uniqueness), crossing-point theorem
  ($3n - 4 < \binom{n}{2} \iff n \ge 6$ for $n \ge 2$; $14 < 15$ at $n = 6$), multi-clique
  hybrid AMO equivalence and clause-count dominance, and occupation indicator clauses
  (equation (7)).
- `Papers/arxiv_2606_16814/MaxSATDDD.lean`: Concrete time partitions (`TimeGrid`), delay
  breakpoint grids (`DelayGrid`), left-endpoint decoding (`decodeSchedule`), telescoping
  marginal-cost soft clauses, baseline and strengthened restricted MaxSAT-DDD formulas
  (`baselineDDDModel`, `strengthenedDDDModel`), exactness equivalence, relaxation soundness,
  infeasibility and global optimality certification, precedence-tightening lower-bound
  monotonicity, refinement cut-off lemmas, Algorithm 1 loop
  invariants, and relative optimality gap properties.
- `Papers/arxiv_2606_16814/Examples.lean`: Formal verification of Figure 1 (including
  infeasibility of the initial schedule, feasibility of the $+2$-delayed timetable, and
  end-to-end global optimality certification via `DDDConfig.ddd_optimality_certificate`),
  Figure 3 (precedence violations and exact propagated earliest times `[0, 3, 5, 9]`), and a
  non-degenerate 6-train bottleneck witness triggering the sequential-counter branch ($n = 6$).

## Source-to-Lean Correspondence

| Paper Reference (`main.tex`) | Lean Declaration(s) in `Papers.arxiv_2606_16814` |
| :--- | :--- |
| §2, Eqs. (1)–(3) (`L209-234`) | `TRPInstance`, `TRPInstance.PathSatisfied`, `TRPInstance.IsFeasible`, `TRPInstance.delay`, `TRPInstance.totalCost`, `TRPInstance.IsOptimalSchedule` |
| §2, Delay costs (`L235-239`) | `stepDelayCost`, `roundDelayCost`, `contDelayCost`, `DelayCostModel`, `DelayCostModel.eval_zero`, `DelayCostModel.eval_nonneg`, `DelayCostModel.eval_mono` |
| §2.1, Fig. 1 (`L241-350`) | `fig1Instance`, `fig1InitialSchedule_pathSatisfied`, `fig1InitialSchedule_not_feasible`, `fig1RescheduledSchedule_feasible`, `fig1RescheduledSchedule_totalCost`, `fig1RescheduledSchedule_optimal_via_ddd` |
| §3, WPMaxSAT & DDD (`L352-368`) | `SoftClause`, `WPMaxSAT`, `WPMaxSAT.exists_isOptimal_of_satisfiable`, `TimeGrid`, `DelayGrid`, `decodeTime_spec`, `decodeTime_canonicalAssign_le`, `trainSoftClauses_penalty_eq`, `trainSoftClauses_penalty_canonicalAssign_le` |
| §4.2, Eqs. (4)–(5) (`L403-419`) | `effectiveEarliestList`, `TRPInstance.effectiveEarliest`, `TRPInstance.effectiveEarliest_base`, `TRPInstance.effectiveEarliest_succ`, `TRPInstance.earliest_le_effectiveEarliest`, `TRPInstance.effectiveEarliest_isLeast_pathSatisfied`, `TRPInstance.effectiveEarliest_le_of_isFeasible`, `TRPInstance.isFeasible_precedenceTightened_iff`, `TRPInstance.isOptimalSchedule_precedenceTightened_iff`, `TRPInstance.precedencePropSteps_le_totalRouteLength` |
| §4.2, Fig. 3 (`L421-543`) | `fig3Instance`, `fig3_initial_not_pathSatisfied`, `fig3_effectiveEarliestList_eq`, `fig3_effectiveEarliest_values` |
| §4.3, Eqs. (6)–(7) (`L547-568`) | `pairwiseAMO`, `eval_pairwiseAMO_iff`, `length_pairwiseAMO`, `occIndClause`, `eval_occIndClause_iff`, `occEvent_iff_mem_Ico`, `occ_countP_le_one_of_occInd_and_amo` |
| §4.3, Eq. (8) Sinz SC (`L570-579`) | `seqCounterAMO`, `length_seqCounterAMO`, `seqCounterAuxWitness`, `projEquiv_pairwiseAMO_seqCounterAMO`, `seqCounterAMO_unique_aux_of_true` |
| §4.3, Hybrid AMO & $\theta = 6$ (`L580`) | `hybridAMO`, `projEquiv_pairwiseAMO_hybridAMO`, `seqCounter_lt_pairwise_iff`, `crossing_point_six`, `length_hybridAMO_six_eq_min`, `length_hybridAMO_six_le_linear`, `projEquiv_multiCliqueAMO`, `length_multiCliqueHybridAMO_six_le_pairwise`, `length_multiCliqueHybridAMO_six_lt_pairwise` |
| §4.3, Exactness of MaxSAT-DDD (`L580`) | `DDDConfig.baselineDDDModel`, `DDDConfig.strengthenedDDDModel`, `DDDConfig.projEquiv_baseline_strengthened`, `DDDConfig.strengthenedDDDModel_optimal_iff_baseline`, `DDDConfig.strengthenedDDDModel_hard_length_le_baseline`, `DDDConfig.strengthenedDDDModel_hard_length_lt_baseline`, `DDDConfig.strengthenedDDDModel_relaxation_sound`, `DDDConfig.precedenceTightening_preserves_soundness_and_tightens_lb` |
| §4.4, Algorithm 1 (`L588-614`) | `DDDConfig.strengthenedDDDModel_unsat_implies_infeasible`, `DDDConfig.strengthenedDDDModel_isLowerBound_global`, `DDDConfig.ddd_optimality_certificate`, `DDDConfig.pathRefinement_sound_and_cuts`, `DDDConfig.cliqueRefinement_cuts`, `costRefinement_exact_at_delay`, `DDDLoopState`, `DDDLoopInvariant`, `dddLoopStep`, `dddLoopStep_preserves_invariant`, `dddLoop_certifies_optimal_of_eq` |
| §5.5, Optimality gap (`L1016`) | `optimalityGap`, `optimalityGap_nonneg`, `optimalityGap_le_one`, `optimalityGap_eq_zero_iff`, `dddLoop_certifies_optimal_of_gap_zero` |
| Non-degenerate $n = 6$ witness | `sixTrainInstance`, `sixTrainSchedule_feasible`, `sixTrainDDDConfig_isValid`, `sixTrain_joint_nonvacuity` |
