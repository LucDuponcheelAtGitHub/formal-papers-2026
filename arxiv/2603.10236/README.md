# Extending CDCL-based Model Enumeration with Weights

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Extending CDCL-based Model Enumeration with Weights* (`arXiv:2603.10236`) by Giuseppe Spallitta and Moshe Y. Vardi, verified unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Extending CDCL-based Model Enumeration with Weights*
- **Author(s)**: Giuseppe Spallitta, Moshe Y. Vardi
- **Copyright**: Copyright © 2026 Giuseppe Spallitta and Moshe Y. Vardi (`\Copyright{Giuseppe Spallitta and Moshe Y. Vardi}`)
- **Source**: https://arxiv.org/abs/2603.10236 (`arXiv:2603.10236`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Upstream Carriers

This package formalizes all mathematical definitions, algorithms, propositions, remarks, properties, and worked examples in Sections 2–4 of `main.tex` (`arXiv:2603.10236`); Section 5 reports empirical benchmark measurements and plots without formal mathematical claims.

The formalization builds directly on canonical propositional CNF, declared-variable model-counting, and abstract CDCL transition-system carriers from `CslibFrontier`:

- `CslibFrontier.Logics.Propositional.CNF`: `Cslib.Logic.PL.Literal`, `Clause`, `CNF`, `Literal.eval`, `Clause.eval`, `CNF.eval`, `CNF.vars`, and `Std.Sat.Literal.negate`.
- `CslibFrontier.Logics.Propositional.CNF.ModelCount.Declared`: `Cslib.Logic.PL.CNF.modelCountOn` (linking unit-weight WME and WMC directly to declared-variable `#SAT`).
- `CslibFrontier.Algorithms.Lean.CDCL.System`: `Cslib.Algorithms.Lean.CDCL.Entry`, `Trail`, `Trail.lits`, `Trail.vars`, `Trail.level`, `Trail.Sat`, `Trail.Entailed`, `Trail.Falsifies`, `Trail.decisionClause`, `State`, `Step`, `RunInv`, `inv_of_reachable`, and `rank`.

## Module Overview

- `Papers/arxiv_2603_10236.lean`: top-level umbrella re-exporting all submodules.
- `Papers/arxiv_2603_10236/Defs.lean`: positive literal weights, multiplicative total weights, Weighted Model Enumeration (Definition 1), AllSAT/WMC specializations, threshold and top-$k$ WME, optimistic residual bounds and tightness, and log-domain additive equivalence (Remark 1).
- `Papers/arxiv_2603_10236/WeightPruning.lean`: incremental weight-state maintenance and pruning (Algorithm 1, Proposition 1), weight conflicts (Definition 2), greedy conflict-set extraction and weight-conflict clause learning (Algorithms 2–3, Proposition 2).
- `Papers/arxiv_2603_10236/VariablePriority.lean`: partitioning variables into weight-relevant $W_r$ and weight-irrelevant $W_i$, multiplicative weight factorization, restricted threshold and optimistic-bound pruning, ranking preservation, and tie-class equivalence (Section 3.4).
- `Papers/arxiv_2603_10236/CDCLIntegration.lean`: integration with `Cslib.Algorithms.Lean.CDCL.Step` (Proposition 1 on reachable CDCL trails), threshold-preserving weight-aware CDCL transition system (`WMEStep`) with well-founded termination, residual-aware backtracking (Algorithm 4), and explicit decision-clause blocking soundness (Section 4.2).
- `Papers/arxiv_2603_10236/Examples.lean`: all five worked examples from the paper (the introductory Table 1 instance and Examples 1–4), a verification witness for the Example 3 note below, and unconditional non-degenerate joint witnesses for the main theorems.

## Formalized Results

| Source item (`main.tex`) | Lean declaration(s) in `Papers.arxiv_2603_10236` |
| :--- | :--- |
| Definition 1: Weighted Model Enumeration (`main.tex:173-179`) | `IsPosWeight`, `totalWeight`, `wmeSet`, `mem_wmeSet_iff`, `card_wmeSet` |
| AllSAT & WMC specializations (`main.tex:180-184`) | `wmeSet_unit_weights`, `wmcValue`, `wmcValue_eq_sum_wmeSet`, `wmcValue_unit_weights` |
| Threshold WME & Top-$k$ WME (`main.tex:228-233`) | `thresholdWmeSet`, `mem_thresholdWmeSet_iff`, `IsTopKModels`, `exists_isTopKModels` |
| Remark 1: Log-domain equivalence (`main.tex:237-244`) | `log_totalWeight_eq_sum`, `log_bestVarWeight_eq_max`, `log_optimisticBound_eq_sum`, `threshold_iff_log_ge`, `optimisticBound_lt_iff_log_lt` |
| Algorithm 1: Weight-State Maintenance & Pruning (`main.tex:306-342`) | `WeightState`, `WeightState.init`, `WeightState.assign`, `WeightState.unassign`, `WeightState.weightConflict`, `WeightStateStep`, `WeightState.inv_of_reachable` |
| Proposition 1: Weight pruning soundness (`main.tex:344-372`) | `totalWeight_le_optimisticBound`, `totalWeight_optimisticCompletion`, `weight_pruning_sound`, `cdcl_reachable_weight_pruning_sound` |
| Definition 2: Weight conflict (`main.tex:457-468`) | `HasWeightConflict`, `hasWeightConflict_of_optimisticBound_lt`, `hasWeightConflict_iff_optimisticBound_lt` |
| Algorithms 2 & 3: `AnalyzeWeightConflict` / `GreedyConflictSet` (`main.tex:479-523`) | `sortByWeight`, `greedyConflictLoop`, `greedyConflictState`, `greedyConflictSet`, `weightConflictClause`, `analyzeWeightConflictClause` |
| Proposition 2: Soundness of greedy weight-conflict learning (`main.tex:525-570`) | `greedyConflictState_bound_lt`, `greedy_weight_conflict_sound`, `learn_weightConflictClause_preserves_models`, `thresholdWmeSet_cons_weightConflictClause`, `WMEStep.inv`, `thresholdWmeSet_of_wmeReachable`, `wellFounded_wmeBasicStep` |
| Algorithm 4: `Residual-Aware Backtrack` (`main.tex:696-729`) | `ResidualState`, `residualAwareBacktrack`, `residualAwareBacktrack_inv`, `residualAwareBacktrack_discarded_bound`, `residualAwareBacktrack_stop_spec`, `residualAwareBacktrack_termination_sound` |
| Section 3.4: Weight-based variable priority (`main.tex:834-920`) | `IsWeightIrrelevant`, `irrelevantWeight`, `totalWeight_partition_eq`, `restricted_threshold_ge_iff`, `restricted_threshold_lt_iff`, `optimisticBound_partition_eq`, `restricted_pruning_sound`, `weight_order_preserved_lt`, `weight_order_preserved_le`, `tie_class_same_weight` |
| Section 4.2: Explicit decision-clause blocking (`main.tex:956-960`) | `decisionClause_falsified_of_sat`, `decisionClause_eval_of_entailed` |
| Table 1 & Examples 1–4 (`main.tex:186-226, 374-415, 667-694, 762-810, 857-916`) | `example1_sat_weights`, `example1_modelCount_and_wmc` (Table 1), `example2_pruning_sound` (Example 1), `example3_greedy_conflict_clause` (Example 2), `example4_completions`, `example4_residual_negA1_discrepancy`, `example4_residualAwareBacktrack` (Example 3), `example5_irrelevant_and_cases` (Example 4) |

## Formalization Notes

- **Residual bound in Example 3 (`main.tex:807`, `arXiv:2603.10236`)**: After removing $A_2$ from the trail $\{\neg A_1, A_2, A_3\}$, the narrative at `main.tex:807` writes that the remaining trail is $\mu = \{\neg A_1\}$ and states its optimistic residual bound as $I_{\max}(\mu) = 0.6 \cdot 0.8 \cdot 0.7 = 0.336 > \theta = 0.224$. Under the paper's definition $I_{\max}(\mu) = \prod_{A \in \mathcal{V} \setminus \mathrm{vars}(\mu)} \mathit{best}(A)$ (`main.tex:295`) and the weights of Example 3 (`main.tex:773-780`), the trail $\mu = \{\neg A_1\}$ actually has $I_{\max}(\{\neg A_1\}) = 0.8 \cdot 0.7 = 0.56 \neq 0.336$ and optimistic upper bound $w(\{\neg A_1\}) \cdot I_{\max}(\{\neg A_1\}) = 0.4 \cdot 0.56 = 0.224 \le \theta$. The value $0.6 \cdot 0.8 \cdot 0.7 = 0.336$ is instead $I_{\max}(\varepsilon)$ for the empty trail $\varepsilon$ obtained after Algorithm 4 also pops $\neg A_1$ (and matches $w(\{A_1\}) \cdot I_{\max}(\{A_1\}) = 0.336$ once the solver flips $A_1$). Both calculations and the full trace of Algorithm 4 are verified in `Papers.arxiv_2603_10236.example4_residual_negA1_discrepancy` and `Papers.arxiv_2603_10236.example4_residualAwareBacktrack`.
- **Return-time bound in Proposition 2 (`main.tex:530-531`, `arXiv:2603.10236`)**: Proposition 2 explicitly states as an assumption that the conflict set $S$ returned by `GreedyConflictSet` satisfies $w(S) \cdot I_{\max}(S) < \theta$. In `Papers.arxiv_2603_10236.greedyConflictState_bound_lt`, this condition is proved directly from `WeightConflict(μ)` (`w(μ) · I_max(μ) < θ`) and Algorithm 3, so `Papers.arxiv_2603_10236.greedy_weight_conflict_sound` holds without requiring it as an extra hypothesis.
