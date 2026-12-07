# High-Quality Multi-Constraint Hypergraph Partitioning via Greedy Rebalancing

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical definitions, theorems, corollaries, and dimensional
obstructions in Nikolai Maas, *High-Quality Multi-Constraint Hypergraph Partitioning via Greedy
Rebalancing* (`arXiv:2605.28333`).

## Source & Attribution

- **Title**: *High-Quality Multi-Constraint Hypergraph Partitioning via Greedy Rebalancing*
- **Author(s)**: Nikolai Maas
- **Copyright**: Copyright © 2026 Nikolai Maas (`\Copyright{Nikolai Maas}`)
- **Source**: https://arxiv.org/abs/2605.28333 (`arXiv:2605.28333`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization proves every mathematical definition, observation, theorem, corollary,
algebraic bound, and counterexample-backed dimensional claim in `main.tex`
unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
Engineering implementation details for Mt-KaHyPar (Section 5) and empirical benchmark tables/plots
(Section 6 and Appendices A–C, E) contain no mathematical theorems and are outside the scope of
formal proof.

## Modules

- `Papers/arxiv_2605_28333/Defs.lean`: weighted hypergraphs built on Mathlib's `Hypergraph V`,
  `k`-way partitions, normalization, `ε`-balance, `(λ - 1)` connectivity, scalar and vector
  `L_1^u` imbalance (Definition 1 and Section 4.2), greedy move rating `r(v, V_i)`, fallback
  heuristic ratings (Section 4.3 and Appendix D), the Section 5 postprocessing fit score, and
  the single-dimension load-balancing bridge to `Cslib.GameTheory.LoadBalancingGame.identical`.
- `Papers/arxiv_2605_28333/Rebalancing.lean`: zero-imbalance characterization, heavy-vertex
  infeasibility, balance-gain `L_1` bound (`|Δ L_1^u(v, V_t)| ≤ ‖c(v)‖_1`), single-constraint
  (`d = 1`) rebalancing, **Theorem 1** (`theorem:2d`), **Corollary 1** (`corollary:2d`, in
  arbitrary-selector, normal-form, reachability, and well-founded algorithmic forms), and the
  `2δ ≤ ε` consequence with `u = 1 + ε - δ`.
- `Papers/arxiv_2605_28333/Counterexamples.lean`: unconditional non-degenerate joint-hypothesis
  witness for Theorem 1 / Corollary 1 (`theorem_2d_nonvacuity`), the Section 4.1 / Figure 1
  `d = 2` naive-rebalancing obstruction (`exists_twoDim_naive_stuck_l1_rebalanced`), and both
  the concrete `3`-block and parametric `(2n + 1)`-block higher-dimensional (`d ≥ 3`)
  imbalanced local-minimum obstructions (`exists_imbalanced_local_minimum_of_three_le`,
  `exists_imbalanced_local_minimum_parametric`,
  `exists_imbalanced_local_minimum_parametric_one_plus_delta`).

## Source Correspondence

| Source item (`main.tex`) | Lean declaration(s) in `Papers.arxiv_2605_28333` | Status |
| :--- | :--- | :--- |
| Section 2 (`main.tex:278-294`): weighted hypergraph, `k`-way partition, normalization, `ε`-balance, connectivity `(λ - 1)(Π)`, identical-machine equivalence | `WeightedHypergraph`, `block`, `moveVertex`, `edgeConnectivity`, `WeightedHypergraph.IsNormalized`, `WeightedHypergraph.IsBalanced`, `WeightedHypergraph.connectivity`, `WeightedHypergraph.toLoadBalancingGame`, `WeightedHypergraph.blockWeight_eq_load`, `WeightedHypergraph.isBalanced_oneDim_iff_makespan_le` | Formalized |
| Section 4.1 (`main.tex:393, 396-398`): maximum weight `δ` and `d = 1` rebalancing | `WeightedHypergraph.maxVertexWeight`, `WeightedHypergraph.exists_rebalancing_move_oneDim`, `WeightedHypergraph.greedy_rebalancing_oneDim_terminates` | Formalized |
| Section 4.1 & Figure 1 (`main.tex:384-386, 401-402`): `d = 2` obstruction to naive rebalancing resolved in two `L_1^u`-decreasing moves | `exists_twoDim_naive_stuck_l1_rebalanced` | Formalized |
| Definition 1 (`definition:l1_imbalance`, `main.tex:406-409`) & Section 4.2 vector extension (`main.tex:492-493`) | `WeightedHypergraph.blockL1Imbalance`, `WeightedHypergraph.l1Imbalance`, `WeightedHypergraph.blockVecL1Imbalance`, `WeightedHypergraph.vecL1Imbalance` | Formalized |
| Observation (`main.tex:411`): `L_1^u(Π) = 0` iff all blocks have weight `≤ u` | `WeightedHypergraph.l1Imbalance_eq_zero_iff`, `WeightedHypergraph.vecL1Imbalance_eq_zero_iff`, `WeightedHypergraph.l1Imbalance_eq_zero_iff_isBalanced` | Formalized |
| **Theorem 1** (`theorem:2d`, `main.tex:416-432`): `d = 2` existence of an `L_1^u`-reducing move from any block with `‖c(V_1)‖_∞ > u + δ` when `u ≥ 1 + δ` | `WeightedHypergraph.exists_imbalance_reducing_move_twoDim` (jointly witnessed by `theorem_2d_nonvacuity`) | Formalized (generalizes `c : V → [0, 1]^2` to nonnegative weights) |
| **Corollary 1** (`corollary:2d`, `main.tex:437-446`): `d = 2` greedy `L_1^{1+δ}` rebalancing terminates at a `2δ`-balanced partition | `WeightedHypergraph.exists_imbalanceReducingMove_of_not_isBalanced_twoDim`, `WeightedHypergraph.isBalanced_of_no_imbalanceReducingMove_twoDim`, `WeightedHypergraph.wellFounded_flip_isImbalanceReducingMove`, `WeightedHypergraph.greedy_rebalancing_twoDim_terminates`, `WeightedHypergraph.greedyRebalanceTwoDim`, `WeightedHypergraph.greedyRebalanceTwoDim_spec`, `WeightedHypergraph.exists_greedy_rebalancing_reach_twoDim` | Formalized |
| Section 4.1 (`main.tex:448`) & Section 4.3 (`main.tex:504-505`): failure of the Theorem 1 / Corollary 1 guarantee for `d > 2` (imbalanced local minima, including parametric `(2n + 1)`-block lower bound) | `exists_imbalanced_local_minimum_of_three_le`, `exists_imbalanced_local_minimum_parametric`, `exists_imbalanced_local_minimum_parametric_one_plus_delta` | Formalized for all `d ≥ 3` |
| Section 4.2 (`main.tex:465-474, 485-493`) & Section 6.1 (`main.tex:718`): move gains, rating `r(v, V_i)`, `u = 1 + ε - δ` for `2δ ≤ ε`, per-dimension thresholds | `WeightedHypergraph.connectivityGain`, `WeightedHypergraph.balanceGain`, `WeightedHypergraph.moveRating`, `WeightedHypergraph.cappedMaxVertexWeight`, `WeightedHypergraph.perDimUpperLimit`, `WeightedHypergraph.exists_imbalanceReducingMove_of_not_eps_balanced_twoDim`, `WeightedHypergraph.greedy_rebalancing_twoDim_eps_balanced` | Formalized |
| Section 4.3 (`main.tex:515-521`), Section 5 (`main.tex:578`), & Appendix D (`main.tex:1143-1159`): fallback rating, `|Δ L_1^u(v, V_t)| ≤ ‖c(v)‖_1`, `β_2`, and postprocessing fit score | `WeightedHypergraph.vertexL1Norm`, `WeightedHypergraph.fallbackRating`, `WeightedHypergraph.fallbackBeta2`, `WeightedHypergraph.postprocessingFitScore`, `WeightedHypergraph.postprocessingFitScore_zero`, `WeightedHypergraph.abs_vecBalanceGain_le_vertexL1Norm`, `WeightedHypergraph.abs_balanceGain_le_vertexL1Norm`, `WeightedHypergraph.fallbackBeta3_nonneg`, `WeightedHypergraph.fallbackBeta3_le_one_of_nonpos` | Formalized |
| Section 6.1 (`main.tex:715`): trivial infeasibility when a vertex exceeds `1 + ε` | `WeightedHypergraph.not_isBalanced_of_heavy_vertex` | Formalized |

## Formalization Notes

- **Vertex-weight codomain**: Section 2 (`main.tex:279`) states `c : V → [0, 1]^d` while Section 6.1 (`main.tex:715`) also considers normalized vertex weights exceeding `1 + ε`. Accordingly, `WeightedHypergraph` assumes nonnegative weights `0 ≤ c(v)_j`, so Theorem 1 and Corollary 1 hold in full generality; unit-boundedness `c(v)_j ∈ [0, 1]` is tracked explicitly via `HasUnitBoundedWeights` and verified in all concrete witnesses and counterexamples (`theorem_2d_nonvacuity`, `exists_twoDim_naive_stuck_l1_rebalanced`, `exists_imbalanced_local_minimum_of_three_le`, `exists_imbalanced_local_minimum_parametric`, and `exists_imbalanced_local_minimum_parametric_one_plus_delta`).
- **Canonical carriers**: `WeightedHypergraph V d` wraps Mathlib's `Hypergraph V` (with `vertexSet = Set.univ`), represents `‖c(V_i)‖_∞` and `δ = max_{v,j} c(v)_j` via Mathlib's `Pi` sup-norm (`Mathlib.Analysis.Normed.Group.Constructions`), and connects each weight dimension directly to `Cslib.GameTheory.LoadBalancingGame.identical` (`CslibFrontier.GameTheory.LoadBalancing.Basic`).
- **Higher-dimensional (`d ≥ 3`) lower-bound construction**: Section 4.1 (`main.tex:448`) states that no guarantee analogous to Theorem 1 / Corollary 1 holds for `d > 2`. Alongside the concrete `k = 3` witness (`exists_imbalanced_local_minimum_of_three_le`), `Counterexamples.lean` proves the full parametric `(2n + 1)`-block lower-bound construction (`exists_imbalanced_local_minimum_parametric` and `exists_imbalanced_local_minimum_parametric_one_plus_delta`) valid for all `d ≥ 3`, `n ≥ 1`, `0 ≤ τ ≤ 1 - 1 / (n + 1) - ε` (arbitrarily close to `1`), `1 ≤ u ≤ 1 + τ`, and arbitrarily small vertex-weight bound `δ > 0`.
- **Postprocessing fit score (`Section 5` & `Appendix D`)**: `main.tex:578` prints the Section 5 postprocessing score as `c(u)ᵀ · (1_d - c(V_i))` (matching `β_2(v, V_t)` in Appendix D, `main.tex:1157`), whereas including the per-dimension balance allowance `+ ε_d` gives `c(u)ᵀ · (1_d + ε_d - c(V_i))`. Both are formalized cleanly as `WeightedHypergraph.fallbackBeta2` and `WeightedHypergraph.postprocessingFitScore` (with `postprocessingFitScore_zero` connecting them at `ε = 0`).
- **No source discrepancies**: Every proof step in Theorem 1 and Corollary 1 (`arXiv:2605.28333`) verified cleanly with no mathematical discrepancies.
