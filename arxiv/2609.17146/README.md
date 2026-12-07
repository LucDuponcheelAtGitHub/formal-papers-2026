# Intervention problems in the Linear Threshold Model: a general formulation and new results

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Giacomo Como, Stephane Durand, and Fabio Fagnani, *"Intervention problems in the Linear Threshold Model: a general formulation and new results"* (`arXiv:2609.17146v1`), verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) inside `namespace Papers.arxiv_2609_17146`.

## Source & Attribution

- **Title**: *Intervention problems in the Linear Threshold Model: A general formulation and new results*
- **Author(s)**: Giacomo Como, Stephane Durand, Fabio Fagnani
- **Copyright**: Copyright © 2026 Giacomo Como, Stephane Durand, Fabio Fagnani (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.17146 (`arXiv:2609.17146v1`); arXiv math.OC (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This formalization covers all mathematical definitions, propositions, lemmas, corollaries, and examples compiled in Sections 2 through 5.1 of `Mitter-arxiv.tex` (Sections 1 and 6 are prose). Note that while the abstract (`Mitter-arxiv.tex:168`) mentions a graph quantity termed "oriented path number", no definition or result concerning an oriented path number appears in the compiled body of the preprint.

All declarations are stated over canonical shared digraph and matrix carriers from `PaperLib` (`Matrix.IsNonnegWeightMatrix`, `Matrix.supportDigraph`, `Matrix.outWeight`, `Digraph.SCC`, `Digraph.toSCC`, `Digraph.SCC.IsSink`, `Digraph.isAcyclic_iff_exists_equiv_fin`) and graph types from `Mathlib` (`SimpleGraph.pathGraph`, `SimpleGraph.cycleGraph`, `(⊤ : SimpleGraph (Fin n))`, `SimpleGraph.IsTree`, `Equiv.Perm (Fin n)`), under standard Lean axioms only (`propext`, `Classical.choice`, `Quot.sound`).

Several local statement discrepancies in the preprint (detailed with Lean counterexample theorems and repaired statements in [Formalization Notes](#formalization-notes)) are explicitly witnessed by standard-Lean-axiom counterexamples and formalized in repaired/exact form alongside all downstream results:

- Closedness/unboundedness of successful interventions `ℋ` and discontinuity of `h ↦ F_h^n(0)` (`Mitter-arxiv.tex:265`), and the missing `w_i` factor in target set selection (`Mitter-arxiv.tex:269`).
- The sink-minimizer requirement `IsSinkMinimizingGreedyPerm` needed for greedy cost upper bounds and optimality in Proposition 4.2(2), Proposition 4.4, and Example 5.4 (`Mitter-arxiv.tex:403, 410, 455, 567`).
- Sign transposition in the optimal-cost reversal identity in Corollary 5.3 (`Mitter-arxiv.tex:530`).
- Degree-`1` endpoint weights in the high-threshold line-graph formula of Example 5.4 (`Mitter-arxiv.tex:583-584`).
- Non-strict adjacent inversion swap monotonicity and sufficiency (rather than necessity) of non-decreasing threshold orderings on complete graphs in Example 5.6 (`Mitter-arxiv.tex:633-638`).

## Module Map

| Module | Paper Coverage | Key Declarations |
| :--- | :--- | :--- |
| [`Model.lean`](Papers/arxiv_2609_17146/Model.lean) | Sections 2–3 & Section 4 opening (Prop 2.1, Eq `(2.6)`, Prop 3.1, linear scaling) | `thresholdMap`, `ltmStep`, `successfulInterventions`, `leastActivationCost`, `targetSetCost`, `activatedWeight`, `permCost`, `optimalPerms`, `rowScaleMatrix`, `lcisPermCost`, `lcisOptimalCost`, `maxActivatedWeight` |
| [`GeneralBounds.lean`](Papers/arxiv_2609_17146/GeneralBounds.lean) | Section 4 (Eq `(4.3)`–`(4.6)`, Def 4.1, Prop 4.2, Cor 4.3, Prop 4.4, Ex 4.5 DAGs) | `sinkSCCFinset`, `sinkCount`, `sinkMinCost`, `minPosWeight`, `IsSinkMinimizerSet`, `lcisCostMax`, `lcisCostMin`, `IsGreedyPerm`, `IsSinkMinimizingGreedyPerm`, `lcisCostMin_le_lcisOptimalCost_le_lcisCostMax`, `lcisOptimalCost_eq_zero_of_isAcyclic` |
| [`Undirected.lean`](Papers/arxiv_2609_17146/Undirected.lean) | Section 5 opening (Prop 5.1, reversed permutation, Lemma 5.2, Cor 5.3) | `IsUndirectedWeightMatrix`, `sum_activatedWeight_eq_half_sum_outWeight`, `reversePerm`, `lcisPermCost_one_sub_reversePerm`, `lcisOptimalCost_eq_one_sub_add`, `mem_lcisOptimalPerms_iff_reversePerm_mem_one_sub` |
| [`Examples.lean`](Papers/arxiv_2609_17146/Examples.lean) | Subsection 5.1, Examples 5.4–5.5 (Line `L_n`, Ring `R_n`, Trees) | `lcisPermCost_pathGraph_one`, `lcisPermCost_cycleGraph_one`, `lcisOptimalCost_pathGraph_of_le_half`, `lcisOptimalCost_cycleGraph_of_le_half`, `lcisOptimalCost_pathGraph_of_half_le`, `lcisOptimalCost_cycleGraph_of_half_le`, `SimpleGraph.IsTree.lcisOptimalCost_eq_sum_sub` |
| [`CompleteGraph.lean`](Papers/arxiv_2609_17146/CompleteGraph.lean) | Subsection 5.1, Example 5.6 (Complete graphs `K_n`) | `outWeight_top_adjMatrix`, `maxActivatedWeight_top_adjMatrix`, `lcisPermCost_top_adjMatrix_eq_abs`, `lcisPermCost_top_adjMatrix_swap_le`, `mem_lcisOptimalPerms_top_adjMatrix_of_monotone`, `lcisOptimalCost_top_adjMatrix_eq_of_monotone` |

## Upstream Imports

- `PaperLib.Combinatorics.Digraph.WeightedLaplacian`
- `PaperLib.Combinatorics.Digraph.Components`
- `Mathlib`

## Formalization Notes

This note records verified discrepancies between compiled mathematical statements in `Mitter-arxiv.tex` (`arXiv:2609.17146v1`) and the formalized results in `namespace Papers.arxiv_2609_17146`, all verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

### 1. Compactness of `ℋ` and Continuity of `h ↦ F_h^n(0)` (`Mitter-arxiv.tex:265`)

- **Compiled statement (`Mitter-arxiv.tex:265`, Proposition 2.1 and Eq. `(2.6)`, `arXiv:2609.17146v1`)**: Following Proposition 2.1, the text remarks that the map `h ↦ F_h^n(0)` is continuous and that `ℋ` (`successfulInterventions`) is compact, deducing that the minimum in Eq. `(2.6)` exists.
- **Discrepancy and Lean witness**: Because `thresholdMap` is discontinuous at its threshold, `h ↦ (ltmStep W 1 h)^[2] 0` fails to be continuous on `[0, ∞)^2` even for `K_2` with `θ = 1` (`Papers.arxiv_2609_17146.exists_completeGraph_two_not_continuous_iterate_ltmStep_zero`). Furthermore, `ℋ` is upward closed (`mem_successfulInterventions_of_le`), so it is unbounded and hence never compact when `n > 0` (`Papers.arxiv_2609_17146.not_isCompact_successfulInterventions`).
- **Repair**: `ℋ` is nevertheless closed and nonempty (`Papers.arxiv_2609_17146.isClosed_successfulInterventions`, `Papers.arxiv_2609_17146.successfulInterventions_nonempty`), and the infimum in `leastActivationCost` is indeed attained whenever every agent cost `C_i` is monotone nondecreasing on `[0, ∞)` (`Papers.arxiv_2609_17146.isLeast_successfulInterventions_cost`).

### 2. Missing Out-Weight Factor in Target Set Selection (`Mitter-arxiv.tex:269`)

- **Compiled statement (`Mitter-arxiv.tex:269`, Section 2, `arXiv:2609.17146v1`)**: When specializing to target-set costs `C_i(x) = c_i 1_{x > 0}`, line 269 writes that one may restrict to interventions `h` with `h_i ∈ {0, θ_i}`.
- **Discrepancy and Lean witness**: On graphs with `w_i ≠ 1`, activating node `i` from no active neighbors requires threshold shift `θ_i w_i`, not `θ_i`. On `K_3` (`w_i = 2`) with `θ = 1`, no vector satisfying `∀ i, h_i ∈ {0, θ_i}` belongs to `ℋ` (`Papers.arxiv_2609_17146.exists_completeGraph_three_targetSetCost_unit_missing_outWeight`).
- **Repair**: Restricting to `h_i ∈ {0, θ_i w_i}` preserves `leastActivationCost` (`Papers.arxiv_2609_17146.leastActivationCost_targetSetCost_eq`).

### 3. Sink-Minimizer Hypothesis in Proposition 4.2(2), Proposition 4.4, and Example 5.4 (`Mitter-arxiv.tex:403,410,455,567`)

- **Compiled statement (`Mitter-arxiv.tex:403, 410, 455, 567`, Definition 4.1 / Eq. `(4.6)`, Proposition 4.2(2), Proposition 4.4, Example 5.4, `arXiv:2609.17146v1`)**: Definition 4.1 (Eq. `(4.6)`) requires `σ_t ∈ ⋃_{s < t} N^-_{σ_s}` only for `t > q_𝒢`, leaving the initial `q_𝒢` sink-component vertices unconstrained. Proposition 4.2(2) (line 403, with proof line 410 identifying the initial `t ≤ q_𝒢` cost with `ρ`), Proposition 4.4 ("Moreover", line 455), and Example 5.4 (line 567) state that *every* `𝒢`-greedy permutation satisfies `C(σ) ≤ C^{max}` and is optimal when `θ_i w_i ≤ 1`. Notice that line 567 also remarks immediately afterward that `id` is optimal on `L_n` or `R_n` if and only if `w_1 θ_1 = min_i {w_i θ_i}`.
- **Discrepancy and Lean witness**: Unless each initial sink-component representative minimizes `θ_i w_i` in its sink SCC, the initial cost can strictly exceed `ρ`. On `SimpleGraph.pathGraph 3` with homogeneous threshold `θ_i = 1 / 2` (so `θ_i ∈ (0, 1]` and `θ_i w_i ≤ 1`), `σ = Equiv.swap 0 1` starts at the degree-`2` middle vertex, satisfies `IsGreedyPerm`, and yields `C(σ) = 1 > 1 / 2 = C^{max} = C^*` (`Papers.arxiv_2609_17146.exists_pathGraph_three_greedy_gt_lcisCostMax_and_not_optimal`).
- **Repair**: Introducing `IsSinkMinimizingGreedyPerm` yields `lcisPermCost_le_lcisCostMax_of_isSinkMinimizingGreedyPerm`, proves Corollary 4.3 (`lcisCostMin_le_lcisOptimalCost_le_lcisCostMax`) for all `0 ≤ θ`, and characterizes optimal greedy permutations in Proposition 4.4 and Example 5.4 (`mem_lcisOptimalPerms_iff_isSinkMinimizingGreedyPerm_of_isGreedyPerm`, `mem_lcisOptimalPerms_pathGraph_iff_of_le_half_of_isGreedy`, `mem_lcisOptimalPerms_cycleGraph_iff_of_le_half_of_isGreedy`).

### 4. Sign Transposition in Corollary 5.3 (`Mitter-arxiv.tex:530`)

- **Compiled statement (`Mitter-arxiv.tex:530`, Corollary 5.3, `arXiv:2609.17146v1`)**: Line 530 states `C^*(𝒢, θ) = C^*(𝒢, 1 - θ) - ∑_{i ∈ 𝒱} θ_i w_i + W^*`.
- **Discrepancy and Lean witness**: Minimizing Lemma 5.2 (Eq. `(5.2)`, `C̄(σ̄) = C(σ) - ∑_i θ_i w_i + W^*`, line 508) yields `C^*(𝒢, 1 - θ) = C^*(𝒢, θ) - ∑_i θ_i w_i + W^*` (`Papers.arxiv_2609_17146.lcisOptimalCost_one_sub`), so solving for `C^*(𝒢, θ)` flips the signs of the affine terms. On `SimpleGraph.cycleGraph 3` with `θ_i = 3 / 4`, `C^*(𝒢, θ) = 2`, `C^*(𝒢, 1 - θ) = 1 / 2`, `∑_i θ_i w_i = 9 / 2`, and `W^* = 3`, so the right-hand side on line 530 evaluates to `-1 ≠ 2` (`Papers.arxiv_2609_17146.exists_cycleGraph_three_reversal_sign_counterexample`).
- **Repair**: `Papers.arxiv_2609_17146.lcisOptimalCost_eq_one_sub_add` proves `lcisOptimalCost W θ = lcisOptimalCost W (1 - θ) + (∑ i, θ i * W.outWeight i) - maxActivatedWeight W`.

### 5. Endpoint Degree Factor in Example 5.4 (`Mitter-arxiv.tex:583-584`)

- **Compiled statement (`Mitter-arxiv.tex:583-584`, Example 5.4, `arXiv:2609.17146v1`)**: Treating `L_n` and `R_n` together in the regime `θ_i ≥ 1 / 2`, lines 583–584 substitute `w_i = 2` inside the sum and write `C(σ^*) = min_i (1 - θ_i) w_i + ∑_i (2 θ_i - 1)`.
- **Discrepancy and Lean witness**: On `R_n` (`n ≥ 3`), every vertex has degree `2`, so the formula holds (`Papers.arxiv_2609_17146.lcisOptimalCost_cycleGraph_of_half_le`). On `L_n`, however, the endpoints `0` and `n - 1` have degree `1`. On `SimpleGraph.pathGraph 2` with `θ_i = 3 / 4`, `lcisOptimalCost W θ = 3 / 4 ≠ 5 / 4` (`Papers.arxiv_2609_17146.exists_pathGraph_two_high_threshold_endpoint_counterexample`).
- **Repair**: `Papers.arxiv_2609_17146.lcisOptimalCost_pathGraph_of_half_le` keeps the vertex-degree weights `(θ_i - 1 / 2) * W.outWeight i`.

### 6. Strict Swap Decrease and Necessity of Monotone Order on `K_n` (`Mitter-arxiv.tex:633-638`)

- **Compiled statement (`Mitter-arxiv.tex:633-638`, Example 5.6, `arXiv:2609.17146v1`)**: In Example 5.6, line 633 asserts a strict inequality (`>`) when swapping an adjacent inversion `θ_{σ_k} > θ_{σ_{k+1}}` in `∑_k |θ_{σ_k}(n - 1) - (k - 1)|` (Eq. `(5.5)`), and line 638 concludes that optimal permutations must sort `θ` non-decreasingly (Eq. `(5.4)`).
- **Discrepancy and Lean witness**: Swapping an adjacent inversion can leave the sum unchanged when both `θ_{σ_k}(n - 1)` and `θ_{σ_{k+1}}(n - 1)` lie on the same side of `[k - 1, k]` (1-indexed). On `K_3` with `θ = (1, 1, 1 / 2)`, the non-monotone ordering `(0, 2, 1)` (`Equiv.swap 1 2`) is optimal with `lcisPermCost W θ σ = 2 = lcisOptimalCost W θ` (`Papers.arxiv_2609_17146.exists_completeGraph_three_nonmonotone_optimal_counterexample`), and swapping its inversion at positions `0` and `1` leaves both the adjacent pair sum and `lcisPermCost` unchanged (`Papers.arxiv_2609_17146.exists_completeGraph_three_swap_not_strict_lt`).
- **Repair**: `Papers.arxiv_2609_17146.lcisPermCost_top_adjMatrix_swap_le` establishes the non-strict swap inequality, and `Papers.arxiv_2609_17146.mem_lcisOptimalPerms_top_adjMatrix_of_monotone` proves that every threshold-monotone permutation is optimal.

### 7. Formalization Notes on Standing Hypotheses and Index Typos

- **Threshold upper bound `θ_i ≤ 1` in Example 4.5 (`Mitter-arxiv.tex:466-468`, Example 4.5)**: Setting `(θ_{k_t} w_{k_t} - w_{k_t})^+ = 0` uses the standing model bound `θ_i ≤ 1` from Section 2 (`Mitter-arxiv.tex:231`), explicit in `Papers.arxiv_2609_17146.lcisOptimalCost_eq_zero_of_isAcyclic`.
- **Zero self-loops in Proposition 5.1 (`Mitter-arxiv.tex:486`, Proposition 5.1)**: Rewriting `∑_{1 ≤ s < t ≤ n} W_{σ_t σ_s}` as `(1 / 2) ∑_{t, s} W_{σ_t σ_s}` assumes vanishing diagonal entries `W_{ii} = 0`, explicit in `IsUndirectedWeightMatrix` and `hLoop : ∀ i, W i i = 0`.
- **Sum index in Example 5.5 (`Mitter-arxiv.tex:600`)**: The intermediate formula prints `1 ≤ t ≤ n` instead of `1 < t ≤ n` for the degree-shifted sum; the evaluated identity `C(σ) = ∑_i θ_i w_i - (n - 1)` holds as printed and is formalized in `SimpleGraph.IsTree.lcisPermCost_eq_sum_sub_of_isGreedyPerm`.
