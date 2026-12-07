# Simpler and Improved Replacement Path Coverings (`arXiv:2604.27966`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Davide Bilò, Shiri Chechik, Keerti Choudhary, Sarel Cohen,
and Martin Schirneck, *"Simpler and Improved Replacement Path Coverings"* (`arXiv:2604.27966`).
All definitions, constructions, asymptotic upper bounds, combinatorial lower bounds, and
counterexample/repair theorems are proved unconditionally under standard Lean axioms.

## Source & Attribution

- **Title**: *Simpler and Improved Replacement Path Coverings*
- **Author(s)**: Davide Bilò, Shiri Chechik, Keerti Choudhary, Sarel Cohen, Martin Schirneck
- **Copyright**: Copyright © 2026 Davide Bilò, Shiri Chechik, Keerti Choudhary, Sarel Cohen, and Martin Schirneck
- **Source**: https://arxiv.org/abs/2604.27966 (`arXiv:2604.27966v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Module Structure

Every declaration lives inside `namespace Papers.arxiv_2604_27966` across the following modules:

| Module | Contents |
| :--- | :--- |
| `Papers/arxiv_2604_27966/Defs.lean` | Positively weighted digraphs (`WeightedDigraph` on `Mathlib.Combinatorics.Digraph.Basic`), directed walks, shortest replacement paths, Definition 1 (`ReplacementPathCovering`, `VertexReplacementPathCovering`), and sampling trees with Algorithm 1 (`DetSamplingTree`, `queryForest`, `queryForestCapped`). |
| `Papers/arxiv_2604_27966/LowerBoundGraph.lean` | Skew-Bollobás lower bound (`rpc_coveringValue_ge_of_skew_system`), cycle and layered grid constructions (`cycleDigraph`, `gridDigraph`), and **Theorem 3** (`thm:lower-bound`, `theorem_lower_bound`). |
| `Papers/arxiv_2604_27966/InnerTreeLowerBound.lean` | Section 5.1 binary inner-tree + sink digraph (`innerTreeDigraph`) and lower bound (`innerTree_rpc_lower_bound`). |
| `Papers/arxiv_2604_27966/StirlingLowerBound.lean` | Robbins upper bound via `Mathlib.Analysis.SpecialFunctions.Stirling`, **Lemma 15** (`lem:Stirling`, `choose_ge_stirling`, `lemma_stirling`), and **Corollary 4** (`cor:lb`, `corollary_lb_part1`, `corollary_lb_part2`). |
| `Papers/arxiv_2604_27966/SamplingTreeProb.lean` | Cantelli inequality (`pmf_cantelli`), Bernoulli subset concentration on `Cslib.Probability.PMF.pi`, literal Lemma 11 counterexample (`counterexample_lemma5_literal`), random sampling trees (`samplingTreePMF`), **Lemma 6** (`lem:tree-property`, `lemma_tree_property_prob`, `lemma_tree_property_indep`), and **Lemma 13** (`lem:parent-to-child`, `lemma_parent_to_child_reaches_leaf`, `lemma_parent_to_child_joint`). |
| `Papers/arxiv_2604_27966/DeterministicRPC.lean` | Definitions 7, 9, 10 (`sepThreshold`, `IsActive`, `IsPassive`, `IsWellSeparated`, `IsPoorlySeparated`, `IsHandledByTree`), Observation 8 (`observation_root_well_separated`), repaired **Lemma 11** (`lem:parent-to-child-well-separated-pair`, `lemma_parent_to_child_well_separated_repaired`), Procedure 1 & Algorithm 2 built directly on `Cslib.Algorithms.Lean.PessimisticEstimator.ProductDerandomizer`, **Lemma 12** (`lem:derand-consecutive-layers`, `lemma_derand_consecutive_layers`), and explicit deterministic RPC (`deterministic_rpc_explicit`). |
| `Papers/arxiv_2604_27966/DeterministicRPCAsymptotics.lean` | **Theorem 2** (`thm:det-trees`, `theorem_det_trees_small_f` for `f = o(log L)` and `theorem_det_trees_large_f` for `f = o(log n)`). |
| `Papers/arxiv_2604_27966/RandomizedRPC.lean` | Motwani–Raghavan bound (`motwani_raghavan_lower`), IID sampling-tree forests (`samplingForestPMF` on `Cslib.Probability.PMF.iid`), **Lemma 14** (`lem:correctness`, `lemma_correctness_uncapped`, `lemma_correctness_capped`, `lemma_correctness_vertex_capped`), and Section 4 / Theorem 5 counterexamples (`counterexample_unmodified_alg1_empty_fault`, `counterexample_theorem3_second_clause_small_L`). |
| `Papers/arxiv_2604_27966/RandomizedRPCAsymptotics.lean` | **Theorem 5** (`thm:rand-trees`, `theorem_rand_trees_small_f`, `theorem_rand_trees_small_f_vertex`, `theorem_rand_trees_large_f`, `theorem_rand_trees_large_f_vertex`) for both edge and vertex failures. |
| `Papers/arxiv_2604_27966/Witnesses.lean` | Concrete intended-domain non-vacuity witnesses on a 4-vertex positively weighted diamond digraph (`diamondDigraph`) and concrete instantiations of the main bounds. |

## Paper-to-Lean Correspondence

Item numbers below follow the compiled `lipics-v2021` shared theorem counter in `main.tex`:

| Paper Item (`main.tex`) | Lean Declaration(s) |
| :--- | :--- |
| Definition 1 (`def:RPC`, `main.tex:209-226`) | `ReplacementPathCovering`, `VertexReplacementPathCovering` |
| Theorem 2 (`thm:det-trees`, `main.tex:294-308`) | `theorem_det_trees_small_f`, `theorem_det_trees_large_f` |
| Theorem 3 (`thm:lower-bound`, `main.tex:331-336`) | `theorem_lower_bound` |
| Corollary 4 (`cor:lb`, `main.tex:342-357`) | `corollary_lb_part1`, `corollary_lb_part2` |
| Theorem 5 (`thm:rand-trees`, `main.tex:373-388`) | `theorem_rand_trees_small_f`, `theorem_rand_trees_small_f_vertex`, `theorem_rand_trees_large_f`, `theorem_rand_trees_large_f_vertex` |
| Lemma 6 (`lem:tree-property`, `main.tex:693-698`) | `lemma_tree_property_prob`, `lemma_tree_property_indep` |
| Algorithm 1 (`alg:tree-exact`, `main.tex:702-729`) | `DetSamplingTree.queryTree`, `DetSamplingTree.queryForest`, `DetSamplingTree.queryForestCapped` |
| Definitions 7, 9, 10 & Observation 8 (`main.tex:745-837`) | `sepThreshold`, `IsActive`, `IsPassive`, `IsWellSeparated`, `IsPoorlySeparated`, `observation_root_well_separated`, `IsHandledByTree` |
| Algorithm 2 & Procedure 1 (`main.tex:843-873`) | `derandomizeChild`, `derandomizeChildrenAux`, `derandomizeSubtree`, `derandomizeForestAux` |
| Lemma 11 (`lem:parent-to-child-well-separated-pair`, `main.tex:925-970`) | `counterexample_lemma5_literal`, `lemma_parent_to_child_well_separated_repaired` |
| Lemma 12 (`lem:derand-consecutive-layers`, `main.tex:974-1037`) | `lemma_derand_consecutive_layers` |
| Lemma 13 (`lem:parent-to-child`, `main.tex:1116-1129`) | `lemma_parent_to_child_reaches_leaf`, `lemma_parent_to_child_joint` |
| Lemma 14 (`lem:correctness`, `main.tex:1159-1201`) | `lemma_correctness_uncapped`, `lemma_correctness_capped`, `lemma_correctness_vertex_capped` |
| Section 5.1 binary inner tree (`subsec:lower_construction`, `main.tex:1243-1432`) | `InnerTreeNode`, `innerTreeDigraph`, `innerTree_rpc_lower_bound` |
| Lemma 15 (`lem:Stirling`, `main.tex:1457-1465`) | `choose_ge_stirling`, `lemma_stirling` |

## Formalization Notes

Three localized points in `arXiv:2604.27966` require small parameter or algorithmic refinements
to hold verbatim as stated; in each case, we include a compiling counterexample theorem under
standard Lean axioms together with the sharp repair that preserves every downstream theorem:

1. **Well-separated threshold in Lemma 11 (`lem:parent-to-child-well-separated-pair`,
   `main.tex:925-970`, `arXiv:2604.27966`)**:
   In Section 3 (`def:well-separated`, `main.tex:757` and `main.tex:1066`), a pair `(P, F)` at
   depth `d` is defined to be well separated if `|P ∩ A_x| ≤ p^d L` with `p = (2L)^(-1/h)`, and
   Lemma 11 asserts that conditioning on `F ⊆ A_y` yields
   `Pr[|P ∩ A_y| ≤ p^(d+1) L | F ⊆ A_y] ≥ 1/2` via the binomial median inequality. When `p^(d+1) L`
   is not an integer, the median of `Bin(⌊p^d L⌋, p)` can exceed `p^(d+1) L`. In
   `Papers.arxiv_2604_27966.counterexample_lemma5_literal`, we verify that for `L = 6`, `h = 2`,
   parent depth `d = 0` (child depth `d + 1 = 1`), `f = 1`, `p = 1 / √12 < 1 / 2`, and `|P| = 6`,
   one has `ℙ₂ < (1/2)(1 - ℙ₁) < ℙ₃`. Replacing the threshold by
   `sepThreshold p L h d = (√(p^d L) + 1)^2` for `d < h` and `0` for `d = h` together with
   `p = (25 L)^(-1/h)` (so `p ≤ 1/4` and `p^h L = 1/25`) restores all three inequalities of
   Lemma 11 via Cantelli's one-sided Chebyshev bound
   (`Papers.arxiv_2604_27966.lemma_parent_to_child_well_separated_repaired`), leaving Lemma 12
   and both regimes of Theorem 2 (`thm:det-trees`) intact with unchanged asymptotic bounds.

2. **Subfamily size `|𝒢_F|` for unmodified Algorithm 1 (`main.tex:1220-1225`,
   `arXiv:2604.27966`)**:
   In Section 4 (`main.tex:1222-1225`), the analysis states that in each tree `T_i` the
   probability of reaching a leaf satisfying `F ⊆ A_x` is `(1 - 1/e)^h = 1/C^h`, concluding via a
   Chernoff bound that unmodified Algorithm 1 returns `|𝒢_F| = O(f e^f log n)` graphs w.h.p.
   However, for small fault sets `|F| < f` — in particular the valid query `F = ∅` — the exact
   leaf-reaching probability is `(1 - (1 - p^|F|)^α)^h = 1`, so unmodified Algorithm 1 returns
   all `K` leaf subgraphs with probability `1`
   (`Papers.arxiv_2604_27966.counterexample_unmodified_alg1_empty_fault`). Stopping the query
   loop once `M = O(f e^f log n)` leaf subgraphs have been collected
   (`DetSamplingTree.queryForestCapped M`) deterministically enforces `|𝒢_F| ≤ M = Õ(f e^f)` for
   every `F` (including `F = ∅`) while retaining the `1 - n^(-γ)` high-probability guarantee
   (`Papers.arxiv_2604_27966.lemma_correctness_capped` and
   `Papers.arxiv_2604_27966.lemma_correctness_vertex_capped`).

3. **Small-`L` boundary in the second clause of Theorem 5 (`thm:rand-trees`, `main.tex:386`,
   `arXiv:2604.27966`)**:
   The second paragraph of Theorem 5 states that for `f = o(log n)` the covering value becomes
   `(L / f)^f n^{o(1)}` without restricting `f ≤ L`. When `L < f`, however, `(L / f)^f` can decay
   faster than `n^{-o(1)}`: `Papers.arxiv_2604_27966.counterexample_theorem3_second_clause_small_L`
   exhibits `n_k = k + 16`, `L_k = 2`, and `f_k = max 1 ⌊log n_k / log log n_k⌋ = o(log n_k)` for
   which `(L_k / f_k)^{f_k} n_k^{ε_k} < 1 ≤ coveringValue` eventually for every `ε_k → 0`. The
   formalized theorems `Papers.arxiv_2604_27966.theorem_rand_trees_large_f` and
   `Papers.arxiv_2604_27966.theorem_rand_trees_large_f_vertex` establish both the unconditional
   bound `max ((L / f)^f) 1 * n^{o(1)}` and the exact `(L / f)^f * n^{o(1)}` bound whenever
   `f ≤ L`.
