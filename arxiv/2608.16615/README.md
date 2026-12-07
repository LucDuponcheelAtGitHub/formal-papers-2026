# A Simple Algorithm for the Directed Multiple Source Replacement Paths Problem

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete Lean 4 (`v4.36.0`) formalization of Kaito Harada and Taisuke Izumi, *A Simple Algorithm for the Directed Multiple Source Replacement Paths Problem* (`arXiv:2608.16615`). Every definition, lemma, corollary, algorithm, and theorem in the paper is formalized and proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero custom or megatheorem axioms.

## Source & Attribution

- **Title**: *A Simple Algorithm for the Directed Multiple Source Replacement Paths Problem*
- **Author(s)**: Kaito Harada, Taisuke Izumi
- **Copyright**: Copyright © 2026 Kaito Harada, Taisuke Izumi (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2608.16615 (`arXiv:2608.16615`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Upstream Libraries Used

All new declarations live strictly in `namespace Papers.arxiv_2608_16615` and build directly on existing canonical `Mathlib` and `CslibFrontier` infrastructure:

- **Directed graphs**: `Mathlib.Combinatorics.Digraph.Basic` (`Digraph`).
- **Independent product probability spaces & Chernoff bounds**: `CslibFrontier.Probability.Product` (`Cslib.Probability.PMF.pi`), `CslibFrontier.Probability.Chernoff` (`Cslib.Probability.PMF.pi_sum_ge_one_add_mul`), `CslibFrontier.Probability.PMF.Event`, and `CslibFrontier.Probability.PMF.ToReal`.
- **Weighted shortest-path instances & Dijkstra's algorithm with operation-level cost verification**: `CslibFrontier.Algorithms.Dijkstra.Defs`, `CslibFrontier.Algorithms.Dijkstra.Invariant`, `CslibFrontier.Algorithms.Dijkstra.ListInstance` (`Cslib.Algorithms.Dijkstra.ListInstance`), `CslibFrontier.Algorithms.Lean.Dijkstra.Client` (`Cslib.Algorithms.Lean.Dijkstra.dijkstra`, `dijkstra_correct`), and `CslibFrontier.Algorithms.Lean.Dijkstra.Cost` (`Cslib.Algorithms.Lean.Dijkstra.charge`, `totalCost_dijkstra_le`).

## Module Structure

- `Papers/arxiv_2608_16615.lean` — Top-level umbrella re-exporting all five submodules.
- `Papers/arxiv_2608_16615/DigraphPaths.lean` — Directed walks, single-edge deletion `G \ e` (`deleteEdge`), shortest-path distances in `ℕ∞` (`dist`), simple-path extraction (`Walk.exists_isPath_le`), suffix-distance identities, and adjacency-list digraphs (`AdjDigraph`).
- `Papers/arxiv_2608_16615/BFS.lean` — Computable layer-by-layer breadth-first search (`bfs`), exact distance and parent correctness (`bfs_dist_eq_some_iff`, `bfs_parent_spec`), linear work bound `≤ 2 n + m` (`bfs_steps_le`), canonical BFS tree paths `π(s, t)` (`bfsTreeWalk`), states `(t, e)` (`IsState`), enumeration `allStates`, and `O(n²)` state lookup table (`stateTable`, `stateTableWork_le`).
- `Papers/arxiv_2608_16615/Landmarks.lean` — Multiscale distance thresholds `Δ_k` (`delta`), top level `ℓ = ⌊log₂ √(σ n)⌋` (`maxLevel`, `maxLevel_eq_floor_logb_sqrt`), independent Bernoulli landmark sampling (`landmarkPMF`), Lemma 2 (`landmark_size_whp`), Corollary 3 (`total_landmarks_whp`), Definition 4 (`IsNear`, `IsKFar`, `state_partition`), and Lemma 5 (`far_state_dist_le_farLandmarkMin`, `far_state_decomposition_whp`).
- `Papers/arxiv_2608_16615/AuxGraph.lean` — Weighted directed auxiliary graph `H_s` (`auxGraph : Cslib.Algorithms.Dijkstra.ListInstance`), candidate-scan work counter (`auxBuildScanWork`), Lemma 6 (`auxGraph_dist_ge`, `auxGraph_dist_eq_of_farEvent`, `auxGraph_correctness_whp`), and Lemma 7 (`auxBuildScanWork_le_of_sizeEvent`, `auxGraph_edge_count_of_sizeEvent`, `auxGraph_edge_count_whp`).
- `Papers/arxiv_2608_16615/Algorithm.lean` — Algorithm 1 (`msrpStateOutput`, `msrpOutput`) running `Cslib.Algorithms.Lean.Dijkstra.dijkstra` on `H_s`, end-to-end operation cost model (`msrpRuntime`, `binaryHeapCharge`), Lemma 8 (`msrp_running_time_of_sizeEvent`, `msrp_running_time_whp`), Theorem 1 (`msrp_one_sided_error`, `msrp_main_theorem`, `msrp_main_theorem_binaryHeap`), and concrete intended-domain witness (`witnessDigraph`, `witnessSources`, `witness_joint_nonvacuity`).

## Formalized Results

All line numbers refer to `main.tex` (`arXiv:2608.16615`).

| Source Item (`main.tex`) | Lean Declaration(s) (`Papers.arxiv_2608_16615`) | Summary |
| :--- | :--- | :--- |
| Problem Definition: MSRP (L157–165) | `AdjDigraph`, `deleteEdge`, `dist` | Replacement path distances `dist_{G \ e}(s, t) ∈ ℕ∞` for all `(s, t, e) ∈ S × V × E` |
| Theorem 1 (`thm:main`, L228–231, L572–578) | `msrp_one_sided_error`, `msrp_main_theorem`, `msrp_main_theorem_binaryHeap` | Randomized Monte Carlo MSRP algorithm with deterministic one-sided error (`≥`), exact outputs and `O((m √(σ n) + σ n²) (log₂ n)⁴)` runtime w.p. `≥ 1 - n^{-c}` |
| Section 2.1 & 2.3: BFS Tree & States (L325–336, L373–375) | `bfs`, `bfs_dist_eq_some_iff`, `bfs_steps_le`, `bfsTreeWalk`, `IsState`, `dist_deleteEdge_eq_of_not_isState` | Canonical shortest-path tree `T_s`, states `(t, e)` with `e ∈ π(s, t)`, and invariance of `dist_{G \ e}(s, t)` for non-tree edges |
| Section 2.2: Multiscale Landmarks (L337–341) | `delta`, `maxLevel`, `maxLevel_eq_floor_logb_sqrt`, `sampleProb`, `landmarkPMF`, `landmarkSet`, `allLandmarks` | Scales `Δ_k = (c + 5) 2^k √(n / σ) log₂ n`, top level `ℓ = ⌊log₂ √(σ n)⌋`, and independent product distribution over `L₀, ..., L_ℓ` |
| Lemma 2 (`lem:landmark-size`, L343–362) | `LandmarkSizeEvent`, `landmark_size_fail_le`, `landmark_size_whp` | `|L_k| ≤ (3 c + 7) √(σ n) log₂ n / 2^k` for all `0 ≤ k ≤ ℓ` simultaneously w.p. `≥ 1 - n^{-(c+1)}` |
| Corollary 3 (L365–367) | `card_allLandmarks_le_of_sizeEvent`, `total_landmarks_whp` | Total landmarks `|L| ≤ 2 (3 c + 7) √(σ n) log₂ n = Õ(√(σ n))` w.p. `≥ 1 - n^{-(c+1)}` |
| Definition 4 (`def:near-far`, L377–384) | `IsNear`, `IsKFar`, `isNear_iff_dist`, `isKFar_iff_dist`, `state_partition` | Classification of every state `(t, e)` as either near or `k`-far for a unique `0 ≤ k ≤ ℓ` |
| Lemma 5 (`lem:far`, L394–443) | `farLandmarkMin`, `far_state_dist_le_farLandmarkMin`, `FarDecompEvent`, `far_decomp_fail_le`, `far_state_decomposition_whp` | Deterministic `≤` and simultaneous exact landmark decomposition for all `s ∈ S` and all `k`-far states `(t, e)` w.p. `≥ 1 - n^{-(c+1)}` |
| Section 3: Auxiliary Graph `H_s` (L449–474) | `auxNumVerts`, `zVert`, `baseVert`, `stateVert`, `baseEdges`, `nearStateEdgesWith`, `farStateEdgesWith`, `auxGraph` | Weighted directed auxiliary graph `H_s` represented directly as a `Cslib.Algorithms.Dijkstra.ListInstance` |
| Lemma 6 (`lem:correctness`, L477–503) | `auxGraph_dist_ge`, `auxGraph_dist_eq_of_farEvent`, `auxGraph_correctness_whp` | Deterministic lower bound `dist_{G \ e}(s, t) ≤ dist_{H_s}(z_s, q_{t, e})` and simultaneous equality across all `s ∈ S` and states w.p. `≥ 1 - n^{-(c+1)}` |
| Algorithm 1 (`alg:msrp`, L510–522) | `dijkstraDistMap`, `dijkstraDistMap_eq`, `msrpStateOutput`, `msrpOutput`, `msrp_exact_of_farEvent` | Full MSRP algorithm invoking `Cslib.Algorithms.Lean.Dijkstra.dijkstra` on each `H_s` |
| Lemma 7 (`lem:edge-count`, L524–546) | `auxBuildScanWork`, `auxGraph_m_le_scanWork`, `auxBuildScanWork_le_of_sizeEvent`, `auxGraph_edge_count_of_sizeEvent`, `auxGraph_edge_count_whp` | Simultaneous `O((m √(n / σ) + n²) (log₂ n)³)` bound on candidate scans and edge count of `H_s` for all `s ∈ S` w.p. `≥ 1 - n^{-(c+1)}` |
| Lemma 8 (`lem:running-time`, L548–567) | `dijkstraCost`, `msrpSourceRuntime`, `msrpRuntime`, `binaryHeapCharge`, `msrp_running_time_of_sizeEvent`, `msrp_running_time_whp` | Simultaneous `O((m √(σ n) + σ n²) (log₂ n)⁴)` end-to-end runtime bound (sampling, landmark BFS, source BFS, state table, `H_s` scan/build, Dijkstra, output extraction) w.p. `≥ 1 - n^{-(c+1)}` |
| Intended-Domain Non-Vacuity Witness | `witnessDigraph`, `witnessSources`, `witness_joint_nonvacuity` | Concrete 4-vertex, 4-edge loopless directed graph with 2 sources exhibiting strict finite detour (`2 < 3 < ⊤`), cut disconnection (`⊤`), and Theorem 1 instantiation w.p. `≥ 3/4` |

## Modeling Overview

- **Base-2 logarithms**: Fixing base-2 logarithms (`Real.logb 2`) throughout ensures every inequality holds uniformly for all `n ≥ 2`, `1 ≤ σ ≤ n`, and `c ≥ 0` (including `log₂ n ≥ 1`, `log₂ n ≥ ln n`, `Δ_{ℓ+1} > n`, `ℓ + 1 ≤ 2 log₂ n`, and `2 n^{-(c+1)} ≤ n^{-c}`).
- **Finite-weight `ListInstance` representation**: Base edges `(z_s, b_v)` are added only for vertices `v` reachable from `s` (`dist(s, v) < ∞`), keeping all edge weights in `H_s` finite natural numbers so `H_s` directly instantiates `Cslib.Algorithms.Dijkstra.ListInstance` without affecting any finite shortest path from `z_s`.
- **Operation-level runtime accounting**: Every computational phase of Algorithm 1 is explicitly counted in `msrpRuntime` — landmark Bernoulli draws, exact `bfs.steps` across all landmarks `r ∈ L` and sources `s ∈ S`, exact `stateTableWork` for state enumeration and `n × n` table indexing, exact `auxBuildScanWork` plus graph initialization, exact `Cslib.Algorithms.Lean.Dijkstra` operation cost via `totalCost_dijkstra_le`, and output extraction — yielding an unconditional `O((m √(σ n) + σ n²) (log₂ n)⁴)` bound valid even when `m < n`.
