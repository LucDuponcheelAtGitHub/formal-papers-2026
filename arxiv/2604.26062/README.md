# Incremental Strongly Connected Components with Predictions (`arXiv:2604.26062`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This package formalizes the algorithms, correctness proofs, and runtime analysis of *Incremental Strongly Connected Components with Predictions* by Ronald Deng, Samuel McCauley, Aidin Niaparast, Helia Niaparast, Bennett Ptak, Shirel Quintanilla, Shikha Singh, and Nathan Vosburg (`arXiv:2604.26062`) in Lean 4 (`v4.36.0`) under standard Lean axioms.

## Source & Attribution

- **Title**: *Incremental Strongly Connected Components with Predictions*
- **Author(s)**: Ronald Deng, Samuel McCauley, Aidin Niaparast, Helia Niaparast, Bennett Ptak, Shirel Quintanilla, Shikha Singh, Nathan Vosburg
- **Copyright**: Copyright © 2026 Ronald Deng, Samuel McCauley, Aidin Niaparast, Helia Niaparast, Bennett Ptak, Shirel Quintanilla, Shikha Singh, Nathan Vosburg (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2604.26062 (`arXiv:2604.26062v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Upstream Carriers

The formalization implements the full executable **Learned IncSCC** data structure (Section 3.1) and the **Node Label Data Structure** (Section 3.2), proves exact SCC maintenance across every time step $0 \le t \le m$ with $O(1)$ query cost, and establishes the explicit total work bound $O(m \log m \cdot \max\{\eta, 1\})$ for arbitrary $m \ge 1$ (without requiring $m$ to be a power of two).

Key upstream definitions and theorems reused directly:

- `Mathlib.Combinatorics.Digraph.Basic` (`Digraph V`): directed prefix graphs $G_t = (V, \{e_1, \dots, e_t\})$.
- `Mathlib.Logic.Relation` (`Relation.ReflTransGen`): directed reachability and mutual reachability (`SameSCC`).
- `CslibFrontier.Algorithms.Lean.DFS.SCC` (`Cslib.Algorithms.Lean.DFS.sccs`, `isSCCCondensation_sccs`, `indexComponents`, `StronglyConnected`): executable strongly connected components computation used inside every subproblem build (`buildNode`), verified against `SameSCC`.

## Module Structure

- [`Papers/arxiv_2604_26062.lean`](Papers/arxiv_2604_26062/): top-level umbrella exporting all submodules.
- [`Defs.lean`](Papers/arxiv_2604_26062/Defs.lean): directed prefix graphs (`prefixDigraph`), SCC equivalence (`SameSCC`), edge-arrival permutations, maximum prediction error (`HasMaxError`, `maxError`), online shift-to-front prediction updates (`updateStep`, `updatedPred`), and vertex-pair combining times (`combiningTime`).
- [`SubproblemTree.lean`](Papers/arxiv_2604_26062/SubproblemTree.lean): hierarchical binary split tree (`Subproblem`, `InTree`) on $(0, m]$ for arbitrary $m \ge 1$, root-to-leaf paths (`pathTo`), width/depth bounds, and lowest common ancestors (`lca`, `lcaDepth`).
- [`NodeLabel.lean`](Papers/arxiv_2604_26062/NodeLabel.lean): executable Node Label Data Structure (`NodeLabelState`, `NodeLabelState.{query, mergePair, mergeList, mergeSCCs}`) and the small-to-large doubling potential (`NodeLabelState.potential`), proving $O(n \log n)$ amortized merge cost.
- [`Predictions.lean`](Papers/arxiv_2604_26062/Predictions.lean): prediction-update error bounds (Lemma 4.3), combining-time perturbation bounds (Lemma 4.4), rebuild-edge characterization (Lemma 4.1), and depth-wise wide/narrow subproblem counting lemmas.
- [`OfflineTree.lean`](Papers/arxiv_2604_26062/OfflineTree.lean): executable offline subproblem construction (`buildNode`, `offlineNode`) calling `Cslib.Algorithms.Lean.DFS.sccs` on trimmed active vertices ($|V_x| \le 2 |E_x|$), Lemma 4.2, sharp half-open Lemma 5.1, and the boundary counterexample `edges_in_subproblem_closed_counterexample`.
- [`Algorithm.lean`](Papers/arxiv_2604_26062/Algorithm.lean): executable Learned IncSCC algorithm (`LearnedIncSCC.{init, insertEdge, run, query, queryCost}`), Lemma 5.2 (`LearnedIncSCC.correct_rebuild_necessary`), online-to-offline path equivalence (`LearnedIncSCC.run_path_eq_offlineNode`), Lemma 5.3 (`LearnedIncSCC.union_find_correct`), and exact per-step work accounting (`LearnedIncSCC.init_totalWork`, `LearnedIncSCC.run_totalWork_step_le`).
- [`Runtime.lean`](Papers/arxiv_2604_26062/Runtime.lean): Theorem 1.1 (`runtime_general`, `runtime`, `runtime_of_two_le`) and the unconditional joint non-vacuity witness (`learnedIncSCC_nonvacuity_witness`).

## Paper-to-Lean Correspondence

All 8 numbered results in `main.tex` are formalized inside `namespace Papers.arxiv_2604_26062`:

| Paper Item (`main.tex`) | Lean Declaration(s) | Summary |
| :--- | :--- | :--- |
| Theorem 1.1 (`thm:runtime`, L110–112) | `runtime`, `runtime_of_two_le`, `runtime_general` | Exact SCC queries in `queryCost = 1` ($O(1)$) and total work $\le 69 m (\lceil \log_2 m \rceil + 1) \max\{\eta, 1\}$ (and $\le 138 m \lceil \log_2 m \rceil \max\{\eta, 1\}$ for $m \ge 2$) under no isolated vertices; general form includes $|V|(\lfloor \log_2 |V| \rfloor + 1)$. |
| Lemma 4.1 (`lem:rebuild_edges`, L363–366) | `rebuild_edges` | If subproblem $[\ell, r]$ with midpoint $x$ is rebuilt at step $t$ under the active prediction $\hat{\sigma}_{t-1}$, then $\hat{t} \in [x, x+\eta] \cup [r, r+\eta]$ (and $t \in (x-\eta, x] \cup (r-\eta, r]$). |
| Lemma 4.2 (`lem:combining_time_in_subproblem`, L393–395) | `combining_time_in_subproblem` | If $e = (u, v) \in E_{[\ell, r]}$ in the offline tree on $\hat{\sigma}_t$, then $C_{u,v}(\hat{\sigma}_t) \in [\ell, r]$ when defined, or $r = m$ when undefined. |
| Lemma 4.3 (`lem:updating_predictions`, L418–421) | `updating_predictions`, `updating_predictions_between` | For every edge $e$ and time $t$, $|i_t(e) - i_0(e)| \le 2\eta$ (indeed $|i_{t_1}(e) - i_{t_2}(e)| \le 2\eta$ for all $t_1, t_2$). |
| Lemma 4.4 (`lem:combining_time_changing`, L437–439) | `combining_time_changing`, `combining_time_changing_nat` | For any $u, v$ and time $t$, $C_{u,v}(\hat{\sigma}_t) \in [C_{u,v}(\hat{\sigma}_0) - 2\eta, C_{u,v}(\hat{\sigma}_0) + 2\eta]$. |
| Lemma 5.1 (`lem:edges_in_subproblem`, L478–485) | `edges_in_subproblem`, `edges_in_subproblem_of_ne` | Sharp half-open iff characterization of $e \in E_{[\ell, r]}$ (see Formalization Notes for the closed-endpoint boundary witness `edges_in_subproblem_closed_counterexample`). |
| Lemma 5.2 (`lem:correct_rebuild_necessary`, L497–500) | `LearnedIncSCC.correct_rebuild_necessary`, `LearnedIncSCC.offlineNode_preserved_of_lt_buildStartDepth` | Every unbuilt subproblem on the maintained path preserves combining-time interval membership and its exact offline node across the prediction update $\hat{\sigma}_{t-1} \to \hat{\sigma}_t$. |
| Lemma 5.3 (`lem:union-find-correct`, L511–514) | `LearnedIncSCC.union_find_correct`, `LearnedIncSCC.query_eq_true_iff_sameSCC` | For every $0 \le t \le m$ (including $t = 0$ and $t = m$) and all $u, v \in V$, $L[u] = L[v]$ iff $u$ and $v$ lie in the same SCC of $G_t$. |

Joint non-vacuity of Theorem 1.1 is verified unconditionally by `Papers.arxiv_2604_26062.learnedIncSCC_nonvacuity_witness` on a 4-vertex, 4-edge directed graph with a non-identity prediction of exact error $\eta = 1$ (`HasMaxError witnessPred 1 ∧ ¬ HasMaxError witnessPred 0`) and no isolated vertices.

## Formalization Notes

- **Boundary endpoint in Lemma 5.1 (`lem:edges_in_subproblem`, `main.tex:478-485`, `arXiv:2604.26062`)**:
  The statement of Lemma 5.1 in `main.tex:478-485` writes the equivalence for edge membership in a subproblem $[\ell, r]$ using the closed interval $C_{u,v}(\hat{\sigma}_t) \in [\ell, r]$. At a shared midpoint $x = (\ell + r)/2 > 0$, however, an edge $e = (u, v)$ with $C_{u,v}(\hat{\sigma}_t) = x$ already has both endpoints in the same SCC of $\tilde{G}_x$, so the offline recursion (Section 2.2, `main.tex:202-204`) routes $e$ exclusively to the left child $[\ell, x]$ and deletes it from the right child $[x, r]$; thus $e \notin E_{[x, r]}$ even though $C_{u,v}(\hat{\sigma}_t) = x \in [x, r]$.
  - **Compiled counterexample**: `Papers.arxiv_2604_26062.edges_in_subproblem_closed_counterexample` (`OfflineTree.lean`) verifies this under all standing assumptions of Section 2 ($m = 4 = 2^2$, $V = \mathrm{Fin}\,4$ with no isolated vertices, $\sigma = [(0,1),(1,0),(2,3),(3,2)]$, non-identity prediction $\hat{\sigma}_0 = \mathrm{swap}(0,1)$ with exact maximum error $\eta = 1$, $t = 0$, and right child $I = [2, 4]$ of width $2$): $C_{0,1}(\hat{\sigma}_0) = 2 \in [2, 4]$, yet $e_0 = (0, 1) \notin E_{[2, 4]}$.
  - **Sharp repair**: Replacing the closed interval $[\ell, r]$ with the half-open interval $(\ell, r]$ (precisely `Subproblem.inInterval I c`, which requires $\ell < c \le r$ when $\ell > 0$ and $c \le r$ when $\ell = 0$, simplifying to $\ell < c \le r$ for all non-self-loop edges $u \neq v$) makes the bi-implication exact (`Papers.arxiv_2604_26062.edges_in_subproblem` and `edges_in_subproblem_of_ne`), partitions the combining times at every tree level, and supports Lemma 4.2, Lemma 5.2, Lemma 5.3, and Theorem 1.1 without loss.
