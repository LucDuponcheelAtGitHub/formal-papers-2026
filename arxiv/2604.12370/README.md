# Fully Dynamic Breadth First Search and Spanning Trees in Directed Graphs

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Fully Dynamic Breadth First Search and Spanning Trees in Directed Graphs*
by Gregory Morse and Tamás Kozsik (`arXiv:2604.12370`).

## Source & Attribution

- **Title**: *Fully Dynamic Breadth First Search and Spanning Trees in Directed Graphs*
- **Author(s)**: Gregory Morse, Tamás Kozsik
- **Copyright**: Copyright © 2026 Gregory Morse, Tamás Kozsik (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2604.12370 (`arXiv:2604.12370v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This formalization verifies the dynamic breadth-first search tree (BFST) and global BFS-ordering
maintenance framework of `arXiv:2604.12370` in Lean 4 (`v4.36.0`), building on upstream directed
graph definitions from `Mathlib.Combinatorics.Digraph.Basic` (`Digraph`),
`TauCeti.Combinatorics.Digraph.Basic` (`Digraph.induce`, `Digraph.induce_adj`), and
`CslibFrontier.Foundations.Combinatorics.Digraph.Branching` (`Digraph.IsOutArborescence`,
`Digraph.isOutArborescence_iff`).

Both fully dynamic update algorithms—**Algorithm 1** (incremental edge insertion,
`alg:inc-bfs-add-edge`) and **Algorithm 2** (decremental edge deletion,
`alg:dec-bfs-remove-edge`)—are implemented as executable Lean functions with exact work counters
and unconditionally proved to preserve Invariants **I1** (shortest-path parent/level), **I2**
(contiguous level-indexed global numbering), **I3** (lexicographic parent-minimality and
monotonicity), BFST validity (`IsBFSTree`), and Corneil–Krueger BFS ordering (`IsBFSOrdering`).

For **Theorem 1** (*Affected-region work bound*, `main.tex` lines 395–405), the formalization
proves both (a) a formal refutation of the literal `O(|A_V| + |A_E|)` global-work claim under
Invariant I2 (spanning component-merging insertions, connected insertions, and tree-edge
deletions) and (b) a sharp repaired work bound showing that graph-edge scans are strictly localized
to the affected BFST subtree and that worst-case total work is tight `Θ(n + m)`. See
[Formalization Notes](#formalization-notes) below. Following Lean conventions, the formalization
uses 0-based array indexing (`0 .. bfsRevInt.length - 1`) with root `r` at index `0` and
`bfsLevel[0] = 0`, equivalent by a shift of `1` to the 1-based pseudocode indexing in Appendix A.

## Module Structure

| Module | Contents |
| --- | --- |
| `Papers/arxiv_2604_12370.lean` | Top-level entry point re-exporting all submodules |
| `Papers/arxiv_2604_12370/Defs.lean` | Directed-graph distances (`dist`), `IsBFSTree`, `IsBFSOrdering`, `addEdge`, `delEdge`, `AdjLists` |
| `Papers/arxiv_2604_12370/State.lean` | `BFSState`, Invariants `InvI1`/`InvI2`/`InvI3`, `ValidBFSState`, `succ_contiguous`, no-op guards |
| `Papers/arxiv_2604_12370/StaticBFS.lean` | Executable `staticBFS` and `staticBFS_valid` (existence of valid initial states) |
| `Papers/arxiv_2604_12370/Incremental.lean` | Algorithm 1 (`incBFS`) and exact work counter `IncWork` |
| `Papers/arxiv_2604_12370/IncrementalScan.lean` | Algorithm 1 base invariant (`IncBaseInv`) and edge-scan preservation (`incScanSucc_preserves`) |
| `Papers/arxiv_2604_12370/IncrementalEmit.lean` | Algorithm 1 emit invariant (`SweepInv`) and vertex emission (`incEmitVertex_preserves`) |
| `Papers/arxiv_2604_12370/IncrementalFastPath.lean` | Algorithm 1 `O(1)` fast-path block-skip correctness (`incProcessParent_fastPath_preserves`) |
| `Papers/arxiv_2604_12370/IncrementalParent.lean` | Algorithm 1 parent processing (`incProcessParent_preserves`, `incSweepParents_preserves`) |
| `Papers/arxiv_2604_12370/IncrementalLoop.lean` | Algorithm 1 outer level-by-level loop (`incBFSLoop_valid`) |
| `Papers/arxiv_2604_12370/IncrementalCorrectness.lean` | Top-level Algorithm 1 theorems (`incBFS_valid`, `incBFS_isBFSTree`, `incBFS_isBFSOrdering`, `incBFS_work_bound`) |
| `Papers/arxiv_2604_12370/Decremental.lean` | Algorithm 2 (`decBFS`) and exact work counter `DecWork` |
| `Papers/arxiv_2604_12370/DecrementalPreScan.lean` | Algorithm 2 Stage 1 subtree pre-scan (`isTreeDescendant_spec`, `decPreScanLoop_spec`) |
| `Papers/arxiv_2604_12370/DecrementalSweep.lean` | Algorithm 2 Stage 2 sweep invariant (`DecSweepInv` with `order_pres`) and Fold 1 (`decProcessParent_fold1`) |
| `Papers/arxiv_2604_12370/DecrementalParent.lean` | Algorithm 2 Stage 2 Fold 2, parent processing, and sweep (`decSweepParents_preserves`) |
| `Papers/arxiv_2604_12370/DecrementalLoop.lean` | Algorithm 2 outer loop (`decBFSLoop_valid`) and Stage 3 backward cleanup (`decFinalize_valid`) |
| `Papers/arxiv_2604_12370/DecrementalCorrectness.lean` | Top-level Algorithm 2 theorems (`decBFS_valid`, `decBFS_isBFSTree`, `decBFS_isBFSOrdering`, `decBFS_work_bound`) |
| `Papers/arxiv_2604_12370/WorkBound.lean` | Literal Theorem 1 refutations, sharp repaired Theorem 1, `Ω(n + m)` tight witness, and joint non-vacuity witness |

## Paper-to-Lean Correspondence

| Paper Item (`main.tex`) | Lean Declaration (`Papers.arxiv_2604_12370.*`) |
| --- | --- |
| §1 BFST definition & non-uniqueness (`lines 108–124`) | `IsBFSTree`, `exists_isBFSTree`, `exists_two_distinct_isBFSTree`, `IsBFSTree.dist_tree_edge`, `IsBFSTree.no_forward_jump` |
| §1 Corneil–Krueger BFS ordering (`lines 125–133`) | `IsBFSOrdering`, `ValidBFSState.isBFSOrdering` |
| §3 Invariants I1, I2, I3 (`lines 321–329`) | `InvI1`, `InvI2`, `InvI3`, `ValidBFSState`, `ValidBFSState.succ_contiguous` |
| §3 / Appendix A.1 Algorithm 1 (`lines 453–534`) | `incBFS`, `incBFS_valid`, `incBFS_isBFSTree`, `incBFS_isBFSOrdering`, `incBFS_level_eq_dist`, `incBFS_scanned_in_subtree`, `incBFS_work_bound` |
| §3 / Appendix A.2 Algorithm 2 (`lines 547–645`) | `decBFS`, `decBFS_valid`, `decBFS_isBFSTree`, `decBFS_isBFSOrdering`, `decBFS_level_eq_dist`, `decBFS_prescan_in_subtree`, `decBFS_work_bound` |
| §3 Theorem 1 — literal `O(|A_V| + |A_E|)` bound (`lines 395–405`) | Refuted under Invariant I2 by `affected_region_work_bound_false_insert_merge`, `affected_region_work_bound_false_insert_connected`, `affected_region_work_bound_false_delete`, `no_affected_region_linear_bound_insert`, `no_affected_region_linear_bound_delete` |
| §3 Theorem 1 — repaired bound & `Θ(n + m)` worst case (`lines 395–405`) | `repaired_affected_region_work_bound`, `worst_case_omega_nm` |
| Joint non-vacuity witness (cyclic graph, merge, reattachment) | `nonvacuity_dynamic_bfs` |

## Formalization Notes

- **Theorem 1 (*Affected-region work bound*, `main.tex:395-405`, `arXiv:2604.12370`)**:
  The paper defines the affected region `A = (A_V, A_E)` as the set `A_V` of vertices whose tree
  parent or BFS level changes together with examined edges `A_E` incident to `A_V`
  (`main.tex:388-390`), and states a total update-time bound of `O(|A_V| + |A_E|)` (explicitly
  including component-merging insertions). Under Invariant **I2**, however, the global dense
  numbering `bfs_int : V ↪ [0 .. |V_T| - 1]` places every level `ℓ` in a contiguous block
  `[levelStart ℓ .. levelEnd ℓ]`. Consequently, inserting or deleting a single vertex at level `1`
  shifts the starting index of every deeper level `ℓ ≥ 2` by `±1`:
  - **Component-merging insertion** (`Papers.arxiv_2604_12370.affected_region_work_bound_false_insert_merge`):
    on the directed path `0 → 1 → … → n` plus isolated vertex `n + 1`, inserting `(0, n + 1)`
    changes parent/level on only `|A_V| = 1` vertex with `1` incident edge, yet every valid
    post-update state under Invariant I2 must assign a new `bfs_int` value to all `n - 1`
    unaffected vertices `2, …, n`.
  - **Connected-graph insertion** (`Papers.arxiv_2604_12370.affected_region_work_bound_false_insert_connected`):
    on the connected path `0 → 1 → … → n + 1`, inserting shortcut `(0, n + 1)` yields `|A_V| = 1`
    and at most `2` incident edges, yet forces `≥ n - 1` unaffected vertices to be renumbered.
  - **Tree-edge deletion** (`Papers.arxiv_2604_12370.affected_region_work_bound_false_delete`):
    deleting `(0, n + 1)` from the merged graph yields `|A_V| = 1` and `1` incident edge, yet
    forces `≥ n - 1` unaffected vertices to be renumbered.
  - Unified negations are proved in `Papers.arxiv_2604_12370.no_affected_region_linear_bound_insert`
    and `Papers.arxiv_2604_12370.no_affected_region_linear_bound_delete`.
  - **Sharp repair** (`Papers.arxiv_2604_12370.repaired_affected_region_work_bound` and
    `Papers.arxiv_2604_12370.worst_case_omega_nm`): both Algorithm 1 (`incBFS`) and Algorithm 2
    (`decBFS`) preserve Invariants I1–I3, BFST validity, and BFS ordering unconditionally; graph
    adjacency scans are strictly localized to the updated/detached BFST subtree rooted at `y`
    (`incBFS_scanned_in_subtree`, `decBFS_prescan_in_subtree`); and worst-case total update work is
    tight `Θ(n + m)`.
