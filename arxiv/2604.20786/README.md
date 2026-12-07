# Designing Approximate Binary Trees for Trees (`arXiv:2604.20786`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete Lean 4 (`v4.36.0`) formalization of *Designing Approximate Binary Trees for Trees* by Leon Kellerhals, Mitja Krebs, André Nichterlein, and Stefan Schmid (`arXiv:2604.20786`), proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s.

## Source & Attribution

- **Title**: *Designing Approximate Binary Trees for Trees*
- **Author(s)**: Leon Kellerhals, Mitja Krebs, André Nichterlein, Stefan Schmid
- **Copyright**: Copyright © 2026 Leon Kellerhals, Mitja Krebs, André Nichterlein, Stefan Schmid (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2604.20786 (`arXiv:2604.20786v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Upstream Carriers Reused

- **`Mathlib`**: `SimpleGraph`, `SimpleGraph.IsTree`, `SimpleGraph.dist`, `SimpleGraph.degree`, `SimpleGraph.maxDegree`, `SimpleGraph.pathGraph`, `BinaryTree`, `Nat.log`, `Nat.clog`, `Real.log`, `Real.logb`.
- **`PaperLib`**: `PaperLib.Combinatorics.SimpleGraph.RootedTree` (`IsTree.IsAncestor`, `IsTree.IsChild`, `IsTree.treeParent`, `IsTree.children`, `IsTree.childrenFinset`, `IsTree.sector`, `IsTree.disjoint_sector_of_isChild_ne`, `IsTree.mem_sector_ne_iff_existsUnique_child`, `IsTree.sector_eq_insert_biUnion_children`) and `PaperLib.Combinatorics.SimpleGraph.RootedTreePoset` (`IsTree.treeParentEdgeEquiv`).
- **`Cslib`**: `Cslib.Algorithms.Lean.TimeM` (`TimeM ℕ`, `TimeM.pure`, `TimeM.bind`, `TimeM.tick`) for explicit linear-time complexity accounting of `Bracket Builder` (`≤ 5n`) and `Tournament Runner` (`≤ 2n`, combined `≤ 7n`).
- **`CslibFrontier`**: `Cslib.DataStructure.SearchTree` (`Ordered`, `elements`, `insert`, `ordered_insert`, `elements_insert`, `card_elements`) for Section 2's BST lower bound.

## Module Structure & Paper-to-Lean Correspondence

All declarations live in `namespace Papers.arxiv_2604_20786` and are re-exported by `Papers/arxiv_2604_20786.lean`.

| Source item (`main.tex`) | Module | Lean declaration(s) |
| :--- | :--- | :--- |
| Binary trees, rooted binary trees, `cost_H`, `cost_H(u)` (§1, `main.tex:234-237, 487-506`) | `Defs.lean` | `IsBinaryTree`, `IsRootedBinaryTree`, `isBinaryTree_iff_exists_isRootedBinaryTree`, `edgeCost`, `tbtCost`, `vertexCost`, `edgeCost_eq_sum_vertexCost`, `card_sub_one_le_edgeCost` |
| `BinaryTree α` graph realization & subtree cut separation | `BinaryTreeGraph.lean` | `btGraph`, `btSubgraph`, `btSubgraph_isTree`, `btSubgraph_isRootedBinaryTree`, `btGraph_isBinaryTree`, `btSubgraph_dist_of_btIsAnc`, `btGraph_dist_ge_btDepth_of_outside_subtree` |
| §2 (`ssec:bst`, `main.tex:521-584`): alternating-key path `G` (`cost = n - 1`) vs `Ω(n log n)` for every BST | `BSTLowerBound.lean` | `alternatingPath`, `isBinaryTree_alternatingPath`, `tbtCost_alternatingPath_self`, `exists_balanced_subtree`, `bst_alternatingPath_lower_bound` |
| §3 (`lem:lower-bound`, `eq:lower-bound-1`, `main.tex:596-603`): exact vertex lower bound | `LowerBound.lean` | `bestCaseHeight`, `bestCaseHeight_eq_floor_logb`, `lower_bound_forall_height`, `lower_bound_exact`, `lower_bound_degree_three_nat` |
| §3 (`lem:lower-bound`, `eq:lower-bound-2`, `main.tex:605-609`): simplified logarithmic lower bound (`c_v ≥ Δ(Δ - 1)`) | `LowerBound.lean` | `lower_bound_simplified`, `lower_bound_degree_three_logb` |
| §4 (`lem:first-phase`, `main.tex:721-727`): Algorithm `Bracket Builder` per-vertex upper bound `c_v (⌈log₂ c_v⌉ + 1)` | `BracketBuilder.lean` | `SteinerVertex`, `RootedChildrenRep`, `bracketBuilderM`, `bracketBuilderGraph`, `bracketBuilder_dist_child_le`, `first_phase_vertexCost_le` |
| §4 (`lem:approximation-steiner`, `main.tex:739-760`) & Appendix Table 1 (`tab:bound-ratios`, `main.tex:1008-1066`): linear-time `3`-approximation with `≤ rootedLeaves - 1 ≤ n - 1` Steiner nodes | `BracketBuilder.lean` | `bracketBuilder_steinerCount_eq`, `bracketBuilder_steinerCount_le_card`, `bracketBuilderM_time_le`, `table_bound_ratios_lt_128`, `approximation_steiner` |
| §5 (`lem:invariants`, `main.tex:946-956`): invariants `(i)`–`(iii)` after Phase 1 and throughout Phase 2 | `TournamentRunner.lean` | `MatchStepAt`, `MatchStep`, `TournamentInv`, `bracketBuilder_tournamentInv`, `MatchStep.preserves_tournamentInv`, `reflTransGen_matchStep_preserves_tournamentInv`, `tournamentInv_graph_invariants` |
| §5 (`lem:second-phase`, `main.tex:958-971`): Algorithm `Tournament Runner` cost increase `≤ n - 1` | `TournamentRunner.lean` | `tournamentPotential`, `matchStep_cost_add_potential_le`, `second_phase_cost_increase_le`, `eliminateSteinerM`, `eliminateSteinerM_spec`, `tbtCost_tbtApproxGraph_le_first_phase` |
| §1 & §5 (`thm:approximation`, `main.tex:342-344, 973-977`): linear-time `4`-approximation for `TBT` | `TournamentRunner.lean` | `tbtApproxM`, `tbtApproxGraph`, `tbtApproxM_time_le`, `tbtApprox_isBinaryTree`, `approximation_tbt`, `tbtCost_tbtApproxGraph_le_four_mul`, `exists_four_approx_binaryTree` |
| Concrete non-degenerate intended-domain witnesses | `Witnesses.lean` | `witness_starBranch_pipeline` (`8`-vertex non-binary tree with `4` Steiner nodes), `witness_starK16_lower_bounds` (`K_{1,6}` for `eq:lower-bound-1`/`2`), `witness_bst_alternatingPath4` (concrete `Ordered` BST on `alternatingPath 4`) |
