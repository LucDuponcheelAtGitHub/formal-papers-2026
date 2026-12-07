# The Stacking Number of a Tree (`arXiv:2609.31811v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of John Fairfax-Ball, *"The stacking number of a tree"* (`arXiv:2609.31811v2`).

## Scope

This formalization proves all 19 mathematical theorems, lemmas, propositions, and corollaries—together with Remark 3.4 and Equations (1)–(26)—of `arXiv:2609.31811v2` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). Consistent with Section 7 of `main.tex` (*"Corollary 3.5 is an algorithmic consequence of that theorem and is not part of the formal development"*), the $O(n)$ arithmetic operation-count bound and breadth-first traversal algorithm of Corollary 3.5 (`cor:linear-time`) are intentionally omitted; the underlying two-pass algebraic message identity is formalized in `Defs.lean` as `branchMessageInt_eq_transfer_rootScore_sub_of_isAcyclic` (alongside `branchMessageInt_eq_sum_contrib_of_isAcyclic`).

All results are stated on canonical shared graph and pebbling carriers:

- `SimpleGraph V` and `SimpleGraph.IsTree` (`Mathlib.Combinatorics.SimpleGraph.Acyclic`);
- `SimpleGraph.dist` (`Mathlib.Combinatorics.SimpleGraph.Metric`);
- `SimpleGraph.edgeSide` for tree branches $B_{v \mid p} = T_{v \mid p}$ (`TauCeti.Combinatorics.SimpleGraph.Connectivity.EdgeSide`);
- `SimpleGraph.pebblingSize`, `SimpleGraph.pebblingSingleStack`, `SimpleGraph.pebblingMove`, `SimpleGraph.PebblingStep`, and `SimpleGraph.PebblingSteps` (`PaperLib.Combinatorics.GraphPebbling.Defs`).

## Module Map

- [`Papers/arxiv_2609_31811.lean`](Papers/arxiv_2609_31811/): umbrella module re-exporting all submodules.
- [`Papers/arxiv_2609_31811/Defs.lean`](Papers/arxiv_2609_31811/Defs.lean): Section 1–3 definitions (`configSupp`, `IsStackedAt`, `StackableAt`, `IsStackable`, `IsStackingThreshold`, `stackingNumber`, `leafCountOutside`, `totalLeafCount`, `sigmaEstimator`, `rootedEstimator`, `estim`, `applyMoves`, `IsLegalMoveSeq`, `IsSubtreeMoveSeq`, `moveCount`, `IsBranchOccupied`, `transfer`, `branchMessageInt`, `branchMessage`, `branchMessageContrib`, `rootScore`) and Equations (1)–(8), (11).
- [`Papers/arxiv_2609_31811/Messages.lean`](Papers/arxiv_2609_31811/Messages.lean): Section 3 boundary flux and exact rooted stackability (Equations (9)–(10), Lemma 3.2, Theorem 3.1, Theorem 3.3, Remark 3.4).
- [`Papers/arxiv_2609_31811/Obstruction.lean`](Papers/arxiv_2609_31811/Obstruction.lean): Section 4 extremal zero-score configuration $C_r$, recursive heights $H_v$ and closed form (Equations (12)–(15)), and the score and mass assertions of Theorem 4.1 and Corollary 4.2.
- [`Papers/arxiv_2609_31811/UpperLocal.lean`](Papers/arxiv_2609_31811/UpperLocal.lean): Sections 5.1–5.2 defects $\delta_v$, retained edges, support separation (Lemma 5.1), local defect equations and state classification (Lemma 5.2, Equations (16)–(19)), injective incident owners (Lemma 5.3), and auxiliary orientation, heights $h(v)$, and weights $A_v = 2^{h(v)}$ (Equations (20)–(21)).
- [`Papers/arxiv_2609_31811/UpperBound.lean`](Papers/arxiv_2609_31811/UpperBound.lean): Sections 5.3–5.5 retained-edge and empty-side charges (Lemmas 5.4–5.5), weighted cancellation (Proposition 5.6, Equations (22)–(23)), ambient leaf slack (Lemma 5.7, Equation (24)), source partition and merging (Lemmas 5.8–5.9, Equation (25)), height-dominating root (Proposition 5.10, Equation (26)), and the arbitrary-defect upper bound (Theorem 5.11).
- [`Papers/arxiv_2609_31811/Main.lean`](Papers/arxiv_2609_31811/Main.lean): full Theorem 4.1 and Corollary 4.2 with nonstackability, upward closure (Lemma 6.1), main stacking formula $\mathrm{stack}(T) = \mathrm{estim}(T)$ (Theorem 1.1), exact extremal mass characterization (Corollary 6.2), singleton tree $K_1$ boundary comparison, and concrete $P_3$ non-vacuity check.

## Theorem Correspondence

All public declarations live in `namespace Papers.arxiv_2609_31811`.

| Source Item (`arXiv:2609.31811v2`) | Lean Declaration | Module |
| --- | --- | --- |
| Eq. (4) (`main.tex:150–152`) | `rootedEstimator_sub_one_eq` | `Defs.lean` |
| Eq. (5) (`main.tex:156–162`) | `card_add_one_le_rootedEstimator`, `card_add_one_le_estim` | `Defs.lean` |
| Eq. (11) (`sections/messages.tex:98`) | `transfer_sub_three_le`, `transfer_modEq_three` | `Defs.lean` |
| Theorem 3.1 (`thm:boundary`, `sections/messages.tex:34–40`) | `exists_isSubtreeMoveSeq_clears_and_pos_iff`, `exists_isSubtreeMoveSeq_clears_and_eq_add_branchMessageInt`, `applyMoves_boundary_le_add_branchMessageInt` | `Messages.lean` |
| Lemma 3.2 (`lem:flux`, `sections/messages.tex:44–55`) | `boundaryFlux_le_and_modEq_of_occupied`, `boundaryFlux_eq_neg_three_mul_of_empty` | `Messages.lean` |
| Theorem 3.3 (`thm:root-score`, `sections/messages.tex:143–150`) | `stackableAt_iff_rootScore_pos`, `not_isStackable_iff_forall_rootScore_nonpos` | `Messages.lean` |
| Remark 3.4 (`sections/messages.tex:162–168`) | `one_vertex_branch_three_pebbles_remark` | `Messages.lean` |
| Corollary 3.5 (`cor:linear-time`, `sections/messages.tex:170–176`) | *(intentionally omitted: $O(n)$ arithmetic operation-count bound per Section 7 of `main.tex`; underlying two-pass algebraic identity formalized as `branchMessageInt_eq_transfer_rootScore_sub_of_isAcyclic`)* | `Defs.lean` (identity only) |
| Theorem 4.1 (`thm:obstruction`, `sections/obstruction.tex:39–45`) | `obstructionConfig_rootScore_and_pebblingSize`, `not_isStackable_obstructionConfig`, `obstructionConfig_spec` | `Obstruction.lean`, `Main.lean` |
| Corollary 4.2 (`cor:extremal-obstruction`, `sections/obstruction.tex:68–74`) | `exists_not_isStackable_zero_score_mass_estim_sub_one` | `Main.lean` |
| Lemma 5.1 (`lem:upper-support`, `sections/upper.tex:38–48`) | `edgeSide_union_of_isTree`, `nonretained_edge_exact_one_occupied_of_isTree`, `isRetainedEdge_iff_exists_path_between_occupied`, `isRetainedEdge_of_mem_edges_path_to_occupied`, `pos_of_isRetainedEdge_of_unique_incident`, `not_isRetainedEdge_of_not_isBranchOccupied` | `UpperLocal.lean` |
| Lemma 5.2 (`lem:upper-classification`, `sections/upper.tex:79–98`) | `retained_edge_classification`, `edge_equations_iff_classification`, `isTwoNegativeEdgeState_unique`, `not_both_messages_nonneg` | `UpperLocal.lean` |
| Lemma 5.3 (`lem:upper-owners`, `sections/upper.tex:137–141`) | `fartherEndpoint_comm`, `edgeOwner_injOn_edgeSet`, `fartherEndpoint_eq_right_of_not_isBranchOccupied` | `UpperLocal.lean` |
| Lemma 5.4 (`lem:upper-retained-charge`, `sections/upper.tex:198–203`) | `edgeMessageWeight_le_of_isRetainedEdge` | `UpperBound.lean` |
| Lemma 5.5 (`lem:upper-empty-charge`, `sections/upper.tex:233–238`) | `edgeMessageWeight_eq_of_not_isBranchOccupied`, `emptyCharge_eq_of_not_isBranchOccupied` | `UpperBound.lean` |
| Proposition 5.6 (`prop:upper-weighted`, `sections/upper.tex:252–257`) | `weighted_mass_le_sum_degree_mul_auxWeight` | `UpperBound.lean` |
| Lemma 5.7 (`lem:upper-leaf-slack`, `sections/upper.tex:286–291`) | `pos_of_degree_eq_one_of_one_lt_auxWeight`, `pebblingSize_le_totalLeafCount_add_sum_auxHeight` | `UpperBound.lean` |
| Lemma 5.8 (`lem:upper-source-partition`, `sections/upper.tex:324–330`) | `isTreeConnectedSet_auxSourceFibre`, `auxHeight_eq_dist_of_mem_auxSourceFibre` | `UpperBound.lean` |
| Lemma 5.9 (`lem:upper-merge`, `sections/upper.tex:350–360`) | `dist_eq_of_isTreeConnectedSet_of_adj`, `IsTreeConnectedSet.union_of_adj`, `exists_root_le_dist_union` | `UpperBound.lean` |
| Proposition 5.10 (`prop:upper-consolidation`, `sections/upper.tex:383–388`) | `exists_root_auxHeight_le_dist` | `UpperBound.lean` |
| Theorem 5.11 (`thm:mass-bound`, `sections/upper.tex:403–410`) | `pebblingSize_le_estim_sub_one_of_rootScore_nonpos` | `UpperBound.lean` |
| Lemma 6.1 (`lem:upward`, `main.tex:170–174`) | `upward_stacking_threshold`, `isStackingThreshold_of_le` | `Main.lean` |
| Theorem 1.1 (`thm:main`, `main.tex:81–86`) | `stackingNumber_eq_estim`, `stackingNumber_eq_estim_of_two_le_card` | `Main.lean` |
| Corollary 6.2 (`cor:zero-extremal`, `main.tex:196–203`) | `isGreatest_pebblingSize_not_isStackable`, `isGreatest_pebblingSize_zero_score`, `sSup_pebblingSize_not_isStackable_eq_zero_score_and_estim_sub_one` | `Main.lean` |
| Singleton tree $K_1$ remark (`main.tex:76–79, 210–212`) | `singleton_tree_stackingNumber_and_estim`, `stackingNumber_of_unique`, `estim_of_unique` | `Main.lean` |

## Source & Attribution

- **Title**: *The stacking number of a tree*
- **Author(s)**: John Fairfax-Ball
- **Copyright**: Copyright © 2026 John Fairfax-Ball (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.31811 (`arXiv:2609.31811v2`); arXiv math.CO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
