# Nearest Graph Laplacians with Prescribed Connected Components (`arXiv:2608.18128v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Udit Raj, Sudeepto Bhattacharya, and Prince Kanhya, *Nearest Graph
Laplacians with Prescribed Connected Components: A Convex Framework for Network Reconstruction*
(`arXiv:2608.18128v1`, arXiv math.OC, 2026), compiled source
`latest_main_file.tex`, verified under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

The notes below record a mathematical statement discrepancy identified while formalizing Udit Raj,
Sudeepto Bhattacharya, and Prince Kanhya, *Nearest Graph Laplacians with Prescribed Connected
Components: A Convex Framework for Network Reconstruction* (`arXiv:2608.18128v1`, compiled source
`latest_main_file.tex`), together with the compiled counterexample
and sharp characterization proved under standard Lean axioms.

---

### 1. Early-Stopping Condition in Algorithm 1

#### Compiled Source Location
- `latest_main_file.tex`, Section 7, Algorithm 1
  (`\label{alg:blockwise_optimization}`, lines 915–917).

#### Discrepancy Description
Line 915 of Algorithm 1 states the early-stopping branch:
> **if** the graph associated with $L$ already has connected components $C_1, \dots, C_k$ **then**
> set $M^\star = L$ and stop.

For a connectivity margin $\varepsilon > 0$ in Problem $(P)$, already having connected components
$C_1, \dots, C_k$ implies that $L$ satisfies $L U = 0$, symmetry, and nonpositive off-diagonal
entries, so $L$ belongs to the weak feasible set. However, it does not guarantee the principal-block
semidefinite constraints $L_j \succeq \varepsilon P_j$ (equivalently $\lambda_2(L_j) \ge
\varepsilon$ on every non-singleton block $C_j$). When some non-singleton block has algebraic
connectivity strictly less than $\varepsilon$, $L$ is infeasible for Problem $(P)$ and the unique
minimizer $M^\star$ is strictly distinct from $L$.

#### Compiled Counterexample (`Papers/arxiv_2608_18128/BlockwiseReduction.lean`)
`Papers.arxiv_2608_18128.nearestComponentLaplacian_ne_self_fin2_counterexample` constructs an
explicit counterexample on two vertices (`Fin 2`) with single prescribed block `Set.univ`
(`fin2SinglePartition`), unweighted complete-graph Laplacian
$L = \begin{pmatrix} 1 & -1 \\ -1 & 1 \end{pmatrix}$ ($\lambda_2(L) = 2$), and connectivity
margin $\varepsilon = 3 > 0$, proving under standard Lean axioms that:
1. $L$ is a valid weighted graph Laplacian (`IsWeightedGraphLaplacian L`),
2. `laplacianGraph L` already has the exact prescribed connected component `Set.univ`,
3. $L$ fails the block constraint $L \succeq 3 P$ (`L ∉ feasibleSet C 3`), and
4. the unique global minimizer satisfies $M^\star \ne L$.

#### Sharp Characterization Formalized in Lean 4
- `Papers.arxiv_2608_18128.nearestComponentLaplacian_eq_self_iff_of_connectedComponents_eq`
  proves that whenever `laplacianGraph L` has connected components $C_1, \dots, C_k$,
  $M^\star = L$ holds if and only if $\lambda_2(L_j) \ge \varepsilon$ for every block $C_j$ of
  cardinality at least $2$.
- `Papers.arxiv_2608_18128.nearestComponentLaplacian_eq_self_iff_connectedComponents_and_ascEigenvalues`
  establishes the full unconditional equivalence for any weighted graph Laplacian $L$ and $\varepsilon > 0$:
  $M^\star = L$ if and only if `laplacianGraph L` has connected components $C_1, \dots, C_k$ and
  every non-singleton block satisfies $\lambda_2(L_j) \ge \varepsilon$.

## Source & Attribution

- **Title**: *Nearest Graph Laplacians with Prescribed Connected Components: A Convex Framework for Network Reconstruction*
- **Author(s)**: Udit Raj, Sudeepto Bhattacharya, Prince Kanhya
- **Copyright**: Copyright © 2026 Udit Raj, Sudeepto Bhattacharya, Prince Kanhya (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2608.18128 (`arXiv:2608.18128v1`); arXiv math.OC (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope and Mathematical Notes

- **Formalized scope**: Every mathematical definition, structural characterization, convex
  optimization theorem, spectral/nullspace/connected-component result, blockwise semidefinite
  reduction, weight-cleanup verification, and non-singleton connectivity property in Sections 2–10
  of `arXiv:2608.18128v1` (`latest_main_file.tex`, where `main.tex`
  and `theorem.tex` are uncompiled earlier drafts in the source archive) is formalized and proved
  under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and
  zero custom axioms.
- **Canonical shared carriers**: Built on `Mathlib` (`Matrix`, `SimpleGraph`, `IndexedPartition`,
  `Matrix.PosSemidef`, Loewner `MatrixOrder`, `StrictConvexOn`), `TauCeti`
  (`TauCeti.Analysis.Matrix.Frobenius`, `TauCeti.Analysis.Matrix.Eigenvalues.Basic`), and
  `PaperLib` (`ElectricalNetwork.ResistorNetwork`, `Matrix.consensusProjMatrix`,
  `Matrix.IsDisagreementBasis`, `Matrix.secondSmallestEigenvalue`).
- **Explicit edge-case hypotheses**: In Section 3 Lemma 3.1 (`Defs.lean`), the connectedness
  characterizations state explicitly `Nonempty V` for $\ker(H) = \mathrm{span}\{\mathbf{1}\}$ and
  `2 ≤ Fintype.card V` for $\lambda_2(H) > 0$.
- **Early-stopping note (`## Formalization Notes`)**: In Section 7 Algorithm 1, the early-stopping check returns $M^\star = L$ whenever
  `laplacianGraph L` already has connected components $C_1, \dots, C_k$; for $\varepsilon > 0$
  this requires $\lambda_2(L_j) \ge \varepsilon$ on every non-singleton block (`Fin 2`
  counterexample `nearestComponentLaplacian_ne_self_fin2_counterexample` and sharp criterion
  `nearestComponentLaplacian_eq_self_iff_of_connectedComponents_eq`).
- **Numerical CVX experiments (Section 8 & Appendix)**: The underlying positive-affection
  symmetrization `posSymmWeights` and concrete $[3, 2, 2, 1]$ `Fin 8` verification
  `example3221_joint_verification` are proved in `Defs.lean` and `BlockwiseReduction.lean`,
  while floating-point MATLAB/CVX solver outputs and figure plots (`Example 1`, `Table 1`,
  `Table 2`, `Appendix`) lie outside the exact real-arithmetic theorem scope.

## Module Map

| Module | Contents |
|:--- |:--- |
| `Papers/arxiv_2608_18128.lean` | Root umbrella module exporting all five formalization modules. |
| `Papers/arxiv_2608_18128/Defs.lean` | Weighted graph Laplacians (`IsWeightedGraphLaplacian`), extracted weight matrix (`laplacianWeightMatrix`), synthesis (`graphLaplacianOfWeights`), positive-affection symmetrization (`posSymmWeights`), `ResistorNetwork` and `SimpleGraph.lapMatrix` bridges, ascending eigenvalues (`ascEigenvalues`), support graph (`laplacianGraph`), and Section 3 Dirichlet identity, PSD, and component-nullspace theorems. |
| `Papers/arxiv_2608_18128/BlockPartitions.lean` | Block-indicator matrix (`blockIndicatorMatrix`), Section 5 nullspace/component lower bound (`card_le_card_connectedComponent_of_mul_blockIndicatorMatrix_eq_zero`), `principalBlock`, `assembleBlocks`, cross-block entry vanishing (`apply_eq_zero_of_mem_of_notMem`), centering-projector coercivity, and reduced disagreement-basis LMI equivalence (`loewner_smul_consensusProjMatrix_iff_reduced`). |
| `Papers/arxiv_2608_18128/Optimization.lean` | Squared Frobenius objective (`frobObjective`), strengthened feasible set (`IsFeasibleProblemP`, `feasibleSet`), Proposition 1 witness (`feasibleWitness`, `feasibleSet_nonempty`), Proposition 2 unique minimizer (`existsUnique_minimizer_problemP`, `nearestComponentLaplacian`), variational inequality, fixed-point criterion, and strict separation from `weakFeasibleSet`. |
| `Papers/arxiv_2608_18128/MainTheorem.lean` | Blockwise reachability criteria, Section 5 Remark spectral equivalence (`weakFeasibleSet_range_supp_eq_iff_ascEigenvalues`), `charpoly_blockDiagonal'`, Section 6 Main Theorem and Corollary (`nearestComponentLaplacian_exact_components_and_spectrum`), and spectral-gap formula $\lambda_{k+1}(M^\star) = \min_{n_j \ge 2} \lambda_2(M^\star_j) \ge \varepsilon$. |
| `Papers/arxiv_2608_18128/BlockwiseReduction.lean` | Per-block subproblems (`IsBlockFeasible`, `nearestBlockLaplacian`), singleton-block zero reduction, reduced disagreement-basis equivalence (`eq_nearestBlockLaplacian_iff_reduced`), blockwise assembly (`nearestComponentLaplacian_eq_assembleBlocks`), sharp early-stopping theorem and `Fin 2` counterexample, Algorithm 2 weight-cleanup verification (`thresholdWeights_nearestComponentLaplacian_verification`), and Section 8 `Fin 8` `[3, 2, 2, 1]` verification (`example3221_joint_verification`). |

## Source-to-Lean Correspondence

| Compiled Source Item (`latest_main_file.tex`) | Lean Declaration (`namespace Papers.arxiv_2608_18128`) |
|:--- |:--- |
| Section 2 (`L179–207`), Section 8 (`L1039–1050`) | `IsWeightedGraphLaplacian`, `laplacianWeightMatrix`, `graphLaplacianOfWeights`, `posSymmWeights`, `IsWeightedGraphLaplacian.toResistorNetwork`, `laplacianGraph`, `lapMatrix_eq_graphLaplacianOfWeights`, `isWeightedGraphLaplacian_lapMatrix`, `laplacianGraph_lapMatrix`, `isWeightedGraphLaplacian_graphLaplacianOfWeights_posSymm` |
| Section 2 (`L219–291`), Section 4 (`L433–490`) | `blockIndicatorVec`, `blockIndicatorMatrix`, `principalBlock`, `ascEigenvalues`, `ascEigenvalues_mono`, `ascEigenvalues_one_eq_secondSmallestEigenvalue`, `loewner_smul_consensusProjMatrix_iff_dotProduct`, `dotProduct_ge_smul_of_loewner_smul_consensusProjMatrix`, `le_ascEigenvalues_one_of_loewner_smul_consensusProjMatrix`, `isDisagreementBasis_iff_transpose_mulVec_one_and_orthonormal` |
| Section 3 Lemma 3.1 (`L297–373`) | `IsWeightedGraphLaplacian.dotProduct_mulVec_eq_half_sum`, `IsWeightedGraphLaplacian.sum_abs_offDiag_le_diag`, `IsWeightedGraphLaplacian.posSemidef`, `IsWeightedGraphLaplacian.dotProduct_mulVec_eq_zero_iff_forall_adj`, `IsWeightedGraphLaplacian.mulVec_eq_zero_iff_forall_reachable`, `IsWeightedGraphLaplacian.ker_toLin'_eq_span_connectedComponent_indicator`, `IsWeightedGraphLaplacian.finrank_ker_toLin'_eq_ncard_connectedComponent`, `IsWeightedGraphLaplacian.finrank_ker_toLin'_eq_card_connectedComponent`, `IsWeightedGraphLaplacian.connected_laplacianGraph_iff_ker_eq_span_one`, `IsWeightedGraphLaplacian.connected_laplacianGraph_iff_ascEigenvalues_one_pos` |
| Section 4 Problem $(P)$ (`L394–499`), Section 9 (`L1394–1417`) | `frobObjective`, `IsFeasibleProblemP`, `feasibleSet`, `isClosed_feasibleSet`, `convex_feasibleSet`, `strictConvexOn_frobObjective`, `continuous_frobObjective`, `tendsto_frobObjective_cocompact_atTop` |
| Section 4 Proposition 1 (`L500–540`) | `feasibleWitness`, `isFeasibleProblemP_feasibleWitness`, `feasibleSet_nonempty` |
| Section 4 Proposition 2 (`L542–567`) | `existsUnique_minimizer_problemP`, `nearestComponentLaplacian`, `nearestComponentLaplacian_mem_feasibleSet`, `frobObjective_nearestComponentLaplacian_le`, `frobObjective_nearestComponentLaplacian_lt_of_ne`, `nearestComponentLaplacian_unique`, `eq_nearestComponentLaplacian_iff_inner_le_zero` |
| Section 4 Remark (`L569–579`) | `weakFeasibleSet`, `feasibleSet_subset_weakFeasibleSet`, `zero_notMem_feasibleSet_of_two_le_card`, `feasibleSet_ssubset_weakFeasibleSet` |
| Section 5 Theorem 5.1 (`L593–678`) | `mul_blockIndicatorMatrix_eq_zero_iff`, `linearIndependent_blockIndicatorVec`, `finrank_span_blockIndicatorVec`, `span_blockIndicatorVec_le_ker`, `card_le_finrank_ker_of_mul_blockIndicatorMatrix_eq_zero`, `card_le_ncard_connectedComponent_of_mul_blockIndicatorMatrix_eq_zero`, `card_le_card_connectedComponent_of_mul_blockIndicatorMatrix_eq_zero` |
| Section 5 Remark (`L684–697`) | `weakFeasibleSet_card_connectedComponent_eq_iff_finrank_ker`, `weakFeasibleSet_range_supp_eq_iff_forall_connected`, `weakFeasibleSet_range_supp_eq_iff_card_connectedComponent_eq`, `weakFeasibleSet_range_supp_eq_iff_ascEigenvalues` |
| Section 6 Main Theorem & Corollary (`L709–897`) | `apply_eq_zero_of_mem_of_notMem`, `eq_assembleBlocks_principalBlock`, `charpoly_eq_prod_principalBlock`, `map_ascEigenvalues_eq_sum_principalBlock`, `IsFeasibleProblemP.ker_principalBlock_eq_span_one`, `IsFeasibleProblemP.le_ascEigenvalues_one_principalBlock`, `IsFeasibleProblemP.connected_laplacianGraph_principalBlock`, `IsFeasibleProblemP.reachable_iff_same_block`, `IsFeasibleProblemP.connectedComponentEquiv`, `IsFeasibleProblemP.range_connectedComponent_supp_eq_range`, `IsFeasibleProblemP.ker_toLin'_eq_span_blockIndicatorVec`, `IsFeasibleProblemP.ascEigenvalues_card_eq_inf'`, `IsFeasibleProblemP.le_ascEigenvalues_card`, `nearestComponentLaplacian_exact_components_and_spectrum` |
| Section 7 Algorithm 1 (`L901–950`), Section 10 (`L1462–1468`) | `IsBlockFeasible`, `blockFeasibleSet`, `nearestBlockLaplacian`, `nearestBlockLaplacian_eq_zero_of_card_le_one`, `IsReducedBlockFeasible`, `isReducedBlockFeasible_iff_isBlockFeasible`, `eq_nearestBlockLaplacian_iff_reduced`, `nearestComponentLaplacian_eq_assembleBlocks`, `principalBlock_nearestComponentLaplacian`, `nearestComponentLaplacian_eq_self_iff_of_connectedComponents_eq`, `nearestComponentLaplacian_ne_self_fin2_counterexample` |
| Section 7 Algorithm 2 (`L953–1000`) | `thresholdWeights`, `thresholdWeights_eq_self_of_le_pos`, `exists_pos_threshold_laplacianWeightMatrix`, `thresholdWeights_nearestComponentLaplacian_verification` |
| Section 8 Example 2 (`L1179–1235`) | `partition3221`, `indexedPartition3221`, `card_blocks_partition3221`, `inputLaplacian3221`, `MStar3221`, `inputLaplacian3221_connected_and_notMem_feasibleSet`, `example3221_joint_verification` |
