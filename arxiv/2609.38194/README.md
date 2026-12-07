# A Moving-Horizon Approximate Branch-and-Reduce Method for Deep Classification Trees

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of the mathematical definitions, algorithms, and theorems from
`arXiv:2609.38194v1` (*Transactions on Machine Learning Research*, August 2026). All declarations
and proofs across the paper modules and supporting decision-tree infrastructure compile strictly
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no custom axioms,
imported external pillars, or `sorry`s.

## Formalization Notes

1. **Subtree parameter slice range in the moving-horizon update (`main.tex`, Section 4.3, Eq. (25), referenced by Algorithm 3)**

   In `arXiv:2609.38194v1`, the moving-horizon subtree replacement at $1$-based branch node $t \in \mathcal{N}_B$ is written as
   $$T[t \cdot 2^j : (t + 1) \cdot 2^j - 1] \Leftarrow T_{\mathrm{sub}}[2^j : 2^{j+1} - 1], \quad j \in \{0, \ldots, d - d_{\mathrm{sub}}\},$$
   where $d_{\mathrm{sub}} = d - \lfloor \log_2 t \rfloor$ is the depth of the subtree $T_{\mathrm{sub}}$ rooted at $t$. Because $d - d_{\mathrm{sub}} = \lfloor \log_2 t \rfloor$ equals the depth of node $t$ *above* the subtree root rather than the height $d_{\mathrm{sub}}$ of $T_{\mathrm{sub}}$ *below* $t$, the upper bound $j \le d - d_{\mathrm{sub}}$ stops prematurely whenever $d - d_{\mathrm{sub}} < d_{\mathrm{sub}}$. In particular, at the root node ($t = 1$, first iteration of Algorithm 3), $d_{\mathrm{sub}} = d$ gives $d - d_{\mathrm{sub}} = 0$, updating only node $t = 1$ ($j = 0$) and leaving all remaining branch nodes ($1 \le j < d_{\mathrm{sub}}$) and leaf labels ($j = d_{\mathrm{sub}}$) of $T$ unchanged. As a result, replacing a subtree via this literal slice fails to realize $T_{\mathrm{sub}}$'s loss $U_{\mathrm{sub}}$ on $\mathcal{I}_t$ and breaks the total-loss update $U \leftarrow U - U_t + U_{\mathrm{sub}}$.

   **Counterexample and verified formulation.** In [`MovingHorizon.lean`](Papers/arxiv_2609_38194/MovingHorizon.lean), `replaceSubtreeTruncated` models the literal $j \le d - d_{\mathrm{sub}}$ update, and `mhtrans_truncated_counterexample` exhibits a unit-scaled $4$-sample XOR dataset (`Dataset 4 2 (Fin 2)`) at $d = 2$ and root node $t_1 = 1$ ($0$-based $t = 0$, $d_{\mathrm{sub}} = 2$) where `CART` produces loss $U = U_0 = 2$, `ABR` finds a zero-loss depth-$2$ subtree ($U_{\mathrm{sub}} = 0 < U_0$), yet `replaceSubtreeTruncated` retains positive empirical loss ($\ne U - U_0 + U_{\mathrm{sub}} = 0$). Using full subtree replacement `AxisAlignedTree.replaceSubtree`—which updates branch levels $j \in \{0, \ldots, d_{\mathrm{sub}} - 1\}$ together with the leaf-label level $j = d_{\mathrm{sub}}$—yields zero empirical loss and restores the exact total-loss update and Corollary 4.3 (`mhabrAcceptedLosses_chain_gt`, `mhabrLoss_le_cartLoss`, `mhabrLoss_two_eq_optimalLoss`).

## Source & Attribution

- **Title**: *A Moving-Horizon Approximate Branch-and-Reduce Method for Deep Classification Trees*
- **Author(s)**: Chenxuanyin Zou, Jiayang Ren, Qiangqiang Mao, Jing Liu, Marcus Lai, Yankai Cao
- **Copyright**: Copyright © 2026 Chenxuanyin Zou, Jiayang Ren, Qiangqiang Mao, Jing Liu, Marcus Lai, Yankai Cao (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.38194 (`arXiv:2609.38194v1`); Transactions on Machine Learning Research, August 2026
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Caveats

- **Formalized scope**: Covers all mathematical definitions, algorithms, lemmas, propositions,
  theorems, and corollaries in `main.tex` (Sections 2–4, the analytical tolerance-termination
  bound in Section 5.2, and the two-step lookahead `ABR²`/`MHABR²` and optimality-relationship
  results in Section 5.5 and Figure 3) and `appendix.tex` (Appendix C.1–C.3, including the
  16-point XOR geometry from Figure 4), built on the reusable carrier
  `BinaryDecisionTree.AxisAlignedTree` in
  `PaperLib/Computability/DecisionTree/AxisAlignedTree.lean`.
- **Empirical evaluations**: Experimental benchmark tables and runtime plots on the 59 UCI datasets
  (Section 5.1–5.4, Section 5.6, Appendix B, and Appendix D) are empirical evaluations rather than
  mathematical theorems and are outside the theorem scope.
- **Discrepancies documented**: One index-range discrepancy in the subtree-parameter update equation
  in Section 4.3 (Eq. (25)) is documented with a compiling unit-scaled counterexample and
  the verified full-subtree-replacement formulation in `## Formalization Notes`.

## Module Map

| Module | Source Coverage | Key Formalized Contents |
|:--- |:--- |:--- |
| `PaperLib.Computability.DecisionTree.AxisAlignedTree` | Shared carrier | `AxisAlignedTree`, `descendantAt`/`localIndex`, `constTree`, `joinSubtrees`, `subtreeAt`, `replaceSubtree` |
| [`Papers/arxiv_2609_38194.lean`](Papers/arxiv_2609_38194/) | Umbrella | Re-exports all paper modules under `Papers.arxiv_2609_38194` |
| [`Defs.lean`](Papers/arxiv_2609_38194/Defs.lean) | Section 2 | `Dataset`, `zeroOneLoss`, `empiricalLoss`, `optimalLoss`, candidate thresholds, Bellman root-subtree identities |
| [`ReductionTheory.lean`](Papers/arxiv_2609_38194/ReductionTheory.lean) | Sections 3.1, 5.2 | Subset loss bounds, Lipschitz split sensitivity, lower bound, safe reduction, bisection termination |
| [`CartBaseline.lean`](Papers/arxiv_2609_38194/CartBaseline.lean) | Appendix C.1 | `majorityLabel`, lexicographic `cartBestSplit`, `cartTree`, `cartLoss`, depth-$1$ optimality, monotonicity |
| [`BranchAndReduce.lean`](Papers/arxiv_2609_38194/BranchAndReduce.lean) | Section 3.2, App. C.2 | `exactTreeSearch` (`BR`) global optimality and `rcartTree` (`R-CART`) equivalence with `cartTree` |
| [`MovingHorizon.lean`](Papers/arxiv_2609_38194/MovingHorizon.lean) | Sections 4.1–4.5 | `approxTreeSearch` (`ABR`), depth-$2$ optimality, `mhabr` monotonicity, `mhtrans` counterexample |
| [`TwoStepLookahead.lean`](Papers/arxiv_2609_38194/TwoStepLookahead.lean) | Section 5.5, Fig. 3 | `abrTwoStep` (`ABR²`), `mhabrTwoStep` (`MHABR²`), depth-$3$ optimality, ordering chain, binarization gap |
| [`Complexity.lean`](Papers/arxiv_2609_38194/Complexity.lean) | Section 4.5 | Partition log-sum bound, explicit work recurrences, and `Asymptotics.IsBigO` bounds for `CART`, `BR`, `ABR`, `MHABR` |
| [`XorAnalysis.lean`](Papers/arxiv_2609_38194/XorAnalysis.lean) | Section 4.4, App. C.3 | `xorDistractorPMF`, `greedy_split_failure`, `xor_reduction_immunity`, 8-sample & Figure 4 16-point benchmarks |

## Result-to-Declaration Index

| Source Item | Lean Declaration(s) |
|:--- |:--- |
| Section 2.1–2.2 (Eqs. (1), (3), (5)) | `Dataset`, `empiricalLoss`, `optimalLoss`, `candidateThreshold`, `leftSampleCount`, `optimalLoss_eq_min_featureOptimalLoss`, `optimalLoss_succ_eq_min_splitOptimalLoss` |
| Lemma 3.1 | `familyOptimalLoss_diff_bounds`, `optimalLoss_diff_bounds` |
| Lemma 3.2 | `abs_splitOptimalLoss_sub_le`, `abs_splitOptimalLoss_sub_le_real` |
| Lower Bound (Eq. 15) | `regionLowerBound_le_splitOptimalLoss` |
| Lemma 3.3 | `le_splitOptimalLoss_of_mem_reductionSet`, `inf_sdiff_reductionSet_preserve_optimum` |
| Algorithm 1 & Theorem 3.4 | `exactTreeSearch`, `exactSplitSearch`, `exactTreeSearch_global_optimum`, `empiricalLoss_exactTreeSearch_le` |
| Lemma 4.1 & Algorithm 2 | `approxTreeSearch`, `approxOptimalLoss_le_abrLoss_and_le_cartLoss`, `abrLoss_false_eq_approxOptimalLoss`, `abrLoss_two_eq_optimalLoss` |
| Section 4.3 (Eq. (25)), Algorithm 3 & Corollary 4.3 | `replaceSubtreeTruncated`, `mhtrans_truncated_counterexample`, `mhabr`, `mhabrAcceptedLosses_chain_gt`, `mhabrLoss_le_cartLoss`, `mhabrLoss_le_abrLoss`, `mhabrLoss_two_eq_optimalLoss` |
| Theorem 4.4 | `sum_nLogCost_le`, `cartWork_le`, `brWork_le`, `abrWork_le`, `mhabrWork_le`, `cartWork_isBigO`, `brWork_isBigO_fixed_depth`, `mhabrWork_isBigO`, `mhabrWork_coarse_isBigO` |
| Section 5.2 | `card_div_le_of_bisectionDescendant`, `bisectionTerminationBound` |
| Section 5.5 & Figure 3 | `abrTwoStep`, `abrTwoStepLoss_three_eq_optimalLoss`, `mhabrTwoStep`, `mhabrTwoStepAcceptedLosses_chain_gt`, `mhabrTwoStepLoss_le_abrTwoStepLoss`, `mhabrTwoStepLoss_three_eq_optimalLoss`, `abrTwoStepLoss_false_le_abrLoss_false`, `fig_relationship_no_reduce_chain`, `fig_relationship_mh_improvements`, `optimalLoss_le_restrictedThresholdOptimalLoss`, `optimalLoss_le_restrictedThresholdOptimalLoss_le_mem`, `exists_binarization_strict_gap` |
| Appendix C.1 & C.2 | `cartLoss_one_eq_optimalLoss`, `cartLoss_anti_depth`, `rcartBestSplit_eq_cartBestSplit`, `rcartTree_eq_cartTree` |
| Appendix C.3 (Theorems 9.2–9.3) | `xorDistractorPMF`, `IsXorDistractorDataset`, `greedy_split_failure`, `xor_reduction_immunity`, `xorEightSampleDataset_benchmark`, `xorTopologyFigureDataset_benchmark` |
