# Online K-d Tree for Approximate Neighborhood Search in Data Streams

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the data structures, invariants, distance metrics, split criteria, dynamic streaming operations, and approximate neighborhood search algorithm from Barboza, Sabourin, and Cruz (*Online K-d tree for approximate neighborhood search in data streams*, `arXiv:2606.02752v1`, 2026). All Lean declarations live in `namespace Papers.arxiv_2606_02752` and are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Online K-d tree for approximate neighborhood search in data streams*
- **Author(s)**: Eduardo V. L. Barboza, Robert Sabourin, Rafael M. O. Cruz
- **Copyright**: Copyright © 2026 Eduardo V. L. Barboza, Robert Sabourin, Rafael M. O. Cruz (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2606.02752v1 (`arXiv:2606.02752v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers the entire mathematical and algorithmic specification in Section 3 (`main.tex:173-389`) together with the approximation parameter and rebuild hyperparameters referenced in Section 4 (`main.tex:404, 463, 500`):

- K-d tree spatial node invariants (`main.tex:181-186`) and recursive median-splitting construction with cyclic split dimensions (`main.tex:194`);
- Dynamic insertion (`main.tex:202`), lazy deletion (`main.tex:204`), and periodic rebuilding under the growth factor $\gamma$ and deleted-proportion threshold $\beta$ (`main.tex:226-233, 404`), including memory-overhead bounds and amortized rebuild analysis;
- Algorithm 1 (`main.tex:241-279`) with exact and $(1 + \varepsilon)$-approximate pruning (`main.tex:463`), Minkowski ($L^p$, Euclidean, Manhattan) split criteria (`main.tex:244`), Canberra distance (Equation (1), `main.tex:359-362`), Canberra split-criterion soundness (`main.tex:364`), and the single-dimension Canberra pruning barrier (`main.tex:371`);
- End-to-end streaming refinement and amortized rebuild-work certification via `Cslib.DataStructure.StateTransitionSpec`, `Cslib.DataStructure.StateTransitionImpl`, and `Cslib.DataStructure.Amortized`, plus `Cslib.Algorithms.Lean.TimeM` step accounting.

The empirical classification-accuracy, neighborhood-precision, and throughput benchmark tables in Section 4 (Tables 1–3, `main.tex:416-496`) report experimental measurements on external datasets and are outside the scope of mathematical formalization.

## Module Structure

| Module | Summary |
| :--- | :--- |
| [Papers/arxiv_2606_02752.lean](Papers/arxiv_2606_02752/) | Top-level re-export umbrella |
| [Distances.lean](Papers/arxiv_2606_02752/Distances.lean) | Canberra distance (Equation (1)), Minkowski/Euclidean/Manhattan distances on `EuclideanSpace ℝ (Fin d)`, Canberra metric axioms, 1D unimodality, and split-criterion soundness |
| [KDTree.lean](Papers/arxiv_2606_02752/KDTree.lean) | `Instance`, `KDTree`, node invariants (`IsValid`), cyclic splits (`HasCyclicSplits`), and recursive median-splitting `KDTree.build` with logarithmic height bound |
| [Dynamic.lean](Papers/arxiv_2606_02752/Dynamic.lean) | `KDTree.insert`, `KDTree.lazyDelete` (with `TimeM ℕ`), `OnlineKDTree`, rebuild triggers (`γ`, `β`), memory bounds, amortized rebuild potential, and height analysis |
| [ANN.lean](Papers/arxiv_2606_02752/ANN.lean) | Algorithm 1 (`annSearch`, `annVisits`, `annSearchM`), exact & `(1 + ε)`-ANN correctness, Canberra pruning barrier, and `StateTransitionImpl` / `Amortized` streaming refinement |
| [Witnesses.lean](Papers/arxiv_2606_02752/Witnesses.lean) | Concrete non-degenerate 2D witnesses for joint hypothesis satisfiability, Canberra subtree pruning, Canberra pruning barrier, and lazy-deletion exclusion |

## Source-to-Lean Correspondence

| Paper item (`main.tex`) | Lean declaration(s) in `Papers.arxiv_2606_02752` |
| :--- | :--- |
| Node structure & invariants (`main.tex:181-186`) | `Instance`, `KDTree`, `KDTree.IsValid` |
| Recursive median-splitting build & cyclic splits (`main.tex:194`) | `KDTree.HasCyclicSplits`, `KDTree.build`, `KDTree.isValid_build`, `KDTree.hasCyclicSplits_build`, `KDTree.toMultiset_build`, `KDTree.height_build_le_log` |
| Dynamic insertion & `O(log n)` balanced cost (`main.tex:202`) | `KDTree.insert`, `KDTree.insertM`, `KDTree.isValid_insert`, `KDTree.insertSteps_le_height`, `KDTree.insertM_time_le_of_balanced` |
| Lazy deletion & `O(log n)` balanced cost (`main.tex:204`) | `KDTree.lazyDelete`, `KDTree.lazyDeleteM`, `KDTree.isValid_lazyDelete`, `KDTree.height_lazyDelete`, `KDTree.activeMultiset_lazyDelete_add_of_mem`, `KDTree.lazyDeleteM_time_le_of_balanced` |
| Periodic rebuild criteria `γ`, `β` & memory management (`main.tex:226-233, 404`) | `OnlineKDTree`, `OnlineKDTree.shouldRebuildSize`, `OnlineKDTree.shouldRebuildDeleted`, `OnlineKDTree.shouldRebuildDeleted_iff_div`, `OnlineKDTree.rebuild`, `OnlineKDTree.onlineInsert`, `OnlineKDTree.onlineDelete`, `OnlineKDTree.WellFormed`, `OnlineKDTree.size_le_inv_one_sub_beta_mul_activeSize`, `OnlineKDTree.size_bound_paper_beta`, `OnlineKDTree.amortized_onlineInsert`, `OnlineKDTree.amortized_onlineDelete` |
| Minkowski split criterion (`main.tex:244`) | `minkowskiDist`, `manhattanDist`, `minkowskiSplitCriterion`, `isSplitLowerBound_minkowski`, `isSplitLowerBound_euclidean`, `isSplitLowerBound_manhattan` |
| Algorithm 1 (`main.tex:249-279, 463`) | `updateNeighbors`, `shouldSearchSubtree`, `annSearch`, `annVisits`, `annSearchM`, `IsApproxKNN`, `IsExactKNN`, `annSearch_isApproxKNN`, `annSearch_isExactKNN`, `annSearch_euclidean_isExactKNN`, `annSearch_manhattan_isExactKNN`, `annSearch_minkowski_isApproxKNN` |
| Canberra distance (Equation (1), `main.tex:359-362`) | `canberraCoord`, `canberraDist`, `canberraDist_nonneg`, `canberraDist_comm`, `canberraDist_eq_zero_iff`, `canberraDist_triangle`, `canberraDist_le_dim` |
| Canberra split criterion & pruning soundness (`main.tex:364`) | `canberraSplitCriterion`, `canberraCoord_antitone_of_le`, `canberraCoord_monotone_of_le`, `isSplitLowerBound_canberra`, `annSearch_canberra_isApproxKNN`, `annSearch_canberra_isExactKNN` |
| Canberra single-dimension curse-of-dimensionality drawback (`main.tex:371`) | `canberraSplitCriterion_le_one`, `annVisits_canberra_eq_size_of_dist_gt`, `witness_canberra_pruning_barrier` |
| Streaming refinement & amortized rebuild work (`main.tex:202-279, 404`) | `onlineANNSpec`, `onlineKDTreeExec`, `onlineKDTreeImpl`, `onlineKDTreeAmortized`, `onlineKDTree_canberra_amortized` |

## Formalization Notes

1. **Zero-coordinate convention in Canberra distance (`main.tex:359-364`, Equation (1)):** The formula $\frac{|x_1[i] - x_2[i]|}{|x_1[i]| + |x_2[i]|}$ is indeterminate at $x_1[i] = x_2[i] = 0$. Following the standard Canberra convention (matching Lean's real division `0 / 0 = 0`), `canberraCoord 0 0 = 0`, under which `canberraDist` satisfies all metric axioms (`canberraDist_eq_zero_iff`, `canberraDist_triangle`) and coordinate unimodality (`canberraCoord_le_of_between`).
2. **Algorithm 1 pruning threshold (`main.tex:244, 271, 364, 463`):** The compiled pseudocode leaves `ShouldSearchSubtree` abstract while describing coordinate split criteria $c$ and an optional approximation parameter $\varepsilon$ (`main.tex:463`). In `shouldSearchSubtree`, the opposite subtree is explored whenever fewer than $k$ neighbors have been collected or $(1 + \varepsilon) \cdot c < \mathrm{maxDist}(\mathrm{neighbors})$. At $\varepsilon = 0$, this yields exact $k$-NN recovery (`annSearch_isExactKNN`); for general $\varepsilon \ge 0$, every returned neighbor lies within factor $(1 + \varepsilon)$ of every unselected active point (`annSearch_isApproxKNN`).
3. **Tree balance between periodic rebuilds (`main.tex:233, 500`):** While Section 3 remarks informally that the $\gamma$-growth and $\beta$-deleted-proportion rebuild criteria keep the tree balanced (`main.tex:233`), Section 4 accurately characterizes them as a balance heuristic (`main.tex:500`). Rebuilding via median splitting restores logarithmic height $O(\log n)$ on coordinate-distinct active points (`OnlineKDTree.height_rebuild_le_log`), and the two criteria guarantee constant memory-overhead factor $(1 - \beta)^{-1}$ (`OnlineKDTree.size_le_inv_one_sub_beta_mul_activeSize`) and constant amortized active-node rebuild work (`onlineKDTreeAmortized`). However, between rebuilds, adversarial monotone insertions can grow height linearly without triggering either criterion; `OnlineKDTree.exists_unbalanced_wellFormed_between_rebuilds` constructs an explicit `WellFormed` tree at $\gamma = 2$, $\beta = 0.3$ of size $2n_0 - 1$ and height at least $n_0$ for every $n_0 \ge 2$.
