# An Optimal Algorithm for Cardinality-Constrained Diameter Partitioning (`arXiv:2605.03431`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of **Chao Xu and Mingdong Yang**, *"An Optimal Algorithm for
Cardinality-Constrained Diameter Partitioning"* (`arXiv:2605.03431`), verified unconditionally under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s.

All results of Sections 1, 2, and 4 — Equation (1), Lemma 1.1 (`lem:identity`), Theorem 2.1
(`thm:single-c`), Theorem 2.2 (`thm:tree-dp`), Corollary 2.1 (`cor:explicit`), and Theorem 4.1
(`thm:lower-bound`) — are proved unconditionally for both diameter partitioning and
cardinality-constrained 2-anticlustering with maximum dispersion (2-MDCC). Section 3 and
Corollary 3.1 (`cor:euclidean`) are formalized as exact `TimeM ℕ` reductions to Euclidean
MAX-MST/MIN-MST and diameter/closest-pair subroutines together with their unconditional planar
($d = 2$) and high-dimensional ($d \ge 3$) asymptotic combination theorems (see
[Formalization Notes](#formalization-notes)).

## Source & Attribution

- **Title**: *An Optimal Algorithm for Cardinality-Constrained Diameter Partitioning*
- **Author(s)**: Chao Xu, Mingdong Yang
- **Copyright**: Copyright © 2026 Chao Xu, Mingdong Yang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2605.03431 (`arXiv:2605.03431v1`, version `v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Structure

| Module | Contents |
| :--- | :--- |
| `Papers/arxiv_2605_03431.lean` | Root entry point re-exporting all submodules |
| `Papers/arxiv_2605_03431/Defs.lean` | Colorings, `subsetDiam`/`partDiam`/`optDiam`, 2-MDCC (`subsetDisp`/`partDisp`/`optDisp`) and negation duality, threshold graphs, `IsMaxSpanningTree`, `treeMonoMax`/`optTreeBottleneck`, and `RootedTree` |
| `Papers/arxiv_2605_03431/Reduction.lean` | Section 1 (`sec:reduction`): MST bottleneck property, Equation (1), Lemma 1.1, optimal diameter decomposition, threshold characterization of $M^*(c)$, and dual 2-MDCC decomposition |
| `Papers/arxiv_2605_03431/SingleCardinality.lean` | Section 2, Theorem 2.1 (`thm:single-c`): $O(n \log^2 n)$ divide-and-conquer FFT subset-sum solver, Avis's linear-time forest reduction, and $O(n \log^3 n) = O(n \mathrm{polylog} n)$ single-cardinality bottleneck tree 2-coloring (plus 2-MDCC dual) |
| `Papers/arxiv_2605_03431/TreeDP.lean` | Section 2, Theorem 2.2 (`thm:tree-dp`): child-by-child running-table DP with exact $\binom{n}{2}$ pair count, $O(n^2)$ all-cardinalities correctness, and $O(n)$ argmin labeling reconstruction |
| `Papers/arxiv_2605_03431/ExplicitAlg.lean` | Prim's $O(n^2)$ maximum spanning tree algorithm and Corollary 2.1 (`cor:explicit`) for both diameter partitioning and 2-MDCC |
| `Papers/arxiv_2605_03431/Euclidean.lean` | Section 3 (`sec:euclidean`) and Corollary 3.1 (`cor:euclidean`): failure of Euclidean weight negation, `TimeM ℕ` reductions to geometric MST and diameter/closest-pair subroutines, and $d = 2$ / $d \ge 3$ asymptotic combination theorems |
| `Papers/arxiv_2605_03431/LowerBound.lean` | Section 4 (`sec:lower-bound`) and Theorem 4.1 (`thm:lower-bound`): $\Omega(n^2)$ randomized edge-weight query lower bound on genuine $\{1, 2\}$-metrics for both diameter partitioning and 2-MDCC |
| `Papers/arxiv_2605_03431/Witnesses.lean` | Concrete non-degenerate joint non-vacuity witnesses on 4-vertex non-metric graphs, Euclidean point sets in $\mathbb{R}^d$, and $\{1, 2\}$-metric query instances |

## Main Results Correspondence

| Source item (`main.tex`) | Lean declaration(s) in `Papers.arxiv_2605_03431` |
| :--- | :--- |
| Introduction — 2-MDCC equivalence by weight negation (`main.tex:651-656`) | `optDisp_eq_negWithTopWithBot_optDiam_neg`, `partDisp_eq_negWithBot_partDiam_neg` |
| Section 1 — Avis's threshold characterization (`main.tex:686-689`) | `admitsProperTwoColoring_complete_thresholdGraph_iff_optDiam_le` |
| Equation (1) (`eq:decomp`, `main.tex:721`) | `partDiam_eq_max_diam_chi_treeMonoMax` |
| Lemma 1.1 (`lem:identity`, `main.tex:709-715`) | `admitsProperTwoColoring_complete_threshold_iff` |
| Section 1 — Optimal diameter decomposition (`main.tex:768-769`) | `optDiam_eq_max_diam_chi_optTreeBottleneck`, `optTreeBottleneck_eq_bot_iff`, `exists_treeEdge_eq_optTreeBottleneck` |
| Theorem 2.1 (`thm:single-c`, `main.tex:779-784`) | `bottleneckTreeSingleC_ret`, `bottleneckTreeSingleC_time_le`, `bottleneckTreeMaxMinSingleC_ret`, `bottleneckTreeMaxMinSingleC_time_le` |
| Theorem 2.2 (`thm:tree-dp`, `main.tex:801-807`) | `totalAbsorbPairs_eq_choose_two`, `treeDPOpt_eq_optTreeBottleneck`, `treeDP_time_le`, `reconstructLabeling_spec`, `reconstructLabeling_time_le` |
| Corollary 2.1 (`cor:explicit`, `main.tex:854-862`) | `primMaxSpanningTree_spec`, `primMaxSpanningTree_time_le`, `diameterPartitionAllCard_spec`, `diameterPartitionAllCard_time_le`, `diameterPartitionReconstruct_spec`, `diameterPartitionReconstruct_time_le`, `mdccAllCard_spec`, `mdccAllCard_time_le`, `mdccReconstruct_spec`, `mdccReconstruct_time_le` |
| Section 3 — Euclidean dual & negation failure (`main.tex:864-886`) | `neg_euclidWeight_not_pseudoMetric`, `euclidean_diamPart_reduction`, `euclidean_mdcc_reduction`, `partDisp_eq_min_disp_chi_treeMonoMin`, `optDisp_eq_min_disp_chi_optTreeMaxMin` |
| Corollary 3.1 (`cor:euclidean`, `main.tex:889-897`) | `euclideanDiamPartVia_ret`, `euclideanDiamPartVia_time_le`, `euclideanDiamPartVia_time_planar`, `euclideanDiamPartVia_time_highDim`, `euclideanMDCCVia_ret`, `euclideanMDCCVia_time_le`, `euclideanMDCCVia_time_planar`, `euclideanMDCCVia_time_highDim` |
| Theorem 4.1 (`thm:lower-bound`, `main.tex:901-909`) | `advDiamWeight_isOneTwoMetric`, `advDispWeight_isOneTwoMetric`, `optDiam_advDiamWeight`, `optDisp_advDispWeight`, `diameterPartition_randomized_query_lower_bound`, `mdcc_randomized_query_lower_bound`, `quadratic_lower_bound_of_choose_le` |

## Upstream Libraries Reused

- **`Mathlib`**: `SimpleGraph`, `SimpleGraph.IsTree`, `SimpleGraph.IsAcyclic.coloringTwo`, `Sym2`, `EuclideanSpace`, `MetricSpace`, `WithBot`/`WithTop`, `Polynomial`, `Real.rpow`.
- **`Cslib`**: `Cslib.Algorithms.Lean.TimeM`, `Cslib.Algorithms.Lean.MergeSort.MergeSort` (`TimeM.mergeSort`, `TimeM.mergeSort_correct`, `TimeM.mergeSort_time`), `Cslib.Algorithms.Lean.Query.FreeM`.
- **`CslibFrontier`**:
  - `CslibFrontier.Foundations.Combinatorics.SimpleGraph.MinimumSpanningTree` (`SimpleGraph.IsSpanningTree`, `SimpleGraph.edgeWeightSum`, `SimpleGraph.IsMST`, `SimpleGraph.IsMOE`, `SimpleGraph.IsSpanningTree.swap_edge`, `SimpleGraph.IsMST.exists_sup_edge_of_isMOE`, `SimpleGraph.exists_isMST`)
  - `CslibFrontier.Foundations.Combinatorics.SimpleGraph.Acyclic` (`SimpleGraph.IsTree.pathTo`, `SimpleGraph.IsTree.parent`, `SimpleGraph.IsTree.adj_iff_parent`)
  - `CslibFrontier.Algorithms.Lean.Query.Arith.FFT.{Defs,Correctness,Cost}` (`Cslib.Query.fftMul`, `Cslib.Query.eval_fftMul_eq_mul`, `Cslib.Query.countQueries_fftMul_le`)
  - `CslibFrontier.Algorithms.Lean.Query.BinarySearch` (`Cslib.Algorithms.Lean.lowerBound`, `Cslib.Algorithms.Lean.lowerBound_spec`)
  - `CslibFrontier.Computability.Complexity.Problems.SubsetSum` (`Cslib.Complexity.SubsetSumInstance`, `Cslib.Complexity.SubsetSum`, `Cslib.Complexity.mem_SubsetSum`)
  - `CslibFrontier.Computability.QueryComplexity.{Randomized,Randomized.Nisan,Threshold}` (`Cslib.RandomizedDecisionTree`, `Cslib.RandomizedDecisionTree.Computes.exists_one_sub_two_mul_mul_blockSensitivity_le_cost`, `Cslib.QueryComplexity.blockSensitivity_threshold_one_right`)

## Formalization Notes

1. **Unconditional proof of Theorem 2.1 (`thm:single-c`) via divide-and-conquer FFT**: In the source
   preprint (`main.tex:793-797`), each binary-search step invokes Koiliaris–Xu (2019, Theorem 1.1)
   to decide a nonnegative subset-sum instance with total sum $O(n)$ in $O(n \mathrm{polylog} n)$
   time. To verify Theorem 2.1 unconditionally under standard Lean axioms without external axioms,
   `SingleCardinality.lean` proves a self-contained $O(n \log^2 n)$ divide-and-conquer FFT
   subset-sum algorithm (`subsetSumDecideFFT`) multiplying $\prod (1 + X^d)$ over $\mathbb{C}$ via
   `Cslib.Query.fftMul` (with algebraic $2^k$-th roots of unity built by iterated square roots),
   giving an explicit $O(n \log^3 n) = O(n \mathrm{polylog} n)$ time bound for
   `bottleneckTreeSingleC`.
2. **Reduction formulation of Section 3 / Corollary 3.1 (`cor:euclidean`)**: Corollary 3.1 in
   `main.tex:864-897` combines Lemma 1.1 and Theorem 2.1 with four external computational-geometry
   algorithms from the literature (Preparata–Shamos 1985; Monma–Paterson–Suri–Yao 1990;
   Agarwal–Edelsbrunner–Schwarzkopf–Welzl 1991; Agarwal–Matoušek–Suri 1992). Keeping the
   formalization strictly under standard Lean axioms without axiomatizing those external geometric
   algorithms, `Euclidean.lean` formalizes the exact `TimeM ℕ` reductions (`euclideanDiamPartVia`,
   `euclideanMDCCVia`) parameterized by geometric MST and diameter/closest-pair subroutines,
   proving exact correctness, additive cost transfer, the planar ($d = 2$) $O(n \log^3 n)$
   combination bound, and the high-dimensional ($d \ge 3$)
   $O(n^{2 - 2/(\lceil d/2 \rceil + 1) + \varepsilon})$ combination bound (with explicit domination
   of the $O(n \log^3 n)$ and $O(n \log n)$ terms by $n^{4/3} < n^{\alpha}$). Concrete $O(n^2)$
   instantiations via Prim's algorithm in `Witnesses.lean` establish unconditional non-vacuity of
   the subroutine contracts.
3. **Computational models**: Running times of deterministic real-weighted algorithms
   (Theorems 2.1–2.2, Corollaries 2.1 and 3.1) are accounted in `Cslib.Algorithms.Lean.TimeM ℕ`,
   charging each elementary comparison, arithmetic query, table update, and traversal step. Adaptive
   randomized edge-weight query algorithms in Theorem 4.1 (`thm:lower-bound`) are modeled as
   finitely supported distributions (`Convexity.StdSimplex ℝ`) over
   `Cslib.FreeM (EdgeWeightQuery n)` programs, with query counts measured by
   `Cslib.FreeM.countQueries` and reduced to `Cslib.RandomizedDecisionTree` for
   `Cslib.threshold (Nat.choose m 2) 1`.
