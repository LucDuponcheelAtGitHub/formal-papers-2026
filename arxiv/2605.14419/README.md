# zSort: Stable Distribution Sort using Z-Score Partitioning (`arXiv:2605.14419`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical definitions, algorithm invariants, correctness and
stability theorems, and complexity analysis in *"zSort: Stable Distribution Sort using Z-Score
Partitioning"* (`arXiv:2605.14419`), verified entirely under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) with zero `sorry`s.

## Source & Attribution

- **Title**: *zSort: Stable Distribution Sort using Z-Score Partitioning*
- **Author(s)**: Hriday Jain, Ketan Sabale, Aditya Shastri, Hiren Kumar Thakkar, Ashutosh Londhe
- **Copyright**: Copyright © 2026 Hriday Jain, Ketan Sabale, Aditya Shastri, Hiren Kumar Thakkar, Ashutosh Londhe (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2605.14419 (`arXiv:2605.14419v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope Summary

All mathematical definitions, invariants, correctness/stability properties, and balanced best-case
complexity claims in Section 3 (`main.tex`, lines 112–281) are
proved under standard Lean axioms, together with direct formal disproofs of the Section 3.1.1
worst-case complexity and general-$\beta$ bounds (`main.tex:262–273`) and formalization notes on
two local discrepancies in Equation (1) and Algorithm 1's `meanEst` recursive heuristic.
Section 4 (`main.tex:283–452`) consists of empirical C++/VTune hardware benchmarks and plots, which
are outside formal mathematical scope.

## Refuted Complexity Claims (Section 3.1.1)

The following key complexity claims in Section 3.1.1 (*Worst Case* and *General Proof*, `arXiv:2605.14419`) do not hold under the paper's standing definitions and are formally disproved under standard Lean axioms (standing-hypothesis non-vacuity witnessed by `Papers.arxiv_2605_14419.nonvacuity_standing_hypotheses`):

- Algorithm 1 (main.tex:179, `arXiv:2605.14419`): reusing the `min == mean` early-exit guard inside `zsortRec` with the midpoint estimator `meanEst` (`main.tex:219, 234`) can return an unsorted cluster under Algorithm 1's default parameters (`n = 147`, `k = 12`, `scale = 3`, `|C_1| = 97 > 96`), disproved by `Papers.arxiv_2605_14419.meanEst_early_exit_unsorted_counterexample`; moreover, `meanEst` fails strict cluster shrinkage (`Papers.arxiv_2605_14419.meanEst_zero_progress_counterexample`).
- Worst-Case depth bound (main.tex:268, `arXiv:2605.14419`): worst-case recursion depth $d \le 3$ and $d = O(1)$ is disproved on exact-mean `zSortDefault` (`k = ⌊√n⌋`, `scale = k / 4`, cutoff `96`) by `Papers.arxiv_2605_14419.refute_worst_case_depth_le_three` (exact depth `4 > 3` at `n = 100`) and `Papers.arxiv_2605_14419.refute_worst_case_constant_depth` (depth `n - 96` exceeds every `D : ℕ`).
- Level-2 partition bound (main.tex:268, `arXiv:2605.14419`): worst-case level-2 partition size $\le n / \sqrt{n} = \sqrt{n}$ is disproved by `Papers.arxiv_2605_14419.refute_worst_case_level2_sqrt_bound` (for every `n ≥ 100`, bucket `0` has size `n - 1` at level 1 and `n - 2 > √n` at level 2).
- Equation (main.tex:269) (`arXiv:2605.14419`, worst-case total cost $T(n) \le 3 c n = \Theta(n)$): disproved on exact-mean `zSortDefault` by `Papers.arxiv_2605_14419.refute_worst_case_linear_work` (exact partition-pass work `(n - 96) * (n + 97) / 2` exceeds `C * n` for every `C : ℝ`) and on the skewed recurrence Equation (main.tex:267) by `Papers.arxiv_2605_14419.refute_skewed_recurrence_linear_bound` (exceeds `3 * c * n` for all `c > 0`, `n ≥ t + 7`).
- General Proof for $k = n^\beta$ (main.tex:270, `arXiv:2605.14419`): asserting level-1 size $\le n^{1-\beta}$ and constant depth $j = O(1 / \beta)$ for $0 < \beta < 1$ is disproved by `Papers.arxiv_2605_14419.refute_general_beta_bound` (for every `0 < β < 1` and `D : ℕ`, there exist `n > 96` with `k = ⌊n^β⌋₊ ≥ 2` and a non-monotone integer array whose level-1 bucket `0` has size `n - 1 > n^(1 - β)` and whose recursion depth exceeds `D`).

Downstream results not formalized (depend on refuted Section 3.1.1 claims): no additional theorem-level claims depend on Section 3.1.1; the abstract's prose assertion of key-width-invariant worst-case pass complexity (`main.tex:48`, `main.tex:69`) is likewise not supported without distribution assumptions (see also `Papers.arxiv_2605_14419.meanEst_zero_progress_counterexample`).

## Formalization Notes

1. **Sign convention in Equation (1) (`main.tex:126, 130–132, 190`, `arXiv:2605.14419`)**:
   The prose at `main.tex:126` specifies adding the *absolute value* $|z_{\min}|$ of the minimum
   z-score, matching Algorithm 1 line 190 (`Zmin ← |(min - mean) / std|`), whereas Equation (1)
   (`main.tex:130–132`) writes $+ z_{\min}$ with $z_{\min}$ described as the minimum z-score.
   Because $s_{\min} < \mu$ on every non-constant dataset, taking signed $z_{\min} = (s_{\min} - \mu)/\sigma < 0$
   produces negative indices outside $\{0, \dots, k - 1\}$:
   `Papers.arxiv_2605_14419.zMapLiteral_neg_counterexample` verifies that on `[0, 2]` with
   `scale = 1`, literal Equation (1) evaluates to `-2` and `⌊-2⌋ = -2 < 0`. Using
   `Zmin = |(min - μ) / σ|` (`zMap`) resolves the discrepancy and simplifies algebraically to
   `((x - zMin) / zStd) * scale ≥ 0` (`zMap_eq_sub_zMin_div_zStd_mul`, `zMap_nonneg_of_mem`).

2. **Algorithm 1 `zsortRec` with midpoint estimate `meanEst` (`main.tex:179–181, 217–221, 234–242`, `arXiv:2605.14419`)**:
   While `meanEst` satisfies the exact inverse midpoint identity
   `h(meanEst(j)) = j + 1 / 2` and `meanEst(j) = (x + y) / 2` (`zMap_meanEst`,
   `meanEst_eq_midpoint`), passing `meanEst` into `zsortRec` while retaining the rest of
   Algorithm 1's logic (`main.tex:234`) introduces two behaviors that differ from exact-mean
   recursion:
   - *Early-termination check*: For the exact cluster mean, `min == mean` holds if and only if
     all keys in the cluster are equal (`zMin_eq_zMean_iff_all_eq`). With `meanEst`, however,
     `Papers.arxiv_2605_14419.meanEst_early_exit_unsorted_counterexample` exhibits a 147-element
     integer array under Algorithm 1's exact default parameters (`k = Nat.sqrt 147 = 12`,
     `scale = 3`) whose cluster `C_1 = 18 :: replicate 96 15` has length `97 > 96` (entering
     `zsortRec`), satisfies `zMin id C_1 = 15 = meanEst`, and is strictly unsorted (`18 > 15`).
   - *Strict cluster shrinkage*: Recomputing the exact per-cluster mean guarantees
     `zStd ≤ (zMax - zMin) / 2` (`zStd_le_half_range`), forcing `zBucket zMin = 0 < 1 ≤ zBucket zMax`
     and strict shrinkage `(cluster ... j).length < l.length` on every non-constant cluster when
     `2 ≤ k` and `1 / 2 ≤ scale` (`cluster_length_lt`). Under an external `meanEst`,
     `Papers.arxiv_2605_14419.meanEst_zero_progress_counterexample` shows that when `μEst` lies
     sufficiently far above `zMax id c` (as occurs on bucket `0` of `[0, 1, ..., m - 1, R]` for
     large outlier `R`), every element of `c` re-maps to bucket `0` with zero shrinkage.
   The main recursive sorting definition (`zSortRec` / `zSortDefault`) therefore formalizes the
   exact-mean recursive algorithm, which unconditionally terminates, sorts, and preserves stability
   (`zSortDefault_correct_and_stable`).

3. **Worst-case complexity and General Proof (`main.tex:262–273`, `arXiv:2605.14419`)**:
   In Section 3.1.1 (`main.tex:268`), the proof starts from a skewed level-1 partition of size
   $n - O(1)$ and then asserts without justification that level 2 splits into parts of size at
   most $n / \sqrt{n} = \sqrt{n}$. On a geometric sequence `[1, B, B^2, ..., B^(n - 1)]` (or its
   non-monotone permutation `nonMonotoneGeomList B n = [B, 1, B^2, ..., B^(n - 1)]`), the single
   largest entry dominates the standard deviation at every recursive call, forcing all remaining
   `m - 1` entries into bucket `0` (`cluster_geomList_split`). Consequently, exact-mean zSort
   incurs recursion depth `n - threshold` (`zSortDepth_geomList`) and quadratic partition-pass
   work `(n - threshold) * (n + threshold + 1) / 2` (`zSortWork_geomList`), refuting $d \le 3$,
   level-2 size $\le \sqrt{n}$, $T(n) = \Theta(n)$, and the general-$n^\beta$ $O(1 / \beta)$
   claim. By contrast, under balanced splitting—and concretely on uniform integer grids
   `uniformGrid 0 n` for all `n ≥ 100`—the paper's Best-Case bounds hold rigorously
   (`best_case_sqrt_depth_and_cost`, `balanced_beta_depth_iff`, `zSortDefault_uniformGrid_best_case`).

## Module Structure

- [Papers/arxiv_2605_14419.lean](Papers/arxiv_2605_14419/): umbrella re-export module.
- [Papers/arxiv_2605_14419/ZScore.lean](Papers/arxiv_2605_14419/ZScore.lean): empirical mean, min/max, variance, standard
  deviation, z-score standardization, shifted mapping `zMap`, Popoviciu bound, `meanEst`
  identities, and Equation (1) sign counterexample.
- [Papers/arxiv_2605_14419/Partition.lean](Papers/arxiv_2605_14419/Partition.lean): clusters `C_j`, ordering invariant
  `max(C_j) < min(C_{j+1})`, Algorithm 1 histogram/prefix-sum/scatter bridge via
  `Cslib.Algorithms.CountingSort.position`, stability (`IsStable`, `Tuple.sort`), permutation
  invariance, and strict cluster shrinkage.
- [Papers/arxiv_2605_14419/Algorithm.lean](Papers/arxiv_2605_14419/Algorithm.lean): recursive exact-mean `zSortRec` and
  `zSortDefault`, correctness, stability, permutation invariance of depth/work, `Cslib`
  comparison-sort lower bound recall, and `meanEst` heuristic counterexamples.
- [Papers/arxiv_2605_14419/Complexity.lean](Papers/arxiv_2605_14419/Complexity.lean): balanced Best-Case recurrence and
  uniform-grid `zSortDefault` realization (`depth ≤ 2`, `work ≤ 2 n`), all six worst-case
  and general-$\beta$ refutations, and the standing-hypothesis non-vacuity witness.

## Main Results

| Source item (`main.tex`) | Lean declaration(s) | Status |
| :--- | :--- | :--- |
| Comparison-sort $\Omega(n \log n)$ bound (`main.tex:60, 73, 79`) | `comparison_sort_lower_bound` | Recalled from `Cslib` |
| Z-score centering, unit variance & order (`main.tex:120–126`) | `zMean_zScore_eq_zero`, `zVar_zScore_eq_one`, `zScore_le_iff` | Proved |
| Shifted mapping $h$ & Eq. (1) sign note (`main.tex:126–136, 190`) | `zMap_eq_sub_zMin_div_zStd_mul`, `zMap_nonneg_of_mem`, `zMapLiteral_neg_counterexample` | Proved (+ sign note) |
| Cluster partition & $\max(C_j) < \min(C_{j+1})$ (`main.tex:113–118, 138–143`) | `cluster_disjoint`, `exists_mem_cluster`, `zMax_cluster_lt_zMin_cluster_succ` | Proved |
| Early termination `min == mean` (`main.tex:153–154, 179–181`) | `zMin_eq_zMean_iff_all_eq`, `zMin_eq_zMean_iff_zStd_eq_zero` | Proved |
| Histogram, offsets & stable scatter (`main.tex:194–210`) | `bucketCount_eq_cluster_length`, `bucketOffset_eq_sum_bucketCount`, `ofFn_clustersArr_eq_scatterPass`, `scatterPerm_eq_tuple_sort_bucket` | Proved via `CslibFrontier` |
| Exact-mean zSort correctness, stability & permutation invariance (`main.tex:152–232`) | `cluster_length_lt`, `zSortRec_perm`, `zSortRec_sorted`, `zSortRec_stable`, `zSortTuplePerm_eq_tuple_sort`, `zSortDefault_correct_and_stable`, `zSortDefault_metrics_perm` | Proved |
| Midpoint `meanEst` identity & heuristic notes (`main.tex:179, 219, 234–242`) | `zMap_meanEst`, `meanEst_eq_midpoint`, `meanEst_early_exit_unsorted_counterexample`, `meanEst_zero_progress_counterexample` | Proved (+ heuristic notes) |
| Best-Case recurrence & balanced $n^\beta$ (`main.tex:274–281`) | `balancedRecurrence_pow`, `best_case_sqrt_depth_and_cost`, `balanced_beta_depth_iff`, `zSortDefault_uniformGrid_best_case` | Proved |
| Worst-Case $d \le 3$, level-2 $\le \sqrt{n}$, $T(n) \le 3 c n$ (`main.tex:262–269`) | `refute_worst_case_depth_le_three`, `refute_worst_case_level2_sqrt_bound`, `refute_worst_case_constant_depth`, `refute_worst_case_linear_work`, `refute_skewed_recurrence_linear_bound` | Refuted |
| General Proof $k = n^\beta$, $j = O(1/\beta)$ (`main.tex:270–273`) | `refute_general_beta_bound` | Refuted |
| Standing-hypothesis non-vacuity | `nonvacuity_standing_hypotheses` | Proved |

## Upstream Declarations Reused

- **`CslibFrontier.Algorithms.Sorting.Counting`**: `Cslib.Algorithms.CountingSort.position`,
  `count_lt_succ`, `sum_count_eq_count_lt`, `position_lt`, `position_lt_same`, `position_lt_key`,
  and `position_bijective` (directly modeling Algorithm 1's histogram, prefix-sum offsets, and
  stable scatter pass).
- **`Cslib.Algorithms.Lean.Query.Sort.LowerBound`**: `Cslib.Query.IsSort.lowerBound_infinite`
  (classical comparison-sort lower bound referenced in Sections 1 and 2).
- **`Mathlib`**: `Tuple.sort`, `Tuple.eq_sort_iff`, `Tuple.isStable_iff`
  (`Mathlib.Data.Fin.Tuple.Sort`); `IsStable` (`Mathlib.Order.Monotone.Defs`);
  `List.insertionSort`, `List.perm_insertionSort`, `List.pairwise_insertionSort`,
  `List.sublist_insertionSort` (`Mathlib.Data.List.Sort`); `Real.sqrt`, `Real.log`, `Real.rpow`,
  `Nat.floor`, `Int.floor`.
