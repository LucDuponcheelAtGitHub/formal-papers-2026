# Computational Complexity of the Interval Ordering Problem (`arXiv:2604.24237`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Computational Complexity of the Interval Ordering Problem* by Simeon Pawlowski and Vincent Froese (`arXiv:2604.24237`, 2026). Every definition, algorithm, lemma, theorem, and corollary in the compiled source (`main.tex`) is formalized unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) in `namespace Papers.arxiv_2604_24237`.

## Source & Attribution

- **Title**: *Computational Complexity of the Interval Ordering Problem*
- **Author(s)**: Simeon Pawlowski, Vincent Froese
- **Copyright**: Copyright © 2026 Simeon Pawlowski and Vincent Froese
- **Source**: https://arxiv.org/abs/2604.24237 (`arXiv:2604.24237`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

Given a finite set $\mathcal{I}$ of half-open real intervals $[s, e)$ and an arbitrary cost function $f : \mathbb{R} \to \mathbb{R}$, the *$f$-Interval Ordering* problem ($f$-IO) asks for an ordering $\sigma$ of $\mathcal{I}$ minimizing
$$\sum_{i=1}^{n} f\!\left(\left|I_{\sigma(i)} \setminus \bigcup_{j < i} I_{\sigma(j)}\right|\right),$$
where $|S|$ denotes the total length of a finite union of half-open intervals.

This formalization covers all results of the paper:

- **Section 3 (General Cost Functions):** Recursive decomposition of optimal costs (Lemma 1), the dynamic programming algorithm `algComputeOptM` (Algorithm 1, Lemma 2), $O(n^3)$ covered-interval preprocessing (Lemma 3), $O(n^2 \cdot 2^n)$ exposed-part enumeration (Lemma 4), and the $O(n^3 \cdot 2^n)$ general solver (Theorem 1).
- **Section 4 (Polynomial-Time Solvable Cases):**
  - *Shifted-subadditive costs* ($f - f(0)$ subadditive): existence of interval-exposed optimal orderings (Lemma 5), $O(n^3)$ enumeration of the $O(n^2)$ single-interval exposed parts (Lemma 6), $O(n^5)$ solver for interval-exposed optima (Theorem 2) and shifted-subadditive costs (Corollary 1).
  - *Shifted-superadditive costs* ($f - f(0)$ superadditive, e.g. $f(x) = 2^x$): existence of optimal orderings placing no interval before a proper subinterval (Lemma 7), $O(n^3)$ enumeration of the $O(n^2)$ resulting exposed parts (Lemma 8), and $O(n^5)$ solver (Theorem 3).
  - *Pairwise intersecting or touching intervals*: $O(n^6)$ exact solver for arbitrary $f : \mathbb{R} \to \mathbb{R}$ whenever every covered area is a single interval (Theorem 4).
- **Section 5 (Hardness Results):**
  - *Exponential oracle query lower bound*: explicit $n$-interval family with $\ge 2^{n-1}$ avoidable exposed-part lengths (Lemma 9) and $\ge 2^{n-1}$ worst-case query lower bound formalized via `Cslib.FreeM` and `Cslib.Query.LowerBound` (Theorem 5).
  - *NP-hardness via Partition*: polynomial-time many-one reduction from `Partition` (Problem 2, reusing `CslibFrontier.Computability.Complexity.Problems.Partition` and `PolyTime`) for general 3-piece linear-slope cost functions (Theorem 6), continuous strictly increasing/decreasing 3-piece costs (Corollary 2), and subadditive/superadditive cost functions (Corollary 3).
- **Section 6 (Parameterized Complexity):**
  - *Maximum component count $\alpha_{\mathcal{I}}$*: $|\mathcal{E}_{\mathcal{I}}| \le (2n^2)^{\alpha_{\mathcal{I}}}$ and XP solver running in $O((2n + 2)^{2\alpha_{\mathcal{I}} + 4})$ time (Theorem 7).
  - *Maximum proper subinterval count $s_{\mathcal{I}}$*: $|\mathcal{E}_{\mathcal{I}}| \le 2n^2 \cdot 2^{s_{\mathcal{I}}}$ and FPT solver running in $O((n + 1)^5 \cdot 2^{s_{\mathcal{I}}})$ time, specializing to $O((n + 1)^5)$ on agreeable instances $s_{\mathcal{I}} = 0$ (Theorem 8).

## Formalization Notes

- **Algorithm 1 (`main.tex:625`, `arXiv:2604.24237`, pseudocode `k`-counter initialization):** In the compiled pseudocode of Algorithm 1 (`alg:compute-opt`), the counter $k \leftarrow |\mathcal{I}_C| - 1$ is initialized at `main.tex:625` *before* the `ForEach` $E \in \mathcal{E}_{\mathcal{I}}$ loop (`main.tex:626`), and then decremented inside the inner loop (`main.tex:636`) without being reset between successive candidates $E \in \mathcal{E}_{\mathcal{I}}$. Executing the pseudocode literally allows an earlier candidate $E_1$ to decrement $k$ before a subsequent candidate $E_2$ is evaluated, causing the wrong number of zero-length terms $k \cdot f(0)$ to be added for $E_2$. The accompanying proof of Lemma 2 (`main.tex:654`) explicitly assumes that $k$ equals $|\mathcal{I}_C| - 1 - \sum_l |\mathcal{I}_{C'_l}|$ freshly for each candidate $E$.
  - **Compiling counterexample (standard Lean axioms):** `Papers.arxiv_2604_24237.algComputeOpt_literal_line625_counterexample` in `Algorithm1Correctness.lean` proves that on the 2-interval instance $\mathcal{I} = \{[0, 2), [0, 1)\}$ with $f(0) = 10$, $f(1) = 100$, $f(2) = 0$, the true optimal cost is $\mathrm{opt}(\mathcal{I}) = 10$, whereas evaluating $E_1 = [1, 2)$ before $E_2 = [0, 2)$ with $k$ initialized outside the loop returns $0 \ne 10$.
  - **Repair and full downstream verification:** Resetting $k \leftarrow |\mathcal{I}_C| - 1$ at the start of each `ForEach` $E \in \mathcal{E}_{\mathcal{I}}$ iteration (as implemented in `algEvalCandidateM` inside `algComputeOptM`) matches `main.tex:654`, preserves the $O(|\mathcal{C}_{\mathcal{I}}| \cdot |\mathcal{E}_{\mathcal{I}}| \cdot n)$ running time (`algComputeOptM_time_le`), and yields exactness in Lemma 2 (`algComputeOptM_correct`) and all downstream solvers (Theorems 1–4, 7, and 8).

## Statement-by-Statement Coverage

| Source Claim (`main.tex`) | Lean Declaration(s) (`Papers.arxiv_2604_24237.*`) | Module |
| :--- | :--- | :--- |
| Problem 1 (`pr:f-interval-ordering`, L249) | `RealInterval`, `Ordering`, `exposedPart`, `seqCost`, `optCost`, `IntervalOrderingYes` | `Defs.lean` |
| Lemma 1 (`lem:recursion`, L580) | `optCost_recursion` | `Recursion.lean` |
| Algorithm 1 (`alg:compute-opt`, L621) | `algComputeOptM`, `algComputeOptM_time_le` | `Algorithm1.lean` |
| Lemma 2 (`lem:DP-correct`, L646) | `algComputeOptM_correct`, `algComputeOptM_correct_of_subset` | `Algorithm1Correctness.lean` |
| Lemma 3 (`lem:preproc`, L670) | `preprocCoveredIntervalsM`, `preprocCoveredIntervalsM_time_le`, `preprocCoveredIntervalsM_spec` | `Preproc.lean` |
| Lemma 4 (`lem:compute-exposed`, L688) | `computeExposedPartsM`, `computeExposedPartsM_spec_and_time`, `card_exposedParts_le` | `GeneralAlgorithm.lean` |
| Theorem 1 (`thm:general-time`, L728) | `solveGeneralM`, `solveGeneralM_correct_and_time` | `GeneralAlgorithm.lean` |
| Lemma 5 (`lem:subadd-property`, L754) | `IsIntervalExposed`, `exists_optimal_interval_exposed_of_shiftedSubadditive` | `SubadditiveProperty.lean` |
| Lemma 6 (`lem:interval-exposed-subset`, L875) | `computeIntervalExposedM`, `computeIntervalExposedM_time_le`, `computeIntervalExposedM_spec` | `SubadditiveCase.lean` |
| Theorem 2 (`thm:interval-exposed`, L898) | `solveIntervalExposedM`, `solveIntervalExposedM_correct_and_time` | `SubadditiveCase.lean` |
| Corollary 1 (`cor:subadditive`, L908) | `solveSubadditiveM_correct_and_time` | `SubadditiveCase.lean` |
| Lemma 7 (`lem:sup-add-property`, L923) | `NoIntervalBeforeProperSubinterval`, `shiftedSuperadditive_two_rpow`, `exists_optimal_noIntervalBeforeProperSubinterval_of_shiftedSuperadditive` | `SuperadditiveProperty.lean` |
| Lemma 8 (`lem:sup-add-subset`, L1072) | `card_supAddExposedPartsFinset_le`, `computeSupAddExposedM`, `computeSupAddExposedM_time_le`, `computeSupAddExposedM_spec` | `SuperadditiveProperty.lean`, `SuperadditiveAlgo.lean`, `SuperadditiveCase.lean` |
| Theorem 3 (`thm:superadditive`, L1092) | `solveSuperadditiveM`, `solveSuperadditiveM_correct_and_time` | `SuperadditiveCase.lean` |
| Theorem 4 (`thm:pairwise-intersecting`, L1111) | `solveSingleIntervalCoveredM`, `solveSingleIntervalCoveredM_correct_and_time`, `solvePairwiseIntersectingM_correct_and_time` | `PairwiseIntersecting.lean` |
| Lemma 9 (`lem:lower-bound`, L1147) | `lowerBoundInstance`, `exists_lower_bound_instance` | `LowerBound.lean` |
| Theorem 5 (`thm:lower-bound`, L1165) | `CostOracleQuery`, `oracle_lower_bound`, `oracle_lower_bound_cslib` | `LowerBound.lean` |
| Problem 2 (`pr:partition`, L1194) | `PartitionProblem`, `partitionProblem_npHard` (re-exporting `Cslib.Complexity.Partition`) | `NPHardness.lean` |
| Theorem 6 (`thm:general-reduction`, L1202) | `general_reduction_npHard`, `general_reduction_shift_npHard` | `NPHardness.lean` |
| Corollary 2 (`cor:general-reduction`, L1245) | `hardIncCost_continuous_strictMono_npHard`, `hardDecCost_continuous_strictAnti_npHard` | `NPHardness.lean` |
| Corollary 3 (`cor:sub-superadditive-hardness`, L1261) | `hardSubaddCost_subadditive_npHard`, `hardSuperaddCost_superadditive_npHard` | `NPHardness.lean` |
| Theorem 7 (`thm:parameter-alpha`, L1282) | `alphaParam`, `card_exposedPartsFinset_le_of_alpha`, `computeExposedByAlphaM_spec`, `solveByAlphaM_correct_and_time`, `solveByAlphaM_poly_of_const_alpha` | `ParameterizedAlphaAlgo.lean`, `ParameterizedAlpha.lean` |
| Theorem 8 (`thm:fpt-subintervals`, L1303) | `subintervalParam`, `IsAgreeable`, `subintervalParam_eq_zero_iff_isAgreeable`, `card_exposedPartsFinset_le_of_subintervals`, `computeExposedBySubintervalsM_spec`, `solveBySubintervalsM_correct_and_time`, `solveBySubintervalsM_agreeable_poly` | `ParameterizedSubintervalsAlgo.lean`, `ParameterizedSubintervals.lean` |

## Module Structure

- `Papers/arxiv_2604_24237.lean` — root umbrella module re-exporting all submodules.
- `Defs.lean` — intervals, orderings, exposed parts, costs, interval decompositions, and subadditivity/superadditivity predicates.
- `ElementaryCells.lean` — endpoint grids, elementary cell masks, finiteness of `coveredIntervalsFinset` and `exposedPartsFinset`.
- `Recursion.lean` — Lemma 1 (`optCost_recursion`).
- `Algorithm1.lean`, `Algorithm1Correctness.lean` — Algorithm 1 in `TimeM ℕ`, `O(|C_I|·|E_I|·n)` time bound, Lemma 2, and the `main.tex:625` counterexample.
- `SortingAndCompression.lean`, `Preproc.lean` — weighted `TimeM ℕ` merge sort, `O(n log n)` coordinate compression, run subtraction, and Lemma 3 (`O(n^3)` preprocessing).
- `GeneralAlgorithm.lean` — Lemma 4 (`O(n^2·2^n)` exposed-part enumeration) and Theorem 1 (`O(n^3·2^n)` general solver).
- `SubadditiveProperty.lean`, `SubadditiveCase.lean` — Lemma 5, Lemma 6, Theorem 2, and Corollary 1 (`O(n^5)`).
- `SuperadditiveProperty.lean`, `SuperadditiveAlgo.lean`, `SuperadditiveRealize.lean`, `SuperadditiveCase.lean` — Lemma 7, Lemma 8, and Theorem 3 (`O(n^5)`).
- `PairwiseIntersecting.lean` — Theorem 4 (`O(n^6)`).
- `LowerBound.lean` — Lemma 9 and Theorem 5 (`≥ 2^{n-1}` query lower bound).
- `NPHardness.lean` — Problem 2, Theorem 6, Corollary 2, and Corollary 3.
- `ParameterizedAlphaAlgo.lean`, `ParameterizedAlpha.lean` — Theorem 7 (`O((2n + 2)^{2α_ℐ + 4})` XP solver).
- `ParameterizedSubintervalsAlgo.lean`, `ParameterizedSubintervals.lean` — Theorem 8 (`O((n + 1)^5 · 2^{s_ℐ})` FPT solver and agreeable specialization).
- `Witnesses.lean` — unconditional non-degenerate (`|ℐ| = 3`) joint-hypothesis witnesses for all main theorems.

## Upstream Libraries Used

- **`Mathlib`**: real intervals (`Set.Ico`), finite sets, `Fin` permutations, `Real.rpow`, `Real.sqrt`, continuity, and `Nat.clog`.
- **`Cslib`**: `Cslib.Algorithms.Lean.TimeM` (cost-instrumented running-time monad), `Cslib.Algorithms.Lean.MergeSort.MergeSort` (`TimeM.mergeSort`, `clog2_half_le`, `clog2_floor_half_le`), `Cslib.Foundations.Control.Monad.Free` (`FreeM`), and `Cslib.Algorithms.Lean.Query.Bounds` (`Cslib.Query.LowerBound`).
- **`CslibFrontier`**: `CslibFrontier.Computability.Complexity.PolyTime` (`Cslib.Complexity.NPHard`, `PolyTimeReducible`, `Encoding`), `CslibFrontier.Computability.Complexity.Problems.Partition` (`Cslib.Complexity.Partition`, `Cslib.Complexity.Partition_npHard`).
