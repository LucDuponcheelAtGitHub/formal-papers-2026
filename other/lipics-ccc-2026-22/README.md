# Multilinear Algebraic Branching Programs and the Min-Partition Rank Method

> This formalization is of the published version of the paper (DOI `10.4230/LIPIcs.CCC.2026.22`) — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then, e.g. in a subsequent revision or extended publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of *Multilinear Algebraic Branching Programs and the Min-Partition Rank Method* by Théo Borém Fabris, Nutan Limaye, Srikanth Srinivasan, and Amir Yehudayoff (LIPIcs CCC 2026, `doi:10.4230/LIPIcs.CCC.2026.22`).

Every theorem, lemma, observation, and corollary of the paper—including Raz's $n^{\Omega(\ln n)}$ multilinear formula lower bound (Theorem 1), the Alon–Kumar–Volk unbalancing lower bound (Observation 13), the Csáki–Erdős–Révész bridge-excursion bound (repaired Lemma 17), the gluing upper bound (Theorem 18), the random-walk discrete Fréchet distance bound (Lemma 22 and Theorem 23 / Theorem 8), the two-way equivalence between full-rank multilinear ABPs and balanced-chain set systems (Theorems 3, 24–26, 28), the superpolynomial mlABP vs. multilinear formula separation (Corollary 27), the $2^{\Omega(n^{1/5})}$ lower bound for sums of interval mlABPs (Theorem 29 / Corollary 9), and the Section 5.5 set-multilinear characterizations and lower bounds—is proved without `sorry` strictly under standard Lean axioms.

## Source & Attribution

- **Title**: *Multilinear Algebraic Branching Programs and the Min-Partition Rank Method*
- **Author(s)**: Théo Borém Fabris, Nutan Limaye, Srikanth Srinivasan, Amir Yehudayoff
- **Copyright**: Copyright © Théo Borém Fabris, Nutan Limaye, Srikanth Srinivasan, and Amir Yehudayoff (retained under CC BY 4.0).
- **Source**: `lipics-ccc-2026-22`; DOI: https://doi.org/10.4230/LIPIcs.CCC.2026.22; LIPIcs CCC 2026
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Notes

Two boundary-case formulations in the source manuscript (`paper.md`) require slight sharpening when stated universally with explicit quantifiers; in both cases the formalization includes a compiling disproof of the literal boundary statement together with a sharp repaired theorem from which all downstream results follow unchanged. We also record the exact manuscript hypotheses on ABP size:

1. **Observation 13 (boundary condition in Alon–Kumar–Volk unbalancing, `paper.md`)**: The manuscript cites Alon–Kumar–Volk for families of sets $S$ of size $2k \le |S| \le n - 2k$ guaranteeing $|f(S)| \le 2k$. At the literal boundary $|S| = 2k$, a single set $S$ ($m = 1$) already satisfies $|f(S)| \le |S| = 2k$ for every partition $f$ (`Papers.lipics_ccc_2026_22.observation13_boundary_counterexample`), refuting the universal lower bound $m \ge c n / k$ on $2k \le |S_i| \le n - 2k$ (`Papers.lipics_ccc_2026_22.observation13_literal_false`). Restricting to interior sizes $l \in [\lfloor 19n/40 \rfloor, \lfloor 21n/40 \rfloor]$ yields the Alon–Kumar–Volk lower bound $m \ge n / (20000 (k + 1))$ (`Papers.lipics_ccc_2026_22.alon_kumar_volk_unbalancing`), and summing over all such layers establishes Observation 13's $\Omega(n^2 / (k + 1))$ lower bound on $k$-balanced-chain set systems for $k \le n / 5$ (`Papers.lipics_ccc_2026_22.observation13_balanced_chain_lower_bound`).
2. **Lemma 17 (literal equality at large $a$ in the bridge-excursion bound, `paper.md`)**: The manuscript states the two-sided asymptotic identity $\mathbb{P}_B[\lambda(B) \le 2a] = C(n, a) \min\{(n + 1)^{-1/2}, a^{-1/2}\} \exp(-\beta n / a)$ with universal constants $0 < C_1 \le C(n, a) \le C_2$ and $\beta > 0$ for all $a \ge n^{2/3}$. At $a = n \ge n^{2/3}$ with $n = \lceil C_2^2 \rceil + 1$, every bridge of length $2n$ satisfies $\lambda(B) \le 2n$, so $\mathbb{P}_B[\lambda(B) \le 2n] = 1$, whereas the right-hand side is at most $C_2 (n + 1)^{-1/2} < 1$, as verified in `Papers.lipics_ccc_2026_22.lemma17_literal_false` (and `Papers.lipics_ccc_2026_22.lemma17_literal_interior_false` shows the claimed equality also fails for sufficiently large $n \ge N_0$ at the interior point $a = n / 2$). Dropping the false upper bound and the polynomial prefactor (which only strengthens the lower bound) yields the uniform lower bound $c \exp(-\beta n / a) \le \mathbb{P}_B[\lambda(B) \le 2a]$ for universal constants $c, \beta > 0$ and all $n \ge 1$, $a \ge 1$ (`Papers.lipics_ccc_2026_22.lemma17_repaired_lower_bound` and the real-parameter corollary `Papers.lipics_ccc_2026_22.lemma17_repaired_lower_bound_real`), sufficing without loss for `Papers.lipics_ccc_2026_22.lemma19_gluing` and `Papers.lipics_ccc_2026_22.theorem18_balanced_chain_upper_bound`.
3. **ABP size assumption $s \ge n$ in Theorems 3 and 28 vs. Section 5.5 (`paper.md`)**: Both Theorem 3 and Theorem 28 in the source manuscript explicitly assume $s \ge n$ (`Fintype.card X ≤ A.size`), which is faithfully preserved in `Papers.lipics_ccc_2026_22.theorem28_balanced_chain_from_mlabp` and `Papers.lipics_ccc_2026_22.theorem3_mlabp_balanced_chain_equivalence`. In Section 5.5, where no $s \ge n$ hypothesis is stated for set-multilinear extraction, both `Papers.lipics_ccc_2026_22.theorem_smabp_to_balanced_chain` and `Papers.lipics_ccc_2026_22.theorem_set_multilinear_tight_char` hold for arbitrary set-multilinear ABP size $s \ge 1$ without requiring $s \ge n$.

## Module Structure and Main Results

| Source Item | Lean Declaration (`Papers.lipics_ccc_2026_22.*`) | Module |
| :--- | :--- | :--- |
| Balanced partitions, chains, intervals, walks, Fréchet distance, $M_f(P)$, full rank | `IsBalanced`, `IsBalancedChain`, `IsAvgBalancedChain`, `intervalSetSystem`, `walk`, `longestExcursion`, `frechetDist`, `coeffMatrix`, `rank_coeffMatrix_mul_le_of_isBalanced`, `IsFullRank`, `IsAlmostFullRank` | `Defs.lean` |
| Syntactically multilinear formulas, mlABPs, interval mlABPs, $\Sigma_\pi\text{mlABP}$, set-multilinear ABPs | `ArithFormula`, `MlABP`, `MlABP.evalFromTo_eq_sum_first_bad_edge`, `MlABP.evalFromTo_eq_sum_first_bad_vertex`, `IntervalMlABP`, `SumIntervalMlABP`, `smCoeffMatrix`, `IsSMFullRank`, `SetMultilinearABP` | `ABPDefs.lean` |
| Definition 11, Section 1 example, Theorem 12, Lemma 14, Lemma 15 | `card_intervalSetSystem_le_sum_choose`, `card_intervalSetSystem_le_pow`, `intervalSetSystem_worst_case_partition`, `theorem12_interval_chainBalance`, `lemma14_worst_case_to_avg_case`, `lemma15_reduce_balance_to_one` | `BalancedChain.lean` |
| Observation 13 (Alon–Kumar–Volk unbalancing & $\Omega(n^2 / k)$ lower bound) | `observation13_boundary_counterexample`, `observation13_literal_false`, `alon_kumar_volk_unbalancing`, `observation13_balanced_chain_lower_bound` | `Unbalancing.lean` |
| Lemma 17 (Csáki–Erdős–Révész bridge excursion lower bound) | `lemma17_literal_false`, `lemma17_literal_interior_false`, `lemma17_repaired_lower_bound`, `lemma17_repaired_lower_bound_real` | `BridgeExcursion.lean` |
| Lemma 19 (gluing) & Theorem 18 ($n^{O(\ln n / \ln\ln n)}$ upper bound) | `lemma19_gluing`, `theorem18_balanced_chain_upper_bound` | `UpperBound.lean` |
| Theorem 1 (Raz's $n^{\Omega(\ln n)}$ multilinear formula lower bound) | `theorem1_raz_multilinear_formula_lower_bound` | `RazLowerBound.lean` |
| Random-walk moments, exponential potential, Fréchet reduction, Hoeffding blocks | `walkProb_block_large_ge`, `walkProb_reachesTargets_le`, `reachesTargets_of_frechetDist_lt`, `walkProb_few_good_blocks_le` | `WalkMoments.lean` |
| Lemma 21, Lemma 22, Theorem 23 (Theorem 8) | `lemma21_discrepancy_le_frechet`, `lemma22_frechet_random_walks`, `theorem23_intervals_not_avg_balanced` | `FrechetLowerBound.lean` |
| Theorems 24, 25, 26 & Corollary 27 | `theorem24_full_rank_mlabp_from_one_balanced`, `theorem25_full_rank_mlabp_from_l_balanced`, `theorem26_full_rank_mlabp_infinite_field`, `corollary27_mlabp_formula_separation` | `ABPUpperBound.lean` |
| Theorem 28, Theorem 3, Theorem 29 (Corollary 9) | `theorem28_balanced_chain_from_mlabp`, `theorem3_mlabp_balanced_chain_equivalence`, `theorem29_sum_interval_mlabp_lower_bound` | `ABPLowerBound.lean` |
| Section 5.5 set-multilinear Kronecker bound, $\log_N$ extraction, $\Sigma_\pi$ lower bound | `rank_smCoeffMatrix_mul_le_of_isBalanced`, `theorem_smabp_to_balanced_chain`, `theorem_sum_interval_smabp_lower_bound` | `SetMultilinear.lean` |
| Section 5.5 set-multilinear construction, $N = n^{\Theta(1)}$ equivalence, non-vacuity witnesses | `theorem_balanced_chain_to_smabp`, `theorem_set_multilinear_tight_char`, `nonvacuity_fullRank_mlabp_and_formula`, `nonvacuity_setMultilinear_fullRank` | `SetMultilinearUpper.lean` |

## Upstream Libraries Reused

This formalization builds on `Mathlib` and `CslibFrontier`, including:
- `Mathlib.Combinatorics.Nullstellensatz` (`MvPolynomial.combinatorial_nullstellensatz_exists_eval_ne_zero`)
- `CslibFrontier.Foundations.Combinatorics.LovaszSteinCover` (`Cslib.exists_cover_card_le_of_mul_le_card_hit`)
- `CslibFrontier.Foundations.Combinatorics.CentralBinomial` (`Cslib.choose_half_sq_mul_le`)
- `CslibFrontier.Foundations.Combinatorics.Hypergeometric` (`Cslib.sum_card_inter_sub_sq_le`)
- `CslibFrontier.Foundations.Combinatorics.BinomialTail` (`Cslib.one_sub_mul_exp_add_mul_exp_le`, `Cslib.sum_filter_le_mul_sub_choose_mul_pow_le`)
- `CslibFrontier.Foundations.Combinatorics.LittlewoodOfford` (`Cslib.Combinatorics.LittlewoodOfford.choose_half_le_two_pow_div_sqrt`)
- `CslibFrontier.Foundations.LinearAlgebra.Matrix.Kronecker` & `CslibFrontier.Foundations.LinearAlgebra.Matrix.Rank`
- `CslibFrontier.Foundations.Data.MvPolynomial.SchwartzZippel` (`MvPolynomial.exists_eval_ne_zero_of_totalDegree_lt_card`)
