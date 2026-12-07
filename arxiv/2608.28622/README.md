# PUFFER: Incremental Fuzzy Deduplication for Continuously Evolving Corpora (`arXiv:2608.28622v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of the mathematical definitions, operational semantics,
complexity derivations, and optimal-fanout analysis in Xiao Yang, Erik Edward Aldape, and
Beren Millidge, *PUFFER: Incremental Fuzzy Deduplication for Continuously Evolving Corpora*
(`arXiv:2608.28622v1`, 2026).

## Source & Attribution

- **Title**: *PUFFER: Incremental Fuzzy Deduplication for Continuously Evolving Corpora*
- **Author(s)**: Xiao Yang, Erik Edward Aldape, Beren Millidge
- **Copyright**: Copyright © 2026 Xiao Yang, Erik Edward Aldape, Beren Millidge (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2608.28622v1 (`arXiv:2608.28622v1`, 2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all mathematical statements and derivations in `arXiv:2608.28622v1` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **MinHash-LSH rule and fixed-width hash collision residual** (Section 2, `sec:methods`, lines 354–388).
2. **PUFFER segmented index operations and lifecycle invariants** (Section 2, `sec:methods`, Fig. 1 / Algorithm 1, lines 311–340 and 393–511): exact binary-search membership and query complexity, sorted merge/deduplication, within-dataset and historical screening equivalence, decision-preserving compaction, counterfactual dataset-scoped withdrawal, and crash-retry determinism/idempotence.
3. **Complexity derivations for `T`-fanout tiered compaction** (Abstract line 165, Section 3 lines 610 and 659, and Appendix B, `app:complexity`, lines 913–982): `T ^ ℓ` segment weights, `L ≤ log_T K`, rest live-segment count `S ≤ (T - 1)(L + 1) + P = O(log_T K)`, exact base-`T` digit counter characterization at rest, commit/compaction/withdrawal/cumulative `O(N log₂ N log_T K)` bounds, and `Θ(K N)` repeated snapshot rebuilding comparison.
4. **Optimal fanout modeling, exact digit sums, and Lambert optimization** (Section 3 Eq. (1), lines 665–669, and Appendix E, `app:lambert`, lines 1112–1399): exact base-`T` counter objective (`eq:exact-objective`), exact per-level digit totals (`eq:digit-sum-exact`), exact cumulative novel and rewrite sums (`eq:novel-finite-exact`, `eq:rewrite-digit-exact`), smooth equidistribution and Stirling asymptotics, duplicate early-stopping fixed point `Ē = (T + 3)/4`, exact algebraic assembly of `𝒞_smooth(T)` (`eq:csmooth`), unique global optimality and monotonicity of `T_Lambert = exp(1 + W₀((ρ - 1) / e))`, full scalar and Mező–Baricz generalized-Lambert stationary equations (`eq:scalar`), and rigorous verification of the paper's numerical operating point (`G = (141, 141, 111, 31)`, `Σ_0 = 519`, `Σ_1 = 456`, `B_95̄ ≈ 29.24`, `ρ ≈ 2.279`, `T_Lambert ≈ 3.80`, `T_gen ≈ 3.49`).

Empirical systems benchmarks and wall-clock/memory/Parquet throughput experiments (Section 3 figures/table and Appendices C–D) are experimental measurements rather than mathematical theorems and are outside the scope of formal proof.

## Upstream Libraries Reused

- **`CslibFrontier.Probability.LocalitySensitiveHash.MinHash` & `CslibFrontier.Probability.LocalitySensitiveHash`**: Jaccard similarity (`Cslib.Probability.jaccard`), MinHash (`Cslib.Probability.minHash`), Broder's theorem (`collisionProb_minHash`), and the MinHash-LSH banding S-curve (`orCollisionProb_andHash_minHash`, `sCurve`).
- **`CslibFrontier.Probability.HashFamily` & `CslibFrontier.Probability.PMF.Uniform`**: universal hash families (`Cslib.Probability.IsUniversalHash`) for the fixed-width band-key collision union bound.
- **`CslibFrontier.Algorithms.Lean.Query.BinarySearch`**: bisection (`Cslib.Algorithms.Lean.lowerBound`, `lowerBound_spec`) and query-complexity instrumented binary search (`Cslib.Query.lowerBoundQ`, `countQueries_lowerBoundQ_le`).
- **`Cslib.Algorithms.Lean.MergeSort.MergeSort`**: verified merge and merge-sort algorithms with comparison complexity bounds (`Cslib.Algorithms.Lean.TimeM.merge`, `mergeSort`, `merge_time`, `mergeSort_time`).
- **`Mathlib`**: `Nat.digits`, `Nat.log`, `Nat.clog`, `Real.logb`, `Real.Gamma`, `Stirling.stirlingSeq`, `Asymptotics.IsBigO`, mean value / monotonicity calculus, and intermediate value theorems.

## Module Overview

| Module | Source section(s) | Main formalization content |
| :--- | :--- | :--- |
| `Papers.arxiv_2608_28622.MinHashLSH` | Section 2 (`sec:methods`, L354–388) | Jaccard similarity, MinHash-LSH S-curve `1 - (1 - J^R)^B`, universal-hash union bound `B U / 2^w`, 64-/128-bit estimates |
| `Papers.arxiv_2608_28622.IndexSemantics` | Section 2 (Fig. 1 / Alg. 1, L311–511) | `SortedSegment`, `BandIndex`, exact binary search, sorted merge, `withinDedup`, `screenedDataset`, `commitBand`, `CompactStep`, `withdrawBand`, retry idempotence |
| `Papers.arxiv_2608_28622.Complexity` | Abstract, Sec. 3, Appendix B (`app:complexity`, L913–982) | `TierReachable`, `T^ℓ` weight invariant, `O(log_T K)` segment bound, base-`T` rest counter, commit/compaction/withdrawal/cumulative bounds, `Θ(K N)` snapshot cost |
| `Papers.arxiv_2608_28622.DigitSums` | Appendix E (`app:lambert`, L1130–1285, L1376–1378) | Base-`T` counter objective, Fubini duplicate-cost identity, closed-form `G_ℓ`, `Σ_0`, `Σ_1`, `Ψ_K(T)`, equidistribution & Stirling asymptotics, `Ē = (T + 3)/4` |
| `Papers.arxiv_2608_28622.LambertOpt` | Sec. 3 Eq. (1) & Appendix E (L665–669, L1285–1399) | Principal Lambert `W₀`, `𝒞_smooth(T)`, unique global optimality & monotonicity of `T_Lambert`, `eq:scalar`, generalized-Lambert reduction, operating-point bounds |

## Correspondence with Source Paper

| Source claim (`arXiv:2608.28622v1`) | Lean declaration(s) in `Papers.arxiv_2608_28622` |
| :--- | :--- |
| Jaccard similarity `J(A, B) = \|A ∩ B\| / \|A ∪ B\|` (L358) | `jaccard`, `jaccard_eq_div` |
| MinHash-LSH collision probability `P_LSH(J) = 1 - (1 - J^R)^B` (L363–386) | `minHash`, `lshCollisionProb`, `minHash_collisionProb`, `minHash_lsh_collisionProb` |
| Fixed-width hash collision union bound `≤ B U / 2^w` & 64-/128-bit numbers (L377–382) | `bandHashCollisionProb_ennreal_le`, `bandHashCollisionProb_le`, `hashCollisionResidual_64_1e9`, `hashCollisionResidual_64_1e12`, `hashCollisionResidual_128_eq_div_64` |
| Exact binary-search membership & `O(log n)` comparisons (L421–429, L940) | `binarySearchMem_eq_true_iff`, `binarySearchQ_eval`, `binarySearchQ_countQueries_le` |
| Within-dataset & historical screening `D'_k`, `D''_k` (Alg. 1 L316–320, L410–432) | `withinDedup`, `withinDedup_bandKey_inj`, `historicalQuery_eq_true_iff`, `screenedDataset_eq_sdiff_union` |
| Sorted commit `U_{k,b}`, lineage invariant, and `T`-way merge (L434–479) | `pairwise_lt_sortUniqueKeys`, `mem_sortUniqueKeys`, `pairwise_lt_mergeManySortedUnique`, `mem_mergeManySortedUnique`, `WellFormedBand.commitBand` |
| Compaction preserves membership decisions (L479–481) | `CompactStep.preserves_bandKeyUnion`, `CompactStep.preserves_bandQueryExcluding`, `CompactStep.preserves_wellFormed` |
| Dataset-scoped withdrawal & uncompacted metadata-only fast path (L447–455, L485–497) | `WellFormedBand.withdrawBand`, `withdrawBand_keyUnion_eq`, `withdrawBand_no_victim_exclusive_keys`, `withdrawBand_uncompacted_local` |
| Deterministic crash-retry idempotence (L499–511) | `retry_bandQueryExcluding_eq`, `retry_commitBand_idempotent` |
| Level-`ℓ` segment holds `T^ℓ` arrivals; `L ≤ log_T K` (L924–927) | `TierReachable.weight_eq_pow`, `TierReachable.level_le_natLog`, `TierReachable.level_le_logb` |
| Rest live-segment count `S ≤ (T - 1)(L + 1) + P = O(log_T K)` & base-`T` counter (L928–935, L1137) | `TierReachable.liveSegmentCount_le`, `TierReachable.liveSegmentCount_le_real`, `liveSegmentBound_isBigO`, `TierReachable.unprotectedLevelCount_eq_digit` |
| Commit cost `∑ m_k log₂ m_k ≤ N log₂ m_max ≤ N log₂ N` (L946–950) | `commitCost_sum_log_le`, `commitCost_mergeSort_le` |
| Compaction writes `≤ N log_T K` & withdrawal merge `≤ N clog₂ K` (L952–967) | `compactionWrites_le`, `balancedMerge`, `balancedMerge_time_le` |
| Cumulative cost `O(N log₂ N log_T K)` vs. `Θ(K N)` snapshot rebuild (L165, L969–981) | `cumulativeCostBound_isBigO`, `two_mul_snapshotRebuildCost`, `snapshotRebuildCost_bounds` |
| Exact base-`T` counter model & duplicate expected prefix cost (L1136–1181) | `liveSegmentSizes_pairwise_ge`, `length_liveSegmentSizes`, `sum_liveSegmentSizes_eq`, `dupScreenCostOfList_eq_expected_prefix`, `exactObjective` |
| Exact novel counter formula, `G_ℓ` (`eq:digit-sum-exact`), `Σ_0`, `Σ_1` (`eq:novel-finite-exact`), `Ψ_K(T)` (`eq:rewrite-digit-exact`) (L1194–1233) | `novelScreenCost_eq_counter`, `two_mul_perLevelDigitTotal`, `perLevelDigitTotal_eq`, `cumNovelCost_eq_sigma`, `rewriteCount_eq_digitSum` |
| Smooth asymptotics of `Σ_0`, `Σ_1`, `Ψ_K(T)` (L1240–1244) | `sigma0_asymptotic`, `sigma1_asymptotic`, `rewriteCount_asymptotic` |
| Duplicate fixed point `Ē = (T + 3)/4` & Gamma/Stirling formula for `B_M̄` (L1269–1283) | `dupProbe_fixedPoint`, `dupProbe_avg_occupancy`, `avgLogSize_eq_gamma`, `avgLogSize_asymptotic` |
| Smooth cost `𝒞_smooth(T)` (`eq:csmooth`) & novel-bracket split/ratio (L1286–1322) | `smoothCost_eq_sum_components`, `novelBracket_split`, `novelBracket_remainder_ratio` |
| Coarse optimum `T_Lambert = exp(1 + W₀((ρ - 1)/e))`, uniqueness & monotonicity (Sec. 3 Eq. (1), L665–668, L1328–1342) | `lambertW0_mul_exp`, `lambertRho_eq_div`, `hasDerivAt_coarseCost`, `lambertFanout_stationary_iff`, `lambertFanout_isUniqueGlobalMin`, `lambertFanout_strictMonoOn_rho`, `lambertFanout_strictMono_costRatio`, `lambertFanout_strictAnti_novelKeys` |
| Full scalar stationary equation (`eq:scalar`), `λ = 0` Lambert form, & `λ ≠ 0` Mező–Baricz generalized Lambert form (L1344–1368) | `hasDerivAt_smoothCost`, `deriv_smoothCost_eq_zero_iff_scalar`, `scalar_iff_lambert_of_lambda_eq_zero`, `scalar_iff_genLambert_of_lambda_ne_zero` |
| Numerical operating point (`K = 96`, `T = 4`, `G_ℓ`, `Σ_0`, `Σ_1`, `B_95̄`, `ρ`, `T_Lambert`, `T_gen`) (L1370–1378) | `operatingPoint_digitSums`, `operatingPoint_rho_and_lambert_bounds`, `operatingPoint_genLambert_root_bounds` |
