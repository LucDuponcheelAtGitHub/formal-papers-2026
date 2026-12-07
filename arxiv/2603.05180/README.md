# CRISP: Correlation-Resilient Indexing via Subspace Partitioning (`arXiv:2603.05180`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Dimitris Dimitropoulos, Achilleas Michalopoulos, Dimitrios
Tsitsigkos, and Nikos Mamoulis, *CRISP: Correlation-Resilient Indexing via Subspace Partitioning*
(`arXiv:2603.05180`, `main.tex`). All formalized definitions,
algorithmic invariants, complexity bounds, and probabilistic retrieval guarantees—including
**Theorem 1 (Conditional Recall Lower Bound)**—are proved unconditionally under standard Lean
axioms.

## Source & Attribution

- **Title**: *CRISP: Correlation-Resilient Indexing via Subspace Partitioning*
- **Author(s)**: Dimitris Dimitropoulos, Achilleas Michalopoulos, Dimitrios Tsitsigkos, Nikos Mamoulis
- **Copyright**: Copyright © 2026 Dimitris Dimitropoulos, Achilleas Michalopoulos, Dimitrios Tsitsigkos, Nikos Mamoulis (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2603.05180 (`arXiv:2603.05180v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Module Layout

Every formalizable mathematical definition, algorithmic invariant, complexity statement, and theorem
in Sections 3--5 of `main.tex` is formalized in
`namespace Papers.arxiv_2603_05180` and exported via `Papers/arxiv_2603_05180.lean`. Empirical
benchmark plots and hardware-throughput experiments in Section 6 are out of scope for formal proof.

| Module | Contents |
| :--- | :--- |
| `Papers/arxiv_2603_05180/Defs.lean` | Core primitives: `ExecutionMode`, `IsNearestNeighbor`, `IsUniqueNearestNeighbor`, `IsTopK`, `rotateVec`, `rotateDataset`, `binaryQuantize`, `bqHammingDist`, `partialSqDist`, `adsamplingThreshold`, `adsamplingPrunes`, `collisionCount`, `stochasticCollisionCount`, `cellWeight`, `candidateSet`, `sampleMean`, `sampleCovariance`, `cevCutoff`, `cumulativeExplainedVariance`, `shouldRotate`. |
| `Papers/arxiv_2603_05180/Preprocessing.lean` | Exact `L²` isometry and nearest-neighbor/top-`k` invariance of orthogonal rotation; positive semidefiniteness and orthogonal conjugation `Rᵀ Σ R` of empirical sample covariance; CEV floor equivalence, `[0, 1]` and `k/D` bounds, isotropic rotation bypass, low-rank rotation trigger, and orthogonal invariance; ADSampling monotonicity and full-dimension safety; BQ Hamming metric bounds. |
| `Papers/arxiv_2603_05180/CSRIndex.lean` | Per-subspace and multi-subspace CSR structures (`SubspaceCSR`, `CrispCSRIndex`), constructive CSR builder (`buildSubspaceCSR`, `buildCrispCSRIndex`) with representation and contiguous-bucket proofs, executable Algorithm 1 (`alg:dual_query`) dual-mode score accumulation (`accumulateScores`), Stage 3 exact `L²` verification (`exactVerifyNearest`), and Section 4.4 space/peak-memory complexity bounds. |
| `Papers/arxiv_2603_05180/ConditionalRecall.lean` | Hoeffding lower-tail inequality, collision-count expectation and variance, **Theorem 1 (Conditional Recall Lower Bound)**, end-to-end rotated CRISP Guaranteed Mode exact-retrieval lower bound, Chebyshev polynomial comparison with asymptotic dominance (`o`), and boundary/sharpness analysis of `τ < M · p*`. |
| `Papers/arxiv_2603_05180/Witnesses.lean` | Unconditional non-degenerate intended-domain joint-hypothesis witnesses (`D = 10`, `N = 4`, `M = 10`, `K = 2`, `p* = 4/5`, `α = 1/2`, `τ = 5`, non-identity orthogonal reflection `R ≠ 1`, isotropic vs. rank-1 correlated empirical covariance matrices). |

## Source-to-Lean Correspondence

| Source Reference (`main.tex`) | Lean Declaration(s) (`Papers.arxiv_2603_05180.*`) |
| :--- | :--- |
| §3 Similarity Search (`main.tex:248-252`) | `IsNearestNeighbor`, `IsUniqueNearestNeighbor`, `IsTopK` |
| §3 Eq. (1) Subspace Collision Count (`main.tex:261-263`) | `collisionCount`, `stochasticCollisionCount`, `stochasticCollisionCount_eq_collisionCount`, `collisionCount_le` |
| §3 Randomized Orthogonal Rotation (`main.tex:275-276`, `321`) | `rotateVec`, `rotateDataset`, `isometry_rotateVec`, `isNearestNeighbor_rotateDataset_iff`, `isTopK_rotateDataset_iff` |
| §3 Binary Quantization (`main.tex:282`) | `binaryQuantize`, `bqHammingDist`, `bqHammingDist_comm`, `bqHammingDist_triangle`, `bqHammingDist_le_dim` |
| §3 Eq. (2) ADSampling (`main.tex:290-294`) | `partialSqDist`, `adsamplingThreshold`, `adsamplingPrunes`, `partialSqDist_mono`, `partialSqDist_full`, `adsamplingPrunes_full_implies_dist_gt` |
| §4.1 Spectral Correlation Check & CEV (`main.tex:312-324`) | `sampleCovariance`, `sampleCovariance_posSemidef`, `sampleCovariance_rotateDataset`, `cevCutoff_eq_floor`, `cumulativeExplainedVariance_nonneg`, `cumulativeExplainedVariance_le_one`, `cevCutoff_div_le_cumulativeExplainedVariance`, `cumulativeExplainedVariance_smul_one`, `not_shouldRotate_isotropic`, `cumulativeExplainedVariance_eq_one_of_rank_le`, `shouldRotate_of_rank_le`, `cumulativeExplainedVariance_conj_orthogonal` |
| §4.2 Cache-Coherent CSR Indexing (`main.tex:412-423`) | `SubspaceCSR`, `SubspaceCSR.Represents`, `buildSubspaceCSR`, `buildSubspaceCSR_represents`, `SubspaceCSR.mem_bucketList_iff`, `SubspaceCSR.bucketList_nodup`, `SubspaceCSR.bucketList_length`, `CrispCSRIndex`, `buildCrispCSRIndex_represents` |
| §4.3 Algorithm 1 (`\label{alg:dual_query}`, `main.tex:336-374`, `451-504`) | `ExecutionMode`, `cellWeight`, `accumulateScores`, `accumulateScores_guaranteed_eq_collisionCount`, `collisionCount_le_accumulateScores_optimized`, `accumulateScores_optimized_le_two_mul`, `candidateSet_guaranteed_subset_optimized`, `exactVerifyNearest`, `guaranteed_exactVerify_of_mem_candidateSet`, `guaranteed_exactVerify_eq_of_unique` |
| §4.4 Complexity Analysis (`main.tex:506-518`) | `crispSpaceUsage`, `inPlacePeakMemory`, `decoupledPeakMemory`, `verificationCost`, `inPlacePeakMemory_le_decoupled`, `crispSpaceUsage_le_linear`, `crispSpaceUsage_isBigO_fixedK` |
| §5 Theorem 1 (`\label{theorem:conditionalrecall}`, `main.tex:524-554`) | `hoeffding_lower_tail_unit`, `integral_stochasticCollisionCount`, `retrieval_failure_prob_le`, `conditional_recall_lower_bound`, `conditional_recall_lower_bound_exp_form`, `crisp_guaranteed_mode_recall_lower_bound`, `crisp_guaranteed_mode_recall_lower_bound_rotated` |
| §5 Chebyshev Comparison & Vacuity (`main.tex:186`, `269`, `559`) | `variance_stochasticCollisionCount`, `chebyshev_failure_prob_le`, `hoeffding_isLittleO_chebyshev`, `hoeffding_eventually_lt_chebyshev`, `recall_bound_eq_zero_at_mean`, `recall_bound_strictly_fails_above_mean` |

## Upstream Library Reuse

- **`Mathlib`**: `EuclideanSpace ℝ (Fin D)` (`Mathlib.Analysis.InnerProductSpace.PiL2`),
  `Matrix.orthogonalGroup` (`Mathlib.LinearAlgebra.UnitaryGroup`),
  `Matrix.PosSemidef` and `Matrix.IsHermitian.eigenvalues₀` (`Mathlib.Analysis.Matrix.PosDef`,
  `Mathlib.Analysis.Matrix.Spectrum`), `hammingDist` (`Mathlib.InformationTheory.Hamming`),
  `ProbabilityTheory.hasSubgaussianMGF_of_mem_Icc` and
  `ProbabilityTheory.HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun`
  (`Mathlib.Probability.Moments.SubGaussian`), `ProbabilityTheory.meas_ge_le_variance_div_sq`
  (`Mathlib.Probability.Moments.Variance`), `ProbabilityTheory.iIndepSet.iIndepFun_indicator`
  (`Mathlib.Probability.Independence.Basic`), and `ProbabilityTheory.bernoulliMeasure`
  (`Mathlib.Probability.Distributions.Bernoulli`).
- **`TauCeti`**: `Matrix.PosSemidef.eigenvalues₀_nonneg`,
  `Matrix.PosSemidef.eigenvalues₀_eq_zero_of_rank_le`, and
  `Matrix.IsHermitian.eigenvalues_apply_equivOfCardEq`
  (`TauCeti.Analysis.Matrix.Eigenvalues.Basic`), plus `TauCeti.orthogonalDiagonalReflection`
  (`TauCeti.LinearAlgebra.Matrix.OrthogonalGroup.Basic`).

## Formalization Notes

- **Rank indexing in Algorithm 1 (`main.tex:348-355`, `461-467`)**: Following Algorithm 1 line 11
  (`rank ← rank + 1` before testing `rank ≤ k_size`) and Figure 3 ("Ranks 1--6 receive double
  weight"), cell visit ranks in `subspaceAccumulate` and `cellWeight` are 1-indexed.
- **Chebyshev vs. Hoeffding comparison (`main.tex:186`, `559`)**: The exponential failure bound
  `exp(-2 M (p* - α)²)` dominates Chebyshev's polynomial bound `p*(1 - p*) / (M (p* - α)²)`
  asymptotically as `M → ∞` (formalized in `hoeffding_isLittleO_chebyshev` and
  `hoeffding_eventually_lt_chebyshev`), while for small `M` and `p*` close to `1` the
  variance-sensitive Chebyshev bound can be numerically smaller.
- **Sharpness of `τ < M · p*` (`main.tex:531`, `559`)**: As remarked in Section 5, the bound
  evaluates to `0` at `τ = M · p*` (`recall_bound_eq_zero_at_mean`), and when `τ > M · p*` the
  formula can strictly overestimate the retrieval probability
  (`recall_bound_strictly_fails_above_mean`).
