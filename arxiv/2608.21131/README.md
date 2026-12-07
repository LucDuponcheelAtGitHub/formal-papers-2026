# Billion-Scale Nearest-Neighbor Search under Fully Homomorphic Encryption on a Single GPU, Balancing Leakage and Cost (`arXiv:2608.21131`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of the mathematical definitions, identities, algorithmic
correctness proofs, and combinatorial/probabilistic access-pattern leakage results from
`arXiv:2608.21131`, proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Billion-Scale Nearest-Neighbor Search under Fully Homomorphic Encryption on a Single GPU, Balancing Leakage and Cost*
- **Author(s)**: Isamu Isozaki, Madison Bratina, Edward Kim
- **Copyright**: Copyright © 2026 Isamu Isozaki, Madison Bratina, Edward Kim (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2608.21131 (`arXiv:2608.21131v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

`arXiv:2608.21131` is an applied systems paper without numbered theorem environments. This package
formalizes every mathematical formula, algorithmic correctness claim, privacy-defense theorem, and
evaluation-metric property stated in prose and display equations of `main.tex`
under standard Lean axioms. Empirical GPU latency measurements, hardware ablations, and dataset
benchmark curves/tables (Tables 1–5 and Figures 1–10) are experimental observations rather than
mathematical theorems and are outside proof scope.

## Modules

| Module | Mathematical scope | Source reference |
| :--- | :--- | :--- |
| [`PackedBSGS.lean`](Papers/arxiv_2608_21131/PackedBSGS.lean) | Ciphertext storage (`80 L R`), Halevi–Shoup diagonal matvec, plaintext-prerotated BSGS, window-packed BSGS with plaintext `0/1` masks and single final fold, per-giant-step folding counterexamples, and sub-`√R` baby-step optimality | §2 (`main.tex:131-150`), §3.1 (`main.tex:220-223`, `259-276`) |
| [`RankScoring.lean`](Papers/arxiv_2608_21131/RankScoring.lean) | Linear rank projection norm distortion, raw inner product `‖qR‖ cos θ`, ranked cosine recovery and order preservation, membership threshold equivalence and Chebyshev error margin, Deep1B `96 → 128` zero-padding isometry, residual PQ table decomposition, and `db-leak@k` | §3.1 (`main.tex:212-258`), §3.3 (`main.tex:346-375`), §4.3 (`main.tex:467-469`, `579-581`) |
| [`Hierarchy.lean`](Papers/arxiv_2608_21131/Hierarchy.lean) | Two-level flat routing hierarchy, `-∞`-masking equivalence (`WithBot ℝ`), routing leaf containment ceiling on rerank recall and duplicate-tolerant recall, beam-width monotonicity, and decoy-filtering invariance | §3.2 (`main.tex:287-338`), §4.2 (`main.tex:524-536`), Table 5 (`main.tex:953-954`) |
| [`IntersectionAttack.lean`](Papers/arxiv_2608_21131/IntersectionAttack.lean) | Random vs. seeded fixed-group padding, `t`-repeat intersection attack `R_t`, seeded durability, exact exponential decay and asymptotic recovery against random padding under `Cslib.Probability.PMF.iid`, uniform `m`-decoy specialization, and equal-budget algebra `B = N_c G_c = N_ℓ G_ℓ` | §5.1–5.2 (`main.tex:696-720`, `734-737`, `768-779`, `899-959`) |
| [`LeakageMetrics.lean`](Papers/arxiv_2608_21131/LeakageMetrics.lean) | Relative localization (`Cslib.Probability.jaccard`), seeded group-granularity collapse, access-pattern uniqueness `U_τ`, normalized co-access `J_{ij}` (cosine of `0/1` membership vectors, scale invariance, same-parent and same-group inseparability), Neighbor Recovery@`k` with exact hypergeometric chance baseline `k / n`, Hubert–Arabie Adjusted Rand Index and Parent Recovery, and query-similarity lift | §5.1–5.2 (`main.tex:722-876`) |

## Main Results

All declarations live inside `namespace Papers.arxiv_2608_21131` and are re-exported by
[`../arxiv-2608.21131.lean`](Papers/arxiv_2608_21131/):

- **Ciphertext storage (`main.tex:131-150`)**: `bytesPerVector_eq` proves
  `bytesPerVector R L n = 80 * L * R` independent of ring dimension `n ≠ 0`, with
  `bytesPerVector_ranked_128`, `bytesPerVector_ranked_256`, and
  `bytesPerVector_membership_vs_ranked_ratio` (`12 / 5`).
- **Window-packed BSGS projection (`main.tex:83`, `main.tex:220-223`, `main.tex:259-276`)**:
  `diagonalMatVec_eq_mulVec` and `bsgsMatVec_eq_mulVec` prove exactness of Halevi–Shoup diagonal
  matvec and plaintext-prerotated BSGS for any `0 < B`, `R ≤ B * G`.
  `finalFold_cyclicRot_packWindows` proves window-mixing permutation invariance under a single
  fold, and `packedBSGSProj_eq_transpose_mulVec` proves that window-packed BSGS with plaintext
  `0/1` masks and a single final fold recovers `Wᵀ q` identically (with `windowMixing_occurs`
  witnessing nontrivial cross-window mixing).
- **Failure of per-giant-step folding (`main.tex:267`)**: `accumFoldAfterGiantStep_packIdx`
  derives the exact `c^(G - 1 - g)` overcounting factor of iterative accumulator folding, while
  `accumFoldAfterGiantStep_ne_transpose_mulVec` and
  `foldWindowZeroBeforeGiantRot_ne_transpose_mulVec` construct explicit counterexamples.
- **Sub-`√R` baby-step shift (`main.tex:267-271`)**: `packedBSGSRotationCost_ge_min`,
  `packedBSGSRotationCost_eq_min_iff`, and `optimalBabyStep_lt_textbook` /
  `optimalBabyStep_unweighted_lt_sqrt` prove that per-chunk baby rotations with shared giant
  rotations shift the continuous minimizer strictly below the single-chunk optimum (`√R`).
- **Rank-reduced scoring, zero-padding, and residual PQ (`main.tex:212-258`, `346-375`, `467-469`, `579-581`)**:
  `projection_distorts_norm`, `raw_score_eq_norm_mul_cosine`, `ranked_score_div_norm_eq_cosine`,
  `ranked_score_le_iff_cosine_le`, `scaled_threshold_eq_sqrt_sq`, `membership_threshold_ge_iff`,
  `membership_chebyshev_margin_pos`/`_neg`, `zeroPad_inner`/`_norm`/`_cosineSim`,
  `deep1B_zeroPad_exact`, `residualPQ_inner_eq_table_sum`, and `residualPQ_oneHot_size_le_flat`.
- **Two-level hierarchy and recall bounds (`main.tex:287-338`, `524-536`, `953-954`)**:
  `isTopK_maskScore_iff` establishes exact equivalence between `-∞`-masking (`WithBot ℝ`) over all
  leaves and scoring only the coarse neighborhood `A(q)`. `exactRecall_le_leafContainment`,
  `exactRecall_le_dupTolRecall`, `exactRecall_eq_leafContainment_of_perfect_rerank`,
  `leafContainment_mono`, and `isTopK_padded_filter_iff` formalize the routing recall ceiling and
  decoy-filtering invariance.
- **Intersection attack and equal-budget defense (`main.tex:696-720`, `734-737`, `768-779`, `899-959`)**:
  `intersectionAttack_seededPad_eq` proves seeded padding stays strictly invariant across all
  `t ≥ 1` repeats, whereas `randomResidual_mem_prob_eq_pow`, `expectedRandomResidualCard_eq`,
  `tendsto_expectedRandomResidualCard`, `randomResidual_ne_prob_le`,
  `tendsto_randomResidual_exact_recovery`, and `expectedRandomResidualCard_uniform` /
  `tendsto_uniformRandomPadding_collapse` prove exponential decay `E[|R_t|] = |S| + ∑_{x ∉ S} p_x^t → |S|`
  and `P[R_t = S] → 1` under `Cslib.Probability.PMF.iid`. `equalBudget_group_ratio`,
  `equalBudget_coarse_gt_leaf`, and `equalBudget_datacomp_operating_point` formalize
  `B = N_c G_c = N_ℓ G_ℓ`.
- **Leakage metrics (`main.tex:722-876`)**: `jaccard_seededPad_eq_groupFootprint` proves Jaccard
  overlaps under uniform partition seeded padding collapse to group-footprint granularity;
  `accessUniqueness_one_eq_card_eq` and `accessUniqueness_one_seeded_eq_and_ge` characterize
  uniqueness at `τ = 1`; `normalizedCoAccess_eq_cosineSim_membershipVec`,
  `normalizedCoAccess_eq_one_iff`, `normalizedCoAccess_replicate_eq`,
  `coarsePick_coAccess_eq_one_of_same_parent`, and `seededPad_coAccess_eq_one_of_same_group`
  formalize normalized co-access; `expected_neighborRecovery_uniform_eq` proves the exact `k / n`
  hypergeometric chance baseline; `adjustedRandIndex_eq_one_of_same_partition`,
  `parentRecovery_ari_eq_one`, and `strongestPartner_same_parent` formalize Parent Recovery via
  Hubert–Arabie ARI; and `similarityLift_gt_of_lower_baseline` /
  `similarityLift_eq_one_of_universal_pad` formalize query-similarity lift.

## Formalization Notes

- **Upstream library reuse**: Relative localization directly reuses `Cslib.Probability.jaccard`
  (`CslibFrontier.Probability.LocalitySensitiveHash.MinHash`); i.i.d. repeated decoy sampling and
  uniform subset draws reuse `Cslib.Probability.PMF.iid` (`CslibFrontier.Probability.IID`) and
  `Cslib.Probability.PMF.uniformOfFinset` (`Cslib.Probability.PMF`); vector scoring, cosine
  similarity, masking, and code-space Hamming distance reuse Mathlib's `EuclideanSpace`,
  `InnerProductGeometry.angle`, `WithBot`, and `hammingDist`.
- **BSGS packing generality and per-giant-step folding**: `bsgsMatVec_eq_mulVec` and
  `packedBSGSProj_eq_transpose_mulVec` zero-pad out-of-range diagonals `g * B + b ≥ R` so the
  proof covers both divisor baby steps (`B = 4` at `R = 256`, `B = 2` at `R = 128`) and
  non-divisor choices (such as `B = 23` at `R = 512`). Because `main.tex:267` states in prose that
  folding after each giant step is wrong without pinning one implementation, both natural bad
  variants—iteratively folding the running accumulator via `foldBroadcast` (overcounting earlier
  giant steps by `c^(G - 1 - g)`) and masking each folded giant step to window `0` prior to
  rotation (losing wrap-around entries)—are formally refuted.
- **Parent Recovery clustering**: In `main.tex:794-796`, Parent Recovery links each leaf to its
  single strongest co-access partner and takes connected components. Under distinct parent query
  supports, `strongestPartner_same_parent` proves every strongest-partner edge stays strictly
  within its true coarse parent fiber (zero cross-parent merges), while
  `parentRecovery_ari_eq_one` proves that equivalence classes of unit co-access (`J_{ij} = 1`)
  recover the exact parent partition with `ARI = 1`.
