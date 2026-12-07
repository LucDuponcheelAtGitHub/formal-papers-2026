# EnCAgg: Enhanced Clustering Aggregation for Robust Federated Learning against Dynamic Model Poisoning

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of the algorithmic constructions, invariants, and theoretical
convergence analysis in Tianyun Zhang, Zhen Yang, Haozhao Wang, Ru Zhang, and Yongfeng Huang,
*EnCAgg: Enhanced Clustering Aggregation for Robust Federated Learning against Dynamic Model
Poisoning* (`arXiv:2605.22506`).

All definitions and theorems are formalized inside `namespace Papers.arxiv_2605_22506` and proved
unconditionally under standard Lean axioms. Section 6 empirical benchmark tables and plots (MNIST,
CIFAR-10, MIND) are outside the mathematical proof scope, except for the orthogonal PCA
decomposition of the adaptive attack in Section 6.2.5 (`main.tex:826-839`), which is formalized in
`PCABound.lean`. Two statement-level discrepancies in Section 5.2 Case 2 are documented with
compiling counterexamples and sharp repaired theorems under `## Formalization Notes`.

## Source & Attribution

- **Title**: *EnCAgg: Enhanced Clustering Aggregation for Robust Federated Learning against Dynamic Model Poisoning*
- **Author(s)**: Tianyun Zhang, Zhen Yang, Haozhao Wang, Ru Zhang, Yongfeng Huang
- **Copyright**: Copyright © 2026 Tianyun Zhang, Zhen Yang, Haozhao Wang, Ru Zhang, Yongfeng Huang (retained by the authors under CC BY 4.0; `main.tex` also retains the unedited IEEEtran sample template footer `\IEEEpubid{0000--0000/00\$00.00~\copyright~2021 IEEE}`).
- **Source**: https://arxiv.org/abs/2605.22506 (`arXiv:2605.22506v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Structure & Source Correspondence

| Source item (`main.tex`) | Module | Lean declaration(s) |
| :--- | :--- | :--- |
| §4.2.1 Gradient Projecting (`main.tex:179-191`) | `PCABound` | `sampleMean`, `unbiasedSampleCov`, `pcaEigenvalues`, `pcaEigenvectorBasis`, `pcaProject2D`, `canonicalPCAProject2D` |
| §4.2.2 Clustering Radius Selection (`main.tex:193-214`) | `Algorithm` | `orderedPairs`, `sortedPairwiseDistances`, `selectClusteringRadius`, `length_sortedPairwiseDistances`, `exists_root_pair_dist_eq_radius`, `selectClusteringRadius_mono`, `selectRootPair`, `selectRootPair_fst_lt_snd`, `norm_selectRootPair_eq_radius` |
| §4.2.3 DBSCAN Density-Reachability Clustering (`main.tex:216-230, 264`) | `DBSCAN` | `epsNeighbors`, `isCorePoint`, `directlyDensityReachable`, `densityReachable`, `coreAdj`, `coreConnected`, `DBSCANResult`, `benignCluster`, `noiseSet`, `dbscan`, `root_pair_mem_epsNeighbors`, `dbscan_label_core_eq_iff`, `dbscan_label_eq_none_iff`, `dbscan_isolated_eq_none`, `dbscan_cluster_nonempty`, `dbscan_card_partition`, `dbscan_mem_cluster_density_reachable`, `dbscan_root_pair_same_label_of_core` |
| §4.2.4 Algorithm 1 Gradients Filtering (`main.tex:246-288`) | `Algorithm` | `rootAvgDist`, `selectBenignLabel`, `refinedBenignSet`, `rootClusterLabel`, `filterGradientsFromDBSCAN`, `filterGradients`, `mem_refinedBenignSet_exists_known_dist_le`, `refinedBenignSet_high_dim_dist_sq_le`, `mem_filterGradients_iff` |
| §4.3–4.6 Re-clustering, Aggregation, Generator MLP & Losses (`main.tex:291-385`) | `Algorithm` | `secondRoundRetained`, `secondRoundRetained_subset_union_known`, `mem_secondRoundRetained_high_dim_dist_sq_le`, `aggregateGradients`, `globalModelUpdate`, `aggregateGradients_eq_gradient_globalLoss`, `encAggRound`, `encAggRound_case1_eq_gradientDescent_step`, `sigmoid`, `GeneratorWeights`, `generatorPseudoGrad`, `generatorConfidence`, `abs_generatorPseudoGrad_lt_one`, `generatorConfidence_mem_Ioo`, `clusteringClassLoss`, `pseudoGradMeanOffset`, `pseudoGradStdOffset`, `directionDiversityLossOfStats`, `directionDiversityLoss`, `directionDiversityLoss_collapse`, `distanceDiversityLoss`, `totalGeneratorLoss`, `totalGeneratorLoss_nonneg`, `algorithm_nonvacuity_witness` |
| §5.1 Assumptions 1–3 (`main.tex:394-404`) | `SmoothDescent` | `IsLSmooth`, `gradientDescent`, `smooth_nonconvex_nonvacuity_witness` |
| §5.1 Lemma 1 (`main.tex:406-425`) | `SmoothDescent` | `IsLSmooth.descent_upper_bound`, `generator_descent_step`, `generator_descent_step_half` |
| §5.1 Average gradient bound & Theorem 1 (`main.tex:427-438`) | `SmoothDescent` | `generator_sum_grad_norm_sq_le`, `generator_avg_grad_norm_sq_le`, `generator_convergence_theorem`, `generator_convergence_theorem_inv_L` |
| §5.2 Assumptions 1–3 & Case 1 (`main.tex:443-487`) | `SmoothDescent` | `globalLoss`, `gradient_globalLoss`, `BoundedClientVariance`, `BoundedClientGradient`, `boundedClientVariance_of_boundedClientGradient`, `global_case1_loss_antitone`, `global_case1_loss_converges`, `global_case1_avg_grad_norm_sq_tendsto_zero`, `global_case1_min_grad_norm_sq_tendsto_zero`, `global_case1_grad_norm_tendsto_zero` |
| §5.2 Case 2 Lemma 1 (`main.tex:504-540`) | `PCABound` | `sq_sub_le_two_mul_sum_sq_sub`, `sq_sub_eq_two_mul_sum_sq_sub_extreme`, `sq_inner_sub_le_two_mul_eigenvalue`, `pca_tail_sum_le_of_basis`, `pca_high_dim_dist_sq_le_of_basis`, `pca_high_dim_dist_sq_le`, `pca_high_dim_dist_sq_le_floor`, `lemma1_floor_counterexample` |
| §5.2 Case 2 Chain Sums & Radius Criteria (`main.tex:541-604`) | `Case2RadiusBound` | `chainSum`, `chainSumTight`, `chainSum_le`, `weighted_chainSum_le`, `isotropicPerturbBound`, `oppositeSignVec`, `isotropicRadiusBound`, `isotropic_inner_eq`, `isotropic_inner_nonneg_iff_ratio`, `isotropic_inner_nonneg_iff_eps_le`, `exists_nonneg_eps_isotropic_iff`, `norm_div_sqrt_le_l2_sq_div_l1`, `isotropic_radius_insufficient_for_l2_adversary`, `l2_alignment_of_pca_uniform_bound`, `l2_alignment_of_pca_chain_bound`, `exists_nonneg_eps_l2_iff`, `inexact_descent_step`, `inexact_avg_grad_norm_sq_le` |
| §6.2.5 Adaptive Attack Orthogonal Decomposition (`main.tex:826-839`) | `PCABound` | `adaptive_attack_pca_invisible`, `adaptive_attack_norm_sq` |

## Upstream Library Reuse

- **`Mathlib`**: `HasGradientAt` / `gradient` (`Mathlib.Analysis.Calculus.Gradient.Basic`),
  `EuclideanSpace` (`Mathlib.Analysis.InnerProductSpace.PiL2`),
  `Matrix.IsHermitian.eigenvectorBasis` and `LinearMap.IsSymmetric.eigenvalues`
  (`Mathlib.Analysis.Matrix.Spectrum`), `Real.tanh` and `Real.abs_tanh_lt_one`
  (`Mathlib.Analysis.Complex.Trigonometric`), `Real.log` (`Mathlib.Analysis.SpecialFunctions.Log.Basic`),
  and interval fundamental theorem of calculus (`Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus`).
- **`TauCeti`**: `Matrix.sampleCovariance` (`TauCeti.Analysis.Matrix.SampleSecondMoment`), bridged
  explicitly to `unbiasedSampleCov` via `unbiasedSampleCov_eq_smul_sampleCovariance`.
- **`CslibFrontier`**: `Cslib.MachineLearning.OnlineLearning.OCO.ogd`
  (`CslibFrontier.MachineLearning.OnlineLearning.OnlineGradientDescent`), used directly to define
  `gradientDescent`.

## Formalization Notes

1. **Non-integer `γ` in Section 5.2 Case 2 Lemma 1 (`main.tex:504-511`, `main.tex:538`, `arXiv:2605.22506`)**:
   Lemma 1 assumes `‖g_m - g_a‖ ≤ γ ε` (`main.tex:506`), and its proof derives the intermediate
   2D bound `‖g_m - g_a‖^2 ≤ γ^2 ε^2` (`main.tex:523`), but the displayed conclusion (`main.tex:510`,
   `main.tex:538`) writes `⌊γ⌋^2 ε^2 + 2(n - 1)(d - 2)λ₂`. When `γ` is not an integer, `⌊γ⌋ < γ`
   and the literal `⌊γ⌋^2` inequality does not hold in general.
   - **Counterexample**: `Papers.arxiv_2605_22506.lemma1_floor_counterexample` constructs a
     6-sample, 3-dimensional gradient set with strictly positive distinct covariance eigenvalues
     `λ₁ = 9/40 > λ₂ = 1/250 > λ₃ = 1/1000 > 0`, `γ = 3/2`, and `ε = 1`, where
     `‖P₂(g 0) - P₂(g 1)‖ ≤ γ ε` holds while
     `⌊γ⌋^2 ε^2 + 2(n - 1)(d - 2)λ₂ = 26/25 < 9/4 = ‖g 0 - g 1‖^2`.
   - **Repaired statements**: `Papers.arxiv_2605_22506.pca_high_dim_dist_sq_le` (and
     `pca_high_dim_dist_sq_le_of_basis`) establish the sharp bound with `γ^2 ε^2`;
     `Papers.arxiv_2605_22506.pca_high_dim_dist_sq_le_floor` recovers the exact `⌊γ⌋^2 ε^2`
     bound under Assumption 4's floor hypothesis `‖P₂(g_m) - P₂(g_a)‖ ≤ ⌊γ⌋ ε` (`main.tex:501`),
     which coincides with `main.tex:506` whenever `γ ∈ ℕ` (for instance `γ = 3` in Table 1).

2. **Isotropic coordinate perturbation vs. general `ℓ₂`-bounded adversaries in Section 5.2 Case 2 (`main.tex:546-549`, `main.tex:574`, `main.tex:579-601`, `arXiv:2605.22506`)**:
   In `main.tex:546-575`, each malicious offset of norm at most `R_i` is modeled by an isotropic
   coordinate vector `(a₁ R_i / √d, …, a_d R_i / √d)` with `a_j = ±1` opposing `g_bb`. Within that
   isotropic model, the entire equivalence chain `main.tex:579-601` holds exactly and is formalized
   in `isotropic_inner_eq`, `isotropic_inner_nonneg_iff_ratio`,
   `isotropic_inner_nonneg_iff_eps_le`, and `exists_nonneg_eps_isotropic_iff`. However, for a
   general `ℓ₂`-bounded malicious offset constrained only by Lemma 1's Euclidean norm bound
   `‖g_m - g_a‖ ≤ R_i`, the worst-case inner product is `-‖g_bb‖₂ R_i` (aligned with `-g_bb`),
   whereas the isotropic vector gives `-(‖g_bb‖₁ / √d) R_i`. By Cauchy–Schwarz
   (`Papers.arxiv_2605_22506.norm_div_sqrt_le_l2_sq_div_l1`),
   `‖g_bb‖₂ / √d ≤ ‖g_bb‖₂^2 / ‖g_bb‖₁`, with strict inequality whenever coordinates of `g_bb`
   have unequal magnitudes.
   - **Counterexample**: `Papers.arxiv_2605_22506.isotropic_radius_insufficient_for_l2_adversary`
     constructs an 8-sample, 4-dimensional gradient set with strictly positive distinct covariance
     eigenvalues `λ₁ = 9/56 > λ₂ = 1/350 > λ₃ = 1/1400 > λ₄ = 1/3150 > 0`, `g_bb = (1, 0, 0, 0)`,
     `κ = 1`, `γ = 1`, and `ε = 3/2`. Both `main.tex:600` and `main.tex:594` (`3/2 ≤ 8/5`) as well
     as Lemma 1 hold, yet `⟪g_bb, g_bb + (g 1 - g 0)⟫ = -1/2 < 0`.
   - **Repaired statements**: `Papers.arxiv_2605_22506.l2_alignment_of_pca_uniform_bound`,
     `Papers.arxiv_2605_22506.l2_alignment_of_pca_chain_bound`, and
     `Papers.arxiv_2605_22506.exists_nonneg_eps_l2_iff` prove the sharp Cauchy–Schwarz sufficient
     conditions guaranteeing `0 ≤ ⟪g_bb, g_bb + ∑ r, (g (mal r) - g a)⟫` for every `ℓ₂` adversary
     satisfying Lemma 1. In addition, `inexact_descent_step` and `inexact_avg_grad_norm_sq_le`
     connect `L`-smoothness directly to perturbed aggregated gradient descent.

3. **Unbiased sample covariance convention and `(d - 1)` vs. `(d - 2)` in `S_γ, S_u` (`main.tex:528`, `main.tex:553-554`)**:
   The factor `2(n - 1)λ_ℓ` in `main.tex:528` corresponds to the standard unbiased sample
   covariance matrix `Σ = (1 / (n - 1)) ∑_i (g_i - ḡ)(g_i - ḡ)ᵀ` (`unbiasedSampleCov`). In
   `main.tex:553-554`, `S_γ` and `S_u` write `(d - 1)` instead of Lemma 1's `(d - 2)`; because
   `d - 2 ≤ d - 1 ≤ d`, both `chainSumTight` and `chainSum` satisfy the stated upper bounds
   (`chainSumTight_le_chainSum`, `chainSum_le`, `weighted_chainSum_le`).

## Verification

```bash
lake build
lake exe module-system 'Papers.arxiv_2605_22506'
lake exe axioms \
  --module 'Papers.arxiv_2605_22506.DBSCAN' \
  --module 'Papers.arxiv_2605_22506.Algorithm' \
  --module 'Papers.arxiv_2605_22506.PCABound' \
  --module 'Papers.arxiv_2605_22506.SmoothDescent' \
  --module 'Papers.arxiv_2605_22506.Case2RadiusBound'
```
