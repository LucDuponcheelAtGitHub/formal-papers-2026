# Learning Augmented Exact Exponential Algorithms (`arXiv:2606.18807`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Learning Augmented Exact Exponential Algorithms* by Tatiana Belova,
Yuriy Dementiev, and Danil Sagunov (`arXiv:2606.18807`), proved unconditionally under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) across six modules in
`namespace Papers.arxiv_2606_18807`.

## Source & Attribution

- **Title**: *Learning Augmented Exact Exponential Algorithms*
- **Author(s)**: Tatiana Belova, Yuriy Dementiev, Danil Sagunov
- **Copyright**: Copyright © 2026 Tatiana Belova, Yuriy Dementiev, Danil Sagunov (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2606.18807 (`arXiv:2606.18807v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Structure

| Module | Contents |
| :--- | :--- |
| `Papers.arxiv_2606_18807.Defs` | Shannon binary entropy (`Real.binEntropy / Real.log 2`), $\Phi$-`Subset`, $\Phi$-`Extension`, `ExtensionSolver`, Feedback Vertex Set (Example 1), `NoisyPredictor` (pairwise & mutual independence), `IsSetInclusionFamily`, `mlsGamma`, `mlsGammaRepaired`. |
| `Papers.arxiv_2606_18807.AnalyticBounds` | Binomial-sum entropy bound, Lemma 1, Lemma 5, Claim 1 (counterexample, valid ranges, Algorithm 1 first-part bound, repaired literal Claim 1), Lemma 6, Lemma 7, and Section 3 exponential inequalities. |
| `Papers.arxiv_2606_18807.Concentration` | Lemma 2 (pairwise Chebyshev and mutual Hoeffding), Hoeffding–Serfling right-tail bound for `TauCeti.Probability.hypergeometricMeasure`, mode mass lower bound, and Lemma 4 (biased hypergeometric sampling). |
| `Papers.arxiv_2606_18807.SetInclusionFamily` | Greedy and block-decomposed deterministic `(n, k, t)`-set-inclusion families (Lemma 3 / Theorem 3.3 of [MLS]) and classical Monotone Local Search (Theorem 1, randomized and deterministic). |
| `Papers.arxiv_2606_18807.Algorithms` | Section 2.1 prediction-guided exhaustive search, Claim 2, Algorithm 1 (`alg:noisy-mls`), and Theorem 2 (`thm:noisy-mls`). |
| `Papers.arxiv_2606_18807.UnknownQuality` | Section 3 model sum bounds (Lemmas 8 and 9), full sequential-halving unknown-`ε` algorithms and expected-runtime theorems under mutual independence, and a non-degenerate joint-hypothesis witness on Feedback Vertex Set over `K₄`. |

## Theorem & Definition Map

| Paper Item (`main.tex`) | Lean Declaration(s) (`Papers.arxiv_2606_18807.*`) |
| :--- | :--- |
| Implicit set systems & $\Phi$-`Extension` (`main.tex:348-356`) | `SubsetProblem`, `SubsetProblem.IsSolution`, `SubsetProblem.HasExtension`, `SubsetProblem.HasExactExtension`, `ExtensionSolver` |
| Example 1: Feedback Vertex Set (`main.tex:357-366`) | `feedbackVertexSetProblem`, `feedbackVertexSet_extension_iff`, `feedbackVertexSet_triangle_witness` |
| Noisy predictor model (`main.tex:367-370`, `601-604`) | `NoisyPredictor`, `NoisyPredictor.IsPairwiseIndep`, `NoisyPredictor.IsMutuallyIndep`, `NoisyPredictor.predictedSet`, `NoisyPredictor.predictedZeroSet` |
| Theorem 1: Classical MLS (`main.tex:393-395`, `758-761`) | `classical_mls_randomized_theorem`, `classicalMlsSubset`, `classicalMlsSubset_spec` |
| Section 2.1 Exhaustive Search (`main.tex:448-452`, `594-730`) | `exhaustiveSearchWithPrediction`, `card_exhaustiveSearchCandidates_le`, `thm_exhaustive_search_with_predictions` |
| Lemma 1 (`lemma:enthropy-near-half`, `main.tex:615-617`) | `rpow_two_shannonBinEntropy_half_sub_le` |
| Lemma 2 (`lemma:sum_near_expectation`, `main.tex:665-677`) | `prob_sum_le_of_pairwise_indep`, `prob_sum_le_of_iIndepFun`, `prob_sum_le_of_iIndepFun_general` |
| Lemma 3 (`lemma:universal-family`, `main.tex:766-773`) | `IsSetInclusionFamily`, `blockSetInclusionFamily`, `blockSetInclusionFamily_spec`, `subexpSizeExp_div_tendsto_zero`, `subexpTimeExp_div_tendsto_zero` |
| Theorem 2 (`thm:noisy-mls`, `main.tex:778-780`) | `mlsGainConst`, `noisyMlsFixedSize`, `noisyMlsSubset`, `thm_noisy_mls` |
| Lemma 4 (`lemma:partition-of-t`, `main.tex:800-944`) | `hypergeometric_hoeffding_serfling`, `exists_biased_sampling_partition` |
| Algorithm 1 (`alg:noisy-mls`, `main.tex:954-988`) | `mlsGamma`, `algMlsOptimalT`, `algMlsOptimalT1`, `algMlsValidK1`, `noisyMlsFixedSize`, `noisyMlsSubset` |
| Lemma 5 (`lemma:1-2xlogx`, `main.tex:1022-1025`) | `rpow_two_shannonBinEntropy_le_one_add_two_mul_logb` |
| Claim 1 (`claim:mls-first-part-bound`, `main.tex:1037-1053`) | `mls_first_part_bound_counterexample`, `mls_first_part_bound_of_le_four_thirds`, `mls_first_part_bound_of_ge_nine_fifths`, `mls_first_part_bound_for_mls_rate`, `mls_first_part_bound_repaired` |
| Lemma 6 (`lemma:c**-x`, `main.tex:1056-1071`) | `rpow_neg_le_one_sub_half_log_mul`, `exp_neg_le_one_sub_half` |
| Lemma 7 (`lemma:modified-local-search-bound`, `main.tex:1074-1084`) | `exists_modified_local_search_bound` |
| Claim 2 (`claim:main-runtime`, `main.tex:1092-1112`) | `algMlsOptimalChoice_bound`, `exists_mls_biased_runtime_bound` |
| Lemma 8 (`main.tex:1156-1176`) & Section 3 Exhaustive Search | `unknown_quality_exhaustive_model_sum_le`, `unknownQualityExhaustive`, `thm_unknown_quality_exhaustive` |
| Lemma 9 (`main.tex:1182-1205`) & Section 3 MLS | `unknown_quality_mls_model_sum_le`, `unknownQualityMls`, `thm_unknown_quality_mls` |
| Non-degenerate joint-hypothesis witness | `noisy_algorithms_nonvacuity_witness` |

## Upstream Libraries Reused

- **Mathlib**: `Real.binEntropy` (`Mathlib.Analysis.SpecialFunctions.BinaryEntropy`),
  `SimpleGraph.IsAcyclic` (`Mathlib.Combinatorics.SimpleGraph.Acyclic`),
  `IndepFun.variance_sum`, `variance_le_sub_mul_sub`, and `meas_ge_le_variance_div_sq`
  (`Mathlib.Probability.Moments.Variance`), and `hasSubgaussianMGF_of_mem_Icc` /
  `HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun` (`Mathlib.Probability.Moments.SubGaussian`).
- **TauCeti**: `TauCeti.Probability.hypergeometricMeasure`,
  `TauCeti.Probability.hypergeometricWeight`,
  `TauCeti.Probability.integral_id_map_cast_hypergeometricMeasure`, and
  `TauCeti.Probability.variance_id_map_cast_hypergeometricMeasure`
  (`TauCeti.Probability.Distributions.Hypergeometric.Basic`).

## Formalization Notes

### Claim 1 (`claim:mls-first-part-bound`, `main.tex:1037-1053`, `arXiv:2606.18807`)

In Algorithm 1 (`main.tex:957-962`), the threshold parameter is set to
`γ(c) = (1 - 1/c) / (20 ln(c / (c - 1)))` for `1 < c ≤ 4/3` and `γ(c) = 0.05` for `c > 4/3`.
Claim 1 (`main.tex:1037-1039`) asserts the intermediate inequality
`2^{H(γ(c))} < 1 + (1 - 1/c) / 2 ≤ 2 - 1/c - (1 - 1/c) ε`.
In the `c > 4/3` branch (`main.tex:1043`), `1/c < 0.75` implies `1 - 1/c > 0.25` and hence
`1 + (1 - 1/c) / 2 > 1.125` (rather than `1 + 0.75 / 2 = 1.375` as written on line 1043), whereas
`2^{H(0.05)} ≈ 1.2196`. Consequently, the literal intermediate bound
`2^{H(γ(c))} < 1 + (1 - 1/c) / 2` does not hold on `c ∈ (4/3, 1.7831...)`.

- **Counterexample (`c = 3/2`)**: `Papers.arxiv_2606_18807.mls_first_part_bound_counterexample`
  proves unconditionally under standard Lean axioms that at `c = 3/2`,
  `1 + (1 - 1 / (3/2)) / 2 < 2 ^ shannonBinEntropy (mlsGamma (3/2))`.
- **Valid ranges of the literal inequality**:
  `Papers.arxiv_2606_18807.mls_first_part_bound_of_le_four_thirds` (`1 < c ≤ 4/3`) and
  `Papers.arxiv_2606_18807.mls_first_part_bound_of_ge_nine_fifths` (`c ≥ 9/5`).
- **Theorem 2 holds verbatim for Algorithm 1 as written**: The runtime bound actually needed for
  the first part of Algorithm 1 in the proof of Theorem 2 (`main.tex:1051-1053`, `1114-1122`) is
  `2^{H(γ(c))} < 1 + (1 - 1/c)(1 - γ(c)^2 ε^2 / 4) = 2 - 1/c - (1 - 1/c) γ(c)^2 ε^2 / 4`.
  `Papers.arxiv_2606_18807.mls_first_part_bound_for_mls_rate` proves that this inequality holds
  for Algorithm 1's exact `γ(c)` (`0.05` for `c > 4/3`) for **all** `c > 1` and `ε ∈ [0, 1/2]`.
- **Repaired threshold for literal Claim 1**: Replacing the constant branch `0.05` by
  `0.02 = 1/50` (`Papers.arxiv_2606_18807.mlsGammaRepaired`) satisfies the literal inequality
  `2^{H(γ'(c))} < 1 + (1 - 1/c) / 2` for all `c > 1`
  (`Papers.arxiv_2606_18807.mls_first_part_bound_repaired`).
