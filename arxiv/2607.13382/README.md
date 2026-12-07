# Residual-Christoffel Sampling for Random Feature Collocation of Linear PDEs (`arXiv:2607.13382`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical definitions, algorithms, propositions, lemmas, theorems,
corollaries, and remarks of Jiale Linghu and Yangshuai Wang, *"Residual-Christoffel Sampling for
Random Feature Collocation of Linear PDEs"*, `arXiv:2607.13382` (`2026-07-15`).

## Formalization Notes

Source: Jiale Linghu and Yangshuai Wang, *"Residual-Christoffel Sampling for Random Feature
Collocation of Linear PDEs"*, `arXiv:2607.13382` (`2026-07-15`, `CC0 1.0`).

None.

## Source & Attribution

- **Title**: *Residual-Christoffel Sampling for Random Feature Collocation of Linear PDEs*
- **Author(s)**: Jiale Linghu, Yangshuai Wang
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2607.13382 (`arXiv:2607.13382v1`); arXiv math.NA (2026)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All declarations live in `namespace Papers.arxiv_2607_13382` (exported via
`Papers/arxiv_2607_13382.lean`) and are proved under **standard Lean axioms**
(`propext`, `Classical.choice`, `Quot.sound`), with zero `megatheorem` axioms and zero conditional
conjecture or preprint hypotheses.

- **Formalized scope**: Sections 2, 3, 4.1, 4.2, and Appendix A of `arXiv:2607.13382` (note: local
  staging metadata records unversioned `arXiv:2607.13382` submitted `2026-07-15`).
- **Numerical experiment boundary**: Section 5 consists of empirical PDE
  collocation benchmarks, runtime comparisons, and diagnostic plots rather than mathematical
  theorems, and is therefore outside formal theorem scope.

## Module Map

| Module | Paper Section | Contents |
|:--- |:--- |:--- |
| `Papers.arxiv_2607_13382.Formulation` | Sec. 2 | Random feature trial space, operator/boundary residual vectors, interior residual Gram `G`, spectral ordering `eigenval0`, gap-aware numerical rank `gapAwareRank`, truncated pseudoinverse `truncatedPinv`, whitening matrix `whiteningMatrix`, and scalar residual-Christoffel function `residualChristoffel` (`∫ K_M dμ = r`). |
| `Papers.arxiv_2607_13382.LeastSquares` | Sec. 2 | Multi-equation system Gram `systemGram` and `systemChristoffel` (`∫ K_{M,sys} dμ = r`), empirical whitened Grams, normalized weights, assembled/transformed boundary-augmented least-squares equivalence, and boundary-aware augmented/mixture Grams (`augmentedGram`, `mixtureGram`). |
| `Papers.arxiv_2607_13382.ChristoffelSampling` | Sec. 3 | Population scalar and system residual-Christoffel probability measures (`christoffelMeasure`, `systemChristoffelMeasure`), inverse-Christoffel weights, row-norm identities/bounds, i.i.d. sample unbiasedness, and reference quadrature Grams (`quadratureGram`, `systemQuadratureGram`). |
| `Papers.arxiv_2607_13382.FinitePoolSampling` | Sec. 3 | Finite-candidate score normalizer `candidateScoreSum`, target Grams `candidateGram` / `systemCandidateGram`, discrete PMF `finitePoolPMF`, conditional unbiasedness, ridge scores `ridgeResidualChristoffel` / `systemRidgeChristoffel`, finite effective dimension `finiteEffectiveDim`, and Algorithm 1 (`algChristoffel`, `algSystemChristoffel`). |
| `Papers.arxiv_2607_13382.GreedySampling` | Sec. 3 | Regularized greedy Gram `greedyGram`, exact one-step log-determinant maximization `prop_greedy_maximizes_log_det_increment` and `prop_greedy_regularized_step` (Proposition 1), Algorithm 2 (`greedySelectIdx`, `greedySelectIdx_spec`), Sherman–Morrison inverse updates (`greedySelectInv`), and `2 × 2` system surrogate separation. |
| `Papers.arxiv_2607_13382.GramConcentration` | Sec. 4.1 | Empirical whitened Gram unbiasedness `lem_unb_scalar` / `lem_unb_system` / `lem_unb_finitePool` / `lem_unb_finitePool_system` (Lemma 1), candidate mismatch decomposition, and population/finite-pool Matrix Chernoff concentration `thm_sc_scalar` / `thm_sc_system` / `thm_sc_finitePool_*` (Theorem 1). |
| `Papers.arxiv_2607_13382.Conditioning` | Sec. 4.1 | Whitened interior collocation blocks `whitenedInteriorBlock` / `systemWhitenedInteriorBlock`, deterministic and probabilistic rank, injectivity, singular-value ratio `σ_1 / σ_r`, and pseudoinverse condition-number bounds `cor_cond_*` (Corollary 1), and weight-normalization invariance. |
| `Papers.arxiv_2607_13382.ResidualOperator` | Sec. 4.2 & App. A | Synthesis/sample-covariance operators `featureOp` / `sampleCovOp`, finite-Gram-to-operator singular-value cospectrality `paddedEigenval0_l2FeatureGram_eq_singularValue_sampleCovOp`, residual kernel `residualKernel`, covariance operator `residualCovOp`, trace identity/bound `operatorTrace_residualCovOp` / `operatorTrace_residualCovOp_le`, and integral-operator identity `residualKernelOp_eq_residualCovOp`. |
| `Papers.arxiv_2607_13382.OperatorLimit` | Sec. 4.2 & App. A | Hilbert–Schmidt variance identity/bound, operator trace ratio `operatorTraceRatio`, sample-complexity identity `sample_condition_trace_eq_traceRatio`, finite-feature operator concentration `operator_limit_prob_bound`, and almost-sure uniform spectral convergence `operator_limit_ae_tendsto` (Theorem 2). |
| `Papers.arxiv_2607_13382.FeatureAnalyticity` | Sec. 4.2 | Constant-coefficient differential residual features `constCoeffResidualFeature`, feature-level polyellipse analyticity transfer `residualKernel_analytic_of_feature_analytic`, `Real.sin` analyticity `sin_residualKernel_analytic`, and pole-guarded `Real.tanh` analyticity `tanh_residualKernel_analytic`. |
| `Papers.arxiv_2607_13382.SpectralDecay` | Sec. 4.2 & App. A | Stretched-exponential singular-value decay `spectral_decay_of_polyellipse` / `spectral_decay_residualCovOp_of_polyellipse` (Theorem 3) and polylogarithmic operator ridge effective dimension `operatorEffectiveDim_bound_of_polyellipse` (Corollary 2). |
| `Papers.arxiv_2607_13382.RidgeSampling` | Sec. 4.2 | Spectral formulas for `finiteEffectiveDim`, whitened ridge Gram `ridgeWhitenedGram`, exact Loewner congruence equivalence `l2_opNorm_ridgeConjugate_le_iff_loewner`, continuous ridge-leverage measure `ridgeChristoffelMeasure`, and row summand moments. |
| `Papers.arxiv_2607_13382.RidgeLeverage` | Sec. 4.2 | Matrix Bernstein ridge-leverage concentration `thm_ridge_tail` / `thm_ridge_concentration` (Theorem 4), `0 < ℓ ≤ τ_1` operator effective-dimension specialization, additive-vs-multiplicative effective-dimension separation `exists_additive_spectral_close_large_effectiveDim_ratio`, and relative-ridge scaling `relativeRidge_operator_scale_prob_bound`. |

Shared probability and approximation foundations imported by this formalization include
`PaperLib.Probability.Concentration.MatrixChernoff`,
`PaperLib.Probability.Concentration.MatrixBernstein.Classical`, and
`PaperLib.NumericalAnalysis.Approximation.PolyellipseDecay.{Basic,SingularDecay,EffectiveDim}`.

## Headline Results Correspondence

| Paper Item | Lean Declaration(s) |
|:--- |:--- |
| Proposition 1 | `prop_greedy_maximizes_log_det_increment`, `prop_greedy_regularized_step` |
| Algorithm 1 | `algChristoffelTruncated`, `algChristoffelRidge`, `algChristoffel`, `algChristoffel_isProbabilityMeasure_and_sum_probs`, `algSystemChristoffel`, `algSystemChristoffel_isProbabilityMeasure_and_sum_probs` |
| Algorithm 2 | `greedySelectIdx`, `greedySelectPoints`, `greedySelectIdx_injective`, `greedySelectIdx_spec`, `greedySelectInv_eq_inv` |
| Lemma 1 | `lem_unb_scalar`, `lem_unb_system`, `lem_unb_finitePool`, `lem_unb_finitePool_system` |
| Theorem 1 | `thm_sc_scalar`, `thm_sc_system`, `thm_sc_finitePool_scalar`, `thm_sc_finitePool_system` |
| Corollary 1 | `cor_cond_deterministic`, `cor_cond_scalar`, `cor_cond_system`, `cor_cond_finitePool_scalar`, `cor_cond_finitePool_system` |
| Theorem 2 | `operator_limit_prob_bound`, `operator_limit_ae_tendsto`, `sample_condition_trace_eq_traceRatio` |
| Theorem 3 | `spectral_decay_of_polyellipse`, `spectral_decay_residualCovOp_of_polyellipse` |
| Corollary 2 | `operatorEffectiveDim_bound_of_polyellipse`, `operatorEffectiveDim_bound_of_polyellipse_le_singularValue_zero` |
| Theorem 4 | `thm_ridge_tail`, `thm_ridge_concentration` |
| Remarks | `mixtureGram_l2_opNorm_mul_l2_opNorm_inv_eq`, `finitePool_candidate_decomposition`, `systemFinitePool_candidate_decomposition`, `whitenedInteriorBlock_normalizedWeights_cond`, `systemWhitenedInteriorBlock_normalizedWeights_cond`, `exists_additive_spectral_close_large_effectiveDim_ratio` |
