# Formalization of *No Subspace to Track: Non-Identifiability and Optimizer State in Low-Rank Training* (`arXiv:2607.05872v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a complete Lean 4 formalization of the mathematical definitions,
constructions, lemmas, propositions, theorems, and remarks from Noel Thomas, *No Subspace to Track:
Non-Identifiability and Optimizer State in Low-Rank Training* (`arXiv:2607.05872v2`).

All declarations are isolated inside `namespace Papers.arxiv_2607_05872` and proved strictly
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and
zero external `megatheorem`s. Two qualitative/statement discrepancies in the compiled source are
explicitly repaired and witnessed by concrete counterexamples under standard Lean axioms in
`## Formalization Notes`. Empirical Pythia, GPT-2, Qwen2.5, Llama-3, and ViT-B measurements,
hardware comparisons, experimental tables, and figure plots lie outside the mathematical theorem
scope.

## Formalization Notes

All items below correspond strictly to compiled LaTeX source in the source archive
(`arXiv:2607.05872v2`). Every counterexample and adjusted formulation is proved in Lean 4 strictly under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

### 1. Spectral Coverage: Ratio of Expectations vs. Expectation of Ratio

- **Compiled source**: `sections/energy.tex:11–14` (Eq. `eq:coverage`) and
  `sections/appendix.tex:150–159` (Proposition 4, `prop:coverage`).
- **Source claim**: Given gradient second-moment matrix $\Sigma_g$ with eigenvalues
  $\lambda_1 \ge \cdots \ge \lambda_n$ and an orthonormal basis $U$ spanning the top-$r$
  eigenvectors, the paper states
  $$\mathbb{E}_g[\gamma_g] = \mathbb{E}_g\!\left[\frac{\|U U^\top g\|_F^2}{\|g\|_F^2}\right] = \frac{\sum_{i=1}^r \lambda_i}{\sum_{i=1}^n \lambda_i}.$$
- **Note**: The proof in `sections/appendix.tex:156–159` computes the numerator and
  denominator expectations separately, $\mathbb{E}[\|U U^\top g\|^2] = \sum_{i=1}^r \lambda_i$
  and $\mathbb{E}[\|g\|^2] = \sum_{i=1}^n \lambda_i$, which yields the **ratio of expectations**
  $\mathbb{E}[\|U U^\top g\|^2] / \mathbb{E}[\|g\|^2]$ rather than the expectation of the ratio
  $\mathbb{E}[\gamma_g]$.
- **Formalization & counterexample (`Papers/arxiv-2607.05872/TransportAndCoverage.lean`)**:
  - **Sharp amended theorem**: `Papers.arxiv_2607_05872.coverage_ratio_of_expectations_of_secondMoment`
    and `Papers.arxiv_2607_05872.coverage_ratio_of_expectations_le_top_eigenvectors_of_secondMoment`
    prove the ratio-of-expectations identity and variational optimality of the top-$r$ eigenvectors
    for any distribution with finite second-moment matrix $\Sigma_g$, specialized to centered
    Gaussians in `Papers.arxiv_2607_05872.coverage_ratio_of_expectations` and
    `Papers.arxiv_2607_05872.coverage_ratio_of_expectations_le_top_eigenvectors`.
  - **Isotropic exactness**: `Papers.arxiv_2607_05872.integral_energyCaptureVec_isotropicGaussian`
    verifies that in the isotropic Gaussian case $g \sim \mathcal{N}(0, \lambda_0 I_n)$
    ($\lambda_0 > 0$, $1 \le n$, $r \le n$), the literal expectation of the ratio does equal $r / n$.
  - **Anisotropic counterexample**: `Papers.arxiv_2607_05872.anisotropic_coverage_expectation_lt_spectral_ratio`
    establishes that for $n = 2$, $r = 1$, $0 < \lambda_2 < \lambda_1$,
    $g \sim \mathcal{N}(0, \mathrm{diag}(\lambda_1, \lambda_2))$, and $U = [1; 0]$, one has
    $\mathbb{E}_g[\gamma_g] < \lambda_1 / (\lambda_1 + \lambda_2)$.
    `Papers.arxiv_2607_05872.counterexample_prop_coverage_fin2` instantiates this at
    $\Sigma_g = \mathrm{diag}(4, 1)$ (showing $\Sigma_g \succ 0$, $\lambda_1 \ge \lambda_2$,
    $U$ orthonormal with $\Sigma_g U = 4 U$, $g \neq 0$ almost surely, ratio of expectations
    equal to $4/5$, and $\mathbb{E}_g[\gamma_g] < 4/5$).

### 2. Forgetting-Factor Optimum: Interiority Threshold and Small-$T$ Rebound

- **Compiled source**: `sections/remedies.tex:102–104` (Section 5.3, `sec:remedies:beta2`) and
  `sections/appendix.tex:377–379, 411` (Appendix H, `app:forgetting`).
- **Source claim**: In the bias–variance model
  $$\mathrm{MSE}(\beta_2) = \frac{1 - \beta_2}{1 + \beta_2}\,s^2 + \overline{\Delta^2}\,\frac{1 - \beta_2^{2T}}{T(1 - \beta_2^2)},$$
  the prose states without parameter conditions that under periodic target resets
  ($\overline{\Delta^2} > 0$, $T \ge 2$) the minimizer $\beta_2^\star$ over $[0, 1]$ is interior in
  $(0, 1)$ and decreases monotonically as the refresh interval $T$ shrinks.
- **Note**:
  1. The right-endpoint derivative at $\beta_2 = 1$ is
     $\mathrm{MSE}'(1) = -s^2 / 2 + (T - 1)\overline{\Delta^2}$. Because $\mathrm{MSE}$ is strictly
     convex on $[0, 1]$, the unique minimizer $\beta_2^\star$ is interior in $(0, 1)$ if and only
     if $s^2 / 2 < (T - 1)\overline{\Delta^2}$; whenever $(T - 1)\overline{\Delta^2} \le s^2 / 2$,
     the unique minimizer remains at the boundary $\beta_2^\star = 1$.
  2. When $T$ shrinks into the small-$T$ saturation regime, the lag derivative at a fixed
     $\beta_2 \in (0, 1)$ can decrease rather than increase (in fact $\mathrm{Lag}'(1) = (T - 1)\overline{\Delta^2}$
     decreases linearly as $T$ shrinks), pushing the minimizer $\beta_2^\star$ back upward toward $1$.
- **Formalization & counterexamples (`Papers/arxiv-2607.05872/ForgettingFactor.lean`)**:
  - **Sharp interior-optimum criterion**: `Papers.arxiv_2607_05872.optimalBeta2_mem_Ioo_iff` and
    `Papers.arxiv_2607_05872.optimalBeta2_eq_one_iff` give exact necessary and sufficient
    conditions for $\beta_2^\star \in (0, 1)$ and $\beta_2^\star = 1$, respectively.
  - **Boundary-optimum counterexample**: `Papers.arxiv_2607_05872.counterexample_optimalBeta2_not_interior`
    proves that for $s^2 = 16$, $\overline{\Delta^2} = 1$, and $T = 5$,
    `optimalBeta2 16 1 5 = 1 ∉ Set.Ioo (0 : ℝ) 1`.
  - **Pre-saturation shift vs. small-$T$ rebound**: `Papers.arxiv_2607_05872.optimalBeta2_lt_of_lagDeriv_gt`
    and `Papers.arxiv_2607_05872.optimalBeta2_three_lt_ten` formalize the pre-saturation downward
    shift (`optimalBeta2 1 1 3 < 7 / 10 < optimalBeta2 1 1 10 < 1`) and
    `Papers.arxiv_2607_05872.tendsto_optimalBeta2_atTop_one` establishes $\beta_2^\star(T) \to 1$
    as $T \to \infty$, while `Papers.arxiv_2607_05872.counterexample_optimalBeta2_rebounds_for_small_T`
    proves that at $s^2 = 1, \overline{\Delta^2} = 1$, both $T = 3$ and $T = 2$ yield interior
    minima in $(0, 1)$ yet shrinking $T$ from $3$ to $2$ strictly increases the optimum
    (`optimalBeta2 1 1 3 < 2 / 3 < optimalBeta2 1 1 2`).

## Source & Attribution

- **Title**: *No Subspace to Track: Non-Identifiability and Optimizer State in Low-Rank Training*
- **Author(s)**: Noel Thomas
- **Copyright**: Copyright © 2026 Noel Thomas (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2607.05872 (`arXiv:2607.05872v2`); arXiv cs.LG (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Map

- [`../arxiv-2607.05872.lean`](Papers/arxiv_2607_05872/): Umbrella module importing all five paper
  modules.
- [`SubspaceGeometry.lean`](Papers/arxiv_2607_05872/SubspaceGeometry.lean) (`sections/setup.tex`, `sections/noident.tex`,
  `sections/appendix.tex` Appendices A & F):
  - GaLore gradient projection `gaLoreProjectedGrad`, EMA timescales `adamClock` and
    `adamClock_default_values` (`τ_m = 10`, `τ_v = 1000` vs `100`).
  - Sign-corrected chordal distance `chordalDistance`, orthogonal and diagonal-sign invariance
    (`chordalDistance_mul_orthogonal`, `chordalDistance_mul_diagonal_sign`), extremal
    characterizations (`chordalDistance_eq_zero_iff`,
    `chordalDistance_eq_zero_iff_orthonormalProjMat_eq`, `chordalDistance_eq_max_iff`), random
    column-sign artifact (`mean_norm_mul_signDiag_sub_sq`, `mean_norm_mul_signDiag_sub_self_sq`),
    orthogonal Procrustes minimization (`chordalDistance_le_norm_mul_orthogonal_sub`,
    `exists_orthogonal_norm_sub_eq_chordalDistance`), and sign alignment
    (`chordalDistance_le_sign_aligned_frobenius`, `chordalDistance_eq_sign_aligned_frobenius_of_isDiag`).
  - Gapless singular-subspace non-uniqueness (`exists_orthogonal_isTopLeftSingularBasis_of_no_gap`),
    implied mean principal angle `impliedMeanAngle`, subspace overlap `subspaceOverlap`,
    reproducible rank `reproducibleRank`, and gradient energy capture `energyCapture`
    (`energyCapture_of_isTopLeftSingularBasis`).
- [`HaarMoments.lean`](Papers/arxiv_2607_05872/HaarMoments.lean) (`sections/appendix.tex` Appendix B, Eq. `eq:haar_moments`):
  - Entrywise integrability and Haar moments on `Matrix.orthogonalGroup (Fin r) ℝ` under
    `MeasureTheory.orthogonalHaarProbMeasure r`: `integral_orthogonalHaar_entry_eq_zero` (`0`),
    `integral_orthogonalHaar_sq` (`1 / r`), `integral_orthogonalHaar_pow_four` (`3 / (r (r + 2))`),
    and off-diagonal fourth moments `integral_orthogonalHaar_sq_mul_sq` and
    `integral_orthogonalHaar_row_sq_mul_sq` (`1 / (r (r + 2))`), plus row and column partition
    checks (`sum_integral_orthogonalHaar_fourth_moments`,
    `sum_integral_orthogonalHaar_row_fourth_moments`).
- [`BlindEstimatorBound.lean`](Papers/arxiv_2607_05872/BlindEstimatorBound.lean) (`sections/appendix.tex` Appendix B
  Theorem 1 `thm:blind_lower_bound` & Remark 2, Appendix H, `sections/noident.tex`):
  - Exact rotated second-moment formula `expected_rotated_secondMoment_eq_transported` and Haar
    moments of `transportedSecondMomentVec`.
  - Fiberwise and `σ(λ)`-measurable Weingarten blind-estimator decompositions and lower bounds
    (`blind_estimator_mse_decomp`, `blind_estimator_lower_bound`,
    `blind_estimator_eq_iff_meanPredictorVec`, `blind_estimator_sigma_measurable_mse_decomp`,
    `blind_estimator_sigma_measurable_lower_bound`, `blind_estimator_sigma_measurable_eq_iff`).
  - Canonical-carry `(r + 4) / 2` suboptimality (`canonical_carry_mse`,
    `canonical_carry_suboptimality_ratio`) and coordinate-jump variance bounds
    (`mean_coord_jump_sq_eq`, `mean_coord_jump_sq_bounds`).
  - Squared-entry representation `sqEntryMap`, unique `O(r)`-fixed sum-preserving predictor
    `eq_meanPredictorVec_iff_fixed_and_sum_eq`, and linear intertwiner obstruction
    `eq_zero_of_linear_intertwiner_sqEntryMap`.
  - Partial reproducible core `k⋆` (`partial_core_mse_decomp`, `partial_core_suboptimality_ratio`,
    `partial_core_pythia_benchmark_ratio`) and Haar tail redraw scaling as `r / d → 0`
    (`integral_reproducibleRank_stdTallFrame`, `integral_subspaceOverlap_stdTallFrame`,
    `integral_sq_chordalDistance_stdTallFrame_bounds`).
- [`TransportAndCoverage.lean`](Papers/arxiv_2607_05872/TransportAndCoverage.lean) (`sections/appendix.tex` Appendix C
  Proposition 3 `prop:mmse`, `sections/energy.tex`, and Appendix D Proposition 4
  `prop:coverage`):
  - Orthogonal projection decomposition `orth_decomp_projectedMoment`, exact MMSE decomposition
    `mmse_first_moment_transport_decomp`, optimality `mmse_first_moment_transport_le`, and
    uniqueness `mmse_first_moment_transport_eq_iff`.
  - Repaired spectral coverage ratio-of-expectations identity and variational optimality for both
    general finite-second-moment laws (`coverage_ratio_of_expectations_of_secondMoment`,
    `coverage_ratio_of_expectations_le_top_eigenvectors_of_secondMoment`) and centered Gaussians
    (`coverage_ratio_of_expectations`, `coverage_ratio_of_expectations_le_top_eigenvectors`),
    isotropic expectation-of-ratio exactness (`integral_energyCaptureVec_isotropicGaussian`), and
    anisotropic Gaussian counterexamples (`anisotropic_coverage_expectation_lt_spectral_ratio`,
    `counterexample_prop_coverage_fin2`).
- [`ForgettingFactor.lean`](Papers/arxiv_2607_05872/ForgettingFactor.lean) (`sections/remedies.tex`, `sections/appendix.tex`
  Appendix H `app:forgetting`, Eq. `eq:ff_mse`):
  - Finite-step EMA rollout `emaRollout`, probability-space per-step and cycle-averaged MSE
    derivations (`integral_emaRollout_sub_sq_eq`, `mean_integral_emaRollout_sub_sq_eq_forgettingMSE`),
    and closed-form identity `forgettingMSE_eq_ff_mse`.
  - Noise monotonicity `strictAntiOn_forgettingNoiseTerm`, lag monotonicity
    `strictMonoOn_forgettingLagTerm`, no-reset optimum `no_reset_unique_minimizer`, strict
    convexity `strictConvexOn_forgettingMSE`, and sharp interiority threshold
    `optimalBeta2_mem_Ioo_iff` and `optimalBeta2_eq_one_iff`.
  - Pre-saturation downward shift (`optimalBeta2_lt_of_lagDeriv_gt`, `optimalBeta2_three_lt_ten`),
    rare-reset asymptotic limit `tendsto_optimalBeta2_atTop_one`, and boundary/small-`T`
    counterexamples (`counterexample_optimalBeta2_not_interior`,
    `counterexample_optimalBeta2_rebounds_for_small_T`).

## Verification

Build, lint, module-system, and axiom checks for this paper run via:

```bash
lake build
lake exe runLinter --no-build
lake exe module-system 'Papers.arxiv_2607_05872'
lake exe axioms --module 'Papers.arxiv_2607_05872'
```
