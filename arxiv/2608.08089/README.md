# On the Optimality of Antithetic Randomization for Cross-Validation (`arXiv:2608.08089`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical definitions, constructions, lemmas, propositions,
examples, and theorems of Srijan Chattopadhyay, Sifan Liu, and Snigdha Panigrahi, *"On the
optimality of antithetic randomization for cross-validation"* (`arXiv:2608.08089`). All mathematical
results in Sections 2–5 and Appendices A–B are proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`), with zero additional axioms or megatheorems. Numerical simulation
figures in Section 6 and Appendix C are outside the mathematical formalization scope.

## Formalization Notes

None. All compiled mathematical definitions, lemmas, propositions, examples, and theorems in
`main.tex` (`arXiv:2608.08089`) hold as stated under standard Lean
axioms.

## Source & Attribution

- **Title**: *On the optimality of antithetic randomization for cross-validation*
- **Author(s)**: Srijan Chattopadhyay, Sifan Liu, Snigdha Panigrahi
- **Copyright**: Copyright © 2026 Srijan Chattopadhyay, Sifan Liu, Snigdha Panigrahi (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2608.08089 (`arXiv:2608.08089v1`); arXiv math.ST (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope & Conventions

Every declaration lives inside `namespace Papers.arxiv_2608_08089` and is stated on canonical
`Mathlib`, `TauCeti`, and `PaperLib` carriers (`EuclideanSpace ℝ (Fin n)`,
`Matrix (Fin n) (Fin d) ℝ`, `ProbabilityTheory.multivariateGaussian`, `ProbabilityTheory.HasLaw`,
`ProbabilityTheory.HasGaussianLaw`, `TauCeti.Probability.ExchangeableFamily`,
`MeasureTheory.condExp`, and `ProbabilityTheory.condVar`).

In accordance with the normal-means problem setup $Y \sim \mathcal{N}(\mu, \sigma^2 I_n)$ on
$\mathbb{R}^n$ with $1 \le i \le n$, results whose conclusions require non-empty coordinate sets
(such as the converse direction of `sum_omega_ae_eq_zero_iff`, the unit-Jacobian normalization
$\mathbb{E}\|\nabla g(Y)\|_{\mathrm{F}}^2 = 1$ in Theorem 4.1, and the even-$K \ge 4$ Rademacher
strict-suboptimality comparison) carry the explicit hypothesis `0 < n`.

## Module & Theorem Map

| Module | Paper Section / Result | Key Lean Declarations |
|:--- |:--- |:--- |
| `Defs.lean` | Sec. 2.1–2.3, Sec. 3, Assump. 2.1, Assump. 3.1, Assump. 5.1, Sec. 5.2 | `cvPredictionError`, `cvPredictionError_eq_risk_add`, `mse_eq_bias_sq_add_svar_add_rvar`, `cvTrainFold`, `cvTestFold`, `indepFun_cvTrainFold_cvTestFold`, `cvEstimator`, `IsExchangeableNormalRandomization`, `sum_omega_ae_eq_zero_iff`, `IsWeaklyDiffWithMoments`, `piecewiseSmoothEstimator`, `IsPiecewiseSmoothComponents`, `IsPiecewiseSmooth`, `cvControlVariate`, `adjustedCvEstimator`, `condExp_cvControlVariate_ae_eq_zero` |
| `GaussianShift.lean` | Appendix A, Lemma A.4 (`lem:gaussian-shift-continuity`, `eq:uniform-gaussian-shift-bound`) | `exists_uniform_gaussian_shift_bound`, `uniform_gaussian_shift_bound`, `memLp_of_memLp_inflated`, `gaussian_shift_continuity`, `tendsto_gaussian_shift_continuity`, `tendsto_gaussian_shift_continuity_matrix` |
| `GaussianHalfSpace.lean` | Appendix A.4 & Appendix B (`eq:gaussian-upper-halfspace-moment`, `eq:gaussian-lower-halfspace-moment`) | `integral_indicator_gt_gaussianReal`, `integral_indicator_lt_gaussianReal`, `integral_indicator_gt_gaussian`, `integral_indicator_lt_gaussian`, `integral_dotProduct_mulVec_gaussian`, `variance_dotProduct_mulVec_gaussian`, `ae_eq_const_of_integral_exp_neg_eq`, `isSymm_ae_eq_of_quadForm_ae_eq` |
| `AsymptoticTools.lean` | Appendix A auxiliary analysis | `memLp_of_memLp_inflated_le`, `weakDiff_gaussian_shift_ae_eq`, `weakDiff_inner_gaussian_shift_ae_eq`, `weakDiff_norm_sq_gaussian_shift_ae_le`, `integral_condVarGiven_add_le`, `le_integral_condVarGiven_add`, `integral_abs_condVarGiven_sub_le`, `integral_condVarGiven_inner_omegaBar` |
| `SmoothNecessity.lean` | Sec. 3, Theorem 3.1 (`thm:alpha to 0`); Appendix A.1, Lemma A.1 (`lem:smooth-small-noise-limit`) | `smoothRegularTerm`, `smoothRegularLimit`, `tendsto_smoothRegularTerm_L2`, `tendsto_condVar_smoothRegularTerm_L1`, `tendsto_integral_condVar_smoothRegularTerm`, `tendsto_reducibleVariance_of_rho_eq`, `reducibleVariance_isBigO_one_of_rho_eq`, `reducibleVariance_isTheta_inv_of_rho_gt`, `reducibleVariance_isBigO_one_iff_rho_eq` |
| `AntitheticSchemes.lean` | Sec. 4, Prop. 4.1 (`lem: recipe:AR`), Examples 4.1–4.3 (`ex:normal`, `ex:rademacher`, `ex:rotations`) | `IsMatrixAntitheticScheme`, `antitheticOmega`, `IsMatrixAntitheticScheme.isExchangeableNormalRandomization`, `centeringMatrix`, `isMatrixAntitheticScheme_jointNormal`, `hasGaussianLaw_jointNormalOmega`, `BalancedRademacher`, `isMatrixAntitheticScheme_rademacher`, `cyclicRotMatrix`, `isMatrixAntitheticScheme_rotation` |
| `AntitheticVariance.lean` | Appendix A.4, Lemma A.2 (`lem:reducible:variance`) | `symmJacobian`, `antitheticCrossDev`, `frobeniusSq_symmJacobian_le`, `variance_quadForm_antitheticOmega`, `tendsto_reducibleVariance_matrixAntithetic`, `reducibleVarianceLimit`, `reducibleVarianceLimit_matrixAntithetic`, `reducibleVarianceLimit_jointNormal` |
| `JointNormalityRigidity.lean` | Appendix A.4 (Gram matrix & Jensen rigidity in proof of Theorem 4.1) | `stackedAntitheticMatrix`, `antitheticGramMatrix`, `stackedAntitheticOmega`, `canonicalAntitheticGram`, `charFun_map_stackedAntitheticOmega`, `hasGaussianLaw_stackedAntitheticOmega_iff_offDiag`, `hasGaussianLaw_antitheticOmega_iff_offDiag`, `not_hasGaussianLaw_rademacherOmega`, `hasGaussianLaw_rademacherOmega_two` |
| `MinimaxOptimality.lean` | Sec. 4, Theorem 4.1 (`thm:minimax`) & Appendix A.4 (`prf:thm:minimax`) | `unitJacobianEstimatorSet`, `minimaxTestEstimator`, `reducibleVarianceLimit_minimaxTestEstimator`, `worstCaseReducibleVariance`, `bddAbove_reducibleVarianceLimit_image`, `le_worstCaseReducibleVariance_matrixAntithetic`, `worstCaseReducibleVariance_eq_minimax_iff_hasGaussianLaw`, `achievableAntitheticRisks`, `sInf_achievableAntitheticRisks_eq`, `worstCaseReducibleVariance_rademacher_gt` |
| `HardThresholdRidge.lean` | Sec. 5.2 & Appendix B (`app:hard-thresholded-ridge-control-variate`) | `ridgeMatrix`, `ridgeBeta`, `hardThresholdBeta`, `hardThresholdRidgeEstimator`, `hardThresholdRidgeEstimator_eq_piecewiseSmoothEstimator`, `isPiecewiseSmooth_hardThresholdRidge`, `ridgeCondMoment`, `condExp_indicator_hardThreshold_ae_eq`, `hardThresholdControlVariate`, `adjustedHardThresholdEstimator`, `hardThresholdControlVariate_eq` |
| `NonSmoothVariance.lean` | Sec. 5.1, Theorem 5.1 (`thm:reducible-variance-nonsmooth`); Appendix A, Lemma A.3 (`lem:small-noise-increment`) | `small_noise_increment_isBigO`, `reducibleVariance_nonsmooth_isBigO_of_rho_eq`, `reducibleVariance_nonsmooth_isTheta_of_rho_gt`, `reducibleVariance_hardThresholdRidge_isBigO_of_rho_eq`, `reducibleVariance_hardThresholdRidge_isTheta_of_rho_gt` |
| `ControlVariateVariance.lean` | Sec. 5.2, Theorem 5.2 (`thm:controlvariate`) & Appendix A (`prf:thm:controlvariate`) | `condExp_adjustedCvEstimator_ae_eq`, `integral_adjustedCvEstimator_eq`, `svar_adjustedCvEstimator_eq`, `reducibleVariance_adjustedCvEstimator_isBigO_one_of_rho_eq`, `reducibleVariance_adjustedCvEstimator_isTheta_inv_of_rho_gt`, `reducibleVariance_adjustedCvEstimator_isBigO_one_iff_rho_eq`, `reducibleVariance_adjustedHardThresholdEstimator_isBigO_one_iff_rho_eq` |
