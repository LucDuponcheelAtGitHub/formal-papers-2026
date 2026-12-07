# Latent Representation Learning Based Model Correction and Uncertainty Quantification for PDEs

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical models, probabilistic formulations, operator reductions,
and analytical PDE/ODE benchmarks in Wenwen Zhou, Xiaodong Feng, Ling Guo, and Hao Wu,
*Latent representation learning based model correction and uncertainty quantification for PDEs*
(`arXiv:2603.24948v1`).

## Formalization Notes

None.

### Routine Formalization & Notation Notes

The mathematical equations and closed-form analytical expressions in `arXiv:2603.24948v1`
(`LVM_GP_CM_modified_version.tex`), including the non-Newtonian
power-law channel velocity profile (Section 4.3.1, line 778) and the closed-form Newtonian model
discrepancy `s(y) = 4 μ₁ c⁴ |y|³ / μ₀⁴ + c` at `n = 0.25` (Section 4.3.1, line 834), hold without
amendment. Two standard sign/notation conventions in the exposition are recorded for clarity:

1. **Prior marginal variance in the encoder distribution `q_E(z₁ | x)` (§2.2 line 202, §3.1 line
   227, §3.2 line 370)**: For a general Gaussian-process prior `z₀ ~ GP(0, K(x, x'))`, the marginal
   covariance of `z₁(x, ω) = diag(m(x)) z̄(x) + diag(1 - m(x)) z₀(x, ω)` at `x` is
   `diag(1 - m(x)) K(x, x) diag(1 - m(x))` (`ConfidenceEncoder.law_encode_general_cov`), which
   specializes to the paper's written `diag(1 - m(x))²` under unit pointwise prior variance
   `K(x, x) = I_M` (`ConfidenceEncoder.law_encode_eq_inducedLaw`, matching `ω_E ~ N(0, I_M)` in
   Eq. `\label{eq:encoder_z_method}`).
2. **Sign convention of the training objective and Algorithm 1 update (§2.2 lines 182–186 vs. §3.2
   lines 349–404)**: Section 2.2 writes `L_data` as a negative log-likelihood to be minimized,
   whereas Section 3.2 defines `L_{data,u}`, `L_{data,b}`, and `L_{data,f}` as positive empirical
   log-likelihood averages to be maximized (`L = L_data - β L_reg`, line 388) and writes the
   Algorithm 1 update `W ← W + η ∂L/∂W` (line 403, labeled "gradient descent" in line 401).
   `CoupledLikelihood.lean` follows the explicit formulas of Section 3.2 and Algorithm 1, modeling
   `L = L_data - β L_reg` as the log-likelihood maximization objective and `W + η • gradient L W` as
   `gradientAscentStep`.

## Source & Attribution

- **Title**: Latent representation learning based model correction and uncertainty quantification for PDEs
- **Authors**: Wenwen Zhou, Xiaodong Feng, Ling Guo, and Hao Wu
- **Copyright**: Copyright © 2026 Wenwen Zhou, Xiaodong Feng, Ling Guo, and Hao Wu, retained under the Creative Commons Attribution 4.0 International license
- **Source**: https://arxiv.org/abs/2603.24948 (`arXiv:2603.24948v1`, `math.NA`, March 26, 2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`), https://creativecommons.org/licenses/by/4.0/ (full legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: The original preprint is licensed without warranties of any kind as set forth in Section 5 of CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: The Lean 4 modules in `Papers/arxiv_2603_24948/`, the umbrella module `Papers/arxiv_2603_24948.lean`, and the accompanying `README.md` files are an AI-generated mathematical formalization adapted from the source preprint `arXiv:2603.24948v1`. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All declarations in `Papers.arxiv_2603_24948` are proved in Lean under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s, zero external megatheorem
axioms, and zero unproven conjecture hypotheses.

The source paper is an applied computational methodology paper containing three numbered `remark`
environments and no numbered theorems, lemmas, propositions, or definitions; Sections 4 and
Appendix A present numerical simulation benchmarks (MATLAB `ode45`, finite-difference, and lattice
Boltzmann reference solvers, finite-iteration Adam optimization runs, and empirical comparisons
against Ensemble PINNs and B-PINNs). This formalization covers all analytical PDE/ODE formulations,
probabilistic latent-space equations, operator reductions, and closed-form benchmark identities in
Sections 2–4, while empirical training trajectories, finite-iteration optimizer curves, and
tabulated numerical error figures in Section 4 and Appendix A lie outside formal scope.

## Section-to-Module Mapping

| Paper section (`arXiv:2603.24948v1`) | Lean 4 module | Formalized content |
|:--- |:--- |:--- |
| §2.1 Model corrections in PINNs & §3.1 Remark 3.1 | `Papers.arxiv_2603_24948.PINNCorrection` | General boundary-value PDEs on `Ω ⊆ ℝ^d` (`PDEProblem`), Gaussian observation model (`noisyObservationLaw`), standard PINN loss (`pinnTotalLoss`), misspecification inconsistency (`pinnTotalLoss_pos_of_misspecified`), additive/operator-level correction (`modelDiscrepancy`, `correctedOperator`), finite-sample non-identifiability (`exists_distinct_corrections_same_pinnLoss`), and Remark 3.1 reduction (`remark_operator_correction_special_case`) |
| §2.2 & §3.1 Confidence-aware encoder & KL regularizer | `Papers.arxiv_2603_24948.ConfidenceEncoder` | Confidence-gated latent map `z₁(x, ω)` (`ConfidenceEncoder.encode`), induced Gaussian law `q_E(z₁ \mid x)` (`law_encode_eq_inducedLaw` and general covariance `law_encode_general_cov`), Gaussian-process preservation (`isGaussianProcess_encode`), exact closed-form KL divergence (`toReal_pointwiseKL_eq`), divergence to `∞` at `m_i(x) = 1` (`pointwiseKL_eq_top_of_confidence_one`), and unbiasedness of empirical log-density ratio estimation (`integral_empiricalPointwiseKL_eq_pointwiseKL`) |
| §3.1 Solution decoder, Remark 3.2 & §4 activations | `Papers.arxiv_2603_24948.IntegralOperatorDecoder` | Smoothness of `softplus`, `Real.tanh`, and `mish` (`contDiff_mish`), normalized Gaussian kernel positivity and unit mass (`integral_normalizedGaussianWeight_eq_one`), operator-norm bounds (`norm_integral_kernel_le`), deep integral neural operator stacks (`IntegralOperatorDecoder`), pointwise MLP specialization (`apply_eq_mlp_of_projMatrix_zero`), Remark 3.2 dual integral-operator decoders (`DualOperatorDecoders`), and a concrete 1D decoder on `[0, 1]` |
| §2.2, §3.1–§3.2 Coupled likelihood, Algorithm 1 & Remark 3.3 | `Papers.arxiv_2603_24948.CoupledLikelihood` | End-to-end `LVMGPCorrectionModel`, conditional Gaussian laws `(condLawU, condLawB, condLawF)` and forcing variance invariance (`variance_condLawF_eq`), Monte Carlo log-likelihood and KL-regularized training objectives (`mcDataObjective`, `totalTrainingObjective`), exact homoscedastic and small-noise reduction to sample-averaged corrected PINN loss (`mcDataObjective_homoscedastic_eq_const_sub_pinn`, `tendsto_neg_var_mul_mcDataObjective`), and local Taylor ascent for `gradientAscentStep` |
| §3.1–§3.2 Predictive UQ propagation, Remark 3.3 & §4 metric | `Papers.arxiv_2603_24948.UncertaintyQuantification` | Epistemic + aleatoric predictive variance decomposition (`variance_predictiveSolRV_eq_epistemic_add_aleatoric`), zero-noise epistemic reduction (`variance_predictiveSolRV_zero_noise`), shared-latent solution–correction covariance invariance (`cov_predictiveSolRV_correction`), corrected-forcing variance and negative-covariance reduction (`variance_correctedForcingRV`, `variance_sum_lt_of_neg_cov`), unbiasedness and Strong Law almost-sure convergence of `empiricalMean` and `empiricalVar`, and `relativeL2ErrorOn` |
| §4.1 ODE system & §4.2 Reaction-diffusion equation | `Papers.arxiv_2603_24948.ODEReactionDiffusion` | Logistic vs. cosine reaction ODE (`S1`–`S3`), exact `S3` discrepancy, impossibility of any constant-parameter `S2` fit for `f(t) = sin(3π t)` and `u(0) = 0` (`not_exists_lambda_misspec_eq_true_solution`), unconditional Grönwall uniqueness (`ode_solution_unique`), trajectory reconstruction stability (`ode_reconstructed_stability`), and 1D reaction-diffusion PDE (`S1`–`S3`), boundary compatibility, initial spatial curvature (`hasDerivAt_deriv_rdInitialCond`), and `S2` misspecification (`not_exists_lambda_rd_misspec_eq_true`) |
| §4.3 2D non-Newtonian channel & cavity flows | `Papers.arxiv_2603_24948.NonNewtonianFlows` | Power-law shear-rate tensor and viscosity (`powerLawViscosity`), exact differentiation and verification of the analytical channel velocity profile on all `ℝ` (`hasDerivAt_channelVelocity`, `channelVelocity_solves_powerLaw_pde`), exact closed-form Newtonian discrepancy specialized at `n = 1/4` to `4 μ₁ c⁴ \lvert y \rvert³ / μ₀⁴ + c` (`channelExactDiscrepancy_n_quarter`), impossibility of constant-viscosity Newtonian channel fit (`not_exists_const_viscosity_newtonian_channel`), lid-driven cavity boundary profile (`cavityLidVelocity`), 2D steady non-Newtonian vs. corrected Newtonian Navier–Stokes equivalence (`solvesCorrectedNewtonian_of_nonNewtonian`), and vanishing constitutive discrepancy for `C²` divergence-free constant-viscosity flows (`constitutiveDiscrepancy2D_eq_zero_of_const_viscosity`) |
