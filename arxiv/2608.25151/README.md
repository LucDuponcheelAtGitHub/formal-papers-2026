# Formalization of *"No Free Compression in Quantum Relaxations for Optimization"*

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Stuart Hadfield, *"No Free Compression in Quantum Relaxations for Optimization"* (`arXiv:2608.25151`), covering all definitions, propositions, theorems, and analytical supplemental results unconditionally under standard Lean axioms.

## Source & Attribution

- **Title**: *No Free Compression in Quantum Relaxations for Optimization*
- **Author(s)**: Stuart Hadfield
- **Copyright**: Copyright © 2026 Stuart Hadfield (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2608.25151 (`arXiv:2608.25151`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Structure

All declarations live in `namespace Papers.arxiv_2608_25151` and are re-exported by `Papers/arxiv_2608_25151.lean`:

| Module | Contents |
|---|---|
| `SkewNormalForm.lean` | Real skew-symmetric $2\times 2$ block normal form (`exists_orthogonal_skewBlock2x2`, `exists_specialOrthogonal_skewBlock2x2`), covariance spectrahedron $\mathcal{K}_n$ (`covarianceBody`), and spectrahedral/Frobenius/ray properties (Eq. (4), Eq. (9), Eq. (12), Eq. (S2)–(S3), Eq. (S8), Eq. (S34)). |
| `MajoranaSystem.lean` | Canonical anticommutation relations (`MajoranaSystem`), concrete $n$-qubit Jordan–Wigner realization (`jordanWignerMajorana`), orthogonal rotations (`MajoranaSystem.transform`), and Cartan–Dieudonné lifting of $SO(2n)$ to fermionic Gaussian unitaries (`exists_gaussianUnitary_of_mem_specialOrthogonalGroup`, §SI). |
| `GaussianCompleteness.lean` | Covariance matrix $\Gamma(\rho)$ (`covarianceMatrix`), canonical product Gaussian states (`canonicalGaussianState`), **Proposition 1 (Gaussian completeness)** (`gaussian_completeness`, `gaussian_quadExpectation_image_eq`), and exact quadratic Majorana Hamiltonian spectrum and operator norm (`quadHamiltonian_spectrum_eq`, `l2_opNorm_quadHamiltonian_eq_sum`, Eq. (S16)–(S17), Eq. (S35)). |
| `TournamentSpectrum.lean` | Sign patterns, skew-adjacency tournament matrices $T_x$ (`tournamentMatrix`, `transitiveTournament`), switching/relabeling equivalence (`IsSwitchingRelabelingEquiv`), Fourier diagonalization of $T_{\mathrm{tr}}$ (`transitiveTournament_opNorm`), and a self-contained proof of Deng et al. (2018) (`tournament_opNorm_le_cot_and_eq_iff`, Eq. (10), Eq. (S7)–(S9)). |
| `ExactMajoranaMargin.lean` | Rank-two dual certificate weights (`certWeight`, `certMatrix`, `sum_certWeight_eq_one`, `re_trace_mul_quadHamiltonian_certMatrix_le`), **Theorem 1 (Exact universal Majorana margin)** (`exact_majorana_margin`), asymptotics (`tan_pi_div_four_mul_bounds`, `tan_pi_div_four_mul_tendsto_one`), small-$n$ values (`exact_majorana_margin_small`), and the $n = 2$ margin-versus-incompatibility separation (`margin_vs_incompatibility_separation`, §SIX). |
| `TypicalMargin.lean` | Frobenius envelope (`sum_sq_quadOp_eq_half_frob`, `sum_sq_quadOp_le`), per-target bound $\delta_x \le 1/\sqrt{2n-1}$ (`majoranaTargetMargin_le_inv_sqrt`), deterministic lower bound $\|T_x\|_{\mathrm{op}} \ge \sqrt{d-1}$ (`sqrt_sub_one_le_tournamentMatrix_opNorm`), and finite-sample sub-Gaussian concentration (`random_tournament_opNorm_concentration`, `typical_majorana_margin_concentration`, §SIII Eq. (S19)–(S21)). |
| `InformationBounds.lean` | Base-2 binary entropy and Pinsker inequality (`binEntropyBits`, `one_sub_binEntropyBits_eq_bernoulli_kl`, `one_sub_binEntropyBits_ge_sq_div_two_log_two`), Holevo superadditivity (`sum_holevoInformation_coord_le`), master QRAC budget (`qrac_coordinate_budget`), **Proposition 2** (`coordinate_information_budget`), generic margin bounds (`generic_margin_bound_of_encoding`, `generic_universalMargin_bound`, `genericUniversalMargin_le_sqrt`), Pauli-$Z$ tightness for $m \le n$ (`pauliZ_universalMargin_eq_one`), and **Proposition S1** (`width_copy_bound`, §SIV & §SVII Eq. (S22)–(S28)). |
| `MinimaxAndApplications.lean` | Sion minimax characterization (`sion_minimax_targetMargin`, `sion_minimax_universalMargin`, Eq. (16), §SVIII Eq. (S31)–(S33)), spin-reversal gauge family (`isingGaugeEnergy_eq_reweighted`, `isingGauge_uniqueOpt`, `isingGauge_fixedFamily_margin_bound`, §SV), odd monotone and $\tanh$ nonlinear rescaling bounds (`nonlinear_decoder_threshold_bound_general`, `nonlinear_decoder_threshold_bound_majorana`, `tanh_rescaling_bound_general`, `tanh_rescaling_bound_majorana`, §SVI Eq. (18)–(20)), single-coordinate promise copy lower and upper bounds (`rootFidelity_kronPow_promiseState`, `single_coordinate_copy_lower_bound`, `majorana_single_coordinate_copy_lower_bound`, `direct_measurement_majority_error_le`, §SVII Eq. (S29)–(S30)), and concrete $2$-qubit Jordan–Wigner witnesses (`concrete_two_qubit_majorana_witness`). |

## Claim-to-Declaration Map

| Paper Claim / Equation | Lean 4 Declaration (`Papers.arxiv_2608_25151.*`) |
|---|---|
| Covariance matrix & body $\mathcal{K}_n$ (Eq. (3)–(4), (S1)–(S3)) | `covarianceMatrix`, `covarianceBody`, `mem_covarianceBody_iff_posSemidef` |
| **Proposition 1 (Gaussian completeness)** (Eq. (5), §SI (S4)–(S5)) | `gaussian_completeness`, `gaussian_quadExpectation_image_eq`, `exists_fermionicGaussian_covarianceMatrix_eq` |
| **Theorem 1 (Exact universal Majorana margin)** (Eq. (7)–(11), §SII) | `exact_majorana_margin`, `exact_majorana_margin_small`, `tan_pi_div_four_mul_bounds`, `tan_pi_div_four_mul_tendsto_one` |
| Sharp tournament skew-spectral bound & uniqueness (Eq. (10), (S9)) | `tournament_opNorm_le_cot_and_eq_iff`, `transitiveTournament_opNorm` |
| Rank-two dual certificate & quadratic spectrum (Eq. (11), (S10)–(S18)) | `sum_certWeight_eq_one`, `re_trace_mul_quadHamiltonian_certMatrix_le`, `quadHamiltonian_spectrum_eq`, `l2_opNorm_quadHamiltonian_eq_sum` |
| Frobenius envelope & typical random-target margin (Eq. (12), §SIII (S19)–(S21)) | `sum_sq_quadOp_le`, `majoranaTargetMargin_le_inv_sqrt`, `sqrt_sub_one_le_tournamentMatrix_opNorm`, `random_tournament_opNorm_concentration`, `typical_majorana_margin_concentration` |
| **Proposition 2 (Coordinate information budget)** (Eq. (13)–(14), §SIV (S22)–(S26)) | `coordinate_information_budget`, `one_sub_binEntropyBits_eq_bernoulli_kl`, `one_sub_binEntropyBits_ge_sq_div_two_log_two` |
| Generic margins & Sion minimax (Eq. (15)–(16), §SVIII (S31)–(S33)) | `genericTargetMargin`, `genericUniversalMargin`, `sion_minimax_targetMargin`, `sion_minimax_universalMargin` |
| Generic universal margin bound & $m \le n$ tightness (Eq. (17), (S27)) | `generic_margin_bound_of_encoding`, `generic_universalMargin_bound`, `genericUniversalMargin_le_sqrt`, `pauliZ_universalMargin_eq_one` |
| Spin-reversal gauge family (§SV) | `isingGaugeEnergy_eq_reweighted`, `isingGauge_uniqueOpt`, `isingGauge_fixedFamily_margin_bound` |
| Nonlinear decoders & $\tanh$ rescaling (Eq. (18)–(20), §SVI) | `nonlinear_decoder_threshold_bound_general`, `nonlinear_decoder_threshold_bound_majorana`, `tanh_rescaling_bound_general`, `tanh_rescaling_bound_majorana` |
| **Proposition S1 (Width–copy bound)** (Eq. (21), §SVII (S28)) | `width_copy_bound`, `qrac_coordinate_budget`, `isDensityMatrix_kronPow` |
| Single-coordinate sign-recovery copy complexity (§SVII (S29)–(S30)) | `rootFidelity_kronPow_promiseState`, `single_coordinate_copy_lower_bound`, `majorana_single_coordinate_copy_lower_bound`, `direct_measurement_majority_error_le` |
| Margin vs. joint-measurement incompatibility separation (§SIX, Eq. (S34)–(S35)) | `margin_vs_incompatibility_separation`, `smul_mem_covarianceBody_iff` |

## Upstream Libraries Reused

- **CslibFrontier**: `Cslib.Quantum.IsDensityMatrix`, `pureState`, `POVM`, `POVM.ofObservable`, `POVM.densityProb`, `POVM.measureDensity`, `holevoInformation`, `classicalQuantumState`, `mutualInformation_classicalQuantumState_prod`, `relativeEntropy_sum_smul_le`, `holevoInformation_le_logb_card`, `mutualInfo_measureDensity_le_holevoInformation`, `rootFidelity`, `traceDistance`, `traceDistance_le_sqrt_one_sub_rootFidelity_sq`, `helstrom_success_le`, `Cslib.Probability.PMF.conditionalEntropy_le_binEntropy_add_mul_logb`, `Cslib.Metric.internalCoveringNumber_closedBall_toNat_le`, and `Matrix.PosSemidef.trace_mul_nonneg`.
- **TauCeti**: `Matrix.sum_sum_norm_sq_le_card_mul_l2_opNorm_sq`, `Matrix.IsHermitian.l2_opNorm_eq_norm_eigenvalues`.
- **Mathlib**: `Mathlib.Topology.Sion` (`Sion.exists_isSaddlePointOn`), `Mathlib.Analysis.SpecialFunctions.BinaryEntropy` (`Real.binEntropy`), `Mathlib.Analysis.Matrix.Spectrum`, `Mathlib.Analysis.Matrix.Order`, and `Mathlib.Analysis.Complex.ExponentialBounds`.
