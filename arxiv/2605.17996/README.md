# McLachlan-Projected Reduced Dynamics for Ill-Posed Schrödingerized Backward Diffusion

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Jeongbin Jo, *McLachlan-projected reduced dynamics for ill-posed Schrödingerized backward diffusion* (`arXiv:2605.17996v1`).

## Formalization Notes

None.

### Standing-Convention Notes

- **Time nonnegativity in sampled trajectory perturbation (`Proposition 1`, Eq. (24))**: The trajectory perturbation bound $\lVert \widehat{c}(t) - c(t)\rVert_2 \le t \sqrt{\kappa(S)\kappa(\widehat{S})} \, \lVert \widehat{G} - G\rVert_2 \, \lVert c(0)\rVert_2$ is stated for $t \ge 0$, matching the integration horizon $0 \le t \le T$ fixed in Section II.C (`Assumption 1`).
- **Hermitian symmetry of sampled pencils (`Proposition 1`)**: As established in Sections III and V, the exact pencil $(S, H_K) = (V^\dagger V, V^\dagger H V)$ satisfies $S \succ 0$ and $H_K^\dagger = H_K$, and the sampled estimators $(\widehat{S}, \widehat{H}_K) = (S + \Delta S, H_K + \Delta H)$ are Hermitian; the formalization states Hermiticity of $(H_K, \Delta S, \Delta H)$ and positive definiteness of $S$ explicitly so that $S^{1/2}$ and $\widehat{S}^{1/2}$ yield Hermitian similarity generators $L^{-1} H_K L^{-1}$ and $\widehat{L}^{-1} \widehat{H}_K \widehat{L}^{-1}$.
- **Spatial reconstruction operator norm (`Corollary 2`, Eq. (27))**: The symbol $\lVert \mathcal{I}_h\rVert_2$ in Eq. (27) denotes the induced operator norm $\lVert \mathcal{I}_h\rVert_{\mathbb{C}^{N_h} \to X}$ of the bounded linear reconstruction map $\mathcal{I}_h : \mathbb{C}^{N_h} \to X$ introduced in Section II.A.

## Source & Attribution

- **Title**: *McLachlan-projected reduced dynamics for ill-posed Schrödingerized backward diffusion*
- **Author(s)**: Jeongbin Jo
- **Copyright**: Copyright © 2026 Jeongbin Jo (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2605.17996 (`arXiv:2605.17996v1`); arXiv math.NA (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Mathematical coverage**: All analytical definitions, assumptions, theorems, propositions, corollaries, and structural remarks in Sections II–V of `arXiv:2605.17996v1`—together with the concrete warped-phase Fourier lift instantiation and spectral eigenvalue flooring regularization from Section VI—are formalized on canonical complex Euclidean and matrix carriers (`EuclideanSpace ℂ n`, `Matrix m n ℂ`, `Matrix.PosDef`, `Matrix.IsHermitian`, `Matrix.unitaryGroup`, and `ContinuousLinearMap`). Empirical Qiskit Aer finite-shot simulator runs and plotted curves (`fig:numerics_combined` in Section VI) are outside formal proof scope.

## Formalization Architecture

- `Papers/arxiv_2605_17996.lean`: Root export module re-exporting the entire formalization.
- `Papers/arxiv_2605_17996/BackwardDiffusion.lean`: Section II (`Problem setting and lifted realization`) and Section VI concrete 1D model instantiation: homogeneous and inhomogeneous semidiscrete linear flows, spatial discretization error $\varepsilon_{\mathrm{space}}$, 1D backward diffusion semidiscrete generator $A_h = -\nu D_h \succeq 0$ with exact Discrete Sine Transform (DST-I) diagonalization and exponential modal blow-up, matched classical spectral low-pass and Tikhonov regularizers, the Schrödingerized lift–recovery interface (`IsLiftRealization`), and explicit warped-phase Fourier lift realizations including the benchmark parameters $(N_x = 7, Q = 16, \nu = 0.05, T = 0.3)$.
- `Papers/arxiv_2605_17996/ProjectedDynamics.lean`: Section III (`McLachlan-projected lifted dynamics`), Section IV.A (`Projection defect` and `Recovered-state error for a fixed frame`), Section V (`Estimator cost and resource accounting`), and the Section VI snapshot frame: McLachlan residual functional $\mathcal{J}(\dot c; c)$, four-way equivalence between global residual minimization, projected pencil ODE $i S \dot c = H_K c$, projected state flow $i \dot\Psi_m = P_V H \Psi_m$, and Galerkin orthogonality $V^\dagger(\dot\Psi_m + i H \Psi_m) = 0$, Gram-norm conservation $\frac{d}{dt}(c^\dagger S c) = 0$, orthonormal reduction, classical linear projection specialization, Arnoldi and snapshot-frame projection defects, fixed-frame lifted and recovered error bounds, Pauli linear-combination decompositions, and ancilla-$|0\rangle_a$ real and imaginary Hadamard-test schematics.
- `Papers/arxiv_2605_17996/ErrorDecomposition.lean`: Section IV.B (`Sampled pencil perturbations`), Section IV.C (`Total error decomposition`), and Section VI.B (`Masking Hamiltonian Shot Noise`): left-preconditioned Neumann generator perturbation bound $\lVert \widehat G - G\rVert_2$, condition-number trajectory perturbation bound $\lVert \widehat c(t) - c(t)\rVert_2 \le t\sqrt{\kappa(S)\kappa(\widehat S)}\lVert \widehat G - G\rVert_2 \lVert c(0)\rVert_2$, orthonormal-frame conditioning simplification, total four-layer physical error decomposition $\lVert u(t) - \widetilde u_m(t)\rVert_X$, and spectral eigenvalue flooring regularization $S_\star, \widehat S_\star$ restoring $\lVert S_\star^{-1}(\widehat S_\star - S_\star)\rVert_2 < 1$.

## Correspondence with `arXiv:2605.17996v1`

| Paper Reference | Formal Declaration(s) (`Papers.arxiv_2605_17996.*`) |
|:--- |:--- |
| Section II.A, Eq. (2)–(4), (7) | `semidiscreteFlow`, `spaceDiscretizationError`, `inhomogeneousSemidiscreteFlow` |
| Section II.B, Eq. (6) & classical filters | `backwardDiffusionGen`, `exists_unit_mode_backwardDiffusion_norm_gt`, `spectralLowPassPropagator`, `tikhonovBackwardFilter` |
| Section II.C, Assumption 1 & Eq. (8)–(9) | `IsLiftRealization`, `liftedInitialState`, `liftedState`, `isLiftRealization_backwardDiffusion_fourierLift` |
| Section III, Eq. (10)–(11) & Definition 1 | `Matrix.mclachlanGram`, `Matrix.mclachlanProjOp`, `Matrix.mclachlanRangeProj`, `reducedAnsatz`, `Matrix.mclachlanResidual` |
| Section III, Theorem 1 (Eq. (13)–(15)) | `projected_coefficient_dynamics_general`, `projected_coefficient_dynamics`, `Matrix.mclachlan_variational_tfae` |
| Section III, Corollary 1 & Remark 1 | `gram_norm_deriv_eq_zero`, `gram_norm_conserved`, `orthonormal_projected_schrodinger`, `classical_galerkin_projection_iff` |
| Section IV.A, Definitions 2–3 & Remark 2 | `Matrix.mclachlanDefect`, `Matrix.mclachlanCumulError`, `arnoldi_projection_defect`, `snapshotFrame` |
| Section IV.A, Theorem 2 (Eq. (19)–(20)) | `fixed_frame_lifted_error_bound`, `fixed_frame_recovered_error_bound`, `fixed_frame_recovered_error_bound_stateFlow` |
| Section IV.B, Proposition 1 (Eq. (23)–(24)) | `sampled_generator_perturbation_bound`, `sampled_coefficient_perturbation_bound`, `sampled_coefficient_perturbation_bound_combined`, `orthonormal_frame_sampled_generator_perturbation_bound` |
| Section IV.C, Corollary 2 (Eq. (27)) | `sampledReducedState`, `projectionError`, `samplingError`, `recoveredSampledApprox`, `layered_physical_error_bound`, `layered_physical_error_bound_with_sampling` |
| Section V, Pauli sum & Figure 1 | `unitaryPreparedFrame_mclachlanProjOp_sum_apply`, `hadamardTest_overlap_block`, `hadamardTest_pauli_transition_block` |
| Section VI, benchmark & spectral floor | `isLiftRealization_benchmark_N7_Q16`, `fixed_frame_recovered_error_bound_benchmark_N7_Q16`, `floored_sampled_pencil_perturbation_bound`, `floored_regularization_regimes_benchmark` |
