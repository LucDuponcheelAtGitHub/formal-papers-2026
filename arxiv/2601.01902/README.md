# An Energy-Stable Approach for Learning Derivative Operators from Noisy Data for Maxwell's Equations

> This formalization is of v7 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of `arXiv:2601.01902v7`
(`main_inline_references.tex`), covering semi-discrete energy
conservation and stability for skew-adjoint periodic convolution stencils in one-dimensional
Maxwell's equations (Proposition 2.1 and Corollary 2.2), constrained stencil-learning quadratic
programming and standard ADMM, the structure-preserving skew-parameterized ADMM solver (SP-ADMM,
eqs. (3.5)–(3.10) and Algorithm 1), exact matrix-exponential evolution and energy-drift
diagnostics, and variable-coefficient layered-medium Maxwell wave propagation with weighted
electromagnetic energy conservation (Section 4.11, eqs. (4.3)–(4.6)), together with supplementary
Fourier-symbol, time-stepping, modal diagonalization, and convergence theorems.

## Source & Attribution

- **Title**: *An Energy Stable Approach for Learning Derivative Operators from Noisy Data for
  Maxwells Equations* (compiled manuscript title: *An Energy-Stable Approach for Learning Derivative
  Operators from Noisy Data for Maxwell's Equations*)
- **Author(s)**: Victory C. Obieke, Ameh Emmanuel Sunday
- **Copyright**: Copyright © 2026 Victory C. Obieke, Ameh Emmanuel Sunday (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2601.01902 (`arXiv:2601.01902v7`); arXiv math.NA (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0)
  (https://creativecommons.org/licenses/by/4.0/, legal code:
  https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY
  4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules (`Papers/arxiv_2601_01902.lean` and
  `Papers/arxiv_2601_01902/*.lean`) and companion `README.md` are an AI-generated mathematical
  formalization adapted from `arXiv:2601.01902v7`. No endorsement by or affiliation with the
  original authors or copyright holders is implied.

## Scope & Coverage

Every declaration in `Papers.arxiv_2601_01902` is proved in Lean 4 under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`), with zero external `megatheorem` axioms and zero
open-conjecture hypotheses. The formalization covers the one-dimensional reduced Maxwell system
(eq. (2.3)), periodic convolution stencils, Proposition 2.1, and Corollary 2.2 (eqs. (2.4)–(2.7)),
the training system and deterministic constrained QP / standard ADMM formulation (eqs. (3.1),
(3.3)–(3.4)), the structure-preserving skew-parameterized ADMM solver (SP-ADMM, eqs. (3.5)–(3.10)
and Algorithm 1), exact matrix-exponential evolution, finite-difference moment recovery (Section
4.1), variable-coefficient layered-medium Maxwell equations (eqs. (4.3)–(4.6), Section 4.11), and
error/drift diagnostics across Sections 2–4 of `arXiv:2601.01902v7` in
`namespace Papers.arxiv_2601_01902`. The motivating 3D vector-calculus curl Maxwell equations
(eqs. (2.1)–(2.2)) reduced to the 1D model (eq. (2.3)) and the stochastic Gaussian noise sampling
distribution (eq. (3.2), $\eta \sim \mathcal{N}(0, \sigma^2 I)$) are outside scope; noisy targets
are formalized deterministically via arbitrary perturbed vectors `bNoisy` (`AnalyticalConvergence`).
Empirical Python/NumPy/SciPy numerical curves, wall-clock timings, and plots in Section 4 are
represented by their exact analytical counterparts: relative $L^2$ error and energy-drift
diagnostics (`relL2Error`, `relDiscreteEnergyDrift`), exact matrix-exponential trajectories
(`maxwellExpE`/`H`, `layeredMaxwellExpE`/`H`), exact continuous traveling-wave and right-going
layered-medium solutions, $O(\Delta x^2)$ truncation bounds, Tikhonov recovery bounds, and
concrete finite-grid witnesses.

## Module Guide

All declarations live in `namespace Papers.arxiv_2601_01902` and are re-exported by
[`Papers/arxiv_2601_01902.lean`](Papers/arxiv_2601_01902/):

| Paper section (`arXiv:2601.01902v7`) | Lean module | Key formalized results |
| :--- | :--- | :--- |
| Section 2.2 (`sec:stencils`, eqs. (2.4)–(2.7), Proposition 2.1, Corollary 2.2) & Section 3.2 (`Cw = 0`) | [`DiscreteOperators.lean`](Papers/arxiv_2601_01902/DiscreteOperators.lean) | Periodic grid `gridStep`/`gridPoint`, stencil index set `StencilIdx R`, periodic convolution `convOp` and circulant matrix `convMatrix` bridged to `Matrix.circulant` (`convMatrix_apply_of_le`, `convMatrix_eq_transpose_circulant`), skew-symmetric stencil equivalence (`isSkewAdjointWrt_convOp_iff_isSkewStencil`), Proposition 2.1 discrete energy conservation (`deriv_discreteEnergy_of_isSemiDiscreteMaxwell`, `discreteEnergy_eq_const_of_isSkewAdjoint`, `discreteEnergy_eq_const_of_isSkewStencil`), Corollary 2.2 squared-norm energy stability (`energy_stability_of_isSkewAdjoint`, `energy_stability_of_isSkewStencil`, `discreteL2NormSq_le_initial_of_isSkewStencil`), and full-row-rank linear constraint matrix `constraintMatrix` (`rank_constraintMatrix`). |
| Section 3.1–3.2 (`sec:learning`, eqs. (3.1), (3.3)) | [`StencilLearning.lean`](Papers/arxiv_2601_01902/StencilLearning.lean) | Periodic Fourier training fields (`fourierSeriesField`) and spectral differentiation (`spectralDeriv`), patch extraction (`extractPatch`), stacked design matrix `designMatrix` and target vector `targetVec` (`\eqref{eq:Awb}`), Tikhonov least-squares objective `lsObj`, strong convexity on `EuclideanSpace ℝ (StencilIdx R)`, and unique solvability of the full constrained QP `\eqref{eq:full-qP}` for $\lambda > 0$ (`existsUnique_isMinOn_qp_zero`, `existsUnique_isMinOn_qpEq_zero`). |
| Section 3.2 (projection & gradient helpers) | [`ConvexSolvers.lean`](Papers/arxiv_2601_01902/ConvexSolvers.lean) | Coordinatewise box projection `projBox` (`projBox_mem_boxSet`, `sub_projBox_dotProduct_le_zero`, `existsUnique_isMinOn_projBox`), least-squares gradient `lsGrad` and smoothness constant $L = \|A\|_2^2 + \lambda = \|A^\top A\|_2 + \lambda$, and supplementary affine-projection (`projEq`), projected gradient (`pgStep`) convergence bounds, and Nesterov (`nagStep`) momentum-schedule, feasibility, and fixed-point optimality results. |
| Section 3.2 (`\eqref{eq:full-qP}`–`\eqref{eq:kkt}`) | [`ADMM.lean`](Papers/arxiv_2601_01902/ADMM.lean) | Standard constrained ADMM saddle-point KKT nonsingularity (`isUnit_det_admmKKTMatrix`, `isUnit_det_admmKKTMatrix_constraintMatrix`), augmented Lagrangian subproblem optimality (`isMinOn_admmAugLag_iff_eq_admmPrimalUpdate`), and fixed-point optimality (`admmStep_fixedPoint_isMinOn`, `admmStep_fixedPoint_eq_unique_qp_min`). |
| Section 4.1 (`subsec:fd-recovery`) | [`FDRecovery.lean`](Papers/arxiv_2601_01902/FDRecovery.lean) | Finite-difference Taylor moment-constraint matrix `fdMomentMatrix` (`rank_fdMomentMatrix = 3`) and exact recovery of `centeredDiffStencil` via KKT and ADMM (`fdMoment_qp_recovery`, `fdMoment_admm_recovery_lam_zero`). |
| Section 3.3 (eq. (3.5)) | [`SPADMMMatrix.lean`](Papers/arxiv_2601_01902/SPADMMMatrix.lean) | Skew parameterization matrix $S$ (`skewParamMat`, `isSkewStencil_skewParamMat_mulVec`, `constraintMatrix_mulVec_skewParamMat_mulVec`, `skewParamMat_transpose_mul_self`, injectivity and surjectivity onto skew stencils). |
| Section 3.3 (eq. (3.6)) | [`SPADMMParam.lean`](Papers/arxiv_2601_01902/SPADMMParam.lean) | Reduced box set `spBoxSet`, reduced design matrix `spDesignMatrix`, reduced objective `spObj`, gradient `spGrad`, and expansion `spObj_add_eq`. |
| Section 3.3 (eqs. (3.7)–(3.10), Algorithm 1 `alg:sp-admm`) | [`SPADMMUpdate.lean`](Papers/arxiv_2601_01902/SPADMMUpdate.lean) | Positive-definite primal linear system (`isUnit_det_spSysMatrix`, `isMinOn_spAugLag_iff_eq_spPrimalUpdate`), over-relaxed ADMM updates `\eqref{eq:sp-a-update}`–`\eqref{eq:sp-u-update}` (`spRelax`, `spProjBox`, `spAdmmStep`), Algorithm 1 iteration (`spAdmmIter`, `spAdmmOutput`) with by-construction skew-adjointness and Corollary 2.2 energy stability for every iterate (`energy_stability_spAdmmOutput`), and fixed-point optimality (`spAdmmStep_fixedPoint_isMinOn`). |
| Section 3.3 (`\eqref{eq:sp-problem}`, `alg:sp-admm`) | [`SPADMM.lean`](Papers/arxiv_2601_01902/SPADMM.lean) | Equivalence and uniqueness bridge linking `spBoxSet`/`spObj` to `qpFeasibleSet`/`lsObj` at $\lambda/2$ (`spObj_eq_lsObj_half_lam`, `existsUnique_isMinOn_spObj`, `spAdmmOutput_mem_qpFeasibleSet_of_pos`, `spAdmmStep_fixedPoint_eq_unique_sp_min`). |
| Section 3.2 (solver witness) | [`ConvexSolverWitness.lean`](Papers/arxiv_2601_01902/ConvexSolverWitness.lean) | Intended-domain non-vacuity witness on `N = 4`, `R = 1` connecting `pgStep`, `nagStep`, and `admmStep` to `witnessOptimalStencil` (`convex_solvers_witness_four_one`). |
| Section 4.1 (FD recovery witness) | [`FDRecoveryWitness.lean`](Papers/arxiv_2601_01902/FDRecoveryWitness.lean) | Intended-domain Section 4.1 FD moment recovery and ablation witness on `N = 4`, `R = 1` (`fd_recovery_witness_four_one`). |
| Section 3.3 (SP-ADMM witness) | [`SPADMMWitness.lean`](Papers/arxiv_2601_01902/SPADMMWitness.lean) | Intended-domain Section 3.3 Algorithm 1 witness on `N = 4`, `R = 1` (`spAdmm_witness_four_one`). |
| Sections 2.1, 4 & 4.11 (`subsec:layered-medium`, eqs. (4.3)–(4.6)) | [`LayeredMedium.lean`](Papers/arxiv_2601_01902/LayeredMedium.lean) | Relative energy drift diagnostic (`relEnergyDrift`, `relDiscreteEnergyDrift_eq_zero_of_isSkewStencil`), exact matrix-exponential semi-discrete evolution (`maxwellExpE`/`H`, `isSemiDiscreteMaxwell_maxwellExp`, `discreteEnergy_maxwellExp_eq_of_isSkewStencil`), piecewise constant permittivity `layeredPermittivity` (`\eqref{eq:layered-eps}`), initial Gaussian pulse `layeredInitialE` and consistent right-going magnetic field `layeredInitialH` (`\eqref{eq:layered-initial-E}`–`\eqref{eq:layered-initial-H}`) with exact continuous PDE verification on $\{x < x_I\}$ (`isLayeredContinuousMaxwellOn_layeredRightWave`), semi-discrete layered-medium Maxwell system and exact weighted discrete electromagnetic energy conservation (`weightedDiscreteEnergy_eq_const_of_isSkewStencil`, `relWeightedEnergyDrift_eq_zero_of_isSkewStencil`, `layeredMaxwell_norm_bound_of_isSkewStencil`), layered matrix-exponential solver (`isSemiDiscreteLayeredMaxwell_layeredMaxwellExp`), and concrete interface witness (`layeredMedium_witness_four_one`). |
| Supplementary (Section 2.2 Fourier analysis) | [`SpectralCFL.lean`](Papers/arxiv_2601_01902/SpectralCFL.lean) | Stencil Fourier symbol `stencilSymbol` (`stencilSymbol_skew_eq_two_I_mul_sum_sin`), discrete Fourier diagonalization on `ZMod N` (`dft_convOpℂ_eq_stencilSymbol_mul`, `unitaryDFT_convOpℂ_eq_stencilSymbol_mul`), numerical wave speed `maxWaveSpeed`, and skew-Hermitian Maxwell block operators (`maxwellBlockMatrix`, `maxwellFourierBlock_eigen_imag`). |
| Supplementary (Section 2.2 time stepping) | [`TimeStepping.lean`](Papers/arxiv_2601_01902/TimeStepping.lean) | Staggered and scalar leapfrog CFL stability and boundary-endpoint growth (`bounded_staggeredLeapfrogMode_of_cfl`, `bounded_of_isScalarLeapfrog_lt_one`), unconditional Crank–Nicolson solvability and exact discrete energy preservation (`existsUnique_isCrankNicolsonStep`, `discreteEnergy_cnStep_iterate`), and unimodular Cayley dispersion factor (`norm_cnDispersionFactor_stencilSymbol_eq_one`). |
| Supplementary (Section 3.2 modal conservation) | [`LearnedSpectral.lean`](Papers/arxiv_2601_01902/LearnedSpectral.lean) | Unitary Fourier–Hadamard diagonalization (`maxwellUnitaryMatrix_mem_unitaryGroup`, `conjTranspose_mul_maxwellBlockMatrix_mul`), Parseval–Plancherel modal energy decomposition (`discreteEnergy_eq_sum_norm_modalCoeff`), and mode-by-mode energy conservation for QP-optimal stencils (`learned_stencil_spectral_of_isQPSolution`). |
| Section 4 (`sec:experiments`, eqs. (4.1)–(4.2)) | [`AnalyticalConvergence.lean`](Papers/arxiv_2601_01902/AnalyticalConvergence.lean) | Relative $L^2$ error diagnostic (`relL2Error`) and constraint residual (`eqResidualNorm`), continuous 1D Maxwell traveling-wave and d'Alembert solutions (`isContinuousMaxwell_travelingWave`, `isContinuousMaxwell_dalembertWave`), $O(\Delta x^2)$ centered finite-difference truncation error (`centeredDiffStencil_grid_truncation_order_two`), Tikhonov recovery bounds (`nonstandard_tikhonov_error_bound`), and noisy unconstrained-vs-constrained energy-stability separation witness (`noisy_unconstrained_vs_qp_separation_witness`). |

## Formalization Notes

None.
