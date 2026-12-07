# Tropical QFT and the sine-Gordon model (`arXiv:2610.12653v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Tropical QFT and the sine-Gordon model* by Michael Borinsky, Jury Radkovski, and Suriyah Rajalingam Kannagi ([arXiv:2610.12653](https://arxiv.org/abs/2610.12653), version `v1`).

## Source & Attribution

- **Title**: *Tropical QFT and the sine-Gordon model*
- **Author(s)**: Michael Borinsky, Jury Radkovski, Suriyah Rajalingam Kannagi
- **Copyright**: Copyright © 2026 Michael Borinsky, Jury Radkovski, Suriyah Rajalingam Kannagi (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2610.12653 (`arXiv:2610.12653v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` (`## Formalization Notes`) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Notes

None.

## Overview & Scope

Every mathematical construction, equation, identity, asymptotic bound, and theorem across Sections 2.1–2.5 and Sections 3.1–3.13 of `sine_gordon_tr.tex` (1,747 lines, `arXiv:2610.12653v1`) is formalized in `namespace Papers.arxiv_2610_12653` and re-exported by [`Papers/arxiv-2610.12653.lean`](Papers/arxiv_2610_12653/). Numerical plot figures (`fig:profiles*`, `fig:galerkin_profiles`, `fig:derivativedata*`, and the numerical integration trajectories in `fig:trajinst`) represent empirical/numerical evaluations and are omitted, while the underlying Galerkin ODE system, Lukyanov–Zamolodchikov integral, recursive perturbation series, and instanton equations are formalized in full.

### Paper Modules (`Papers/arxiv-2610.12653/`)

| Module | Sections | Scope & Key Declarations |
| --- | --- | --- |
| `ScaleInvariant2D.lean` | §2.5 | Scale-invariant free-energy and effective-action ODEs (`IsScaleInvFreeEnergy`, `IsScaleInvEffectiveAction`), $D = 2$ Newton potential $V(x) = -x - \frac{1}{2}\log\lvert 1 - 2x \rvert$, Lambert-$W$ turning points (`turningPointNeg`, `turningPointPos`, `nonperiodicTurningPoint`), and non-zero witnesses |
| `ScaleInvariantPeriodic.lean` | §2.5 | Bounded periodic solutions (`scaleInvPeriodicSol`, `scaleInvSymmetricPeriodicSol`), period function `scaleInvPeriod` via Chicone–Schaaf monotonicity (`strictMonoOn_scaleInvPeriod`, `schaafQuantity_scaleInvPotential`), limits `tendsto_scaleInvPeriod_zero`, `tendsto_scaleInvPeriod_atTop`, and small-energy cosine asymptotics |
| `ScaleInvariantIRFlow.lean` | §2.5, §3.10 | Unbounded solutions (`nonperiodicSol`), global solution dichotomy (`scaleInvEffectiveAction_dichotomy`), and IR fixed-point energy (`irFixedPointEnergy`, `bijOn_irFixedPointEnergy`, `tendsto_irFixedPointEnergy_{zero,sqrt_two}`, `irFixedPoint_periodic_solution`) |
| `TropicalLoop.lean` | §§2.1–2.4 | Formal potential `formalPotential`, multivariable tropical loop operator `tropicalLoopOp`, $\hbar$-scaling `hbarRescale`, PDE predicates (`SolvesTropical{Loop,FreeEnergy,Partition}Eq`), Legendre/exponential bridges, $D = 0$ linearization, Schwinger parametric IR divergence/integrability, Hepp evaluations of propagators/cycles/tadpoles/theta/banana graphs, and open-domain $D = 2$ witnesses |
| `SineGordonPerturbative.lean` | §§3.1–3.3 | Monomial coupling reduction (`solvesBareSGLoopEq_of_solvesTropicalLoopEq`), bare potential kernel (`sgPotential_in_kernel_PDsG`), perturbative 16-coefficient expansion (`sgPertCoeff`, `sgFormalP_D_sgPertSeries`), daisy-loop factorization (`heppBound_daisyLoopGraph`), dimensional-regularization diagram evaluations, and Borel–exponential resummation `alphaRen` |
| `SineGordonRenormalized.lean` | §3.4 | Renormalized coupling `renAlpha`, $\varepsilon$-regulated and $D = 2$ renormalized loop operators (`prenEpsOp`, `prenOp`), vacuum counterterm subtraction (`solvesRegRenSGLoopEq_sub_vacuumCounterterm`), $\varepsilon \to 0$ limit (`solvesRenSGLoopEq_of_tendsto_reg`), order-3 coefficients, and `O(g^4)`/`O(g^6)`/`O(g^8)` Taylor asymptotics |
| `SineGordonRGAmbiguity.lean` | §§3.5–3.6 | Additive scheme-shift ambiguity (`shiftAmbiguityTerm`, `solvesRenSGLoopEq_shift_iff`), multiplicative $\alpha_{\mathrm{ren}}$ rescaling (`rescaledEffectiveAction`, `solvesRenSGLoopEq_rescaled`), minimal-subtraction $\beta$-functions (`betaAlphaRen`, `betaGSq`), sign trichotomy around $g^2 = 2$, and Coleman $8\pi$ dictionary (`betaAlphaRen_sg_dictionary`) |
| `SineGordonResummation.lean` | §3.7 | One-loop cycle series (`hasSum_oneLoop_cycle_series`), $h$-coordinate cleared PDE (`SolvesRenSGLoopEqH`, `solvesRenSGLoopEq_of_hCoord`), two-loop residual bound (`clearedPDEH_gammaHTwoLoop_isBigO`), leading-log resummation (`hasSum_gammaLeadingLog`), and exact $O(\alpha_{\mathrm{ren}}^2)$ resummation |
| `ConvergenceBounds.lean` | §3.8 | Resonant/non-resonant coupling predicates (`IsNonResonantCoupling`, `IsEvenNonResonantCoupling`), recursive Fourier coefficients `renAnsatzCoeff`, uniqueness, Catalan majorant bounds (`renModeWeight_le_catalanMajorant`, `renModeWeight_le_pow`), and convergence radius `convergenceRadius` |
| `ConvergenceTheorem.lean` | §§3.8–3.9 | Uniform Fourier convergence (`tendstoUniformly_renEffectiveActionPartial`), termwise $\varphi$- and $\alpha$-differentiation, Main Theorem `thm_convergence` and `thm_convergence_of_even_nonResonant` (`thm:convergence`), pole density outside $[0, 2]$ (`renModeB_poles_dense`), and finite-mode Galerkin ODE projection (`SolvesGalerkinODE`, `solvesGalerkinODE_iff_mode_projection`, `galerkinZeroModeShifted`) |
| `LargeOrderPerturbative.lean` | §§3.11–3.12 | Lukyanov–Zamolodchikov integral `lzFormula` and integrability `lzIntegrand_integrableOn`, graph $\alpha$-power counting (`graph_alpha_power_counting`), tree and one-loop coefficient functions `hatF0`, `instantonMassM`, `hatF1`, multi-loop recursion `IsLoopOrderSolution`, and Borel transform pole identity |
| `LargeOrderRecursion.lean` | §3.12 | Exact smooth recursive $g^2$-order derivatives `hatLoopEvenDeriv`, minimal-subtraction scheme choice (`hatLoopEvenDeriv_scheme_choice`), Leibniz-product ODE (`hatLoopEvenDeriv_satisfies_leibniz_ode`), and rational 2-point (`0, 0, 1, 35/16, 1253/216`) and 4-point (`0, 1, 3, 19/2, 1919/48`) expansions |
| `LargeOrderInstanton.lean` | §3.13 | Factorial-over-power two-branch Ansatz (`instantonTwoBranch`), Hamilton–Jacobi equation (`SolvesInstantonHJ`, `transseries_leading_hj`), Euler–Lagrange and characteristic action identity (`SolvesInstantonEL`, `action_eq_integral_lagrangian_of_HJ`), singular surface $\Sigma = \{M = 0\}$ and its minimum $(\pi, -\log 2)$, cubic vanishing $p = 3$ and launch velocity $-2\tan(x_0/2)$, regularized $r$-system (`SolvesInstantonRSystem`, `instantonRSystem_action_integral`), and Picard–Lindelöf open-interval witnesses |

### Reusable Foundation Modules (`PaperLib/`)

| Module | Role |
| --- | --- |
| `PaperLib.Analysis.PlanarHamiltonian.SchaafPeriod` | Schaaf's period-monotonicity criterion (`ODE.schaafQuantity` and strict monotonicity of planar Hamiltonian periods), complementing `SeparablePeriod` and `ChiconePeriod` |
| `PaperLib.Combinatorics.Graph.HeppBound` | Symmetric Hepp invariant `Graph.heppOmega`, `Graph.heppBound`, and `Graph.heppBoundEval` for connected multigraphs |
| `PaperLib.Combinatorics.Graph.HeppCycle` | Cyclic multigraph `Graph.cyclicMultigraph` and exact rational/real Hepp evaluation $n / (n - D/2)$ |
| `PaperLib.Combinatorics.Graph.HeppFactorization` | Bridge/block factorization and deletion-contraction rules for `Graph.heppBound` |
| `PaperLib.Combinatorics.Graph.HeppTheta` | Generalized theta multigraph `Graph.thetaGraph`, `Graph.banana`, and their rational/real Hepp evaluations |

Additional reused `PaperLib` modules: `PaperLib.Analysis.SpecialFunctions.LambertWBranches`, `PaperLib.Analysis.PlanarHamiltonian.{ChiconePeriod,SeparablePeriod}`, `PaperLib.Combinatorics.Graph.Tree`, and `PaperLib.RingTheory.MvPowerSeries.Derivation`.

## Paper-to-Formalization Mapping

- **Theorem (`thm:convergence`, `sine_gordon_tr.tex:1249–1258`) and parity/pole remarks (`1259–1260`, `1296–1299`):** `thm_convergence`, `thm_convergence_of_even_nonResonant`, `renAnsatzCoeff_eq_zero_of_odd_add`, `renModeB_poles_dense` (`ConvergenceTheorem.lean`, `ConvergenceBounds.lean`).
- **Sections 2.1–2.4 (`\label{sec:qfttr}`):** `SolvesTropicalLoopEq`, `SolvesTropicalFreeEnergyEq`, `SolvesTropicalPartitionEq`, `legendreTransform_derivatives`, `tropicalLoopEq_iff_tropicalFreeEnergyEq`, `tropicalPartitionEq_iff_tropicalFreeEnergyEq`, `SolvesTropicalPartitionEq_zero_iff`, `formalPotential`, `tropicalLoopOp_formalPotential`, `tendsto_coeff_hbarRescale_formalPotential`, `not_integrableOn_schwinger_Ioi_zero`, `integrableOn_schwinger_pos_xsq`, `heppBoundEval_{singlePropGraph,box,cycle,twoLoopTadpole,theta,banana_three}` (`TropicalLoop.lean`).
- **Section 2.5 (`\label{sec:trop_ren_group_fix}`) and Section 3.10 (`\label{sec:irfixedpoint}`):** `scaleInvPotential`, `turningPoint{Neg,Pos}`, `nonperiodicTurningPoint`, `scaleInvPeriodicSol`, `strictMonoOn_scaleInvPeriod`, `tendsto_scaleInvPeriod_{zero,atTop}`, `nonperiodicSol`, `scaleInvEffectiveAction_dichotomy`, `irFixedPointEnergy`, `bijOn_irFixedPointEnergy`, `irFixedPoint_periodic_solution` (`ScaleInvariant2D.lean`, `ScaleInvariantPeriodic.lean`, `ScaleInvariantIRFlow.lean`).
- **Sections 3.1–3.7 (`\label{sec:sinegordon}`–`\label{sec:resumming}`):** `solvesBareSGLoopEq_of_solvesTropicalLoopEq`, `sgPotential_in_kernel_PDsG`, `sgFormalP_D_sgPertSeries`, `sgPertCoeff_all_sixteen_expansion`, `heppBound_daisyLoopGraph`, `tadpoles_dimReg`, `sgVertexCoupling_alphaRen_eq_tsum`, `solvesRegRenSGLoopEq_sub_vacuumCounterterm`, `solvesRenSGLoopEq_of_tendsto_reg`, `renModePoly_{one,two,three}_taylor_coeffs`, `solvesRenSGLoopEq_{shift_iff,rescaled}`, `betaAlphaRen_sign_iff`, `betaAlphaRen_sg_dictionary`, `oneLoop_cycle_resummation`, `solvesRenSGLoopEq_of_hCoord`, `clearedPDEH_gammaHTwoLoop_isBigO`, `hasSum_gammaLeadingLog`, `renEffectiveAction_order_two_resummation` (`SineGordonPerturbative.lean`, `SineGordonRenormalized.lean`, `SineGordonRGAmbiguity.lean`, `SineGordonResummation.lean`).
- **Sections 3.8–3.9 (`\label{sec:solvingpde}`, `\label{sec:numerics}`):** `renAnsatzCoeff_solves_recursion`, `renAnsatzCoeff_unique_{of_nonResonant,of_even_nonResonant}`, `renModeWeight_le_{catalanMajorant,pow}`, `renEffectiveActionSeries_{solves_pde_of_small,minimal_subtraction,boundary_cond}`, `SolvesGalerkinODE`, `solvesGalerkinODE_iff_mode_projection`, `galerkinApprox_sub_zero_mode_iteratedDeriv` (`ConvergenceBounds.lean`, `ConvergenceTheorem.lean`).
- **Sections 3.11–3.13 (`\label{subsec:comparison-sine-gordon}`–`\label{subsec:tropical-instanton}`):** `lzFormula_pos`, `lzIntegrand_integrableOn`, `graph_alpha_power_counting`, `hatF0_op_zero`, `hatF1_solves_loop1`, `loopMultSeries_iff_isLoopOrderSolution`, `borelTransform_factorial_pole`, `hatLoopEvenDeriv_{scheme_choice,satisfies_leibniz_ode}`, `hat{Two,Four}PointSeries_coeffs`, `tendsto_instantonBranchTerm_{t,dxx}_ratio`, `transseries_leading_hj`, `instantonMomentum_deriv_ratio_nonneg`, `action_eq_integral_lagrangian_of_HJ`, `instantonSurfaceSigma_min`, `instanton_power_ansatz_forces_p_eq_three`, `instanton_cubic_coeff_and_launch_velocity`, `instantonRSystem_sqrt_and_EL`, `instantonRSystem_action_integral` (`LargeOrderPerturbative.lean`, `LargeOrderRecursion.lean`, `LargeOrderInstanton.lean`).
