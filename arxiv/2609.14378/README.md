# Lagrangian Betweenness in Chemical Reaction Dynamics (`arXiv:2609.14378v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of the analytical mathematical definitions, estimates, model systems, and
symmetry arguments from Stephen Wiggins, *From Transition-State Geometry to Gap Times: What
Lagrangian Betweenness Measures in Chemical Reaction Dynamics* (`arXiv:2609.14378v2`), verified
entirely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *From Transition-State Geometry to Gap Times: What Lagrangian Betweenness Measures in Chemical Reaction Dynamics*
- **Author(s)**: Stephen Wiggins
- **Copyright**: Copyright © 2026 Stephen Wiggins (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.14378 (`arXiv:2609.14378v2`); arXiv physics.chem-ph (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Verification Status

All analytical mathematical results in `LB_HCN_arxiv_v2.tex`
(`arXiv:2609.14378v2`) are formalized and machine-checked under standard Lean axioms with zero
`sorry`s and zero external axiomatized theorems:

- **Section 2 & Appendix B.5** (`Defs.lean`): two-time and autonomous tangent maps, largest
  stretching factor $\sigma_{\max}$ (bridged to unit-sphere attainment,
  `ContinuousLinearMap.singularValue`, `Matrix.singularValue`, and `Matrix.spectralNorm`),
  forward/backward finite-time Lyapunov exponents (`Matrix.ftle`), split product, Lagrangian
  betweenness, smooth conjugation chain rule, orthogonal invariance, and an explicit symplectic
  non-orthogonal transformation witness altering $\sigma_{\max}$.
- **Sections 3.1–3.3, 6 (Eqs. 651–655) & 7.3** (`LinearSaddleCenter.lean`): multi-center linear
  saddle-center Hamiltonian flow, spatial constancy $B^{\mathrm{L}}(z; \tau) = e^{\lambda \tau}$,
  stable/unstable/NHIM trajectory convergence, componentwise Lagrangian descriptor $M_\alpha$
  decomposition and transverse derivative blowup for $0 < \alpha < 1$, one-sided finite-difference
  regularity test, and local passage-time scaling.
- **Sections 3.4–3.5 & Appendix A** (`NonlinearEstimate.lean`, `EscapeTimeFlattening.lean`):
  time-varying integral Grönwall inequality, forward and backward Duhamel variation-of-constants
  identities, uniform tangent bound $C_M$ up to $\tau_\rho(\delta)$, split-time averaged bound,
  fixed-$\tau$ $O(\delta^\nu)$ convergence, logarithmic escape-time flattening
  $O(1/\ln(1/\delta)) \to 0$, and an explicit 4D nonlinear saddle-center non-vacuity witness.
- **Section 4.1** (`QuarticModel.lean`, `QuarticOrbit.lean`, `QuarticAsymptotics.lean`,
  `QuarticContrast.lean`): separable 2-DOF quartic saddle Hamiltonian flow, exact separatrices,
  $p_y > 0$ energy section, block-diagonal tangent reduction
  $\sigma_{\max}(D\Phi^t) = \sigma_{\max}(M_{\mathrm{hyp}})$, time-reversal symmetry, $O(r^3)$
  linearized orbit error, $O(r^4)$ Duhamel tangent expansion, positive quadratic expansion
  coefficients $c_x(\tau), c_p(\tau) > 0$, $(U, S)$ eigenbasis cross term, 2-DOF energy-section
  lifting ($E > 0$), and uniform square contrast
  $C_{\mathrm{LB}}(\delta) = \frac{2}{\sqrt{45}}\sqrt{c_x^2 + c_p^2}\,\delta^2 + O(\delta^4)$.
- **Sections 4.2 & 5.1** (`CoupledPeriodicOrbit.lean`, `QuarticContrast.lean`): nonseparable
  coupled Hamiltonian flow, exact $2\pi$-periodic orbit $(0, 0, \cos t, -\sin t)$, Hill
  transverse linearization (independent of $\eta$), rigorous proof that Hill's discriminant exceeds
  $2$ for $|\varepsilon| < 1/2$ (yielding hyperbolic Floquet multipliers $0 < \mu_s < 1 < \mu_u$
  with $\mu_u \mu_s = 1$), $\eta = 0$ reflection symmetry forbidding any linear $O(\delta)$ term,
  local neighborhood equivalence with the uncut coupled Hamiltonian ODE, shrinking-window contrast
  convergence $C_{\mathrm{LB}}(\delta) \to 0$, and the 3-DOF mass-scaled Jacobi HCN/CNH
  Hamiltonian and energy conservation.

Sections 5.2–5.3, 6 (numerical power-law fits), 7.1–7.2, 7.4 (25,000-trajectory DOP853/RK4
ensembles, Spearman rank correlations, and survivor checks), and Appendix B.1–B.4/B.6 report
computational/empirical trajectory experiments using an empirical potential surface rather than
analytical mathematical theorems, and are therefore outside theorem formalization scope.

## Module Inventory

| Module | Source Coverage | Key Declarations |
|:--- |:--- |:--- |
| `Papers/arxiv-2609.14378.lean` | Umbrella export | Public re-export of all 9 modules |
| `Papers/arxiv-2609.14378/Defs.lean` | Sec. 2, App. B.5 | `sigmaMax`, `lagrangianBetweenness`, `autoLagrangianBetweenness`, `exists_symplectic_not_preserving_sigmaMax` |
| `Papers/arxiv-2609.14378/LinearSaddleCenter.lean` | Sec. 3.1–3.3, 6, 7.3 | `linearSaddleFlow`, `autoLagrangianBetweenness_linearSaddleCenter`, `lagrangianDescriptorHyp_eq`, `tendsto_abs_deriv_lagrangianDescriptor_q`, `oneSidedDiffFwd`, `localPassageTime_eq` |
| `Papers/arxiv-2609.14378/NonlinearEstimate.lean` | Sec. 3.4–3.5, App. A | `le_mul_exp_integral_of_le_add_integral`, `fderiv_perturbation_duhamel`, `duhamel_rel_error_bound` |
| `Papers/arxiv-2609.14378/EscapeTimeFlattening.lean` | Sec. 3.4–3.5, App. A | `lb_nonlinear_split_bound`, `lb_escapeTime_isBigO_and_tendsto`, `nonlinearEstimate_nonvacuity_witness` |
| `Papers/arxiv-2609.14378/QuarticModel.lean` | Sec. 4.1 (setup & reduction) | `quarticHam`, `quarticHypHam_eq_zero_iff`, `quarticFullFlow`, `sigmaMax_fderiv_quarticFullFlow_eq`, `autoLagrangianBetweenness_quarticFull_eq_hyp` |
| `Papers/arxiv-2609.14378/QuarticOrbit.lean` | Sec. 4.1 (orbit & cutoff) | `quarticLinX`, `quarticHypFlow_orbit_estimate`, `autoLagrangianBetweenness_quarticHyp_eq_of_lt` |
| `Papers/arxiv-2609.14378/QuarticAsymptotics.lean` | Sec. 4.1 (Duhamel & LB Taylor) | `hypTangentMatrix_duhamel_expansion`, `quarticCx_pos`, `quarticCp_pos`, `autoLagrangianBetweenness_quartic_expansion`, `autoLagrangianBetweenness_quarticFull_expansion` |
| `Papers/arxiv-2609.14378/CoupledPeriodicOrbit.lean` | Sec. 4.2, Sec. 5.1 | `coupledHam`, `coupledPeriodicOrbit`, `two_lt_hillDiscriminant_coupled`, `exists_hyperbolic_floquetMultipliers_coupledHill`, `fderiv_autoLagrangianBetweenness_coupledCutoffFlow_section_zero`, `hcnJacobiHam` |
| `Papers/arxiv-2609.14378/QuarticContrast.lean` | Sec. 4.1–4.2 (contrast & limits) | `squareAvg`, `lbSpatialContrast`, `lbSpatialContrast_quartic_asymptotic`, `lbSpatialContrast_quarticFull_asymptotic`, `lbSpatialContrast_coupled_tendsto_zero`, `lbSpatialContrast_coupled_tendsto_zero_uncut` |

## Shared Carriers Reused

The formalization builds directly on canonical shared types and theorems: `Flow`,
`EuclideanSpace ℝ`, `Matrix.symplecticGroup`, `ContDiffBump`, `TauCeti.SymplecticForm`,
`TauCeti.SymplecticForm.hamiltonianFlow`, `TauCeti.flowOfLipschitz`,
`ContinuousLinearMap.singularValue`, `Matrix.ftle`, `Matrix.singularValue`,
`Matrix.spectralNorm`, `Matrix.hillCompanionMatrix`, `TauCeti.hillDiscriminant`, and
`ODE.IsLinearCaratheodorySolFrom.eq_variationOfConstants`.
