# A Kinetic Interpretation of Thermomechanical Restrictions of Continua

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Patrick E. Farrell, Josef Málek, Ondřej Souček, and Umberto Zerbinati,
*A kinetic interpretation of thermomechanical restrictions of continua* (`arXiv:2602.21384v2`,
`paper.tex`), placed in `namespace Papers.arxiv_2602_21384` and
verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

All mathematical definitions, balance laws, equations of state, asymptotic expansions, selection
procedures, optimization principles, Leslie–Ericksen derivations, and power-law kernel calculations
in Sections 2–8 and Appendices A–B are proved with zero `sorry`s. Five minor repairable
mathematical discrepancies and one cross-reference duplication in `arXiv:2602.21384v2` are
documented with counterexamples and amended formulations in `## Formalization Notes`.

## Formalization Notes

The notes below record mathematical discrepancies identified during formalization of Patrick E. Farrell,
Josef Málek, Ondřej Souček, and Umberto Zerbinati, *A kinetic interpretation of thermomechanical
restrictions of continua* (`arXiv:2602.21384v2`,
`paper.tex`), together with the corresponding standard-Lean-axioms
disproofs and amended statements in `Papers.arxiv_2602_21384`.

All five mathematical discrepancies below are minor repairable calculation or typographical issues
in the source text (none renders the paper's core program or downstream sections invalid).

### 1. Missing $\frac{1}{2}$ Factor in the Matching-Moment Vector (`paper.tex:278, 291`)

- **Location**: Section 2, Eq. (5) inside Remark 1 (`paper.tex:273–293`, specifically
  `paper.tex:278` and `paper.tex:291`).
- **Source statement**: The third component of the collision-invariant vector inside the integrals
  prints $m \lvert \vec{v} \rvert^2$ instead of $\frac{1}{2} m \lvert \vec{v} \rvert^2$, while the
  middle equality (`paper.tex:284`) equals $\frac{1}{2} \rho \lvert \vec{u} \rvert^2 + \rho e$.
- **Lean 4 counterexample and formalization**: `Papers.arxiv_2602_21384.integral_mul_norm_sq_localMaxwellian_ne`
  (`Papers/arxiv_2602_21384/MaxwellianMoments.lean`) proves under $m > 0$, $\rho > 0$, $e > 0$
  that
  $$\int_{\mathbb{R}^3} m \lVert v \rVert^2 f^{(0)}(v)\,dv = \rho \lVert u \rVert^2 + 2\rho e \neq \frac{1}{2} \rho \lVert u \rVert^2 + \rho e.$$
- **Formalization**: `Papers.arxiv_2602_21384.totalEnergyDensity_localMaxwellian`
  (`Papers/arxiv_2602_21384/MaxwellianMoments.lean`) formalizes the repaired kinetic energy moment
  with $\frac{1}{2} m \lVert v \rVert^2$, matching $\frac{1}{2} \rho \lVert u \rVert^2 + \rho e$
  and `paper.tex:338, 383`.

### 2. Prefactor in the Thermal Equation of State (`paper.tex:677`)

- **Location**: Section 5.3, Eq. (66) (`paper.tex:677`).
- **Source statement**: Differentiating
  $$e(\rho, \eta^{(0)}) = \frac{3}{2} \rho^{2/3} \exp\!\left(\frac{2}{3 R_s} (\eta^{(0)} - C)\right)$$
  (Eq. (63), `paper.tex:662`) with respect to $\eta^{(0)}$, the display prints
  $$\theta = \frac{4}{9 R_s} \rho^{2/3} \exp\!\left(\frac{2}{3 R_s}(\eta^{(0)} - C)\right) = \frac{2}{3 R_s} e.$$
- **Lean 4 counterexample and formalization**: `Papers.arxiv_2602_21384.thermal_eos_prefactor_erratum_ne`
  (`Papers/arxiv_2602_21384/ChapmanEnskogEoS.lean`) proves for all $R_s > 0$, $\rho > 0$,
  $C, \eta \in \mathbb{R}$ that the $\frac{4}{9 R_s}$ expression is strictly unequal to
  $\frac{2}{3 R_s} e(\rho, \eta)$ (differing by $\frac{5}{9} R_s^{-1} \rho^{2/3} e^{\frac{2}{3 R_s}(\eta - C)}$).
- **Formalization**: `Papers.arxiv_2602_21384.hasDerivAt_caloricInternalEnergy_entropy` and
  `Papers.arxiv_2602_21384.deriv_caloricInternalEnergy_entropy`
  (`Papers/arxiv_2602_21384/ChapmanEnskogEoS.lean`) prove that
  $\partial e / \partial \eta = \frac{1}{R_s} \rho^{2/3} \exp(\frac{2}{3 R_s}(\eta - C)) = \frac{2}{3 R_s} e$,
  recovering the caloric equation of state $e = \frac{3}{2} R_s \theta$.

### 3. Factor-of-2 Elastic Stress Prefactor and Omitted Terms in Section 8 (`paper.tex:1191, 1199–1201`)

- **Location**: Section 8, the Noll–Coleman constitutive stress equation (`paper.tex:1191`) and
  the compressible Leslie–Ericksen governing equations (`paper.tex:1199–1201`).
- **Source statement**: Starting from the nematic internal energy
  $$e(\theta, \nabla_{\vec{x}} \vec{n}, \rho) = \frac{5}{2} R_s \theta + \frac{\lambda}{2} \rho R_s \theta\,\mathrm{tr}(\nabla_{\vec{x}} \vec{n}^T \nabla_{\vec{x}} \vec{n})$$
  (`paper.tex:1179`) and substituting into the Noll–Coleman stress formula
  $\mathbb{T}^{(*)} = -(\partial e / \partial (\nabla_{\vec{x}} \vec{n}))^T \nabla_{\vec{x}} \vec{n}$
  (`paper.tex:1191`), the governing equations (`paper.tex:1199–1201`) print an elastic stress term
  with prefactor $p \frac{\lambda}{2}$ instead of $\lambda p$ (where $p = \rho R_s \theta$). In
  addition, `paper.tex:1191` omits the isotropic equilibrium pressure $-p\mathbb{I}$ included in
  `paper.tex:1199`, and `paper.tex:1201` drops the couple-stress power term
  $-\mathbb{M} : \nabla_{\vec{x}} \vec{\mu}$ present in the Leslie–Ericksen energy balance equation
  (`paper.tex:1127`).
- **Lean 4 counterexample and formalization**: `Papers.arxiv_2602_21384.leslieEricksen_elasticStress_factor_erratum_ne`
  (`Papers/arxiv_2602_21384/RelaxationAndLeslieEricksen.lean`) proves that for $\lambda, \rho,
  R_s, \theta \neq 0$, $p = \rho R_s \theta$, and $\nabla_{\vec{x}} \vec{n} \neq 0$, the exact
  Noll–Coleman stress satisfies
  $$\mathbb{T}^{(*)}_{\mathrm{elastic}} = -\lambda p\,(\nabla_{\vec{x}}\vec{n})^T \nabla_{\vec{x}}\vec{n} \neq -\frac{\lambda}{2} p\,(\nabla_{\vec{x}}\vec{n})^T \nabla_{\vec{x}}\vec{n}.$$
- **Formalization**: `Papers.arxiv_2602_21384.hasFDerivAt_nematicInternalEnergy` and
  `Papers.arxiv_2602_21384.nollColemanStress_nematicInternalEnergy`
  (`Papers/arxiv_2602_21384/RelaxationAndLeslieEricksen.lean`) establish the exact Fréchet
  derivative $\partial e / \partial G = \lambda p G$ and elastic stress $-\lambda p G^T G$.

### 4. Missing Square in the Appendix A Gaussian Isotropy Identity (`paper.tex:1313`)

- **Location**: Appendix A, `paper.tex:1313`.
- **Source statement**: Evaluating the third term of the first-order entropy production expansion
  (`paper.tex:1309`), the auxiliary isotropy identity prints the unsquared inner product
  $\mathbb{E}_{\sim \mathcal{N}(0,\sigma^2 \mathbb{I})}[g(\vec{w}) \cdot \vec{a}]$ on the
  left-hand side equal to $\frac{1}{3} \mathbb{E}_{\sim \mathcal{N}(0,\sigma^2 \mathbb{I})}[\lvert g(\vec{w}) \rvert^2] \lvert \vec{a} \rvert^2$.
- **Lean 4 counterexample and formalization**: `Papers.arxiv_2602_21384.thermal_isotropy_lhs_erratum_ne`
  (`Papers/arxiv_2602_21384/AppendixChapmanEnskog.lean`) proves by odd symmetry
  (`integral_thermalAuxVec_inner_eq_zero`) that the unsquared integral vanishes identically, whereas
  the right-hand side is strictly positive whenever $m, \rho, e > 0$ and $\vec{a} \neq 0$.
- **Formalization**: `Papers.arxiv_2602_21384.integral_thermalAuxVec_inner_sq_localMaxwellian`
  (`Papers/arxiv_2602_21384/AppendixChapmanEnskog.lean`) proves the amended identity with squared
  left-hand side $\langle g(\vec{w}), \vec{a} \rangle^2$ (matching `paper.tex:1309, 1317`).

### 5. Endpoint $\lambda = 0$ in the Appendix B Power-Law Scaling Claim (`paper.tex:1366`)

- **Location**: Appendix B, `paper.tex:1366`.
- **Source statement**: After deriving $\tau^{-1} \sim \rho \theta^{\lambda / 2}$ and
  $\nu \sim R_s (\rho \tau)^{1 - 2/\lambda}$ (the power-law relaxation-time and viscosity scaling
  equations, `paper.tex:1357–1364`), `paper.tex:1366` states that every power-law scattering kernel
  with $0 \le \lambda < 2$ yields inverse proportionality of $\nu$ and $\kappa$ to $\tau^\alpha$
  ($\alpha = 2/\lambda - 1 > 0$).
- **Lean 4 counterexample and formalization**: `Papers.arxiv_2602_21384.powerLaw_lam_zero_counterexample`
  (`Papers/arxiv_2602_21384/RelaxationAndLeslieEricksen.lean`) proves that at $\lambda = 0$
  (Maxwell molecules), $\tau = (C_B \rho)^{-1}$ solves $\tau^{-1} = C_B \rho \theta^{0/2}$
  independently of $\theta > 0$, so for any $\alpha > 0$ and $C_1 \in \mathbb{R}$ there exists
  $\theta > 0$ with $\nu(\theta) = \tau R_s \theta \rho \neq C_1 / (\tau^\alpha \rho)$ and
  $\nu(\theta) \neq C_1 / (\tau^\alpha \rho^\alpha)$.
- **Formalization**: `Papers.arxiv_2602_21384.powerLaw_transport_scaling`
  (`Papers/arxiv_2602_21384/RelaxationAndLeslieEricksen.lean`) proves the exact inverse-$\tau^\alpha$
  scaling for both $\nu$ and $\kappa$ across the sharp open interval $0 < \lambda < 2$.

### 6. Minor Cross-Reference Duplication (`paper.tex:1244`)

- **Location**: Appendix A, Remark (`paper.tex:1244`).
- **Source text**: Prints "(12), (12), and (25)" (duplicating the mass balance equation Eq. (12))
  in place of mass balance Eq. (12), momentum balance Eq. (18), and internal energy balance Eq. (25).
- **Formalization**: `Papers.arxiv_2602_21384.euler_equations_of_firstOrder_ce_solvability`
  (`Papers/arxiv_2602_21384/EulerAndNavierStokes.lean`) establishes all three Euler balance laws
  (mass, momentum, and internal energy) directly from the first-order Chapman–Enskog solvability
  condition.

## Source & Attribution

- **Title**: *A kinetic interpretation of thermomechanical restrictions of continua*
- **Author(s)**: Patrick E. Farrell, Josef Málek, Ondřej Souček, Umberto Zerbinati
- **Copyright**: Copyright © 2026 Patrick E. Farrell, Josef Málek, Ondřej Souček, Umberto Zerbinati (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2602.21384 (`arXiv:2602.21384v2`); arXiv math-ph (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Map

- [`Papers/arxiv_2602_21384.lean`](Papers/arxiv_2602_21384/): root entry module re-exporting all
  formalized leaf modules.
- [`Defs.lean`](Papers/arxiv_2602_21384/Defs.lean): three-dimensional differential operators (`vecOuter`,
  `spatialGradScalar`, `tensorDivergence`, `materialDerivScalar`, `materialDerivVec`,
  `kineticDerivScalar`, `kineticDerivVec`), local Maxwellian `localMaxwellian`, Boltzmann/BGK
  collision operators (`boltzmannCollisionOp_localMaxwellian`, `bgkCollisionOp`), macroscopic
  moments (`massDensity`, `momentumDensity`, `bulkVelocity`, `peculiarVelocity`,
  `internalEnergyDensity`, `specificInternalEnergy`, `entropyDensity`, `specificEntropy`,
  `cauchyStress`, `totalEnergyDensity`, `totalEnergyFlux`, `heatFlux`, `entropyFlux`,
  `bgkEntropyProduction`), and Chapman–Enskog definitions (`HasZeroHydroMoments`, `cePartialSum`,
  `IsExpansionIndependent`, `caloricInternalEnergy`, `idealGasPressure`, `mechanicalPressure`,
  `firstOrderCorrection`, `bgkViscosity`, `bgkConductivity`).
- [`MaxwellianMoments.lean`](Papers/arxiv_2602_21384/MaxwellianMoments.lean): one-dimensional Gaussian moments
  (`gaussMoment1D`), local Maxwellian normalization and hydrodynamic moments
  (`integral_localMaxwellian`, `massDensity_localMaxwellian`, `momentumDensity_localMaxwellian`,
  `bulkVelocity_localMaxwellian`, `internalEnergyDensity_localMaxwellian`,
  `totalEnergyDensity_localMaxwellian`), Remark 1 matching-moment formalization note disproof
  (`integral_mul_norm_sq_localMaxwellian_ne`), equilibrium stress and vanishing heat flux
  (`cauchyStress_localMaxwellian`, `heatFlux_localMaxwellian`), equilibrium entropy density
  (`entropyDensity_localMaxwellian`), and hard-sphere mean peculiar speed
  (`integral_peculiarSpeed_localMaxwellian`).
- [`BalanceLawsAndHTheorem.lean`](Papers/arxiv_2602_21384/BalanceLawsAndHTheorem.lean): moment flux decompositions
  (`totalEnergyDensity_eq_internal_add_kinetic`,
  `totalEnergyFlux_eq_heatFlux_sub_stress_add_convective`), BGK collision invariants
  (`integral_mass_bgkCollisionOp`, `integral_momentum_bgkCollisionOp`,
  `integral_energy_bgkCollisionOp`), conservative and convective balance equations
  (`conservative_mass_balance_of_bgk`, `conservative_momentum_balance_of_bgk`,
  `kinetic_energy_balance_of_bgk`, `convective_momentum_balance_of_conservative`,
  `internal_energy_balance_of_conservative`, `convective_entropy_balance_of_conservative`), the BGK
  H-theorem (`bgkEntropyProduction_eq_relative_integral`, `bgkEntropyProduction_nonneg`,
  `bgkEntropyProduction_eq_zero_iff`, `bgkEntropyProduction_eq_zero_iff_of_continuous`), and Remark 4
  bounded-domain heat-bath and Clausius inequalities (`integratedEntropy`,
  `deriv_integratedEntropy_ge_boundary_flux`, `deriv_integratedEntropy_nonneg_of_isolated`,
  `exists_swirling_ball3_clausius_witness`).
- [`ChapmanEnskogEoS.lean`](Papers/arxiv_2602_21384/ChapmanEnskogEoS.lean): Knudsen scaling (`mostProbableSpeed`,
  `knudsen_tau_relation`, `bgkCollisionOp_rescaled`), Proposition 1 expansion independence
  (`isExpansionIndependent_massDensity`, `isExpansionIndependent_momentumDensity`,
  `isExpansionIndependent_bulkVelocity`, `isExpansionIndependent_internalEnergyDensity`,
  `isExpansionIndependent_specificInternalEnergy`), Propositions 2–3 $\mathcal{O}(\mathrm{Kn}^2)$
  entropy and entropy-flux asymptotics with non-vacuity witness
  (`entropyDensity_firstOrder_sub_isBigO`, `entropyFlux_firstOrder_sub_heatFlux_isBigO`,
  `exists_nonzero_bounded_solvable_perturbation`), caloric and thermal equations of state
  (`specificEntropy_localMaxwellian`, `caloricInternalEnergy_specificEntropy_localMaxwellian`,
  `hasDerivAt_caloricInternalEnergy_entropy`, `deriv_caloricInternalEnergy_entropy`,
  `thermal_eos_prefactor_erratum_ne`, `thermodynamicPressure_eq_idealGasPressure`), Stokes'
  hypothesis and polyatomic pressure discrepancy (`isExpansionIndependent_kineticPressure`,
  `cauchyStress_eq_deviatoric_add_mechanicalPressure`, `mechanicalPressure_newtonianStress`,
  `polyatomic_pressure_discrepancy`), and Theorem 1 Clausius–Duhem derivation
  (`entropyFlux_eq_inv_temp_smul_heatFlux`, `clausius_duhem_entropy_production`).
- [`AppendixChapmanEnskog.lean`](Papers/arxiv_2602_21384/AppendixChapmanEnskog.lean): Appendix A streaming decomposition and
  Euler-trajectory derivative of $\log f^{(0)}$ (`kineticDerivScalar_eq_materialDerivScalar_add`,
  `kineticDerivScalar_log_localMaxwellian_euler`,
  `neg_tau_kineticDerivScalar_localMaxwellian_eq_firstOrderCorrection`), integrability and
  solvability of `firstOrderCorrection` (`hasZeroHydroMoments_firstOrderCorrection`,
  `integral_firstOrderCorrection_mul_log_localMaxwellian`), fourth-order Isserlis and sixth-order
  thermal isotropy moments (`integral_vecOuter_inner_mul_localMaxwellian`,
  `integral_viscous_sq_idealGas`, `thermalAuxVec`, `thermal_isotropy_lhs_erratum_ne`,
  `integral_thermalAuxVec_inner_sq_localMaxwellian`, `integral_thermal_sq_idealGas`), quadratic
  entropy production (`firstOrderEntropyProduction_quadratic`), and Navier–Stokes–Fourier moment
  closures (`cauchyStress_firstOrder_ce`, `heatFlux_firstOrder_ce`).
- [`EulerAndNavierStokes.lean`](Papers/arxiv_2602_21384/EulerAndNavierStokes.lean): Section 6 zeroth-order Euler closures
  (`eulerStress`, `euler_clausiusDuhem_zero`, `euler_selection_ce`), non-uniqueness counterexamples
  and Remark 10 pressure/traceless analysis (`counterexampleStress`,
  `counterexample_clausiusDuhem_zero`, `counterexample_nonunique`,
  `counterexample_pressure_selection_kn2`, `tracelessCounterexampleStress`,
  `tracelessCounterexample_properties`), first-order BGK entropy-production asymptotic
  (`bgkEntropyProduction_firstOrder_asymptotic`, `exists_nonvacuous_bgkEntropyProduction_asymptotic`),
  Onsager linear irreversible selection (`euler_selection_linear_irreversible`,
  `nsf_selection_linear_irreversible`), Remark 11 nonlinear counterexample
  (`alternativeClosureStress`, `alternativeClosure_clausiusDuhem`,
  `alternativeClosure_nonunique`), primal/dual Rajagopal–Srinivasa selection (`quadDissipationAff`,
  `quadDissipationFlux`, `rajagopalSrinivasa_nsf_primal_unique`,
  `rajagopalSrinivasa_nsf_dual_unique`), Remark 12 Stokes hypothesis
  (`quadDissipationAff_pure_volumetric`), Knudsen backward compatibility (`tendsto_nsf_to_euler_kn`),
  and the Appendix A Remark Euler derivation (`euler_equations_of_firstOrder_ce_solvability`).
- [`RelaxationAndLeslieEricksen.lean`](Papers/arxiv_2602_21384/RelaxationAndLeslieEricksen.lean): Section 7
  Rajagopal–Srinivasa vs. minimal relaxation-time equivalence and uniqueness (`admissibleFluxSet`,
  `isMaxOn_dissipation_iff_isMinOn_relaxTime`, `rajagopalSrinivasa_maximizer_unique`,
  `minRelaxTime_unique`, `exists_quadratic_rajagopalSrinivasa_witness`) and hard-sphere example
  (`bgkHardSphereRelaxTemp`, `firstOrderEntropyProduction_inv_tau_factor`); Section 8
  Boltzmann–Curtiss Maxwellian moments and angular momentum (`skewVec`,
  `euler_angMom_of_symm_stress`, `convective_energy_balance_le`, `euler_energy_le_of_isotropic`,
  `curtissMaxwellian`, `integral_curtissMaxwellian`, `curtissStress_maxwellian`,
  `curtissHeatFlux_maxwellian_eq_zero`, `curtissCoupleStress_maxwellian_eq_zero`), uniaxial nematic
  inertia and Noll–Coleman variational closure (`uniaxialInertia`, `nematicInternalEnergy`,
  `frobInnerCLM`, `hasFDerivAt_nematicInternalEnergy`, `nollColemanStress`, `vecCrossMat`,
  `variational_nollColeman_iff`, `unitDirector_orth_deriv`, `nollColemanStress_nematicInternalEnergy`,
  `leslieEricksen_elasticStress_factor_erratum_ne`); and Appendix B power-law scattering kernels
  (`powerLawKernel`, `integral_rpow_peculiarSpeed_idealGas`, `powerLaw_transport_scaling`,
  `powerLaw_lam_zero_counterexample`).

## Mathematical Scope & Conventions

- **Remark 4 normal convention (`paper.tex:478`)**: In `deriv_integratedEntropy_ge_boundary_flux`,
  the boundary integral $\int_{\partial\Omega} (\vec{\Phi} \cdot \vec{n})\,dS$ in the heat-bath
  inequality $\frac{d}{dt} H(t) \ge \int_{\partial\Omega} (\vec{\Phi} \cdot \vec{n})\,dS$ uses the
  inward unit normal $\vec{n} = -\nu_{\mathrm{out}}$ (`-D.outwardNormal`) on the bounded
  Gauss–Green domain `D` so that boundary inflow increases total entropy consistently with the
  outward-normal divergence theorem.
- **Discrepancies and repairs**: All five repairable mathematical discrepancies and the duplicated
  equation cross-reference in Appendix A (`paper.tex:1244`) are documented in
  `## Formalization Notes` with explicit counterexample theorems and amended formulations.
