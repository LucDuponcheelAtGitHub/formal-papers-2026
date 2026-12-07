# Continuum Granular Flow Model with Restitution-Derived Viscoelastic Damping (`arxiv-2604.21448`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the continuum theory, restitution–viscosity derivation, three-regime
stress-update algorithm, steady Bagnold benchmark, and MPM discretization/stability analysis from
**`arXiv:2604.21448v3`**.

## Source & Attribution

- **Title**: *Continuum granular flow model with restitution-derived viscoelastic damping*
- **Author(s)**: Bodhinanda Chandra, Sachith Dunatunga, Ken Kamrin
- **Copyright**: Copyright © 2026 Bodhinanda Chandra, Sachith Dunatunga, Ken Kamrin (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2604.21448 (`arXiv:2604.21448v3`); DOI: https://doi.org/10.1103/gcml-wkmk; Phys. Rev. Fluids, 11 (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Canonical Carriers

Shared continuum-mechanics, elasticity, spherical-Bessel, and damped-oscillator carriers are
imported from `Mathlib` and `PaperLib` (`Matrix.infinitesimalStrain`,
`Matrix.infinitesimalRotation`, `Elasticity.isotropicElasticity`, `Elasticity.deviatoric`,
`Elasticity.tensorInvariant1`, `Elasticity.deviatoricInvariant2`, `Real.sphericalBesselJ`,
`ODE.underdampedRef`, and `ODE.criticalDampedRef`).

## Formalization Notes

### 1. Radical Constant in Remark 1 (Eq. (41), `article.tex:477–488`, `arXiv:2604.21448v3`)

In Remark 1 (`article.tex`, lines 480–482, unchanged in `arXiv:2604.21448v3`), the half-period
high-restitution relation is printed as

$$\mathcal{E} = \exp\!\left(-\frac{\pi^2 \tilde{\vartheta}}{\sqrt{2 - \pi^2 \tilde{\vartheta}^2}}\right) \qquad \Longleftrightarrow \qquad \tilde{\vartheta} = \frac{2\,|\ln(\mathcal{E})|}{\pi\sqrt{\pi^2 + \ln(\mathcal{E})^2}}\,.$$

The constant `2` under the square root on the left-hand side is a minor typographic slip for `4`:

1. **Inconsistency of the literal printed equivalence**: Solving the printed right-hand equation
   $\tilde{\vartheta} = 2 |\ln \mathcal{E}| / (\pi \sqrt{\pi^2 + (\ln \mathcal{E})^2})$ for
   $\mathcal{E} \in (0, 1]$ gives $|\ln \mathcal{E}| = \pi^2 \tilde{\vartheta} / \sqrt{4 - \pi^2 \tilde{\vartheta}^2}$.
   Conversely, substituting the printed left-hand expression
   `Papers.arxiv_2604_21448.halfPeriodRestitutionPrinted` into the printed right-hand expression
   `Papers.arxiv_2604_21448.halfPeriodViscosityRHS` yields $\sqrt{2}\,\tilde{\vartheta}$ rather
   than $\tilde{\vartheta}$ for every $\tilde{\vartheta} \in (0, \sqrt{2}/\pi)$. In
   `Papers/arxiv_2604_21448/RestitutionModel.lean` (proved under standard Lean axioms), this is
   established in `Papers.arxiv_2604_21448.halfPeriodViscosityRHS_comp_printed` and
   `Papers.arxiv_2604_21448.not_equiv_continuum_restitution_f_printed` (with joint domain
   non-vacuity in `Papers.arxiv_2604_21448.printed_restitution_domain_nonvacuous`).
2. **Adjusted formulation and downstream Remark 1 properties**: Evaluating the damped temporal mode at the
   half-period displacement zero $t_c = \pi / \tilde{\omega}$ gives
   $$\mathcal{E} = \exp\!\left(-\frac{\pi^2 \tilde{\vartheta}}{\sqrt{4 - \pi^2 \tilde{\vartheta}^2}}\right)$$
   (`Papers.arxiv_2604_21448.halfPeriodRestitutionRepaired`, derived in
   `Papers.arxiv_2604_21448.halfPeriod_restitution_from_displacement_zero`). With `4` in place of
   `2`, the equivalence with the printed right-hand side holds across the full underdamped interval
   $\tilde{\vartheta} \in [0, 2/\pi)$ and $\mathcal{E} \in (0, 1]$
   (`Papers.arxiv_2604_21448.equiv_continuum_restitution_f_repaired`), its right-derivative at
   $\tilde{\vartheta} = 0$ agrees with the $-\pi^2 / 2$ slope of Eq. (37)
   (`Papers.arxiv_2604_21448.hasDerivWithinAt_halfPeriodRestitutionRepaired_zero` and
   `Papers.arxiv_2604_21448.hasDerivWithinAt_continuumRestitutionSmooth_zero`), it strictly
   underestimates Eq. (37) for all $\tilde{\vartheta} \in (0, 2/\pi)$
   (`Papers.arxiv_2604_21448.halfPeriodRestitutionRepaired_lt_smooth`), and the right-hand side
   approaches $2/\pi$ as $\mathcal{E} \to 0^+$
   (`Papers.arxiv_2604_21448.tendsto_halfPeriodViscosityRHS_zero_right`), matching all surrounding
   statements in Remark 1 (`article.tex:485–487`). Because Remark 1 is a standalone comparative
   observation, no other equations or results in the paper are affected.

### 2. Updates Verified in `arXiv:2604.21448v3` (`2026-08-25`)

- `article.tex:359, 388` (`eq:space_time_ode`): `v3` corrected the prose references identifying the
  spatial equation as the left-hand-side ODE and the temporal equation as the right-hand-side ODE;
  `SphericalMode.lean` and `RestitutionModel.lean` already formalized the exact spatial and temporal
  ODEs (`separatedSolution_satisfies_radialPDE`, `temporalMode_satisfies_ode`).
- `article.tex:633–686` (Section 3.2): `v3` simplified the trial-state superscripts from
  `(\boldsymbol{\sigma}^{tr,n+1}, p^{tr,n+1}, \tau^{tr,n+1})` to
  `(\boldsymbol{\sigma}^{tr}, p^{tr}, \tau^{tr})`, matching `StressUpdate.lean`.
- `article.tex:1002` (`eq:momentum_balance_weak_residual`, Appendix A.1): `v3` replaced
  $\boldsymbol{\sigma} : \nabla^s \delta\boldsymbol{u}$ with
  $\boldsymbol{\sigma} : \nabla \delta\boldsymbol{u}$; the symmetry equivalence
  `Papers.arxiv_2604_21448.frobenius_inner_symm_eq_infinitesimalStrain` in
  `BagnoldAndStability.lean` confirms both contractions coincide for symmetric Cauchy stress.

## Module Structure & Source Correspondence

| Module | Paper Sections (`article.tex`) | Key Formalized Results |
|:--- |:--- |:--- |
| `Constitutive.lean` | Sec. 1, Sec. 2.1, Sec. 2.3, Sec. 2.4, Table 1 | Newton restitution, Kelvin–Voigt/Maxwell DEM damping duality (`demKelvinVoigtDamping_mul_demMaxwellDamping`), symmetric/skew kinematic decomposition, `O(3)` frame-indifference of the Jaumann stress rate (`jaumannRate_frame_indifferent`), Kelvin–Voigt viscous dissipation non-negativity (`viscousDissipation_nonneg`), Rayleigh shear viscosity (`rayleighShearViscosity_ratio_iff`), `μ(I)` monotonicity/bounds, separation pressure consistency (`viscoelasticSeparationPressure_eq_meanPressure`), isochoric plastic flow rule (`frobenius_inner_stress_plasticFlowRateTensor`), and glass-bead witness (`constitutive_glassBead_nonvacuous`). |
| `SphericalMode.lean` | Sec. 2.2 (`lines 294–387`) | 3D Cartesian divergence of purely radial velocity fields (`cartesianDiv_radialVectorField`), ball-averaged volumetric strain rate (`avgVolStrainRate_radial_ball_radialVolStrainRate`), radial viscoelastic PDE (`hasDerivAt_radialStressRR_add_hoop_diff`), separation of variables (`separatedSolution_satisfies_radialPDE`), spherical Bessel `j₁` mode (`radialSpatialMode_satisfies_ode`), traction-free eigenvalue existence/uniqueness (`existsUnique_fundamentalWavenumber`), and stiff-grain asymptotic expansion `k = π / a + O(1 / (λ / G))` (`fundamentalWavenumber_isBigO`). |
| `RestitutionModel.lean` | Sec. 2.2 (`lines 388–488`), Remark 1, Sec. 4.1, Sec. 4.4 | Underdamped temporal mode ODE (`temporalMode_satisfies_ode`), semicircle frequency–damping law (`temporalOscFrequency_semicircle`), quadratic depth scaling of decay time (`characteristicDecayTime_stiffLimit`), unique half-cycle zero-acceleration contact time `t_c` (`contactTimeSmooth_unique_in_halfPeriod`), release velocity (`radialVelocity_at_contactTime`), branch-cut Heaviside restitution law (`continuumRestitutionExact_eq_smooth`, `tendsto_continuumRestitutionExact_branchPoint`), strict decrease and critical-damping limit `exp(-2)` (`strictAntiOn_continuumRestitutionSmooth`, `tendsto_continuumRestitutionSmooth_critical`, `criticalDamped_restitution_eq_exp_neg_two`), stretched-exponential inversion (`continuumRestitutionApprox_inv_iff`), bulk viscosity closure (`bulkViscosityFromRestitution`), and Remark 1 counterexample + adjusted formulation (`not_equiv_continuum_restitution_f_printed`, `equiv_continuum_restitution_f_repaired`). |
| `StressUpdate.lean` | Sec. 3.2 (`lines 622–695`) | Incremental kinematics, orthogonal equivariance of viscoelastic trial stress (`viscoelasticTrialStress_conj_orthogonal`), quadratic `μ(I)` radial return root localization `S₀ < τ^{n+1} < min(τ^{tr}, S₂)` (`updatedDeviatoricStress_mem_Ioo`), exact and unique `μ(I)` yield consistency (`radialReturn_satisfies_muOfI`, `radialReturn_unique`), director co-directionality (`deviatoricDirector_codirectional`), algebraic return-mapping equivalence (`assembledStressTensor_eq_returnMapping`), viscous-decoupled elastic stress recovery (`updatedElasticStress_eq_elasticCorrector`), and three-regime KKT admissibility (`stressUpdateStep_admissible`). |
| `BagnoldAndStability.lean` | Sec. 4.2, Sec. 4.3 (`line 856`), App. A.1 (`lines 986–1070`), App. A.2 (`lines 1071–1089`) | 3D steady momentum balance (`bagnoldStress_momentum_balance`), static repose criterion `tan Θ ≤ μs` (`bagnoldStress_static_repose_iff`), steady Bagnold velocity profile, ODE uniqueness, and exact independence of `(ϑ, η, e)` (`bagnoldFlow_satisfies_constitutive_and_viscosity_indep`, `bagnoldVelocity_unique`), depth-averaged velocity integral (`integral_bagnoldVelocity_eq_depthAvg`), weak-form stress-gradient symmetry (`frobenius_inner_symm_eq_infinitesimalStrain`), MPM mass/momentum/volume conservation (`mpmConsistentMassMatrix_rowSum`, `mpmNodalMomentum_sum_eq`, `mpmDensityUpdate_satisfies_massODE`), and complex Von Neumann Fourier spectral stability characterization of `Δt_{cr}` with `ϑ → 0` CFL and `M → 0⁺` viscous limits (`vonNeumannAmpMatrix_spectral_stable_iff`, `criticalTimeStep_zero`, `tendsto_criticalTimeStep_viscous_limit`). |

## Scope Note on Numerical Simulation Subsections

- **Numerical Examples (Sections 4.1 and 4.3–4.5)**: All analytical equations and scaling relations
  appearing in Section 4 — the spherical-mode initial velocity (Section 4.1), steady Bagnold flow
  profile and depth average (Section 4.2), static repose threshold (Section 4.3), quadratic depth
  scaling of the decay timescale and semicircle frequency–damping relation (Section 4.4) — are
  formalized in `RestitutionModel.lean` and `BagnoldAndStability.lean`. Multi-particle MPM time
  histories, MATLAB principal-component surface fits, and 3D vibrated-bed visual snapshots carry no
  additional theorem claims.
- **Statement Discrepancies (`## Formalization Notes`)**: In Remark 1 (`article.tex:480–482`), the printed left-hand formula contains a minor typographic
  constant `2` instead of `4` under the radical (`√(2 - π^2 ϑ̃^2)` vs. `√(4 - π^2 ϑ̃^2)`). Both the
  inconsistency of the literal printed equivalence and all properties of the repaired `4 - π^2 ϑ̃^2`
  expression are proved in `RestitutionModel.lean` and documented in `## Formalization Notes`.
