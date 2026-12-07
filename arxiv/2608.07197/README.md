# Lean 4 Formalization of `arXiv:2608.07197`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical model, asymptotic analysis, and numerical discretization results from Zeyu Liu, Fabrice Deluzet, and Chang Yang, *An Asymptotic-Preserving Scheme for Plasma Simulation in Quasi-Neutral and Low-Mach-Number Regimes with Kinetic Upgrades* (`arXiv:2608.07197`), formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *An Asymptotic-Preserving Scheme for Plasma Simulation in Quasi-Neutral and Low-Mach-Number Regimes with Kinetic Upgrades*
- **Author(s)**: Zeyu Liu, Fabrice Deluzet, Chang Yang
- **Copyright**: Copyright © 2026 Zeyu Liu, Fabrice Deluzet, Chang Yang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2608.07197 (`arXiv:2608.07197v1`); arXiv math.NA (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Namespace**: All declarations are enclosed strictly inside `namespace Papers.arxiv_2608_07197` and exported via `Papers/arxiv_2608_07197.lean`.
- **Canonical Upstream Carriers**:
  - Velocity-space 1D Maxwellian moments, orthogonality projections (`maxwellian1D`, `maxwellianProj1D`, `maxwellianProjPerp1D`), and Gaussian integral identities come from `PaperLib.Analysis.PDE.MaxwellianProjection`.
  - Staggered finite-difference operators (`staggeredGrad`, `staggeredDiv1D`, `staggeredLaplacian`, `faceAvg`, `varCoeffEllipticOp`), `augmentedBlock3x3` / `reducedBlock2x2` linear algebra, trapezoidal velocity quadrature (`velNode`, `trapQuad`), and Lax--Friedrichs velocity divergence (`lfVelFlux`, `lfVelDiv`) come from `PaperLib.NumericalAnalysis.FiniteDifference.StaggeredBlock`.
  - Second-order interior Taylor extrema lemmas come from `PaperLib.Analysis.Calculus.SecondOrderTaylor`.
  - Euclidean calculus, parametric differentiation under the integral, Gaussian integrals, matrix invertibility, and `ZMod N` arithmetic use `Mathlib`.
- **Truthful Scope & Modeling Boundaries**:
  - **Covered**: All mathematical definitions, nondimensionalizations, continuous 3D and 1D-1V micro--macro equivalences (Lemma 2.1, Proposition 2.1), quasi-neutral Poisson reformulation and coercivity (Proposition 2.2), the 1D-1V kinetic pressure remainder estimate (Lemma 2.2) via a two-pass weighted Hilbert bootstrap, Hilbert low-Mach asymptotics (Proposition 2.3), augmented system equivalence/limit/Dirichlet uniqueness (Proposition 2.4 and Appendix A), semi-discrete AP/IMEX equivalence and `M → 0` limit (Proposition 3.1), fully discrete staggered/Lax--Friedrichs `AP` / `AP-post` / `IMEX` theory (Proposition 3.2, CFL relaxation, uniform `IsUnit`, steady equilibrium invariance, `O(Δt/M^2)` IMEX solver-residual amplification in §4.2), the §4.3 electron temperature diagnostic, and explicit non-vacuity witnesses on nontrivial profiles.
  - **PDE regularity hypotheses**: In keeping with the paper's asymptotic and a priori energy derivations, continuous PDE theorems state explicit `ContDiff`, differentiability, integrability, strict density positivity, and boundary-value regularity hypotheses on solutions rather than constructing global-in-time existence of strong solutions to the coupled Vlasov--BGK--Poisson PDE.
  - **Omitted empirical benchmarks**: Numerical simulation plots, empirical timing comparisons, and Particle-In-Cell (PIC) code runs in Section 4 (outside the algebraic §4.2 solver-tolerance analysis and §4.3 diagnostic formula) are out of scope.

## Section-to-Module Mapping

| Source Location (`paper-arxiv.tex`) | Mathematical Content | Lean Module | Key Declarations |
|---|---|---|---|
| Overview & shared operators | Differential ops (`spatialPartial`, `velPartial`, `spatialLaplacian`), 3D/1D Maxwellians, all continuous & discrete PDE predicates | `Papers/arxiv_2608_07197/Defs.lean` | `dimMaxwellian`, `dimlessMaxwellian`, `maxwellianProjMD`, `SolvesDimVlasovBGKPoisson3D`, `SolvesMicroMacro3D`, `ReformulatedPoisson3D`, `SolvesMicroMacro1D`, `SolvesAugmentedMicroMacro1D`, `SolvesSemiDiscreteAP1D`, `SolvesFullyDiscreteAP` |
| §2.1–2.2 (Eqs. (2.2), (2.3)) | Dimensionless scaling struct, rescaled fields, general dimensionless Vlasov--BGK--Poisson & moment residual helpers | `Papers/arxiv_2608_07197/ScalingDefs.lean` | `DimlessScalingParams`, `scaleDist3D`, `scaleScalar3D`, `scaleVec3D`, `SolvesDimlessGeneral3D`, `dimlessKineticResidual3D` |
| §2.2 (Eqs. (2.1)–(2.4)) | Nondimensionalization proofs, low-Mach specialization (`ϑ₀ = u₀`), Eq. (2.3) sign-flip counterexample | `Papers/arxiv_2608_07197/Nondimensionalization3D.lean` | `dimMaxwellian_rescaling`, `nondimensionalization_general`, `nondimensionalization_lowMach`, `eq3_literal_sign_counterexample_formula` |
| §2.3 (Lemma 2.1, Eqs. (2.5)–(2.10)) | 3D/dD Maxwellian moments, integration by parts in `v`, projection of `ℳ_e`, `∂_t ℳ_e`, `v · ∇_x ℳ_e`, `g_e`, `∂_t g_e`, `v · ∇_x g_e` | `Papers/arxiv_2608_07197/ProjectionIdentities3D.lean` | `integral_dimlessMaxwellian_eq`, `integral_dimMaxwellian_eq`, `maxwellianProjMD_dimlessMaxwellian`, `maxwellianProjMD_dt_dimlessMaxwellian`, `maxwellianProjMD_micro` |
| §2.3 (Proposition 2.1, Eqs. (2.11)–(2.14)) | Exact bidirectional equivalence of 3D dimensionless Vlasov--BGK--Poisson and isothermal micro--macro system | `Papers/arxiv_2608_07197/MicroMacroEquivalence3D.lean` | `maxwellianProjMD_dimlessKineticResidual3D_iff`, `maxwellianProjPerpMD_dimlessKineticResidual3D_iff`, `solvesMicroMacro3D_iff_solvesDimlessVlasovBGKPoisson3D` |
| §2.4.1 (Proposition 2.2, Eqs. (2.15)–(2.18)) | Density wave equation, reformulated Poisson equivalence under initial compatibility, `λ → 0` quasi-neutral elliptic limit & uniform coercivity | `Papers/arxiv_2608_07197/QuasiNeutralLimit3D.lean` | `microMacro3D_implies_wave_and_reformulatedPoisson`, `reformulatedPoisson3D_iff_poisson_of_compat`, `quasineutral_limit_elliptic`, `quasineutral_operator_coercive`, `quasineutral_operator_integral_coercive` |
| §2.4.2 & Appendix A (commutators) | Microscopic source `Σ_M`, Gaussian weighted bounds, spatial and velocity commutators with `Π^⊥` | `Papers/arxiv_2608_07197/KineticCommutators1D.lean` | `microSigma1D`, `microSource1D_eq_sigma`, `commutator_x_microTransport1D`, `commutator_v_microTransport1D`, `dx_equation_general`, `dv_equation_general` |
| §2.4.2 & Appendix A (weighted bounds) | Directional derivative symmetries, moment bounds, `Σ_M` derivative weights, `o(M^2)` convergence rates | `Papers/arxiv_2608_07197/KineticBounds1D.lean` | `weightedTransportOp1D_le`, `microSigma1D_derivs_weighted`, `o_M_sq_of_bound`, `weighted_step_x_moments` |
| §2.4.2 & Appendix A (bootstrap) | Two-pass weighted Hilbert bootstrap for `g_e`, `∂_x g_e`, `∂_v g_e` up to second spatial/velocity derivatives | `Papers/arxiv_2608_07197/KineticBootstrap1D.lean` | `kineticEstimate1D_weighted` |
| §2.4.2 & Appendix A (Lemma 2.2, Eq. (2.27)) | `O(κ) = o(M^2)` kinetic pressure bound on `ℝ` and `[-V_max, V_max]`, initial-layer relaxation, ill-prepared `O(1/κ)` blow-up, non-constant `Σ_M` witness | `Papers/arxiv_2608_07197/KineticEstimate1D.lean` | `lem_ge_estimate_1d`, `initial_layer_compatibility_1d`, `ill_prepared_dt_blowup`, `ill_prepared_dt_blowup_tendsto`, `microSource1D_nontrivial_witness` |
| §2.4.2 (Proposition 2.3, Eqs. (2.20)–(2.26)) | Low-Mach Hilbert expansion asymptotics (`Tendsto` and `HasSum` regimes), Boltzmann relation, quasi-neutral & Lagrange-multiplier Poisson limit | `Papers/arxiv_2608_07197/HilbertLowMachLimit.lean` | `hilbertSeries`, `prop2_3_hilbert_asymptotics`, `prop2_3_hilbert_hasSum`, `hilbertLimit_boltzmann_iff`, `hilbertLimit_lagrange_poisson`, `hilbertLimit_lam_zero_iff` |
| §2.4.2 & Appendix A (Proposition 2.4, Eqs. (2.30)–(2.36) and augmented limit system) | Equivalence between 1D-1V micro--macro and augmented system with `L`, Hilbert asymptotics, `M → 0` limit, Appendix A equation (`eq:aug:3:0`) sign counterexample | `Papers/arxiv_2608_07197/AugmentedFormulation.lean` | `solvesMicroMacro1D_iff_exists_augmentedMicroMacro1D`, `prop2_4_augmented_hilbert_asymptotics`, `solvesAugmentedMicroMacro1D_limit_M_zero`, `eq_aug3_0_literal_sign_counterexample`, `solvesAugmentedLimit1D_lam_zero_iff` |
| §2.4.2 & Appendix A (Proposition 2.4 non-degeneracy) | Interior maximum principle and uniform Dirichlet uniqueness of the augmented limit elliptic system for all `λ ≥ 0` | `Papers/arxiv_2608_07197/AugmentedUniqueness.lean` | `augmented_elliptic_dirichlet_unique`, `solvesAugmentedLimit1D_elliptic_slice_unique`, `solvesAugmentedLimit1D_uniform_dirichlet_unique` |
| §3.1–3.2 (Proposition 3.1, semi-discrete IMEX/AP system) | Semi-discrete microscopic projection & zero-moment preservation, `IMEX ↔ AP` equivalence, `M → 0` limit & uniform Dirichlet uniqueness | `Papers/arxiv_2608_07197/SemiDiscrete.lean` | `solvesSemiDiscreteMicro1D_iff_eulerForm`, `solvesSemiDiscreteMicro1D_preserves_zeroMoments`, `solvesSemiDiscreteIMEX1D_implies_AP`, `solvesSemiDiscreteAP1D_implies_IMEX_up_to_const`, `solvesSemiDiscreteAP1D_limit_M_zero`, `solvesSemiDiscreteAPLimit1D_uniform_dirichlet_unique` |
| §3.3 & §4.2 (Proposition 3.2, microscopic CFL condition) | Phase-space Lax--Friedrichs + trapezoidal projection, `O(κ)` fully discrete bound, CFL relaxation, `AP ↔ AP-post ↔ IMEX`, uniform `IsUnit`, steady equilibrium preservation, `1/M^2` solver-residual amplification | `Papers/arxiv_2608_07197/FullyDiscrete.lean` | `prop_ge_fulldis`, `prop_ge_fulldis_tendsto_zero`, `collisional_cfl_relaxation`, `microscopicCFL_of_unrelaxed`, `solvesFullyDiscreteAP_iff_APPost`, `solvesFullyDiscreteAPPost_iff_IMEX_periodic`, `fullyDiscreteAP_periodic_unique`, `fullyDiscreteAP_dirichlet_isUnit`, `steady_equilibrium_preserved_AP`, `ap_velocity_perturbation_bound`, `imex_velocity_perturbation_amplification`, `imex_mach_tolerance_blowup_witness` |
| §4.3 & global consistency | Electron temperature diagnostic `T_e = T₀ + ⟨v^2 g_e⟩ / n_e` and nontrivial intended-domain witnesses across every continuous, limit, semi-discrete, and `ZMod 3` discrete system | `Papers/arxiv_2608_07197/Witnesses.lean` | `electronTemperature1D`, `electronTemperature1D_nontrivial_witness`, `continuous3d_nontrivial_witness`, `continuous1d_nontrivial_witness`, `hilbertLimit1D_lam_zero_witness`, `augmentedLimit1D_nontrivial_witness`, `semiDiscrete1D_nontrivial_witness`, `fullyDiscrete_zmod3_M_one_witness`, `fullyDiscrete_zmod3_M_zero_witness` |

## Formalization Notes

This section records two minor typographical discrepancies in the compiled LaTeX source `paper-arxiv.tex` (`arXiv:2608.07197`) encountered during formalization—in Eq. (2.3) and Appendix A equation (`eq:aug:3:0`)—along with the repaired formal definitions and compiling Lean counterexamples constructed on genuine solutions satisfying the paper's standing assumptions.

---

### 1. Lorentz term sign and missing velocity gradient in Eq. (2.3)

- **Compiled source location**: `paper-arxiv.tex`, line 231, Eq. (2.3) (`arXiv:2608.07197`).
- **Literal printed equation**:
  $$\frac{\vartheta_0}{v_0}\partial_{t}f_e + v\cdot\nabla_{x}f_e - \eta E + \frac{\vartheta_0}{v_0} \Omega_e \, v\times B \cdot \nabla_{v}f_e = \frac{1}{\kappa_0} \frac{\vartheta_0}{v_0} \nu_{ee} \left(\mathcal{M}_{e}-f_e \right).$$
- **Mathematical discrepancy**:
  1. In the electrostatic force term, `-\eta E` omits the factor `\cdot \nabla_v f_e` (subtracting a vector field `E` from scalar kinetic terms), whereas the dimensional equation (2.1) and the subsequent low-Mach specialization (2.4) (line 243) write `-\eta E \cdot \nabla_v f_e`.
  2. In the magnetic Lorentz term, substituting the dimensionless scales (2.2) into (2.1) (where the dimensional kinetic equation has `-(e/m_e)(E + v \times B) \cdot \nabla_v f_e`) produces a minus sign, `-\frac{\vartheta_0}{v_0} \Omega_e (v \times B) \cdot \nabla_v f_e`, matching the minus sign in (2.4) (`-\Omega_e M v \times B \cdot \nabla_v f_e`). The literal `+` sign in (2.3) flips the direction of magnetic gyration.
- **Formalization & Counterexample**:
  - **Repaired predicate and theorem**: `SolvesDimlessGeneral3D` in [`Papers/arxiv_2608_07197/ScalingDefs.lean`](Papers/arxiv_2608_07197/ScalingDefs.lean) and `nondimensionalization_general` in [`Papers/arxiv_2608_07197/Nondimensionalization3D.lean`](Papers/arxiv_2608_07197/Nondimensionalization3D.lean) use `- \eta E \cdot \nabla_v f_e - \frac{\vartheta_0}{v_0} \Omega_e (v \times B) \cdot \nabla_v f_e`.
  - **Counterexample (`eq3_literal_sign_counterexample_formula`)**: In [`Papers/arxiv_2608_07197/Nondimensionalization3D.lean`](Papers/arxiv_2608_07197/Nondimensionalization3D.lean), a smooth rotating 3D Maxwellian $f_e(t, x, v) = \mathcal{M}_{1, u_e(t), 1}(v)$ with $u_e(t, x) = (\cos t, \sin t, 0)$, $B = (0, 0, 1)$, $\phi = 0$ ($E = 0$), and unit scaling parameters satisfies all three dimensional moment identities, the dimensional system (2.1) (`SolvesDimVlasovBGKPoisson3D`), and the repaired system (2.3) (`SolvesDimlessGeneral3D`), yet violates the literal `+` Lorentz sign at $(t, x, v) = (0, 0, (0, 1, 0))$ by a nonzero Maxwellian density value.

---

### 2. Sign of the potential flux term in Appendix A equation (`eq:aug:3:0`)

- **Compiled source location**: `paper-arxiv.tex`, line 2197, equation (`eq:aug:3:0`) in Appendix A (`arXiv:2608.07197`).
- **Literal printed equation**:
  $$- \eta \partial_x \left( n_e \partial_x \phi\right) = T_{e,0} \partial^2_{xx} n_e.$$
- **Mathematical discrepancy**:
  As explained immediately below equation (`eq:aug:3:0`) (line 2201), this relation is obtained by differentiating the spatial Boltzmann equilibrium equation (2.22), namely $T_{e,0}\partial_x n_e - \eta n_e \partial_x \phi = 0$, with respect to $x$. Differentiating gives
  $$T_{e,0}\partial^2_{xx} n_e - \eta \partial_x (n_e \partial_x \phi) = 0 \iff +\eta \partial_x (n_e \partial_x \phi) = T_{e,0}\partial^2_{xx} n_e.$$
  The `+` sign also matches taking the formal limit $M \to 0$ in the finite-$M$ augmented equation (2.32) (`M^2 \partial_x L = T_{e,0} \partial_x n_e - \eta n_e \partial_x \phi`) after spatial differentiation, as well as the semi-discrete limit equation (`23:0`). Under the literal `-` sign, the second-order operator reverses ellipticity sign and fails on every non-harmonic positive Boltzmann equilibrium.
- **Formalization & Counterexample**:
  - **Repaired predicate and theorems**: `SolvesAugmentedLimit1D` in [`Papers/arxiv_2608_07197/Defs.lean`](Papers/arxiv_2608_07197/Defs.lean), `solvesAugmentedMicroMacro1D_limit_M_zero` in [`Papers/arxiv_2608_07197/AugmentedFormulation.lean`](Papers/arxiv_2608_07197/AugmentedFormulation.lean), and `solvesAugmentedLimit1D_uniform_dirichlet_unique` in [`Papers/arxiv_2608_07197/AugmentedUniqueness.lean`](Papers/arxiv_2608_07197/AugmentedUniqueness.lean) use `+\eta \partial_x (n_e \partial_x \phi) = T_{e,0}\partial^2_{xx} n_e`.
  - **Counterexample (`eq_aug3_0_literal_sign_counterexample`)**: In [`Papers/arxiv_2608_07197/AugmentedFormulation.lean`](Papers/arxiv_2608_07197/AugmentedFormulation.lean), for arbitrary $\lambda \in \mathbb{R}$, the smooth strictly positive profile $n_e(t, x) = \exp(\cos x)$, $u_e = 0$, $L = 0$, $\phi(t, x) = \cos x$, $g_e = 0$, $n_i(x) = \exp(\cos x) + \lambda^2 \cos x$ with $\eta = T_{e,0} = 1$ satisfies `SolvesAugmentedMicroMacro1D` for every $M, \kappa \in \mathbb{R}$ and satisfies the repaired limit system `SolvesAugmentedLimit1D`, whereas the literal `-` sign fails at $x = 0$ (since $-\partial_x(n_e \partial_x \phi)|_{x=0} = e \ne -e = \partial^2_{xx} n_e|_{x=0}$).
