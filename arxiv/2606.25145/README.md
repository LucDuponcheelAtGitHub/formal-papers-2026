# Nonlinear Lissajous Orbits and Particular Superintegrability

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of A. M. Escobar-Ruiz and R. Azuaje, *"Nonlinear Lissajous orbits and particular superintegrability"* (`arXiv:2606.25145v2`).

## Formalization Notes

Reference source: `main.tex` (`arXiv:2606.25145v2`).

### 1. Implicit Harmonic Lissajous Relation (Section 2.1, Eq. (13))

#### Source statement

In Section 2.1 (Eq. (13)), for a resonant harmonic trajectory
$$x(t) = R_x \cos(\omega_x t - \delta_x), \qquad y(t) = R_y \cos(\omega_y t - \delta_y)$$
with rational frequency ratio $\omega_x / \omega_y = p / q$ ($p, q \in \mathbb{Z}_{>0}$ coprime) and relative phase $\Delta = q \delta_x - p \delta_y$, the preprint writes the single-branch equation
$$\cos\!\left(q\,\arccos\frac{x}{R_x}\right) = \cos\!\left(p\,\arccos\frac{y}{R_y} - \Delta\right)$$
as the implicit orbit relation describing the trajectory.

#### Note

Because $\arccos(\cos\theta) \in [0, \pi]$ agrees with $\theta \bmod 2\pi$ only when $\sin\theta \ge 0$ and equals $-\theta \bmod 2\pi$ when $\sin\theta \le 0$, one has
$$\cos\!\left(p\,\arccos\frac{y}{R_y} - \Delta\right) = \cos\!\bigl(p(\omega_y t - \delta_y) - \mathrm{sgn}(\sin(\omega_y t - \delta_y))\,\Delta\bigr).$$
Consequently, on half-cycles where $\sin(\omega_y t - \delta_y) < 0$, the unbranched right-hand side evaluates $\cos(p(\omega_y t - \delta_y) + \Delta)$ rather than $\cos(q(\omega_x t - \delta_x)) = \cos(p(\omega_y t - \delta_y) - \Delta)$, so the stated equality fails whenever $\Delta \notin \pi\mathbb{Z}$.

#### Formalized counterexample

`Papers.arxiv_2606_25145.erratum_lissajous_orbit_counterexample` in [Harmonic.lean](Papers/arxiv_2606_25145/Harmonic.lean) constructs an explicit harmonic trajectory satisfying all hypotheses ($m = 1$, $A = 1$, $p = q = 1$, initial point $z_0 = (0, 1, 1, 0)$ with amplitudes $R_x = R_y = 1$ and phases $\delta_x = \pi/2$, $\delta_y = 0$, $\Delta = \pi/2$) and proves that at $t = 3\pi/2$:
$$\cos(\arccos(x(3\pi/2)/R_x)) = -1 \neq 1 = \cos(\arccos(y(3\pi/2)/R_y) - \Delta),$$
and moreover that this inequality persists for every choice of $(\delta_x, \delta_y)$ representing $(x(t), y(t))$ in amplitude-phase form.

#### Formalization

In [Harmonic.lean](Papers/arxiv_2606_25145/Harmonic.lean), the relation is proved in three exact forms:

1. **Branch-signed trigonometric form**:
   - `lissajous_orbit_cos_sub_of_sin_nonneg`: $\cos(q \arccos(x/R_x)) = \cos(p \arccos(y/R_y) - \Delta)$ when $\sin(\omega_y t - \delta_y) \ge 0$.
   - `lissajous_orbit_cos_add_of_sin_nonpos`: $\cos(q \arccos(x/R_x)) = \cos(p \arccos(y/R_y) + \Delta)$ when $\sin(\omega_y t - \delta_y) \le 0$.
2. **Exact validity locus of the unbranched equation**:
   - `lissajous_orbit_eq_of_phaseDiff_eq_int_mul_pi` and `lissajous_orbit_eq_of_phaseDiff_eq_zero`: when $\Delta \in \pi\mathbb{Z}$ (in particular $\Delta = 0$, used in the subsequent algebraic curves $f_1, f_4, f_9$), the unbranched identity holds for all $t \in \mathbb{R}$.
3. **Global branch-free algebraic orbit identity**:
   - `lissajous_chebyshev_orbit_sq_eq`: for all $t \in \mathbb{R}$ and all $\Delta \in \mathbb{R}$,
     $$\bigl(T_q(x/R_x) - \cos\Delta \cdot T_p(y/R_y)\bigr)^2 = \sin^2\Delta \cdot \bigl(1 - T_p(y/R_y)^2\bigr).$$

## Source & Attribution

- **Title**: *Nonlinear Lissajous orbits and particular superintegrability*
- **Author(s)**: A. M. Escobar-Ruiz, R. Azuaje
- **Copyright**: Copyright © 2026 A. M. Escobar-Ruiz, R. Azuaje (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2606.25145 (`arXiv:2606.25145v2`); arXiv math-ph (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All definitions, equations of motion, trajectories, period and frequency scaling laws, nonlinear resonance manifolds, orbit characterizations, global and particular integrals of motion, functional independence witnesses, mass-scaling invariances, and non-polynomiality results across Sections 2–4 of `arXiv:2606.25145v2` are formalized and checked under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s, zero external axiomatized theorems, and zero open-conjecture assumptions.

Non-theorem prose in Section 1 (historical background and motivation) and Section 5 (outlook on quantum mechanics and non-separable perturbations) lies outside formal theorem statements; Figures 1–5 illustrate plotted trajectories and scaling curves whose exact mathematical equations and monotonicity properties are formally proved. A branch-sign discrepancy in Section 2.1, Eq. (13), is documented with a verified counterexample and adjusted formulations in `## Formalization Notes`.

## Module Map

### Paper Modules (`Papers/arxiv_2606_25145`)

| Module | Coverage | Key Declarations |
|:--- |:--- |:--- |
| [Papers/arxiv_2606_25145.lean](Papers/arxiv_2606_25145/) | Umbrella export | Re-exports all modules of `Papers.arxiv_2606_25145` |
| [Defs.lean](Papers/arxiv_2606_25145/Defs.lean) | Eq. (1), Sec. 4.1, `L_z` | `PhaseSpace`, `anisoPowerHamiltonian`, `partialEnergyX`, `partialEnergyY`, `IsHamiltonianTrajectory`, `trajectory_unique_of_eq_zero`, `poissonBracket_anisoPowerHamiltonian_angularMomentum`, `diagPos_invariant_of_trajectory`, `diagNeg_invariant_of_trajectory` |
| [Harmonic.lean](Papers/arxiv_2606_25145/Harmonic.lean) | Section 2 (`N = 1`) | `harmFreqX`, `harmFreqY`, `harmTrajectory`, `harmPhase_exists`, `isLeast_period_of_harmFreq_ratio_eq`, `closure_range_pos_eq_Icc_prod_of_irrational`, `erratum_lissajous_orbit_counterexample`, `lissajous_chebyshev_orbit_sq_eq`, `harmComplexIntegralRe`, `harmComplexIntegralIm`, `harmComplexIntegral_fderiv_linearIndependent`, `harmIntegralA4`, `harmIntegralA9` |
| [ActionAngle.lean](Papers/arxiv_2606_25145/ActionAngle.lean) | Action-angle & `J^{(p,q)}` | `turningPointX`, `turningPointY`, `periodX`, `periodY`, `freqScaleConst`, `angularFreqX`, `angularFreqY`, `angularFreq_ratio_eq_one_div_iff`, `exists_powerCos_trajectory`, `powerPhaseAngle1D`, `phaseAngleX`, `phaseAngleY`, `resonantPhaseCos`, `resonantPhaseSin`, `poissonBracket_resonantPhase_eq_zero_iff` |
| [Quartic.lean](Papers/arxiv_2606_25145/Quartic.lean) | Section 3 (`N = 2`) | `quarticAlphaX`, `quarticAlphaY`, `quarticCnTrajectory`, `exists_quartic_jacobiCn_trajectory`, `quarticFreqConst`, `quarticResonantTrajectoryCond`, `quarticResonantOrbitPoly`, `quarticOrbitPoly1`, `quarticOrbitPoly16`, `quarticOrbitPoly81`, `quarticParticular12`, `quarticParticular13`, `quarticParticularGeneral` |
| [GeneralCase.lean](Papers/arxiv_2606_25145/GeneralCase.lean) | Section 4 (`N ≥ 3`) | `strictMonoOn_freqRatio_energyRatio`, `strictMonoOn_resonanceAnisotropyCurve`, `genResonantAnisotropy`, `exists_general_resonant_trajectory`, `spatialOrbit_eq_of_rescaled_masses`, `AN`, `general_resonant_orbit_neg_momX`, `general_resonant_orbit_nonneg_momX`, `general_resonant_orbit_monotonic_branch`, `no_universal_poly_ansatz`, `lowest_resonance_one_two`, `lowest_resonance_one_three` |

### Shared Mathematical Infrastructure (`PaperLib`)

- `PaperLib.Analysis.SpecialFunctions.JacobiElliptic.Multiplication`: `n`-fold rational multiplication formulas `Real.jacobiCn_nat_mul` (`P_n`, `Q_n`, `S_n`), denominator positivity `Real.jacobiCnMulDen_pos`, and explicit lemniscatic double- and triple-angle identities at `k = 1 / √2`.
- `PaperLib.Analysis.SpecialFunctions.GeneralizedCosine`: generalized quarter-period `Real.powerCosQuarterPeriod` (`K_n`), inverse power-cosine `Real.powerArcCos`, global `C^2` periodic power-cosine `Real.powerCos` (`C_n`), ODE representation `Real.eq_scaled_powerCos_of_ode`, and specializations `Real.powerCos_one_eq_cos` and `Real.powerCos_two_eq_jacobiCn`.
