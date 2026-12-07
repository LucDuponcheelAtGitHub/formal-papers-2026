# Stability of the Shape for Circular Vortex Filaments under Non-Symmetric Perturbations

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Masashi Aiki and Mitsuo Higaki, *"Stability of the Shape for Circular Vortex Filaments under Non-Symmetric Perturbations"* (`arXiv:2602.18155v3`).

## Formalization Notes

Compiled manuscript checked: `v3_arXiv_Manuscript.tex` (`arXiv:2602.18155v3`).

### 1. Orientation in the Equality Case of Proposition A.1 (line 1021)

- **Compiled statement**: Proposition A.1 states that for every closed unit-speed curve $\mathbf{x} \in H^2(\mathbb{T}_{2\pi R})^3$, one has $\mathbf{P}[\mathbf{x}] \cdot \mathbf{e}_3 \le \pi R^2$, and asserts: *"Moreover, the equality holds if and only if $\mathbf{x}(\mathbb{T})$ is a circle of radius $R$ on a plane parallel to the $xy$-plane."*
- **Note**: While the upper bound $\mathbf{P}[\mathbf{x}] \cdot \mathbf{e}_3 \le \pi R^2$ holds unconditionally, the unoriented set-theoretic equality condition omits the orientation of the planar projection $\gamma(s) = (x_1(s), x_2(s))$. By Green's theorem, $P_3 = \mathbf{P}[\mathbf{x}] \cdot \mathbf{e}_3$ is the *signed* area enclosed by $\gamma$, so traversing a horizontal circle of radius $R$ in the clockwise (negative) direction reverses the sign to $P_3 = -\pi R^2$.
- **Compiling counterexample (`Papers/arxiv_2602_18155/Isoperimetric.lean`)**:
  - `clockwiseCircleProfile R` (defined as $(R\cos(s/R), -R\sin(s/R), 0)$) is real-valued periodic (`isRealPeriodic_clockwiseCircleProfile`), unit-speed arclength-parametrized (`isArclengthPeriodicCurve_clockwiseCircleProfile`), and has image in $\mathbb{R}^3$ equal to the horizontal circle of radius $R$ (`range_realRep_clockwiseCircleProfile_eq_horizontalCircleSet`), yet satisfies $P_3 = -\pi R^2 \neq \pi R^2$ (`fluidImpulse_inner_e3_clockwiseCircleProfile_ne`, packaged in `exists_clockwise_circle_counterexample`).
- **Formalized repairs (`Papers/arxiv_2602_18155/Isoperimetric.lean`)**:
  - **Oriented equality** (`fluidImpulse_inner_e3_eq_pi_mul_sq_iff`): $\mathbf{P}[\mathbf{x}] \cdot \mathbf{e}_3 = \pi R^2$ holds if and only if $\mathbf{x}$ is a positively oriented (counterclockwise) horizontal circle of radius $R$ up to $z$-axis rotation and spatial translation.
  - **Unoriented equality** (`abs_fluidImpulse_inner_e3_eq_pi_mul_sq_iff_range_eq_horizontalCircleSet` and `abs_fluidImpulse_inner_e3_eq_pi_mul_sq_iff_parametric`): $|\mathbf{P}[\mathbf{x}] \cdot \mathbf{e}_3| = \pi R^2$ holds if and only if the image of $\mathbf{x}$ in $\mathbb{R}^3$ is a circle of radius $R$ lying in a plane parallel to the $xy$-plane (equivalently, $\mathbf{x}$ is either counterclockwise or clockwise parametrized).

## Source & Attribution

- **Title**: *Stability of the Shape for Circular Vortex Filaments under Non-Symmetric Perturbations*
- **Author(s)**: Masashi Aiki, Mitsuo Higaki
- **Copyright**: Copyright © 2026 Masashi Aiki, Mitsuo Higaki (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2602.18155 (`arXiv:2602.18155v3`); arXiv math.AP (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- Global-in-time orbital stability without any smallness assumption (`orbitalStability_of_isPeriodicBinormalSolution` for any $H^4(\mathbb{T}_{2\pi R}; \mathbb{R}^3)$ periodic binormal flow solution `IsPeriodicBinormalSolution`, and `orbitalStability_circularFilament` for Theorem 1.1 combining the stability analysis with Tani–Nishiyama global existence in `PaperLib.Analysis.VortexFilament.FlowWellPosedness`): for all $t \ge 0$, $\mathrm{dist}(\mathbf{x}(t), \Sigma) \le C\sqrt{d_1 + d_2}$ and $|\mathcal{P}_0(\mathbf{x}(t) - \mathbf{x}^R(t) - \mathbf{x}_0)| \le C(d_1 + d_2)t$, where $d_1 = |\mathbf{P}[\mathbf{x}_0] - \pi R^2 \mathbf{e}_3|$ and $d_2 = \|\boldsymbol{\varphi}_{0ss}\|^2 - R^{-2}\|\boldsymbol{\varphi}_{0s}\|^2$.
- Unconditional forward-in-time $H^4$ uniqueness on $[0, \infty)$ for the periodic Da Rios flow (`VortexFilament.IsPeriodicBinormalSolution.eq_of_nonneg` and `eqOn_Ici` in `PaperLib.Analysis.VortexFilament.FlowWellPosedness`).
- All conservation laws (arclength parametrization, vector fluid impulse, relative energy), Fourier mode decompositions, Section 2.1 high-frequency $|n| \ge 2$ energy inner product and Corollary 2.3 three-way squared equivalence, Section 2.2 global $\pm 1$ phase-optimization and fluid-impulse control without smallness thresholds, Section 2.3 zero-mode Fourier impulse cancellation and global $O((d_1 + d_2)t)$ drift estimate, Section 2.4 tilted circular filament optimality and joint non-vacuity (`tiltedCircular_joint_nonvacuity_and_optimality`, `orbitalStability_constant_ge_inv_pi_mul_cube`, `orbitalStability_circularFilament_constant_ge`), and all of Appendix A (`Isoperimetric.lean`).

## Axioms

All declarations in `Papers/arxiv_2602_18155/`—including the full global orbital stability theorem `orbitalStability_circularFilament` (which invokes Tani–Nishiyama global existence `VortexFilament.taniNishiyama_exists_periodicBinormalSolution` from `PaperLib.Analysis.VortexFilament.FlowWellPosedness`)—compile strictly under Lean's standard axioms (`propext`, `Classical.choice`, `Quot.sound`), with no `sorry`, `admit`, or custom axioms.

## Module Map

### Paper Modules (`Papers/arxiv_2602_18155`)

- `Papers/arxiv_2602_18155/Isoperimetric.lean`: Appendix A (Proposition A.1): planar projection and Green's signed-area bridge, isoperimetric inequality $\mathbf{P}[\mathbf{x}] \cdot \mathbf{e}_3 \le \pi R^2$, clockwise circle counterexample (`exists_clockwise_circle_counterexample`), and sharp oriented and unoriented equality characterizations.
- `Papers/arxiv_2602_18155/Basic.lean`: Section 1 symmetry manifold $\Sigma$ (`circularOrbitManifold`), $H^2$ orbital distance (`orbitalDist`), Section 2 perturbation PDE (`hasDerivAt_perturbation_h2`), conservation laws (`conservation_laws`), Fourier mode decomposition (`orbitalDist_sq_eq_pm1OrbitalDistH2_sq_add_highMode`), and Section 2.1 high-frequency relative-energy inner product/norm and Corollary 2.3 equivalence (`energyInner`, `energyNorm`, `hasSum_energyNorm_sq`, `energyNorm_equiv_hmNorm_of_projLe1_eq_zero`, `highModePerturb_hmNorm_equiv`, `highModePerturb_hmNorm_sq_le_relativeEnergy`).
- `Papers/arxiv_2602_18155/LowModes.lean`: Section 2.2 $\pm 1$ orbital distance (`pm1OrbitalDistL2`), exact phase minimization lemma (`min_norm_sub_exp_mul_sq`, `optimalPhase`), orthogonal mode-1 basis (`mode1Lambda`, `mode1Mu`, `mode1Nu`, `coeff_one_eq_basis_expansion`, `norm_coeff_one_sq_eq`, `fluidImpulse_projPm1_inner_e3_eq`), global arclength and fluid-impulse inequalities (`pm1OrbitalDistL2_sq_eq_basis`, `arclength_mode1_basis_eq`, `fluidImpulse_e3_sub_ge_of_arclength`, `mode1_basis_sq_le_fluidImpulse`), $\boldsymbol{\psi}$ norm identity (Lemma 2.6, `l2Norm_pm1ModePerturb_eq`), and global $\pm 1$ stability without smallness (`pm1OrbitalDistL2_sq_le`, `pm1OrbitalDistH2_sq_le`).
- `Papers/arxiv_2602_18155/ZeroMode.lean`: Section 2.3 zero-mode evolution (`hasDerivAt_zeroModeVec_perturbation`), exact Fourier impulse cancellation (`hasSum_zeroModeVec_cross_sub_inv_pi_mul_cube_fluidImpulse`), velocity residual bound (`norm_zeroModeVec_cross_sub_fluidImpulse_le`), and global linear-in-time $O((d_1 + d_2)t)$ drift (`norm_deriv_zeroModeVec_perturbation_le`, `norm_zeroModeVec_perturbation_sub_zero_le`, `norm_zeroModeVec_sub_circularEvolution_sub_init_le`).
- `Papers/arxiv_2602_18155/OrbitalStability.lean`: Theorem 1.1 (`orbitalStability_of_isPeriodicBinormalSolution`, `orbitalStability_circularFilament`) and Section 2.4 tilted circular filament optimality (`tiltedCircularEvolution`, `relativeEnergy_tiltedCircularProfile_sub_circularProfile`, `sup_norm_realRep_tiltedCircularEvolution_sub`, `tiltedCircular_joint_nonvacuity_and_optimality`, `orbitalStability_constant_ge_inv_pi_mul_cube`, `orbitalStability_circularFilament_constant_ge`).

### Supporting `PaperLib` Modules

- `PaperLib/Analysis/VortexFilament/PeriodicCurve.lean`: Real-periodicity (`IsRealPeriodic`), 3D cross products and axial/tilting rotations, normalized $L^2(\mathbb{T}_L)$ and $H^m(\mathbb{T}_L)$ norms (`hmNorm`), Fourier projections (`projZero`, `projPm1`, `projHigh`, `projLe1`), and $H^s$ Sobolev cross product (`crossPeriodic`).
- `PaperLib/Analysis/VortexFilament/PeriodicCurveImpulse.lean`: Unit-speed arclength predicate (`IsArclengthPeriodicCurve`), fluid impulse functional (`fluidImpulse`), circular vortex filament profile (`circularProfile`), and equivariance identities.
- `PaperLib/Analysis/VortexFilament/PeriodicFlow.lean`: Periodic Da Rios binormal flow solution class (`IsPeriodicBinormalSolution`), unconditional conservation laws, relative energy (`relativeEnergy`), translating circular filament (`circularEvolution`), $\mathrm{SO}(3)$ equivariance, and sharpness counterexamples.
- `PaperLib/Analysis/VortexFilament/FlowWellPosedness.lean`: Unconditional $H^4$ forward-in-time uniqueness (`eq_of_nonneg`, `eqOn_Ici`), circular base-case uniqueness and reality sharpness, Tani–Nishiyama global existence (`taniNishiyama_exists_periodicBinormalSolution`), and `taniNishiyamaSolution` flow API.

## Source Correspondence

| Source Reference (`arXiv:2602.18155v3`) | Lean Declaration(s) |
|:--- |:--- |
| Section 1, symmetry manifold $\Sigma$ and orbital distance | `circularOrbitManifold`, `orbitalDist`, `exists_orbitalDist_eq` |
| Theorem 1.1, estimates (1.3) and (1.4) | `orbitalStability_of_isPeriodicBinormalSolution`, `orbitalStability_circularFilament` |
| Section 2, perturbation PDE and mode splitting | `perturbation`, `zeroModePerturb`, `pm1ModePerturb`, `highModePerturb`, `hasDerivAt_perturbation_h2` |
| Lemma 2.1 (i)–(iii), conservation laws | `solution_arclength_preserved`, `solution_fluidImpulse_conserved`, `solution_relativeEnergy_conserved`, `conservation_laws` |
| Section 2, orbital distance decomposition | `orbitalDist_sq_eq_pm1OrbitalDistH2_sq_add_highMode`, `orbitalDist_le_pm1OrbitalDistH2_add_highMode` |
| Section 2.1, Lemma 2.2, and Corollary 2.3 | `energyInner`, `energyNorm`, `hasSum_energyNorm_sq`, `energyNorm_equiv_hmNorm_of_projLe1_eq_zero`, `highModePerturb_hmNorm_equiv`, `highModePerturb_hmNorm_sq_le_relativeEnergy` |
| Section 2.2, Lemma 2.4 (phase minimization) | `hmNorm_projPm1_eq`, `pm1OrbitalDistL2`, `min_norm_sub_exp_mul_sq`, `optimalPhase`, `optimalPhase_minimizes_pm1OrbitalDistL2` |
| Section 2.2, orthogonal basis, Lemma 2.6, and global $\pm 1$ bound | `mode1Lambda`, `mode1Mu`, `mode1Nu`, `pm1OrbitalDistL2_sq_eq_basis`, `arclength_mode1_basis_eq`, `fluidImpulse_e3_sub_ge_of_arclength`, `mode1_basis_sq_le_fluidImpulse`, `pm1OrbitalDistL2_sq_le`, `pm1OrbitalDistH2_sq_le`, `l2Norm_pm1ModePerturb_eq` |
| Section 2.3, zero-mode evolution and linear drift | `hasDerivAt_zeroModeVec_perturbation`, `hasSum_zeroModeVec_cross_sub_inv_pi_mul_cube_fluidImpulse`, `norm_zeroModeVec_cross_sub_fluidImpulse_le`, `norm_zeroModeVec_sub_circularEvolution_sub_init_le` |
| Section 2.4, tilted circular filament example | `tiltedCircularProfile`, `tiltedCircularEvolution`, `relativeEnergy_tiltedCircularProfile_sub_circularProfile`, `sup_norm_realRep_tiltedCircularEvolution_sub`, `tiltedCircular_joint_nonvacuity_and_optimality`, `orbitalStability_circularFilament_constant_ge` |
| Appendix A, Proposition A.1 | `fluidImpulse_inner_e3_le_pi_mul_sq`, `exists_clockwise_circle_counterexample`, `fluidImpulse_inner_e3_eq_pi_mul_sq_iff`, `abs_fluidImpulse_inner_e3_eq_pi_mul_sq_iff_range_eq_horizontalCircleSet` |

## Normalization Notes

- See `## Formalization Notes` for the orientation discrepancy in the equality statement of Proposition A.1 in `arXiv:2602.18155v3`.
- In Section 2.1, `energyInner` and `energyNorm` include the manuscript's $\frac{1}{2\pi R}$ normalization so that $\|u\|_E^2 = R^{-4}\sum_{n\in\mathbb{Z}} n^2(n^2-1)|\hat{u}_n|^2$ (`hasSum_energyNorm_sq`), while `relativeEnergy` in `PaperLib` denotes the unnormalized relative energy $E[u] = \|u_{ss}\|_{L^2(\mathbb{T})}^2 - R^{-2}\|u_s\|_{L^2(\mathbb{T})}^2 = 2\pi R \|u\|_E^2$ matching $d_2 = E[\boldsymbol{\varphi}_0]$ in Theorem 1.1.

## Verification

```bash
lake build --no-ansi
lake exe runLinter --no-build
lake exe axioms --root Papers
```
