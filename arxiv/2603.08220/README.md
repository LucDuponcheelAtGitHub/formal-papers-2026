# Formalization of `arXiv:2603.08220v1`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Caveats on formulating finite elasto-plasticity in curvilinear
coordinates* by Giuliano Pretti, Robert E. Bird, William M. Coombs, and Charles E. Augarde
(`arXiv:2603.08220v1`, `math.NA`). All declarations reside strictly in `namespace
Papers.arxiv_2603_08220` and are proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Caveats on formulating finite elasto-plasticity in curvilinear coordinates*
- **Author(s)**: Giuliano Pretti, Robert E. Bird, William M. Coombs, Charles E. Augarde
- **Copyright**: Copyright © 2026 Giuliano Pretti, Robert E. Bird, William M. Coombs, Charles E. Augarde (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2603.08220 (`arXiv:2603.08220v1`); arXiv math.NA (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Summary

- **Axioms**: Every theorem in `Papers.arxiv_2603_08220` depends exclusively on standard Lean
  axioms (`propext`, `Classical.choice`, `Quot.sound`).
- **Mathematical coverage**:
  - **Section 2 & Appendix C (Cavity Expansion & Cylindrical Calculus)**: Forward/inverse
    cylindrical charts, Jacobians, metrics, shifter, 27 Christoffel symbols, and the radial cavity
    expansion example demonstrating why naive curvilinear determinants (`α` vs `α²`) and raw
    coordinate components (`X^{ii}_{II} = 1` vs physical `X^{<ii II>} = α`) fail without metric
    factors.
  - **Sections 3.1–3.7 (General Curvilinear Kinematics & Covariant Calculus)**: Polar and SVD
    decompositions, two-point shifter properties (metric-adjoint inverse
    `G₀⁻¹ * Sᵀ * Gₜ = S⁻¹` vs raw component transpose `Sᵀ ≠ S⁻¹` in non-orthonormal charts),
    mixed right/left Cauchy–Green tensors, coordinate-invariant Jacobian
    `J = det(X) √(det gₜ) / √(det g₀)`, Christoffel symmetry, covariant basis derivatives,
    two-point covariant gradient chain rule, displacement-based deformation gradients (total,
    inverse, and incremental), and counterexamples to coordinate-tuple displacement and shifter
    index typos.
  - **Section 3.8 & Section 4 (Elastoplasticity, Stresses, Piola Identity & Equilibrium)**:
    Goodbrake intermediate metric `g̊ = (X^p)ᵀ g₀ X^p`, multiplicative Jacobian split `J = J^e J^p`
    and `J^e = exp(tr ε^e)`, first Piola–Kirchhoff, semi-Kirchhoff (`ζ = J^e σ`), Kirchhoff
    (`τ = J σ`), and Eshelby-zeta (`ξ^ζ = ζ - ψ̄ 1`) stresses, angular momentum symmetry,
    curvilinear Nanson's formula and Piola traction transformation, Voss–Weyl identity, curvilinear
    Piola divergence identity `Div P = J div σ`, and strong/weak Updated Lagrangian (UL) vs Total
    Lagrangian (TL) equilibrium equivalence.
  - **Section 5 (Axisymmetric Formulation, Weighted Sobolev Space & FEM Workflows)**: Axisymmetric
    2π volume and oriented surface-of-revolution reductions, weighted axisymmetric Sobolev space
    `AxisymmetricSobolevSpace` (`(H¹(Ω))²` with canonical Sobolev boundary traces via
    `TauCeti.PDE.partialBoundaryTraceL` and `∫_Ω (v_r)² / R < ∞`) and linear subspace
    `axSobolevSubmodule`, Galerkin finite-element residual assembly and UL/TL equivalence, and
    step-by-step consistency between Algorithm 1 (UL) and Algorithm 2 (TL).
  - **Section 6 & Appendix A (Thermodynamics, Hencky Hardening & Modified Cam-Clay)**: Mass
    conservation, time-rate kinematics `∂X/∂t`, additive spatial velocity gradient split
    `l = l^e + l^p`, Jacobi's rate formula for `J^p`, Clausius–Duhem dissipation inequalities in
    semi-Kirchhoff and Eshelby-zeta form, Coleman–Noll isotropic representation, principle of
    maximum plastic dissipation from KKT optimality, decoupled Hencky-hardening energy (exponential
    and linear `κ = 0` cases), and Modified Cam-Clay yield function and critical-state gradient.
  - **Appendix B & Section 6 (Consistent Linearisation & Table 2 Witnesses)**: Covariant vs
    partial derivative distinction for the axisymmetric hoop component, fourth-order tensor
    `fourthOrderB`, plastic Jacobian derivative `∂J^p/∂X`, spatial tangent modulus `spatialTangentA`
    (with Cauchy-stress form and isochoric reduction), full internal-force integrand Fréchet
    derivative, coupled constitutive block linearisation operators `[A]` (stress-solve) and `[Ǎ]`
    (strain-solve), and non-vacuity witnesses for the Section 6 Table 2 hollow-cylinder Sobolev
    space (`IsBoundedLipschitzDomain Ω_cyl` and full equality with `mixedDirichletSubmodule`) and
    Hencky–Cam-Clay KKT yield state.
  - **Numerical benchmarks (`Section 6`)**: Finite-element convergence curves, Gauss-point stress
    trajectories, and Newton–Raphson iteration counts (`Table 3`, `Figs. 6–8`) are empirical
    simulation outputs rather than mathematical claims; the analytical constitutive model,
    geometric domain, and material parameters (`Table 2`) are formalized and verified non-vacuous.

## Module Map

- [`Papers/arxiv_2603_08220.lean`](Papers/arxiv_2603_08220/): Top-level umbrella re-exporting all
  eight submodules.
- [`Papers/arxiv_2603_08220/Defs.lean`](Papers/arxiv_2603_08220/Defs.lean): Curvilinear bases and metrics, cylindrical
  charts, two-point kinematic tensors, Christoffel symbols, covariant differential operators,
  Goodbrake metric, stress measures, and Modified Cam-Clay definitions.
- [`Papers/arxiv_2603_08220/CavityExpansion.lean`](Papers/arxiv_2603_08220/CavityExpansion.lean): Cylindrical coordinate
  chart inverses, Jacobians, metrics, shifter, 27 Christoffel symbols, and Section 2 cavity
  expansion caveats.
- [`Papers/arxiv_2603_08220/KinematicsAndCovariant.lean`](Papers/arxiv_2603_08220/KinematicsAndCovariant.lean): Polar/SVD
  decompositions, shifter metric-adjoint, mixed Cauchy–Green tensors, Jacobian identities,
  covariant basis derivatives, displacement formulas, and Section 3 errata counterexamples.
- [`Papers/arxiv_2603_08220/ElastoplasticAndEquilibrium.lean`](Papers/arxiv_2603_08220/ElastoplasticAndEquilibrium.lean):
  Goodbrake intermediate metric, `J = J^e J^p`, stress symmetry, curvilinear Nanson/Piola
  identities, Voss–Weyl identity, and 3D strong/weak UL/TL equilibrium equivalence.
- [`Papers/arxiv_2603_08220/Axisymmetric.lean`](Papers/arxiv_2603_08220/Axisymmetric.lean): Axisymmetric cylindrical
  evaluations, 2π domain-of-revolution integral reduction, trace-based weighted axisymmetric
  Sobolev space, Galerkin assembly, and UL/TL algorithm step consistency.
- [`Papers/arxiv_2603_08220/ThermodynamicsAndCamClay.lean`](Papers/arxiv_2603_08220/ThermodynamicsAndCamClay.lean):
  Finite-strain elasto-plastic rate kinematics, Clausius–Duhem and Coleman–Noll derivations,
  maximum dissipation, Hencky-hardening energy, Modified Cam-Clay yield model, and Appendix A
  errata counterexamples.
- [`Papers/arxiv_2603_08220/Linearisation.lean`](Papers/arxiv_2603_08220/Linearisation.lean): Axisymmetric hoop covariant
  derivative, `fourthOrderB`, plastic Jacobian derivative, spatial tangent `spatialTangentA`,
  Appendix B.1 erratum counterexample, and coupled constitutive linearisation systems `[A]` and
  `[Ǎ]`.
- [`Papers/arxiv_2603_08220/WitnessesAndTangents.lean`](Papers/arxiv_2603_08220/WitnessesAndTangents.lean): Non-trivial
  Table 2 axisymmetric Sobolev and Hencky–Cam-Clay KKT witnesses, full internal-force integrand
  Fréchet derivative, Appendix A time-rate basis derivative, and Section 5.1 axisymmetric surface
  projections.
- [Formalization Notes](#formalization-notes): Detailed log of five compiled equation
  discrepancies in `arXiv:2603.08220v1` with formal counterexamples and sharp repairs.

## Formalization Notes

All five discrepancies below occur in compiled equations of
`MainArxiv.tex` (`arXiv:2603.08220v1`) and
have no impact on downstream theorems, since subsequent derivations in the paper use the repaired
forms. Each item has a formal counterexample theorem and sharp repair in `Papers.arxiv_2603_08220`
proved under standard Lean axioms.

1. **Curvilinear displacement components from coordinate differences (Section 3.7, `MainArxiv.tex:936–938`, `arXiv:2603.08220v1`)**
   - *Compiled statement*: Writes `${^t_0 U}^A = {^0_t S}^A_a(\phi(P))\,{^t x}^a(\phi(P)) - {^0 x}^A` and `${^t_0 u}^a = {^t x}^a - {^t_0 S}^a_A(\phi^{-1}(p))\,{^0 x}^A(\phi^{-1}(p))$.
   - *Issue*: Coordinate tuples `{^t x}^a` and `{^0 x}^A` do not transform as tangent vector components in non-Cartesian coordinates. True curvilinear displacement components expand the Euclidean Cartesian difference `Φₜ(xₜ) - Φ₀(x₀)` in the covariant basis, so `u = S_{t ← 0} *ᵥ U` holds while the coordinate-tuple formula fails (e.g., in cylindrical coordinates between `(1, 0, 0)` and `(1, π, 0)`).
   - *Formalization*: Counterexample in `Papers.arxiv_2603_08220.material_displacement_formula_erratum_counterexample`; sharp repairs in `Papers.arxiv_2603_08220.displacement_and_shifter` and `Papers.arxiv_2603_08220.curvilinearDefGrad_from_material_displacement` (`Papers/arxiv_2603_08220/KinematicsAndCovariant.lean`).

2. **Inverse incremental deformation gradient shifter index (Section 3.7.2, Eq. (53), `MainArxiv.tex:1011`, `arXiv:2603.08220v1`)**
   - *Compiled statement*: Prints `({^t_{t_n} X}^{-1})^{\mathcal{A}}_b = {^0_{t_n} S}^{\mathcal{A}}_a (\delta^a_b - {^t_{t_n} u}^a|_b)`, using the shifter `{^0_{t_n} S}` between `0` and `t_n`.
   - *Issue*: Inverting the incremental map from `t_n` to `t` shifts spatial indices from `t` back to `t_n` via `{^{t_n}_t S}` rather than `{^0_{t_n} S}` (note that Algorithm 1 UL at `MainArxiv.tex:2144` uses the intended `{^{t_n}_t S}`).
   - *Formalization*: Counterexample in `Papers.arxiv_2603_08220.inv_incr_defGrad_shifter_erratum_counterexample`; sharp repairs in `Papers.arxiv_2603_08220.inv_curvilinearDefGrad_incremental_from_spatial_displacement` (`Papers/arxiv_2603_08220/KinematicsAndCovariant.lean`) and `Papers.arxiv_2603_08220.ul_tl_algorithm_step_consistency` (`Papers/arxiv_2603_08220/Axisymmetric.lean`).

3. **Omitted time derivative in Jacobi's formula for `J^p` (Appendix A, `MainArxiv.tex:2737, 2740`, `arXiv:2603.08220v1`)**
   - *Compiled statement*: Evaluates `∂J^p/∂t` as `J^p (({^0_0 X}^p)^{-T})^A_B ({^0_0 X}^p)^A_B` and `J^p (({^0_0 X}^p)^{-1})_C^D ({^0_0 X}^p)^C_D` without the time derivative `∂/∂t` on the second factor (which equals `D * J^p` rather than `J^p tr(L^p)`).
   - *Issue*: Dropping `∂/∂t` turns `∂J^p/∂t` into `D * J^p` (e.g., `3 ≠ 0` at `X^p = 1`, `∂X^p/∂t = 0` in 3D).
   - *Formalization*: Counterexample in `Papers.arxiv_2603_08220.jacobi_rate_erratum_counterexample`; sharp repairs in `Papers.arxiv_2603_08220.hasDerivAt_plasticJacobian` and `Papers.arxiv_2603_08220.plasticJacobian_rate_eq_frobenius` (`Papers/arxiv_2603_08220/ThermodynamicsAndCamClay.lean`).

4. **Dropped stress-power and energy-rate terms in intermediate Clausius–Duhem display (Appendix A, `MainArxiv.tex:2755–2761`, `arXiv:2603.08220v1`)**
   - *Compiled statement*: Writes `∂(ρ̄ ψ)/∂t + ρ̄ ψ tr({^t l}^p) ≥ 0` in place of the expanded form of the intermediate Clausius–Duhem inequality in Appendix A.
   - *Issue*: The stress-power term `J^p (ζ : l)` and the negative sign on `∂(ρ̄ ψ)/∂t` were dropped (the subsequent Clausius–Duhem display at `MainArxiv.tex:2765–2773` restores the full inequality). The truncated expression can be negative (`-3 < 0` at `l^p = -1`, `ρ̄ ψ = 1`, `∂(ρ̄ ψ)/∂t = 0`) while the full Clausius–Duhem inequality holds (`3 ≥ 0`).
   - *Formalization*: Counterexample in `Papers.arxiv_2603_08220.cd_intermediate_erratum_counterexample`; sharp repair in `Papers.arxiv_2603_08220.clausiusDuhem_eshelbyZeta` (`Papers/arxiv_2603_08220/ThermodynamicsAndCamClay.lean`).

5. **Missing `J^e` factor in Cauchy-stress form of spatial tangent `${^t_0}a_{ac}^{bd}` (Appendix B.1, `MainArxiv.tex:3286`, `arXiv:2603.08220v1`)**
   - *Compiled statement*: In the Cauchy-stress rewrite of `${^t_0}a_{ac}^{bd}` (following `MainArxiv.tex:3254–3272`), replaces `\zeta_a^b` by `\sigma_a^b` inside the `\frac{1}{2 J^e}` bracket.
   - *Issue*: Since `\zeta_a^b = J^e \sigma_a^b`, factoring `J^e` out of the outer expression leaves `J^e \sigma_a^b` inside `\left( \mathcal{D}^{alg} - J^e \sigma_a^b \delta^m_n \frac{\partial (\epsilon^e)^m_n}{\partial (\epsilon^{e,tr})^e_f} \right)`. Omitting `J^e` fails whenever `J^e ≠ 1`.
   - *Formalization*: Counterexample in `Papers.arxiv_2603_08220.spatialTangentA_cauchy_erratum_counterexample`; sharp repair in `Papers.arxiv_2603_08220.spatialTangentA_eq_cauchy_form` (`Papers/arxiv_2603_08220/Linearisation.lean`).
