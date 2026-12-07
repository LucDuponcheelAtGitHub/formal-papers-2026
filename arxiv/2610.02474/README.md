# Formalization of `arXiv:2610.02474v1`: Linear Stability of Electroconvection in a Viscoelastic Electrolyte

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Linear stability of electroconvection in a viscoelastic electrolyte: polymeric-work pathways and eigenmode selection*
- **Author(s)**: Minyoung Kim
- **Copyright**: Copyright © 2026 Minyoung Kim (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2610.02474 (`arXiv:2610.02474v1`); arXiv physics.flu-dyn (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

---

## Overview & Mathematical Scope

This folder contains a Lean 4 (`v4.36.0`) formalization of the analytical mathematical results
in `FLMguide.tex` (`arXiv:2610.02474v1`). All declarations live
inside `namespace Papers.arxiv_2610_02474`, and all formalized theorems are proved under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

Formalized analytical scope:

1. **Governing Oldroyd-B electroconvection system & steady base state**: Dimensionless 2D
   Stokes--Nernst--Planck--Poisson--Oldroyd-B PDE system (`IsElectroconvectionSolution`), steady 1D
   Poiseuille/Oldroyd-B conformation tensor (`poiseuilleBaseVel`, `baseConformation`), PDE
   verification (`poiseuille_baseState_solves_full_pde`), ESC length scale (`escThickness`),
   perturbation charge density (`perturbationChargeDensity_eq_poisson`), and continuous-spectrum
   dispersion relations (`effectiveViscosity_eq_zero_iff`, `continuousSpectrum_growthRate_div_k`,
   `continuousSpectrum_waveSpeed_im`).
2. **Linearization & algebraic reductions**: Normal-mode $\delta = 0$ differentiation for the full
   PDE system (`normalMode_linearization_deriv_at_zero`), continuity elimination
   (`satisfiesLinearizedConformationOn_iff_eliminated`), and fourth-order pressure elimination
   (`linearizedMomentumFourthOrder_of_momentum`).
3. **Mechanical-work balance & decompositions**: Work-rate and deformation functionals (`solventWork`,
   `polymerWork`, `electricWork`, `solventDeformTotal`, `velocityAmplitudeMeasure`), boundary and
   integration-by-parts reductions (`pressureWork_eq_boundary`, `stressDivWork_eq_surf_sub_int`,
   `solventWork_eq_surf_add_int`, `polymerWork_eq_surf_add_int`, `polymerIntWork_eq_normal_add_shear`),
   nonpositivity of solvent dissipation (`solventIntWork_nonpos`), regional and full-domain balances
   (`mechanicalWorkBalance`, `regionalWorkBalance`, `fullDomain_noSlip_workBalance`), interface
   traction cancellation (`interface_surfWork_cancellation`), and electric-work normalization
   (`normalized_noSlip_workBalance`, `normalized_regionalWorkBalance`).
4. **Constitutive pathways & phase efficiency**: Convective rate $\Sigma$, response factor
   $\Lambda$, phase speed $c = -\sigma_i / k$, pathway sources $N_1$--$N_4$ and $S_1$--$S_4$,
   pathway balances and additive decompositions (`pathwayNormalStress_sum`,
   `pathwayShearStress_sum`, `normalPathwayWork_sum`, `shearPathwayWork_sum`), complex phase
   representations (`normalWorkDensity_eq_phase`, `shearWorkDensity_eq_phase`), and magnitude
   capacities / phase efficiencies bounded in $[-1, 1]$ (`normalPhaseEff_mem_Icc`,
   `shearPhaseEff_mem_Icc`, `totalNormalPhaseEff_mem_Icc`, `totalShearPhaseEff_mem_Icc`).
5. **Small-$Wi$ and large-$Wi$ asymptotics & critical-layer breakdown**: Asymptotic $Wi \to 0^+$
   and $Wi \to \infty$ expansions (`nhdsWithin 0 (Ioi 0)` and `Filter.atTop`) of $\Lambda^{-1}$,
   $\hat{A}_{yy}$, $\hat{A}_{xy}$, $\hat{A}_{xx}$, individual pathway stresses and orderings,
   total normal/shear stress recovery of Newtonian dissipation at small $Wi$
   (`smallWi_normalWorkDensity`, `smallWi_shearWorkDensity`), and breakdown of the large-$Wi$
   expansion at neutral critical layers $\bar{U}(y_c) = c$
   (`responseFactor_inv_at_neutral_criticalLayer`, `poiseuille_criticalLayer_exists_iff`).
6. **Joint non-vacuity & source notes**: Concrete smooth witnesses verify joint satisfiability of
   all governing, base-state, linearized, work-balance, phase-efficiency, and asymptotic hypotheses.
   Two localized typographical slips in `FLMguide.tex` (the omitted $V$ in printed $\hat{J}_-$ at
   lines `431-441` and the intermediate conjugation sign typo at line `2162`) are proved via
   counterexamples in [Formalization Notes](#formalization-notes).

Empirical/numerical scope note: Chebyshev/finite-difference eigenspectra, neutral stability curves,
eigenfunction plots, and tabulated numerical pathway efficiencies in Sections 3.1, 3.3, 3.5--3.7,
and Appendices A.1--A.4 and C are numerical computations rather than analytical theorems and are
not reproduced numerically in Lean (the analytical formulas stated in those sections are formalized).

---

## Module Map

| Module | Contents & Source Correspondence |
| :--- | :--- |
| [`Papers/arxiv-2610.02474.lean`](Papers/arxiv_2610_02474/) | Top-level umbrella publicly re-exporting all 12 modules. |
| [`Defs.lean`](Papers/arxiv_2610_02474/Defs.lean) | Differential operators, full 2D PDEs (`eq:fullmomentum`--`eq:fullA`), Poiseuille/Oldroyd-B base state (`eq:basec+`--`eq:baseAyy`), linearized system (`eq:perturbAxx`--`eq:perturbc-`), stress tensors, and normal/shear polymer work (`eq:stress_perturbations_work`--`eq:shear_work`). |
| [`BaseStateAndSpectrum.lean`](Papers/arxiv_2610_02474/BaseStateAndSpectrum.lean) | Base-state PDE verification, ESC thickness (`FLMguide.tex:522`), perturbation charge density, continuous-spectrum dispersion branches (`FLMguide.tex:1257-1267`, App. A.3 `FLMguide.tex:1951-1965`), and full-PDE/eigenproblem witnesses. |
| [`LinearizedReductions.lean`](Papers/arxiv_2610_02474/LinearizedReductions.lean) | Continuity elimination of $\hat{u}$ in conformation equations, fourth-order momentum elimination, and $\delta = 0$ normal-mode linearizations for conformation, electric force, and Poisson equations. |
| [`NormalModeLinearization.lean`](Papers/arxiv_2610_02474/NormalModeLinearization.lean) | Completion of $\delta = 0$ normal-mode differentiation for momentum and Nernst--Planck equations (`normalMode_linearization_deriv_at_zero`) and nontrivial eigenproblem witness on `[0, 2]`. |
| [`ErrataCounterexamples.lean`](Papers/arxiv_2610_02474/ErrataCounterexamples.lean) | Formal verification and constructive witnesses for the two localized typographical discrepancies logged in [Formalization Notes](#formalization-notes). |
| [`WorkPrimitives.lean`](Papers/arxiv_2610_02474/WorkPrimitives.lean) | Definitions, explicit formulas, and nonnegativity of mechanical-work, deformation (`eq:k10_solvent_deformation`), and velocity-amplitude (`eq:velocity_amplitude_measure`) functionals. |
| [`WorkDecompositions.lean`](Papers/arxiv_2610_02474/WorkDecompositions.lean) | Regularity helpers, conjugate incompressibility (`eq:app_incompressibility_identities`), stress integration by parts, surface/internal and normal/shear work decompositions, and solvent dissipation nonpositivity (Sec. 3.4.1, 3.5.3, App. B.1--B.3). |
| [`WorkBalance.lean`](Papers/arxiv_2610_02474/WorkBalance.lean) | Total and regional mechanical-work balances (`eq:mechanical_work_balance`, `eq:regional_work_balance`), no-slip boundary vanishing, interface traction cancellation (`eq:interface_work_cancellation`), electric-work normalization (`eq:work_normalization`), and nonzero no-slip witnesses. |
| [`ConstitutivePathways.lean`](Papers/arxiv_2610_02474/ConstitutivePathways.lean) | Convective rate $\Sigma$, response factor $\Lambda$, phase speed $c$, pathway sources $N_1$--$N_4$ and $S_1$--$S_4$, pathway stresses and additivity (`eq:sigma_lambda`--`eq:pathway_stress_sums`), effective deformations, and local work densities (Sec. 3.4.2--3.4.4, App. B.4). |
| [`PhaseEfficiency.lean`](Papers/arxiv_2610_02474/PhaseEfficiency.lean) | Regional pathway work rates (`eq:pathway_work_rates`--`eq:pathway_work_sums`), complex phase representation (`eq:complex_phase_identity`--`eq:local_phase_work`), magnitude capacities, and `[-1, 1]` phase efficiency bounds (`eq:pathway_magnitude_capacity`--`eq:pathway_phase_efficiency`). |
| [`SmallWiAsymptotics.lean`](Papers/arxiv_2610_02474/SmallWiAsymptotics.lean) | Small-$Wi$ ($Wi \to 0^+$) asymptotic expansions of $\Lambda^{-1}$, conformation components, pathway stresses, stress orderings, Newtonian shear-stress/work recovery, and witness (Sec. 3.4.3 `eq:small_Wi_response`--`eq:small_Wi_work`, App. B.5). |
| [`LargeWiAsymptotics.lean`](Papers/arxiv_2610_02474/LargeWiAsymptotics.lean) | Large-$Wi$ ($Wi \to \infty$) asymptotic expansions of $\Lambda^{-1}$, conformation components, pathway stresses, stress orderings, neutral critical-layer breakdown at $\bar{U}(y_c) = c$, and witness (Sec. 3.4.3 `eq:large_Wi_response`--`eq:convective_response`, Sec. 3.6.3, App. B.6). |

---

## Building and Checking

```bash
lake build
lake exe runLinter --no-build
lake env .lake/build/bin/module-system 'Papers.arxiv_2610_02474'
```

## Formalization Notes

This document records localized typographical discrepancies identified in
`FLMguide.tex` (`arXiv:2610.02474v1`, Minyoung Kim, *Linear stability
of electroconvection in a viscoelastic electrolyte: polymeric-work pathways and eigenmode selection*)
during Lean 4 formalization. Both items are localized printed-display slips that do not invalidate
the downstream work-balance, pathway-decomposition, or asymptotic derivations, which rely on the
consistent equations elsewhere in the text.

All disproofs and verification theorems below are proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) in
[`Papers/arxiv-2610.02474/ErrataCounterexamples.lean`](Papers/arxiv_2610_02474/ErrataCounterexamples.lean) and
[`Papers/arxiv-2610.02474/WorkDecompositions.lean`](Papers/arxiv_2610_02474/WorkDecompositions.lean).

---

### 1. Omitted potential factor $V$ in the printed perturbation anion flux (`FLMguide.tex:431-441`)

- **Source location**: Section 2.2, boundary-condition prose following `eq:perturbc-`
  (`FLMguide.tex:413-442`, specifically lines `431-441`).
- **Discrepancy**: In the bulk anion Nernst--Planck perturbation equation `eq:perturbc-`
  (`FLMguide.tex:383-412`), the wall-normal electromigration divergence term carries the
  dimensionless potential factor $V$:
  $$-V \frac{\partial}{\partial y}\left(\bar{c}_-\frac{\partial\hat{\phi}}{\partial y} + \hat{c}_-\frac{\partial\bar{\phi}}{\partial y}\right).$$
  The corresponding wall-normal anion flux is therefore
  $$\hat{J}_- = \frac{\partial\hat{c}_-}{\partial y} - V\left(\bar{c}_-\frac{\partial\hat{\phi}}{\partial y} + \hat{c}_-\frac{\partial\bar{\phi}}{\partial y}\right)$$
  (`Papers.arxiv_2610_02474.perturbationAnionFlux`). However, lines `431-441` print
  $\hat{J}_- = \partial\hat{c}_-/\partial y - (\bar{c}_-\,\partial\hat{\phi}/\partial y + \hat{c}_-\,\partial\bar{\phi}/\partial y)$
  (`Papers.arxiv_2610_02474.perturbationAnionFluxPrinted`), omitting $V$. (Separately, line
  `421` prints `\hat{v}/\partial y = 0` with a missing `\partial` for the wall-normal derivative
  $\partial\hat{v}/\partial y = 0$, matching `deriv vHat y = 0` from no-slip and continuity.)
- **Formalization and counterexample**:
  - `Papers.arxiv_2610_02474.perturbationAnionFlux_sub_printed` computes the exact difference
    $(1 - V)(\bar{c}_- D\hat{\phi} + \hat{c}_- D\bar{\phi})$.
  - `Papers.arxiv_2610_02474.deriv_perturbationAnionFlux` and
    `Papers.arxiv_2610_02474.anion_transport_integral_balance` show that enforcing
    `perturbationAnionFlux = 0` at $y = 0, 2$ together with $\hat{v}(0) = \hat{v}(2) = 0$ yields exact
    global integral balance over $[0, 2]$.
  - `Papers.arxiv_2610_02474.perturbationAnionFlux_ne_printed` proves strict inequality whenever
    $V \neq 1$ and the electromigration flux is nonzero.
  - `Papers.arxiv_2610_02474.perturbationAnionFlux_discrepancy_witness` exhibits smooth fields
    at $V = 2$ satisfying $\int_0^2 \bar{c}_-\,dy = 2$, $\bar{\phi}(0)=0$, $\bar{\phi}(2)=1$, and
    $\hat{\phi}(0)=\hat{\phi}(2)=0$ for which the printed expression vanishes at both walls while the
    physical anion flux is nonzero at both walls.
  - `Papers.arxiv_2610_02474.SatisfiesLinearizedEigenproblemOn` uses the physical
    `perturbationAnionFlux` (with $V$) and `deriv vHat = 0` at $y = 0, 2$.

---

### 2. Conjugation sign in intermediate polymer-work expansion (`FLMguide.tex:2162`)

- **Source location**: Appendix B.3, equation between `eq:app_incompressibility_identities` and
  `eq:app_normal_shear_decomposition` (`FLMguide.tex:2159-2164`,
  specifically line `2162`).
- **Discrepancy**: Using the convention $(ik)^* = -ik$ (`eq:app_complex_conjugation`, line `1998`),
  the expression in lines `2160-2161` is
  $$-(D\hat{u})^*\hat{\tau}_{p,xy} + ik\hat{v}^*\hat{\tau}_{p,xy} = -(D\hat{u} + ik\hat{v})^*\hat{\tau}_{p,xy} = -\hat{\gamma}^*\hat{\tau}_{p,xy},$$
  where $\hat{\gamma} = D\hat{u} + ik\hat{v}$ (`Papers.arxiv_2610_02474.shearRate`). Line `2162`
  prints $-(D\hat{u} - ik\hat{v})^*\hat{\tau}_{p,xy}$ in the intermediate step, which reverses the
  sign of $ik\hat{v}^*\hat{\tau}_{p,xy}$ relative to both adjacent expressions (`FLMguide.tex:2160-2161`
  and `2163`).
- **Formalization and counterexample**:
  - `Papers.arxiv_2610_02474.conjugate_shearRate_true_identity` verifies the exact identity
    $-(D\hat{u})^*\hat{\tau}_{p,xy} + ik\hat{v}^*\hat{\tau}_{p,xy} = -\hat{\gamma}^*\hat{\tau}_{p,xy}$.
  - `Papers.arxiv_2610_02474.conjugate_shearRate_sign_discrepancy` proves the printed middle term
    differs whenever $k \neq 0$, $\hat{v}(y) \neq 0$, and $\hat{\tau}_{p,xy} \neq 0$.
  - `Papers.arxiv_2610_02474.conjugate_shearRate_sign_witness` gives an explicit numerical witness
    at $k = 1$, $\hat{u} = 0$, $\hat{v} = 1$, $\hat{\tau}_{p,xy} = 1$ (where the printed intermediate
    expression evaluates to $-i$ and the true value is $+i$).
  - `Papers.arxiv_2610_02474.polymerIntWork_eq_normal_add_shear` in
    [`WorkDecompositions.lean`](Papers/arxiv_2610_02474/WorkDecompositions.lean) establishes `eq:app_normal_shear_decomposition`
    directly using the true shear-rate identity.
