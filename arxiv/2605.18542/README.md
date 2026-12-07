# Formalization of *An explicit, energy-conserving particle-in-cell scheme for relativistic plasmas*

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *An explicit, energy-conserving particle-in-cell scheme for relativistic plasmas*
- **Author(s)**: Lee Ricketson, Jingwei Hu
- **Copyright**: Copyright © 2026 Lee Ricketson, Jingwei Hu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2605.18542 (`arXiv:2605.18542v1`); arXiv physics.plasm-ph (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This directory formalizes the mathematical algorithms, optimization theory, analytic inversions,
discrete energy conservation theorems, non-relativistic limits, and temporal accuracy scaling
analyses of Lee F. Ricketson and Jingwei Hu (`arXiv:2605.18542v1`, Sections 2–3 and
Appendices A–C) in Lean 4 (`v4.36.0`), **under standard Lean axioms** (`propext`,
`Classical.choice`, `Quot.sound`).

Formalized mathematical content covers:
- **Relativistic kinematics & PIC operators** (`Defs.lean`): Lorentz factor
  $\gamma(\mathbf{u}) = \sqrt{1 + \|\mathbf{u}\|^2/c^2}$, proper/physical velocity conversions
  $\mathbf{u} \leftrightarrow \mathbf{v}$, grid current deposition $\mathbf{j}_h$, field
  interpolation $\mathbf{F}(\mathbf{x}_p)$, the discrete particle-to-field energy transfer
  identity (`dt_vol_sum_inner_current_eq`), discrete curl integration-by-parts
  (`HasDiscreteIBP`), and Crank–Nicolson/PSATD/FDTD discrete total energies.
- **Per-particle constrained optimization** (`Optimization.lean`): Exact feasibility criterion
  $1 \le \gamma_{\mathrm{target}}$ (`exists_energyConstraint_iff`), equivalence of the direct
  and perturbative scaling factors $\Gamma^n$ (`relGammaFactor_eq_alt`), Lagrange stationarity
  (`lagrange_stationarity_iff`), global optimality (`relOptVelocity_minimizes_sq_dist`), strict
  uniqueness (`relOptVelocity_unique_minimizer`), and the non-relativistic optimization counterpart.
- **Discrete energy conservation** (`EnergyConservation.lean`): Discrete field energy identities
  for Crank–Nicolson (`cn_field_energy_identity`), FDTD with staggered magnetic field energy
  (`fdtd_field_energy_identity`), and PSATD (`psatd_mode_energy_identity`,
  `psatdModeB_preserves_divB`, `IsScaledDFT`), yielding exact one-step conservation theorems for
  non-relativistic CN/FDTD and relativistic CN, FDTD, PSATD, and Appendix C schemes, verified on a
  non-degenerate multi-particle periodic-mesh witness (`nondegenerate_relativistic_cn_step_exists`).
- **Boris & Higuera–Cary analytic inversions** (`HigueraCary.lean`): Relativistic Boris, Vay, and
  Higuera–Cary velocity-averaging formulas, exact inversion of the linear Boris rotation
  (`borisRotationSolve_iff`), and exact inversion and uniqueness of the nonlinear Higuera–Cary
  relativistic half-step and full-step updates (`higueraCaryHalfStep_iff`, `higueraCaryStep_iff`).
- **Non-relativistic limit** (`NonRelativisticLimit.lean`): Exact algebraic ratios and $c \to \infty$
  (`Filter.atTop`) convergence of the relativistic kinetic energy (`tendsto_relKineticEnergy`) and
  correction factor $\Gamma^n \to \Gamma_{\mathrm{classical}}^n$ (`tendsto_relGammaFactor_classical`).
- **Temporal accuracy scaling** (`AccuracyScaling.lean`): Global $1/c$-Lipschitz bound and
  second-order Taylor expansion of $\gamma(\mathbf{u} + \mathbf{a})$ with cubic remainder bound
  (`lorentzFactor_taylor2_bound`), midpoint Lorentz-factor defect bound
  (`midpoint_lorentzFactor_bound`), linear perturbation bounds on $|\Gamma^n - 1|$
  (`relGammaFactor_sub_one_le`), $\mathcal{O}(\Delta t^3)$ scaling for the Higuera–Cary midpoint
  scheme (`hc_scheme_accuracy_scaling`), and $\mathcal{O}(\Delta t^4)$ scaling for the Appendix C
  trapezoidal-velocity scheme (`alt_scheme_accuracy_scaling`).

Non-mathematical simulation benchmarks and experimental plots in Section 4 (two-stream instability,
Landau damping, Weibel instability, and filamentation instability numerical experiments and figures)
are empirical test runs rather than mathematical theorems and are outside the formalization scope;
continuous PDE integration-by-parts motivating the discrete scheme in Section 2.1 and qualitative
local charge conservation remarks citing external cell-splitting algorithms (Section 3,
`eq:charge`) are background motivation rather than proved theorems of the paper.

## Module Map

| Module | Contents |
|:--- |:--- |
| `Papers.arxiv_2605_18542.Defs` | `Vec3`, `vecCross`, Lorentz factor, PIC deposition/interpolation, discrete IBP, energies |
| `Papers.arxiv_2605_18542.Optimization` | Constrained optimization, `relDelta`, `relGammaFactor`, `relOptVelocity`, Lagrange equation |
| `Papers.arxiv_2605_18542.EnergyConservation` | CN/FDTD/PSATD field identities, total energy conservation theorems, periodic witness |
| `Papers.arxiv_2605_18542.HigueraCary` | Boris/Vay/HC averages and Appendix A closed-form analytic inversions |
| `Papers.arxiv_2605_18542.NonRelativisticLimit` | Algebraic ratios and $c \to \infty$ limit recovering $\Gamma_{\mathrm{classical}}^n$ |
| `Papers.arxiv_2605_18542.AccuracyScaling` | Second-order $\gamma$ Taylor remainder and $\mathcal{O}(\Delta t^3)$/$\mathcal{O}(\Delta t^4)$ scaling |
| `Papers.arxiv_2605_18542` | Root re-export module |
