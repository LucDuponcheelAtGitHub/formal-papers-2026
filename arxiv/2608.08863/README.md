# Semilinear Wave Equations in Homothetic Hyperboloidal Coordinates and Tail Decay (`arXiv:2608.08863v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The items below record statement discrepancies identified when formalizing the compiled source `paper.tex` (`arXiv:2608.08863v1`), together with compiling counterexamples and amended formulations proved under standard Lean axioms.

### 1. Omitted `-(2/R) 𝒟_ρ Π` Term in Appendix A Stationary Regular-Ball Evolution Equation

- **Source location**: `paper.tex`, Appendix A (Section A.1, "Regularity at the origin", displayed stationary regular-ball first-order evolution system).
- **Note**: In Section III.D (Poincaré-ball equation `eq:poincare_equation`), the conformal wave equation for $\psi$ includes the mixed time-radial derivative term
  $$-\frac{2\rho}{R}\,\psi_{\tau\rho} = -\frac{2}{R}\,\mathcal{D}_\rho \Pi \qquad (\Pi := \partial_\tau \psi,\ \mathcal{D}_\rho := \rho\,\partial_\rho),$$
  which reduces to $-2\,\mathcal{D}_\rho \Pi$ in the unit-scale convention $R = 1$ used throughout the numerical sections and Appendix A. In Appendix A (Section A.1, "Regularity at the origin"), the homothetic regular-ball equation explicitly includes $-2\,\mathcal{D}_\rho \Pi$, whereas the displayed stationary regular-ball equation,
  $$\partial_\tau \Pi = D(\rho)\,\Delta U - \mathcal{D}_\rho W + C_\Pi(\rho)\,\Pi + C_W(\rho)\,W + C_U(\rho)\,U + S_{\mathrm{stat}}(\rho, U),$$
  omits the cross-derivative term $-2\,\mathcal{D}_\rho \Pi$ (or $-(2/R)\,\mathcal{D}_\rho \Pi$ for general curvature radius $R > 0$, alongside the $R$-dependent factors in $D = (1+\rho^2)^2/(4R^2)$, $(1/R^2)\,\mathcal{D}_\rho W$, and $S_{\mathrm{stat}}$). Because the smooth functions $D, C_\Pi, C_W, C_U$ and $S_{\mathrm{stat}}$ are generated from Section III (equation `eq:poincare_equation`), no choice of zero-order coefficient $C_\Pi(\rho)$ can absorb the radial derivative $\mathcal{D}_\rho \Pi$.
- **Counterexample witness ([`RegularBallSystem.lean`](Papers/arxiv_2608_08863/RegularBallSystem.lean))**:
  - `erratumPhysicalWave` defines the exact smooth focusing cubic ($p = 3$) ODE-type wave solution $\phi(t, x) = \sqrt{2}/(t + 1)$ on $\{(t, x) \in \mathbb{R} \times \mathbb{R}^3 : t > -1\}$ (`erratumPhysicalWave_isFocusingWaveSolutionOn`).
  - Its Poincaré-ball conformal pullback at $R = 1$ is $U(\tau, \chi) = \Omega(1, \|\chi\|)^{-1}\phi = 2\sqrt{2}/(\tau(1 - \|\chi\|^2) + 2)$ (`erratumConformalU`, `erratumConformalU_eq_pullback`), with $\Pi = \partial_\tau U$ (`erratumConformalPi`) and $W = \mathcal{D}_\rho U$ (`erratumConformalW`).
  - `erratum_displayed_ball_discrepancy` evaluates the discrepancy between the displayed right-hand side `stationaryDisplayedBallRHS 3 1` and $\partial_\tau \Pi$ at $\tau = 0$, proving it equals $2\sqrt{2}\,\|\chi\|^2$.
  - `erratum_violates_displayed_ball_system` proves that for every nonzero $\chi \in \mathbb{R}^3$ (in particular every $0 < \|\chi\| \le 1$), the witness violates the displayed stationary regular-ball equation at $\tau = 0$.
- **Amended statement ([`RegularBallSystem.lean`](Papers/arxiv_2608_08863/RegularBallSystem.lean))**:
  - Including the missing term yields `stationaryRepairedBallRHS`:
    $$\partial_\tau \Pi = D(R, \rho)\,\Delta U - \frac{1}{R^2}\mathcal{D}_\rho W - \frac{2}{R}\mathcal{D}_\rho \Pi + C_\Pi(R, \rho)\,\Pi + C_W(R, \rho)\,W + C_U(R, \rho)\,U + S_{\mathrm{stat}}(R, \rho, U),$$
    which for $R = 1$ adds $-2\,\mathcal{D}_\rho \Pi$ to the displayed stationary regular-ball equation in Appendix A (Section A.1).
  - `stationaryRepairedBallRHS_sub_deriv_eq_poincareWaveLHS` and `deriv_eq_stationaryRepairedBallRHS_iff_poincareWaveLHS_eq_zero` prove equivalence with equation `eq:poincare_equation` in Section III.D for every $R \ne 0$, $p \ge 3$, and $\rho > 0$.
  - `erratum_satisfies_repaired_ball_system` and `erratum_satisfies_repaired_ball_system_at_zero` verify that the cubic witness `(erratumConformalU, erratumConformalPi, erratumConformalW)` solves the repaired stationary regular-ball system for all $\tau \ge 0$ and $\|\chi\| \le 1$ (and at $\tau = 0$ for all $\chi \in \mathbb{R}^3$).

### 2. Regularity Hypotheses for Global Minkowski Energy Conservation

- **Source location**: `paper.tex`, Section II.A (`eq:E`), stating $\frac{d}{dt} E_p(t) = 0$ and $E_p(t) = E_p(0)$ "for regular solutions".
- **Formalization ([`ConformalWave.lean`](Papers/arxiv_2608_08863/ConformalWave.lean))**: `hasDerivAt_minkowskiEnergy`, `minkowskiEnergy_eq`, and `minkowskiEnergy_eq_zero` formalize "regular solutions" via explicit integrability and domination hypotheses on $\mathbb{R}^3$: `IsFocusingWaveSolution p ϕ` ($C^2$ classical solution for odd $p \ge 3$) together with integrable energy density `minkowskiEnergyDensity p ϕ t`, integrable energy flux `minkowskiEnergyFlux ϕ t` and its spatial derivative `fderiv ℝ (minkowskiEnergyFlux ϕ t)`, and a locally uniform integrable bound on $\partial_t e_p$ near $t$. The bounded-time locally compactly supported corollaries (`hasDerivAt_minkowskiEnergy_of_locallyCompactSupport`, `minkowskiEnergy_eq_of_locallyCompactSupport`, `minkowskiEnergy_eq_zero_of_locallyCompactSupport`, matching finite speed of propagation for compactly supported initial data) follow directly, and `talentiInstanton_minkowskiEnergy_conservation` provides an explicit non-zero, non-constant global witness on the static quintic ($p = 5$) Aubin–Talenti instanton.

## Source & Attribution

- **Title**: *Semilinear wave equations in homothetic hyperboloidal coordinates and tail decay*
- **Author(s)**: Anıl Zenginoğlu, Sebastiano Bernuzzi, Andrea Nützi
- **Copyright**: Copyright © 2026 Anıl Zenginoğlu, Sebastiano Bernuzzi, Andrea Nützi (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2608.08863 (`arXiv:2608.08863v1`); arXiv gr-qc (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every theorem in `Papers.arxiv_2608_08863` and the companion general conformal geometry module [`PaperLib/Geometry/PseudoRiemannian/ConformalRescale.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Geometry/PseudoRiemannian/ConformalRescale.lean) is proved **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s, zero external axioms, and zero unproven conjecture axioms.

The formalization covers the full analytical core of `arXiv:2608.08863v1` (Sections II–V, the analytical arguments in Sections VI.C, VI.D, and VI.F, and the regular-ball system equivalences in Appendix A):

- **Analytical theorems**: Minkowski focusing wave operator, stress-energy conservation and energy indefiniteness, `n`- and `4`-dimensional conformal Yamabe covariance, general stationary scri-fixing energy decay and Poincaré-ball hyperboloids, homothetic coordinates and static de Sitter geometry (`R[g] = 12`), homothetic energy balance with bulk source (monotonic for `p = 3`, non-monotonic for odd `p ≥ 5` with an explicit Talenti solution witness), regular-ball first-order evolution equivalences, uniform exponential tail decay rates from the Szpak bound and self-similar tail mechanism, logarithmic step-count comparison, non-compact data exponent comparison, and nongeneric monopole rate jump.
- **Concrete solution witnesses**: Global non-vacuity witnesses on exact classical focusing solutions verify that the energy growth hypotheses (`p = 5` Talenti bubble) and the uniform Szpak + self-similar tail + nonvanishing homothetic profile hypotheses (`p = 3` inverse-quadratic wave) are jointly inhabited.
- **Outside mathematical scope**: Dedalus pseudospectral discretization experiments, numerical self-convergence plots, Runge–Kutta quadrature diagnostics, and fitted numerical tables (Sections VI.A, VI.B, VI.E, Table 1, Figures 2–7) are empirical numerical benchmarks rather than mathematical theorems; Rinne's conjectured higher-multipole rates and the Szpak small-data decay estimate enter cleanly as explicit hypotheses where assumed in Sections V–VI.
- **Formalization notes**: Appendix A (Section A.1, "Regularity at the origin") omits the cross-derivative term `-(2/R) 𝒟_ρ Π` from the displayed stationary regular-ball `∂_τ Π` equation, and Section II.A (`eq:E`) leaves "regular solutions" for global Minkowski energy conservation informal; see [Formalization Notes](#formalization-notes).

## Module Map

| Module | Paper Coverage | Key Formalized Results |
|:--- |:--- |:--- |
| [`PaperLib/Geometry/PseudoRiemannian/ConformalRescale.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Geometry/PseudoRiemannian/ConformalRescale.lean) | Sec. II.B foundation | Pseudo-Riemannian conformal rescaling `Ω² g`, Levi-Civita connection tensor, d'Alembertian/Ricci/scalar curvature laws, Yamabe conformal covariance |
| [`Defs.lean`](Papers/arxiv_2608_08863/Defs.lean) | Secs. II–VI, App. A | Core spacetime metrics, wave operators, energy functionals, stationary/Poincaré/homothetic coordinates, tail profiles, regular-ball RHS operators |
| [`ConformalWave.lean`](Papers/arxiv_2608_08863/ConformalWave.lean) | Sec. II | Minkowski metric signature & d'Alembertian bridge, stress-energy conservation, global energy conservation/indefiniteness, `n`/`4`-D conformal equivalence |
| [`StationaryHyperboloidal.lean`](Papers/arxiv_2608_08863/StationaryHyperboloidal.lean) | Sec. III | General stationary scri-fixing, spherical conformal wave divergence form, Noether energy monotonicity, Poincaré-ball hyperboloid metric & speeds |
| [`HomotheticHyperboloidal.lean`](Papers/arxiv_2608_08863/HomotheticHyperboloidal.lean) | Secs. IV.A–IV.B | Dilatation invariants, Milne coordinates, static de Sitter curvature (`R[g] = 12`), Killing vector `∂_τ`, characteristics, conformal wave pullback |
| [`HomotheticEnergy.lean`](Papers/arxiv_2608_08863/HomotheticEnergy.lean) | Sec. IV.C | Homothetic divergence form, local/global energy balance with bulk source `s`, cubic monotonicity (`p = 3`), odd `p ≥ 5` Talenti growth witness |
| [`RegularBallSystem.lean`](Papers/arxiv_2608_08863/RegularBallSystem.lean) | Sec. III.D, App. A | Poincaré-ball PDE pullback, Cartesian vs. spherical Euler operators, regular-ball equivalences, exact cubic witness & repair for App. A formalization note |
| [`TailDecayRates.lean`](Papers/arxiv_2608_08863/TailDecayRates.lean) | Sec. V, Secs. VI.C/D/F | Szpak spherical rates, higher-multipole origin regularity, uniform exponential homothetic decay, efficiency/non-compact/monopole rates, exact cubic joint witness |
