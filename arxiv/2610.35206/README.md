# A PDE-Based Model of Runner Flow in Mass Participation Events

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of **Alice Molinari, Brian Block, Stephanie Stockar, and Simona Sacone**, *A PDE-Based Model of Runner Flow in Mass Participation Events* (`arXiv:2610.35206`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

All references below are to the compiled LaTeX source `root.tex` (`arXiv:2610.35206`) strictly before `\end{document}`.

### 1. Non-Dimensional Inlet Convective Term and Outlet Evaluation — Eqs. (9)–(10) (`root.tex`, lines 119–126)

- **Printed statement**: Eq. (9) writes the dimensionless inlet boundary condition as
  $$-\delta(0)\frac{\partial\varrho(0,\tau)}{\partial\chi} + \omega(0)\frac{\partial\varrho}{\partial\chi}(0,\tau) = \zeta(\tau),$$
  and Eq. (10) writes the dimensionless outlet boundary condition as $\lim_{\chi\to 1}\frac{\partial\varrho(\chi,\tau)}{\partial\chi} = 0$.
- **Note**: Substituting the dimensionless variables $\varrho(\chi,\tau) = \frac{L}{N}\rho(L\chi, T\tau)$, $\delta(\chi) = D(\chi)\frac{T}{L^2}$, $\omega(\chi) = v(\chi)\frac{T}{L}$, and $\zeta(\tau) = \frac{T}{N}J_0(T\tau)$ into Eq. (6) (`-D(0)\partial_x\rho(0,t) + v(0)\rho(0,t) = J_0(t)`) yields $\omega(0)\varrho(0,\tau)$ rather than $\omega(0)\frac{\partial\varrho}{\partial\chi}(0,\tau)$ for the convective term (indeed, the subsequent boundary rearrangement in Eq. (15) uses $\omega(0)\varrho(0,\tau)$). For Eq. (10), the formalization evaluates the zero-Neumann outlet condition directly at $\chi = 1$ matching Eq. (7), and also establishes the limit form in `tendsto_deriv_nondimDensity_one`.
- **Lean witness & repair**: `source_eq9_counterexample` in [`ContinuumPDE.lean`](Papers/arxiv_2610_35206/ContinuumPDE.lean) demonstrates on both the positive steady solution `constDensity 1` (`D ≡ 2`, `v ≡ 1`, `J₀ ≡ 1`) and the initially empty $C^1$ wave solution (`D ≡ 0`, `v ≡ 1`, `J₀(t) = t^3`) that the printed Eq. (9) fails, while the repaired dimensionless Robin condition is equivalent to `HasInletFeedRate` in `hasInletFeedRate_nondim_iff`.

### 2. Non-Dimensional Flow Scaling Factor — Section 2 (`root.tex`, lines 110–111)

- **Printed statement**: The text preceding Eq. (8) states that $\rho$ is scaled by $\frac{\#\ \mathrm{runners}}{L}$ and $J$ is scaled by $\frac{\#\ \mathrm{runners}}{T\cdot 60}$.
- **Note**: Across Eqs. (1)–(6), $\partial_t \rho = -\partial_x J$ and $J = -D\partial_x \rho + v\rho$ use a common time unit for $t$, $D$, $v$, and $J$. When $t = T\tau$, $\delta = D T / L^2$, and $\omega = v T / L$, dividing $J$ by $\frac{N}{T\cdot 60}$ introduces an extraneous factor of $60$ into Eq. (9) (giving $\zeta(\tau)/60$ in place of $\zeta(\tau)$). Dividing $J$ by $\frac{N}{T}$ makes the non-dimensionalization exact.
- **Lean witness & repair**: `source_eq9_counterexample` in [`ContinuumPDE.lean`](Papers/arxiv_2610_35206/ContinuumPDE.lean) exhibits the $60 \neq 1$ mismatch on both `constDensity 1` and the initially empty wave solution; `nondimFeedRate` and `hasInletFeedRate_nondim_iff` use the consistent scaling $(T/N) J_0(T\tau)$.

### 3. Inlet Second-Derivative Taylor Approximation — Eq. (16) (`root.tex`, lines 157–161)

- **Printed statement**: Eq. (16) writes
  $$\frac{\partial^2\varrho}{\partial\chi^2}(0,\tau) = -\frac{2}{\Delta\chi^2}\left(1 + \frac{\omega(0)\Delta\chi}{\delta(0)}\right)\varrho(0,\tau) + \frac{2}{\Delta\chi^2}\varrho(1,\tau) + \frac{2}{\Delta\chi^2}\zeta(\tau).$$
- **Note**: Eliminating $\frac{\partial\varrho}{\partial\chi}(0,\tau) = \frac{1}{\delta(0)}(\omega(0)\varrho(0,\tau) - \zeta(\tau))$ from the forward Taylor expansion $\varrho(\Delta\chi, \tau) = \varrho(0,\tau) + \Delta\chi\,\partial_\chi\varrho(0,\tau) + \frac{\Delta\chi^2}{2}\partial_\chi^2\varrho(0,\tau) + O(\Delta\chi^3)$ gives
  $$-\frac{2}{\Delta\chi^2}\left(1 + \frac{\omega(0)\Delta\chi}{\delta(0)}\right)\varrho(0,\tau) + \frac{2}{\Delta\chi^2}\varrho(\Delta\chi,\tau) + \frac{2}{\Delta\chi\,\delta(0)}\zeta(\tau),$$
  so Eq. (16) prints $\varrho(1,\tau)$ instead of $\varrho(\Delta\chi,\tau)$ and $\frac{2}{\Delta\chi^2}$ instead of $\frac{2}{\Delta\chi\,\delta(0)}$ multiplying $\zeta(\tau)$.
- **Lean witness & repair**: `source_eq16_counterexample` in [`CrankNicolson.lean`](Papers/arxiv_2610_35206/CrankNicolson.lean) shows the printed formula fails on `f₁(x) = x^2` (`ζ = 0`) and on the nonnegative outlet-Neumann profile `f₂(x) = (1 - x)^2` (`δ₀ = 1, ω₀ = 0, ζ = 2, dx = 1/2`), while `inletGhostSecondDeriv` recovers $f''(0) = 2$ exactly and achieves $O(\Delta\chi)$ accuracy in `inletGhostSecondDeriv_taylor_bound`.

### 4. Crank–Nicolson Inlet Update — Eq. (17) (`root.tex`, lines 163–171)

- **Printed statement**: Eq. (17) writes
  $$\begin{aligned}&\varrho(0,\tau+\Delta\tau)\left[\frac{1}{\Delta\tau} + \left(1+\frac{\omega(0)\Delta\chi}{\delta(0)}\right)\frac{\delta(0)}{\Delta\chi^2} + \frac{\omega(0)^2}{2\delta(0)}\right] + \varrho(\Delta\chi,\tau+\Delta\tau)\left[-\frac{\delta(\Delta\chi)}{\Delta\chi^2}\right] \\ &= \varrho(0,\tau)\left[\frac{1}{\Delta\tau} + \left(1+\frac{\omega(0)\Delta\chi}{\delta(0)}\right)\frac{\delta(0)}{\Delta\chi^2} + \frac{\omega(0)^2}{2\delta(0)}\right] + \varrho(\Delta\chi,t)\left[-\frac{\delta(\Delta\chi)}{\Delta\chi^2}\right] + \zeta(t)\left[\frac{2\delta(0)}{\Delta\chi^2}+\frac{\omega(0)}{\delta(0)}\right].\end{aligned}$$
- **Note**: Substituting the Crank–Nicolson time average of $\delta(0)\partial_\chi^2\varrho(0,\cdot) - \omega(0)\partial_\chi\varrho(0,\cdot)$ with `inletGhostFirstDeriv` and `inletGhostSecondDeriv` gives:
  1. On the explicit right-hand side, the spatial operator enters with a minus sign (`- \delta(0)/\Delta\chi^2 - \omega(0)/\Delta\chi - \omega(0)^2/(2\delta(0))` on $\varrho(0,\tau)$ and `+\delta(0)/\Delta\chi^2` on $\varrho(\Delta\chi,\tau)$), rather than repeating the implicit `+` and `-` signs.
  2. The superdiagonal diffusivity factor is $\delta(0)$ rather than $\delta(\Delta\chi)$ (and the explicit arguments are $\tau$ rather than $t$).
  3. The inlet feed term is $\left(\frac{1}{\Delta\chi} + \frac{\omega(0)}{2\delta(0)}\right)(\zeta(\tau) + \zeta(\tau + \Delta\tau))$ rather than $\left(\frac{2\delta(0)}{\Delta\chi^2} + \frac{\omega(0)}{\delta(0)}\right)\zeta(t)$.
- **Lean witness & repair**: `source_eq17_counterexample` in [`CrankNicolson.lean`](Papers/arxiv_2610_35206/CrankNicolson.lean) shows that the printed Eq. (17) fails to preserve the steady-state constant profile $u \equiv 1$ (`N = 2, dt = 1, δ ≡ 1, ω ≡ 1, ζ = 1`), whereas `IsCrankNicolsonInlet` holds and is proven equivalent to the ghost Crank–Nicolson semi-discretization in `isCrankNicolsonInlet_iff_ghost_pde`.

### 5. Crank–Nicolson Outlet Update — Eq. (18) (`root.tex`, lines 173–179)

- **Printed statement**: Eq. (18) writes
  $$\left(\frac{1}{\Delta\tau}+\frac{\delta(1)}{\Delta\chi^2}\right)\varrho(1,\tau+\Delta\tau) + \left(-\frac{\delta(1)}{\Delta\chi^2}\right)\varrho(1-\Delta\chi,\tau+\Delta\tau) = \left(\frac{1}{\Delta\tau}-\frac{\delta(1)}{\Delta\chi^2}\right)\varrho(1,\tau) + \left(-\frac{\delta(1)}{\Delta\chi^2}\right)\varrho(1-\Delta\chi,\tau).$$
- **Note**: Under the backward Taylor expansion $\varrho(1 - \Delta\chi, \tau) \approx \varrho(1,\tau) + \frac{\Delta\chi^2}{2}\partial_\chi^2\varrho(1,\tau)$ with $\partial_\chi\varrho(1,\tau) = 0$, moving the $\tau$-level spatial term to the right-hand side reverses its sign, so the explicit coefficient of $\varrho(1 - \Delta\chi, \tau)$ is $+\frac{\delta(1)}{\Delta\chi^2}$ rather than $-\frac{\delta(1)}{\Delta\chi^2}$.
- **Lean witness & repair**: `source_eq18_counterexample` in [`CrankNicolson.lean`](Papers/arxiv_2610_35206/CrankNicolson.lean) shows that the printed Eq. (18) fails to preserve the steady constant profile $u \equiv 1$ (`N = 2, dt = 1, δ₂ = 1`), whereas `IsCrankNicolsonOutlet` holds and is proven equivalent to the ghost Crank–Nicolson outlet equation in `isCrankNicolsonOutlet_iff_ghost_pde`.

## Source & Attribution

- **Title**: *A PDE-Based Model of Runner Flow in Mass Participation Events*
- **Author(s)**: Alice Molinari, Brian Block, Stephanie Stockar, Simona Sacone
- **Copyright**: Copyright © 2026 Alice Molinari, Brian Block, Stephanie Stockar, Simona Sacone (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2610.35206 (`arXiv:2610.35206v1`); arXiv math.AP (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` form an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Formalization Boundary

- **Formalized under standard Lean axioms**:
  - Continuum 1D convection-diffusion PDE model, constitutive flux relation, initial/boundary conditions, total mass conservation identity, $L^2$ energy dissipation and IBVP uniqueness, non-dimensionalization equivalences, and classical solution witnesses.
  - Crank–Nicolson interior and boundary finite-difference discretizations, second-order space–time truncation error bound on the interior stencil, first-order Taylor accuracy of the repaired inlet/outlet boundary second-derivative approximations, tridiagonal linear system assembly, Levy–Desplanques strict diagonal dominance and unique solvability, CFL positivity preservation, and a concrete $N = 2$ grid witness.
  - Empirical race timing tables, checkpoint crossing flow and interval density, exact runner partition conservation, individual and pooled segment speeds, flux-inversion diffusivity and smooth $\tanh$ diffusivity properties, RMSE/MSE validation error metrics and mean arrival-time bounds, time-windowed mean speed (`timeVaryingSpeed`), runner-sorting permutation invariance, cohort monotonicity and pooled-mean separation, and a concrete six-checkpoint four-runner Columbus-style witness.
- **Outside formalization scope**:
  - The raw 2023 Columbus Marathon dataset (`2967` runners), numerical Particle Swarm Optimization (PSO) parameter-identification runs, and numerical PDE simulation runs reported in Tables 1–2.
  - The external figure files (`Figures/*.JPG`, `Figures/*.jpg`), which are referenced in `root.tex` but not present in the staged LaTeX source archive.
- **Statement discrepancies**: Five mathematical discrepancies in the compiled Section 2 equations of `arXiv:2610.35206` (`root.tex`) are amended in the formalization and documented with compiling counterexamples in `## Formalization Notes`.

## Module Overview

- [`Papers/arxiv_2610_35206.lean`](Papers/arxiv_2610_35206/): Umbrella module importing all three paper modules.
- [`ContinuumPDE.lean`](Papers/arxiv_2610_35206/ContinuumPDE.lean) (Section 2, Eqs. (1)–(11)):
  - `IsConservationLawOn`, `flowOfDensity`, `IsFlowRelationOn`, `flowOfDensity_zero_diffusion`, `flowOfDensity_lt_convection_of_deriv_pos`, `IsDivergenceConvectionDiffusionOn`, `IsSimpleConvectionDiffusionOn`, and equivalence lemmas.
  - `IsInitialEmpty`, `HasInletFeedRate`, `HasOutletZeroNeumann`.
  - `totalMass`, `hasDerivAt_totalMass_eq_net_flux`, `totalMass_sub_initial_eq_flux_integral`, `totalMass_eq_net_flux_integral`.
  - `l2Energy`, `hasDerivAt_l2Energy_eq`, `deriv_l2Energy_nonpos`, `l2Energy_eq_zero_of_isInitialEmpty`, `eqOn_of_isSimpleConvectionDiffusionOn_const`.
  - `nondimDensity`, `dimDensity`, `nondimDiffusion`, `nondimSpeed`, `nondimFeedRate`, `isSimpleConvectionDiffusionOn_nondim_iff`, `boundaryConditions_nondim_iff`, `tendsto_deriv_nondimDensity_one`.
  - `cosineMode`, `constDensity`, and `source_eq9_counterexample`.
- [`CrankNicolson.lean`](Papers/arxiv_2610_35206/CrankNicolson.lean) (Section 2, Eqs. (12)–(18) and tridiagonal system):
  - `spatialStep`, `gridNode`, `cnMidpoint`, `cnInteriorFirstDiff`, `cnInteriorSecondDiff`, `IsCrankNicolsonInteriorAt`, `cnInterior_truncation_bound`.
  - `inletGhostFirstDeriv`, `inletGhostSecondDeriv`, `inletGhostSecondDeriv_taylor_bound`, `IsCrankNicolsonInlet`, `isCrankNicolsonInlet_iff_ghost_pde`.
  - `outletGhostSecondDeriv`, `outletGhostSecondDeriv_taylor_bound`, `IsCrankNicolsonOutlet`, `isCrankNicolsonOutlet_iff_ghost_pde`, `IsCrankNicolsonStep`.
  - `cnLhsMatrix`, `cnRhsMatrix`, `cnLoadVec`, `cnLhsMatrix_isTridiagonal`, `isCrankNicolsonStep_iff_mulVec`, `cnLhsMatrix_strictDiagDominant`, `isUnit_of_strictDiagDominant`, `isUnit_cnLhsMatrix`, `existsUnique_cnStep`, `cnStep_const_steady`, `cnStep_nonneg_of_cfl`, `cnStep_two_witness`.
  - `source_eq16_counterexample`, `source_eq17_counterexample`, `source_eq18_counterexample`.
- [`EmpiricalModel.lean`](Papers/arxiv_2610_35206/EmpiricalModel.lean) (Sections 3–5, Eqs. (19)–(27), Tables 1–2):
  - `RunnerTimingTable`, `IsAdmissibleTimingTable`, `crossingCount`, `intervalCount`, `preStartCount`, `finishedCount`, `empiricalFlow`, `empiricalDensity`, `runner_partition_conservation`.
  - `runnerSegmentSpeed`, `meanSegmentSpeed`, `diffusivityFromFlux`, `diffusivityFromFlux_eq_iff`, `tanhDiffusivity`, `contDiff_tanhDiffusivity`, `hasDerivAt_tanhDiffusivity`, `strictMono_tanhDiffusivity`, `tanhDiffusivity_pos`, `tendsto_tanhDiffusivity_atTop`, `tendsto_tanhDiffusivity_atBot`.
  - `checkpointRMSE`, `isMinOn_checkpointRMSE_iff_isMinOn_sampleMSE`, `checkpointRMSE_eq_zero_iff`, `meanDataTime`, `meanModelTime`, `meanModelTime_mem_Icc`, `percentTimeDiff`, `percentTimeDiff_pos_iff`, `percentTimeDiff_neg_iff`.
  - `timeWindowGroup`, `timeVaryingSpeed`, `sum_card_mul_timeVaryingSpeed`, `permRunners`, `timeVaryingSpeed_permRunners`, `exists_perm_monotone_arrivalTime`, `timeVaryingSpeed_lt_of_bin_faster`, `timeVaryingSpeed_lt_of_arrival_faster`, `exists_bin_speed_straddling_meanSegmentSpeed`, `inf'_lt_meanSegmentSpeed_lt_sup'`.
  - `columbusSampleTable`, `columbusSampleTable_admissible`, `columbusSampleTable_empiricalFlow_pos`, `columbusSampleTable_empiricalDensity_pos`, `columbusSampleTable_cohort_separation`, `columbusSampleTable_metric_evaluations`.
