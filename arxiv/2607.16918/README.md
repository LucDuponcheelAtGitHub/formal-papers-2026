# Novel Adaptive Methods for Hyperbolic Conservation Laws Based on New Quasi-Linear Seventh- and Ninth-Order Schemes

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical schemes, Fourier stability theory, convergence estimators, exact compressible Euler solutions, and adaptive hybrid discretizations presented in `arXiv:2607.16918v1` (`arXiv:2607.16918v1`, submitted `2026-07-18`).

## Formalization Notes

All items below refer to the compiled LaTeX source `Chu_Feng_Kolotilov_Kurganov_Ostapenko.tex` of Shaoshuai Chu, Pingyao Feng, Vadim A. Kolotilov, Alexander Kurganov, and Vladimir V. Ostapenko, *"Novel Adaptive Methods for Hyperbolic Conservation Laws Based on New Quasi-Linear Seventh- and Ninth-Order Schemes"*, `arXiv:2607.16918v1` (`arXiv:2607.16918v1`, submitted `2026-07-18`).

---

### 1. General Artificial-Viscosity Numerical Flux Displays (`\S 2.1`, line 327, and `\S 3.1`, lines 565 and 567)

- **Source location**:
  - Section 2.1, unnumbered display immediately following equation `(2.1cc)` (lines 326–328):
    $$\bm\omega_{j+\frac{1}{2}}^n := \frac{3B}{2\lambda^n}\sum_{i=1-\ell}^\ell (-1)^{i+\ell}\binom{2\ell-1}{i+\ell-1}\bm{F}(\bm{U}_{j+i}).$$
  - Section 3.1, unnumbered display immediately following equation `(3.2)` (lines 564–568):
    $$\bm\omega_{j+\frac{1}{2},k}^{x,n} := \frac{3B_*}{2\lambda^n}\sum_{i=1-\ell}^\ell (-1)^{i+\ell}\binom{2\ell-1}{i+\ell-1}\bm{F}(\bm{U}_{j+i,k}), \qquad \bm\omega_{j,k+\frac{1}{2}}^{y,n} := \frac{3B_*}{2\mu^n}\sum_{i=1-\ell}^\ell (-1)^{i+\ell}\binom{2\ell-1}{i+\ell-1}\bm{G}(\bm{U}_{j,k+i}).$$
- **Note**:
  In the defining three-stage scheme `(2.1a)` (lines 281–284 and 301), the stage-II artificial-viscosity term acts on the **conserved state** $\bm{U}^n$ with sign $(-1)^\ell (D_x^{r+1}\bm{U})_j^n$. Moreover, in `(2.1bb)`–`(2.1cc)` (and `(3.1)`–`(3.2)`), $\bm{\mathcal{F}}_{j+1/2}^{\mathrm{II}} = \bm{\mathcal{L}}_{j+1/2}[\bm{U}^{\mathrm{II}}] - \bm\omega_{j+1/2}^n$ enters with a double minus sign $-\lambda^n(\bm{\mathcal{F}}_{j+1/2}^{\mathrm{II}} - \bm{\mathcal{F}}_{j-1/2}^{\mathrm{II}})$, contributing $+\lambda^n(\bm\omega_{j+1/2}^n - \bm\omega_{j-1/2}^n)$. Because Pascal's identity gives
  $$\sum_{i=1-\ell}^\ell (-1)^{i+\ell}\binom{2\ell-1}{i+\ell-1}\bm{U}_{j+i}^n - \sum_{i=1-\ell}^\ell (-1)^{i+\ell}\binom{2\ell-1}{i+\ell-1}\bm{U}_{j-1+i}^n = +\sum_{m=-\ell}^\ell (-1)^{m+\ell}\binom{2\ell}{m+\ell}\bm{U}_{j+m}^n,$$
  matching $-(-1)^\ell \frac{3B}{2}\sum_{m=-\ell}^\ell (-1)^{m+\ell}\binom{2\ell}{m+\ell}\bm{U}_{j+m}^n$ in `(2.1a)` requires $(-1)^{i+1}\bm{U}_{j+i}^n = (-1)^{\ell+1}(-1)^{i+\ell}\bm{U}_{j+i}^n$ rather than $(-1)^{i+\ell}\bm{F}(\bm{U}_{j+i})$ (and similarly in 2-D). Note that the paper's own explicit seventh-order (`\ell = 4`) and ninth-order (`\ell = 5`) formulas in `(2.1bb1)` (line 343), `(2.1bb2)` (lines 426–428), and Section 3.3 (lines 624–645) already use the state $\bm{U}^n$ and the sign $(-1)^{i+1}$ (with $B = B_* = 1/2^{2\ell}$ specialized in the prefactor of `(2.1bb1)` and `(2.1bb2)`).
- **Lean counterexamples on genuine carriers**:
  1. *Even-$\ell$ sign reversal on scalar linear advection* (`QuasiLinear1DAccuracy.lean`): For $\ell = 4$ ($r = 7$), $\bm{F} = \mathrm{id}$, $\Delta t = 1/2$, $\Delta x = 1$ ($\lambda = 1/2$), $B = B_* = 1/256$, and the Nyquist grid mode $U_j = (-1)^j$, both `(2.1a)` (`qlStep1D_four_nyquist_eq_zero`) and the repaired flux form (`qlFluxStep1D_four_nyquist_eq_zero`) evaluate at $j = 0$ to $0$, whereas the unamended line-327 formula (`qlFluxStep1DPaperLiteral_four_nyquist_eq_two`) evaluates to $2 \neq 0$.
  2. *Flux-vs-state discrepancy on admissible 1-D and 2-D compressible Euler states* (`Adaptive2D.lean`): Even at $\ell = 5$ ($r = 9$, where $(-1)^{i+\ell} = (-1)^{i+1}$ has no sign reversal), on the physically admissible 1-D ideal-gas Euler grid state $\bm{U}_j = (\rho_j, 0, E_j)^\top$ with $\gamma = 7/5$, $\rho_j = 2 + \frac{1}{2}(-1)^j > 0$, $u_j = 0$, and $p_j = 1 > 0$ (`isAdmissibleEuler1D_eulerContactGrid`), the physical flux $\bm{F}(\bm{U}_j) = (0, 1, 0)^\top$ is constant in $j$, so the unamended line-327 step leaves $\bm{U}_0$ unchanged (`qlFluxStep1DPaperLiteral_eulerContactGrid_zero`), whereas `(2.1a)` and `(2.1bb2)` damp the oscillatory density from $5/2$ to $2$ (`euler1DDensity_qlStep1D_eulerContactGrid_zero`, `euler1DDensity_qlFluxStep1D_eulerContactGrid_zero`). Likewise, in 2-D at $\ell = 4$, `qlViscosityFluxX2DPaperLiteral_four_euler2D_ne` proves that line 565 disagrees with Section 3.3's explicit seventh-order viscosity flux on an admissible 2-D Euler grid state.
- **Formalized statement**:
  `qlViscosityFlux1D` (`qlViscosityFlux1D_eq_sum_Icc` in `QuasiLinear1DFlux.lean`) and `qlViscosityFluxX2D` / `qlViscosityFluxY2D` (`Adaptive2D.lean`) replace $(-1)^{i+\ell}\bm{F}(\bm{U}_{j+i})$ by $(-1)^{i+1}\bm{U}_{j+i}^n$, proving exact identity with `(2.1a)` for all $\ell \ge 1$ (`qlFluxStep1D_eq_qlStep1D`) and term-for-term specialization to `(2.1bb1)`, `(2.1bb2)`, and Section 3.3 (`qlViscosityFlux1D_four_eq`, `qlViscosityFlux1D_five_eq`, `qlViscosityFluxX2D_four_eq`, `qlViscosityFluxX2D_five_eq`).

---

### 2. Time-Step Refinement Scaling $\Delta t \sim (\Delta x)^{7/3}$ and $\Delta t \sim (\Delta x)^3$ vs Fixed $1/\Delta t^n$ Viscosity Factor (`\S 2.4`, Remark 2.1, lines 513–517, and `\S 3.2`, lines 597–598)

- **Source location**:
  - Section 2.4, Remark 2.1 (lines 513–517): *"in order to achieve the seventh and ninth order of accuracy, we have used smaller time steps with $\Delta t \sim (\Delta x)^{7/3}$ and $\Delta t \sim (\Delta x)^3$ to balance the spatial and temporal errors for the seventh- and ninth-order QL schemes, respectively."*
  - Section 3.2 (lines 597–598): *"The time steps are selected to be $\Delta t \sim (\Delta x)^{7/3}$ and $\Delta t \sim (\Delta x)^3$ for the seventh- and ninth-order schemes, respectively."*
- **Note**:
  In `(2.1a)` (line 282), the stage-II operator includes $(-1)^\ell \frac{3(\Delta x)^{r+1}}{2\Delta t^n} B (D_x^{r+1}\bm{U})_j^n$ with $\Delta t^n$ in the denominator (equivalently $\lambda^n = \Delta t^n / \Delta x$ in the denominator of $\bm\omega_{j+1/2}^n$ in `(2.1bb1)` and `(2.1bb2)`). Dividing the one-step update by $\Delta t^n$ shows that the PDE-normalized viscosity contribution is $-(-1)^\ell B \frac{(\Delta x)^{r+1}}{\Delta t^n} (D_x^{r+1}\bm{U})_j^n$. Under standard acoustic CFL scaling $\Delta t^n = \lambda_0 \Delta x$ ($\lambda_0 > 0$ fixed), this term is $\mathcal{O}((\Delta x)^r)$. However, if $\Delta t = c (\Delta x)^{r/3}$ while $B = B_* > 0$ is held constant in `(2.1a)`, then $\frac{(\Delta x)^{r+1}}{\Delta t} = \frac{1}{c}(\Delta x)^{r + 1 - r/3}$, which scales as $(\Delta x)^{17/3}$ (order $17/3 < 7$) for $r = 7$ and $(\Delta x)^7$ (order $7 < 9$) for $r = 9$, dominating the $\mathcal{O}((\Delta x)^r)$ spatial accuracy.
- **Lean counterexamples on genuine carriers**:
  In `QuasiLinear1DAccuracy.lean`, on the smooth classical solution $\psi(x, t) = \cos(x - t)$ of $\psi_t + \psi_x = 0$ at $(x, t) = (0, 0)$:
  - `not_qlStep1D_four_cos_unscaled_dt_pde_error_isBigO` proves that for $\ell = 4$ ($r = 7$), $B = B_* = 1/256$, and $\Delta t(\Delta x) = (\Delta x)^{7/3}$, the local PDE truncation error is **not** $\mathcal{O}((\Delta x)^7)$ as $\Delta x \to 0^+$.
  - `not_qlStep1D_five_cos_unscaled_dt_pde_error_isBigO` proves that for $\ell = 5$ ($r = 9$), $B = B_* = 1/1024$, and $\Delta t(\Delta x) = (\Delta x)^3$, the local PDE truncation error is **not** $\mathcal{O}((\Delta x)^9)$ as $\Delta x \to 0^+$.
- **Amended statements**:
  `QuasiLinear1DAccuracy.lean` proves both consistent regimes:
  1. Under fixed Courant ratio $\Delta t = \lambda_0 \Delta x$, `qlStep1D_advection_fixed_courant_pde_error_isBigO` establishes spatial/temporal consistency of `(2.1a)` with constant $B$.
  2. Under the refined time-step law $\Delta t(\Delta x) = c (\Delta x)^{(2\ell - 1)/3}$ ($c > 0$), scaling the effective viscosity coefficient proportionally to the Courant ratio as $B_{\mathrm{eff}}(\Delta t, \Delta x) = B (\Delta t / \Delta x)$ (so that the PDE viscosity prefactor remains proportional to $(\Delta x)^r$ rather than $(\Delta x)^{r+1}/\Delta t$) restores full $\mathcal{O}((\Delta x)^{2\ell - 1})$ ($7$th- and $9$th-order) local PDE truncation accuracy (`qlStep1D_cfl_scaled_viscosity_pde_error_isBigO`).

## Source & Attribution

- **Title**: *Novel Adaptive Methods for Hyperbolic Conservation Laws Based on New Quasi-Linear Seventh- and Ninth-Order Schemes*
- **Author(s)**: Shaoshuai Chu, Pingyao Feng, Vadim A. Kolotilov, Alexander Kurganov, Vladimir V. Ostapenko
- **Copyright**: Copyright © 2026 Shaoshuai Chu, Pingyao Feng, Vadim A. Kolotilov, Alexander Kurganov, Vladimir V. Ostapenko (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2607.16918 (`arXiv:2607.16918v1`, `arXiv:2607.16918v1`); arXiv math.NA (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All formalized definitions, lemmas, and theorems are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero additional axioms or `sorry` placeholders:

- **Covered unconditionally in full generality**:
  - One- and two-dimensional hyperbolic systems of conservation laws (`(1.1)`–`(1.2)`) and inhomogeneous balance laws.
  - Arbitrary odd-order ($r = 2\ell - 1$, $\ell \ge 1$) quasi-linear (QL) spatial central-difference stencil systems (`(2.1aa)`), closed-form Lagrange/Vandermonde existence and uniqueness, conservative numerical-flux weights (`(2.1dd)`), $(2\ell)$-th order central-difference Taylor consistency (`(2.1b)`), second-order $(2\ell)$-th central-difference viscosity consistency, three-stage Gottlieb–Shu–Osher time stepping (`(2.1a)`), conservative flux-difference equivalence (`(2.1bb)`–`(2.1cc)`), discrete conservation, and explicit rational stencils for $\ell \in \{2, 3, 4, 5\}$ (`(2.1bb1)`, `(2.1bb2)`).
  - Exact complex Fourier von Neumann stability analysis on $\psi_t + \psi_x = 0$ (`(Neum1)`–`(Neum12)`), proving the universal half-angle damping symbol $\Theta_\ell(\alpha) = -2^{2\ell}\sin^{2\ell}(\alpha/2)$, the unique Nyquist-damping optimal viscosity $B_* = 1 / 2^{2\ell} = 1 / 2^{r+1}$ ($1/256$ for $r = 7$ and $1/1024$ for $r = 9$), analytical von Neumann stability $\|g(\lambda, B, \alpha)\| \le 1$ across all $\alpha \in [0, 2\pi]$ for every stable parameter regime plotted in Figures 2.1–2.4 ($\lambda = 0.5$ with $B \in [0, 0.006]$ for $r = 7$ and $B \in [0, 0.0015]$ for $r = 9$; and $B = B_*$ across all $\lambda \in [0, 0.75]$ for both $r = 7$ and $r = 9$), and analytical instability witnesses on the discrete angle grid $\alpha_k = \pi k / 20$ at $B = 0.008$ ($r = 7$), $B = 0.002$ ($r = 9$), and $\lambda = 1$ ($r = 7, 9$).
  - One- and two-dimensional compressible ideal-gas Euler equations (`\S 2.4`, `(3.3)`–`(3.4)`), the smooth periodic 1-D simple-wave initial state with constant left Riemann invariant, exact power-law and asymptotic consistency of the three-grid Runge error and convergence-rate estimators, and Shu's smooth 2-D translating isentropic vortex proved to be an exact classical $C^1$ solution of the 2-D Euler system for all $1 < \gamma \le 2$ (including $\gamma = 7/5$ and $\gamma = 5/3$).
  - Dimension-by-dimension 2-D QL schemes (`(3.1)`–`(3.2)`, `\S 3.3`), 1-D slice reductions, diagonal reflection covariance, doubly periodic conservation, and Section 4 benchmark initial/boundary/source properties (Titarev–Toro shock-entropy wave, Woodward–Colella blast wave, 2-D Riemann Configurations 3 and 6, Liska–Wendroff implosion diagonal symmetry, and Rayleigh–Taylor piecewise hydrostatic pressure balance).
- **Scoped / cited external algorithmic details and empirical benchmarks**:
  - In Sections 1, 2.5, 3.3, and 4, the preprint refers to `[RL87, CKX_24, Lie03, CFKKO2025]` for the internal formula of the smoothness indicator and the rough-region second-order central-upwind / overcompressive reconstructions, specifying in the text the domain-partition strategy (applying the indicator separately to density $\rho$ and pressure $p$ with thresholds $\mathtt{C}_1, \mathtt{C}_2$) and the replacement of the fifth-order smooth-region scheme by the seventh- and ninth-order QL schemes. `Adaptive2D.lean` instantiates those building blocks concretely via Löhner's normalized second-difference indicator and characteristic MUSCL (`Minmod2` $\theta = 2$ vs overcompressive $\theta > 2$) central-upwind numerical fluxes, while proving global discrete conservation and exact smooth-region reduction for any interface-flux adaption rule.
  - Floating-point FORTRAN simulation trajectories, density/indicator plots (Figures 4.1–4.7), experimental error tables (Tables 2.1 and 3.1), and workstation CPU runtime comparisons in Sections 2.4, 3.2, and 4 are empirical numerical experiments rather than formal theorems; their mathematical equations, initial/boundary conditions, symmetries, and convergence estimators are formalized directly.
- **Statement discrepancies**: Two typographical/scaling discrepancies in the general display formulas of Sections 2.1, 2.4, 3.1, and 3.2 are documented with compiling counterexamples and sharp amended statements in `## Formalization Notes`.

## Section-to-Module Mapping

| Paper Section | Mathematical Content | Lean Module |
|:--- |:--- |:--- |
| `\S 1` (`(1.1)`), `\S 2`, `\S 2.1` (`(2.1aa)`, `(2.1b)`, `(2.1dd)`) | 1-D conservation laws, uniform meshes, central-difference weight system existence & uniqueness, flux weights $b_i$, spatial Taylor consistency | `Papers/arxiv_2607_16918/QuasiLinear1DBasic.lean` |
| `\S 2.1` (`(2.1a)`, `(2.1bb)`, `(2.1cc)`), `\S 2.2` (`(2.1bb1)`), `\S 2.3` (`(2.1bb2)`) | Three-stage Gottlieb–Shu–Osher QL scheme, conservative numerical-flux equivalence, telescoping & periodic conservation, explicit $\ell = 4, 5$ stencils | `Papers/arxiv_2607_16918/QuasiLinear1DFlux.lean` |
| `\S 2.1` (line 327), `\S 2.4` (Remark 2.1) | Fixed-Courant local PDE truncation order, time-step refinement scaling analysis, counterexamples and CFL-scaled repair | `Papers/arxiv_2607_16918/QuasiLinear1DAccuracy.lean` |
| `\S 2.2` (`(Neum1)`–`(Neum11)`, Figs. 2.1–2.2), `\S 2.3` (`(Neum12)`, Figs. 2.3–2.4) | Complex Fourier eigenfunction action, amplification factor $g(\lambda, B, \alpha)$, optimal viscosity $B_* = 1/2^{r+1}$, seventh- and ninth-order stability & instability theorems | `Papers/arxiv_2607_16918/VonNeumannStability.lean` |
| `\S 1` (`(1.2)`), `\S 2.4`, `\S 3.2` (`(3.3)`–`(3.4)`), `\S 4` (Examples 1–6) | 1-D/2-D ideal-gas Euler equations, Runge 3-grid error & rate estimators, exact 2-D translating isentropic vortex PDE solution, benchmark configurations & Rayleigh–Taylor hydrostatic balance | `Papers/arxiv_2607_16918/EulerEquations.lean` |
| `\S 1`, `\S 2.5`, `\S 3`, `\S 3.1` (`(3.1)`–`(3.2)`), `\S 3.3`, `\S 4` | 2-D dimension-by-dimension QL schemes, symmetry & doubly periodic conservation, Löhner indicator, three-region $(\rho, p)$ classification, adaptive 1-D/2-D Euler schemes, intended-domain non-vacuity | `Papers/arxiv_2607_16918/Adaptive2D.lean` |
| Umbrella | Re-exports all modules for `arXiv:2607.16918v1` | `Papers/arxiv_2607_16918.lean` |
