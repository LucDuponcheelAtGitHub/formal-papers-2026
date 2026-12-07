# Multiphase Lagrangian Structure Function Model in Anisotropic Turbulence (`arXiv:2607.03455v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical derivations, governing continuum equations, scaling laws, and asymptotic analyses of Andrew P. Grace and David Richter's preprint (*arXiv:2607.03455v1*), verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

All items below concern compiled source files of `arXiv:2607.03455v1` (*Development and application of a multiphase Lagrangian structure function model in anisotropic turbulence*, Andrew P. Grace and David Richter). Every formal discrepancy is witnessed by a compiling counterexample theorem in [`Papers/arxiv-2607.03455/Errata.lean`](Papers/arxiv_2607_03455/Errata.lean) under standard Lean axioms, and the corresponding amended statement is formalized across the paper modules.

### 1. Radial unit vector normalization (`Fig1.pdf`, panel (b); `main.tex:145`)
- **Compiled source**: Figure 1(b) writes $\hat{\boldsymbol{r}} = \frac{x_r \hat{\boldsymbol{x}} + y_r \hat{\boldsymbol{y}}}{x_r^2 + y_r^2}$, omitting the square root in the Euclidean denominator.
- **Note**: Whenever $(x_r, y_r) \neq (0, 0)$, the printed vector has norm $(x_r^2 + y_r^2)^{-1/2}$, which differs from $1$ whenever $x_r^2 + y_r^2 \neq 1$.
- **Lean witness & repair**: [`Papers.arxiv_2607_03455.erratum_fig1b_radial_norm_ne_one`](Papers/arxiv_2607_03455/Errata.lean) exhibits `x = 2 e₀` with `‖fig1bRadialVec x‖ = 1 / 2 ≠ 1`; [`radialUnit`](Papers/arxiv_2607_03455/MaxeyRiley.lean) uses `(horizNorm x)⁻¹` and satisfies [`radialUnit_norm`](Papers/arxiv_2607_03455/MaxeyRiley.lean) (`‖radialUnit x‖ = 1`).

### 2. Two-term vs. three-term cylindrical velocity decomposition (`main.tex:153`)
- **Compiled source**: Equation (6) (`main.tex:153`) writes $\boldsymbol{\omega}_p = \omega_\parallel \hat{\boldsymbol{r}} + \omega_z \hat{\boldsymbol{z}}_r$, whereas line 155 notes longitudinal ($\omega_\parallel$), transverse ($\omega_\theta$), and vertical ($\omega_z$) components.
- **Note**: The two-term formula holds if and only if the azimuthal component $\omega_\theta = \langle \boldsymbol{\omega}, \hat{\boldsymbol{\theta}} \rangle$ vanishes.
- **Lean witness & repair**: [`Papers.arxiv_2607_03455.erratum_main153_planar_decomposition`](Papers/arxiv_2607_03455/Errata.lean) exhibits `x = e₀, ω = e₁` with `⟪ω, azimuthalUnit x⟫_ℝ = 1`; [`cylindrical_velocity_decomposition`](Papers/arxiv_2607_03455/MaxeyRiley.lean) and [`cylindrical_planar_decomposition_iff`](Papers/arxiv_2607_03455/MaxeyRiley.lean) formalize the full orthonormal basis expansion and exact reduction condition.

### 3. Mean-gradient coupling operator $\mathcal{M}_i$ (`main.tex:204` vs. `appendix1.tex:122, 141`)
- **Compiled source**: Equation (14) (`main.tex:204`) prints $\mathcal{M}_i = 2 \langle w' \omega'_z \rangle^+ \frac{\partial}{\partial z^+} \langle \omega'_i \rangle^+ + 2 \langle \omega'_i \omega'_\parallel \rangle^+ \frac{\partial}{\partial r^+} \langle \omega_i \rangle^+$, whereas `appendix1.tex:122, 141` derive $\mathcal{M}_i = 2 \varrho \langle w' \omega'_i \rangle \frac{\partial}{\partial z} \langle \omega_i \rangle + 2 \varrho \langle \omega'_\parallel \omega'_i \rangle \frac{\partial}{\partial r} \langle \omega_i \rangle$.
- **Note**: The main-text formula omits the marginal density $\varrho$, replaces $\omega'_i$ by $\omega'_z$ in the first covariance, and replaces $\langle \omega_i \rangle^+$ by the centered fluctuation average $\langle \omega'_i \rangle^+$, which vanishes identically wherever $\varrho \neq 0$, collapsing the entire $\partial_{z^+}$ term to $0$.
- **Lean witness & repair**: [`Papers.arxiv_2607_03455.paperMainMeanCouplingOp_eq`](Papers/arxiv_2607_03455/Defs.lean) proves the $\partial_z$ term vanishes, and [`Papers.arxiv_2607_03455.erratum_main204_meanCouplingOp`](Papers/arxiv_2607_03455/Errata.lean) separates [`paperMainMeanCouplingOp`](Papers/arxiv_2607_03455/Defs.lean) (`= 0`) from [`meanCouplingOp`](Papers/arxiv_2607_03455/Defs.lean) (`= 2 (√(2π))³ > 0`) on [`erratumJpdf`](Papers/arxiv_2607_03455/Errata.lean).

### 4. Factor of $2$ in the uncorrelated outer-scale variance limit (`main.tex:254`)
- **Compiled source**: `main.tex:254` writes $2\langle \delta u^2 \rangle^+ \sim \langle {u'}^2 \rangle$ and $2\langle \delta w^2 \rangle^+ \sim \langle {w'}^2 \rangle$ for $r > h$.
- **Note**: For two uncorrelated (or independent), zero-mean, equal-variance random variables $X, Y$ with variance $\sigma^2$, the second-order increment variance is $\langle (X - Y)^2 \rangle = 2 \sigma^2$, not $\sigma^2 / 2$.
- **Lean witness & repair**: [`Papers.arxiv_2607_03455.erratum_main254_factor`](Papers/arxiv_2607_03455/Errata.lean) constructs independent zero-mean unit-variance Rademacher variables with `fieldSecondOrderSF X Y = 2`; [`integral_sub_sq_eq_two_mul_of_uncorrelated`](Papers/arxiv_2607_03455/FlowPhaseScaling.lean) and [`integral_sub_sq_eq_two_mul_of_indep`](Papers/arxiv_2607_03455/FlowPhaseScaling.lean) formalize the $\langle (X - Y)^2 \rangle = 2 \sigma^2$ identity.

### 5. Fluid-phase anisotropy upper bound typo (`main.tex:318`)
- **Compiled source**: `main.tex:318` writes $\eta^{(f)} > 1$ as $z / h \ll 1$.
- **Note**: For nonnegative second-order structure functions $\langle \delta u_h^2 \rangle^+, \langle \delta w^2 \rangle^+ \ge 0$, the ratio $\eta^{(f)} = (\langle \delta u_h^2 \rangle^+ - \langle \delta w^2 \rangle^+) / (\langle \delta u_h^2 \rangle^+ + \langle \delta w^2 \rangle^+)$ always satisfies $|\eta^{(f)}| \le 1$, and $\eta^{(f)} < 1$ whenever $\langle \delta w^2 \rangle^+ > 0$.
- **Lean witness & repair**: [`Papers.arxiv_2607_03455.erratum_main318_flowAniso_not_gt_one`](Papers/arxiv_2607_03455/Errata.lean) and [`Papers.arxiv_2607_03455.erratum_main318_flowAniso_not_gt_one_nonneg`](Papers/arxiv_2607_03455/Errata.lean) prove `¬ (1 < flowAniso ...)`; [`flowAniso_abs_le_one`](Papers/arxiv_2607_03455/FlowPhaseScaling.lean) and [`flowAniso_lt_one`](Papers/arxiv_2607_03455/FlowPhaseScaling.lean) give the exact bounds.

### 6. Factor of $1/2$ in the flux anisotropy component $\eta_F$ (`main.tex:466, 468`)
- **Compiled source**: `main.tex:466` defines $\eta_F = -\mathrm{St}^+ \frac{(\mathcal{D}_\parallel + \mathcal{M}_\parallel + \mathcal{F}_\parallel) - (\mathcal{D}_z + \mathcal{M}_z + \mathcal{F}_z)}{\varrho \langle {\omega'_\parallel}^2 \rangle^+ + \varrho \langle {\omega'_z}^2 \rangle^+}$ and `main.tex:468` states $\eta^{(p)} = \eta_C + \eta_F$ exactly.
- **Note**: Substituting Eq. (11) (`main.tex:192`) into Eq. (16) (`main.tex:214`) retains the prefactor $1/2$ from $-\frac{1}{2}\mathrm{St}^+ (\mathcal{D}_i + \mathcal{M}_i + \mathcal{F}_i)$, so $\eta^{(p)} = \eta_C + \eta_F$ requires $\eta_F = -\frac{1}{2}\mathrm{St}^+ \frac{(\mathcal{D}_\parallel + \mathcal{M}_\parallel + \mathcal{F}_\parallel) - (\mathcal{D}_z + \mathcal{M}_z + \mathcal{F}_z)}{\varrho \langle {\omega'_\parallel}^2 \rangle^+ + \varrho \langle {\omega'_z}^2 \rangle^+}$.
- **Lean witness & repair**: [`Papers.arxiv_2607_03455.erratum_main461_anisoFluxPrinted`](Papers/arxiv_2607_03455/Errata.lean) verifies a balanced input where [`anisoFluxPrinted`](Papers/arxiv_2607_03455/Defs.lean) fails `η^{(p)} = η_C + η_F`; [`anisoFlux`](Papers/arxiv_2607_03455/Defs.lean) and [`particleAniso_eq_anisoCorr_add_anisoFlux`](Papers/arxiv_2607_03455/ViscousScaling.lean) establish the exact identity.

### 7. Fluctuating-coordinate chain rules (`appendix1.tex:81`)
- **Compiled source**: `appendix1.tex:81` states $\frac{\partial}{\partial z} \to \frac{\partial}{\partial z} - \frac{\partial \langle \omega_i \rangle}{\partial z}\frac{\partial}{\partial \omega'_i}$ and $\frac{1}{r}\frac{\partial}{\partial r} r \to \frac{1}{r}\frac{\partial}{\partial r} r - \frac{\partial \langle \omega_i \rangle}{\partial r}\frac{\partial}{\partial \omega'_i}$ under $\omega_i = \omega'_i + \langle \omega_i \rangle$ and $w = w' + \langle w \rangle$.
- **Note**: Because $w = w' + \langle w(r, z) \rangle$ also shifts the reference vertical velocity coordinate by a $(r, z)$-dependent mean, the exact multivariable chain rule includes the additional terms $-\frac{\partial \langle w \rangle}{\partial z}\frac{\partial}{\partial w'}$ and $-\frac{\partial \langle w \rangle}{\partial r}\frac{\partial}{\partial w'}$ whenever $\langle w \rangle$ is not constant in $(r, z)$. (In the downstream velocity integration of `appendix1.tex:99`, these extra $w'$-derivative terms integrate to zero and do not alter the moment balance equations.)
- **Lean witness & repair**: [`Papers.arxiv_2607_03455.erratum_app1_81_chain_rule`](Papers/arxiv_2607_03455/Errata.lean) demonstrates the discrepancy when $\langle w \rangle(r, z) = z$; [`partialZ_flucShift`](Papers/arxiv_2607_03455/SecondOrderBalance.lean) and [`radialDiv_flucShift`](Papers/arxiv_2607_03455/SecondOrderBalance.lean) formalize the complete chain rules, with [`partialZ_flucShift_of_const_meanW`](Papers/arxiv_2607_03455/SecondOrderBalance.lean) and [`radialDiv_flucShift_of_const_meanW`](Papers/arxiv_2607_03455/SecondOrderBalance.lean) capturing the reduced form when $\partial_z \langle w \rangle = 0$ or $\partial_r \langle w \rangle = 0$.

### 8. Power-law mixed-moment prefactor $A_0$ vs. $A_0^{1/2}$ and dimensional $u_\tau$ in $\langle w \rangle$ (`main.tex:407`, `appendix2.tex:24, 26`)
- **Compiled source**: `main.tex:407` and `appendix2.tex:24` write $\langle w' {\omega'_i}^n \rangle \sim u_\tau^{n+1}(\lambda_i A_0 \mathcal{L}_i^{n/3}(r/z)^{n/3})$ after stating $\langle {w'}^2 \rangle \sim A_0 u_\tau^2$ and $\langle w' {\omega'_i}^n \rangle \sim \lambda_i (\langle {w'}^2 \rangle)^{1/2}(\langle {\omega'_i}^{2n} \rangle)^{1/2}$; `appendix2.tex:26` writes dimensional $\langle w \rangle \sim -\beta \mathrm{Sv}^+$, whereas `appendix2.tex:79` uses $\langle w \rangle \sim -\beta u_\tau \mathrm{Sv}^+ = -\beta v_g$.
- **Note**: Taking the square root of $\langle {w'}^2 \rangle \sim A_0 u_\tau^2$ gives $A_0^{1/2}$ rather than $A_0$ whenever $A_0 \notin \{0, 1\}$, though the leading $\mathcal{O}(1)$ small-scale plateaus depend only on $\mathcal{L}_i, C_i, \alpha, \varphi, \psi$ and are unaffected. In `appendix2.tex:26`, dimensional consistency with `appendix2.tex:79` (and dimensionless `main.tex:410`) requires multiplying by $u_\tau$.
- **Lean witnesses & repairs**: [`Papers.arxiv_2607_03455.erratum_app2_24_sqrt_A0`](Papers/arxiv_2607_03455/Errata.lean) and [`Papers.arxiv_2607_03455.erratum_app2_26_meanW_utau`](Papers/arxiv_2607_03455/Errata.lean) witness both discrepancies; [`powCovWCorr`](Papers/arxiv_2607_03455/AsymptoticFlux.lean), [`powFluxWCorr`](Papers/arxiv_2607_03455/AsymptoticFlux.lean), [`viscousFluxContribPar_sqrt_invariance`](Papers/arxiv_2607_03455/AsymptoticFlux.lean), [`viscousFluxContribVert_sqrt_invariance`](Papers/arxiv_2607_03455/AsymptoticFlux.lean), and [`powMeanW`](Papers/arxiv_2607_03455/AsymptoticFlux.lean) formalize the repaired expressions and $\mathcal{O}(1)$ plateau invariance.

### Additional minor typographical notes in compiled TeX
- `main.tex:163`: writes $\Omega = [0, \infty) \cup [-\pi, \pi] \cup \mathbb{R}^3 \cup \mathbb{R}^3 \cup \mathbb{R}^3$ where the Cartesian product $\times$ is intended by $d\boldsymbol{\xi} = r\,dr\,d\theta\,d\boldsymbol{x}\,d\boldsymbol{v}\,d\boldsymbol{\omega}$ (`IsNormalizedJPDF` integrates over the product domain).
- `appendix1.tex:26`: omits $d$ before $\omega_z$ in $d\omega_\parallel \omega_z dw$.
- `appendix2.tex:67`: prints $\mathcal{D}_i = \varrho \langle w \rangle \frac{\partial}{\partial z} \langle {\omega'_i}^2 \rangle + \langle \omega_\parallel \frac{\partial}{\partial r} \langle {\omega'_i}^2 \rangle$ (missing $\varrho$ and closing $\rangle$ on $\langle \omega_\parallel \rangle$, restored at `appendix2.tex:79`).

## Source & Attribution

- **Title**: *Development and application of a multiphase Lagrangian structure function model in anisotropic turbulence*
- **Author(s)**: Andrew P. Grace, David Richter
- **Copyright**: Copyright © 2026 Andrew P. Grace, David Richter (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2607.03455 (`arXiv:2607.03455v1`); arXiv physics.flu-dyn / math-ph / math.MP (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all analytical derivations and mathematical statements in compiled `{main.tex, appendix1.tex, appendix2.tex}` and diagrams `Fig1.pdf`, `fig1_schematic.pdf` (`arXiv:2607.03455v1`) under standard Lean axioms:
- Viscous Maxey–Riley single-particle and relative two-particle ODEs, wall-unit rescaling, and cylindrical polar orthonormal decomposition in `EuclideanSpace ℝ (Fin 3)` (§2.1, `Fig1.pdf`).
- Kinetic-theory phase-space JPDF master PDEs, dominated differentiation and velocity integration by parts, zeroth-moment conservation, dimensional and viscous second-order structure function balance equations, and the exact anisotropy decomposition $\eta^{(p)} = \eta_C + \eta_F$ (§2.1, §3.2, `appendix1.tex`).
- Forced incompressible Navier–Stokes Poiseuille channel model with no-slip lower and no-stress upper boundaries and horizontal periodicity (`PaperLib.Analysis.PDE.IncompressibleFluid`), together with fluid-phase second-order structure function scaling limits across dissipative, inertial, logarithmic, and uncorrelated outer regimes (§2.2, §2.3, §2.4.1, `fig1_schematic.pdf`).
- Small-scale power-law closures, Appendix B evaluations of $\mathcal{M}_i$, $\mathcal{D}_i$, and $\mathcal{F}_i$, $\mathcal{O}((r/z)^{2/3})$ asymptotic balance, $\mathcal{O}(1)$ equilibrium plateaus, $(z^+)^{-1}$ wall-distance decay, and $A_0$ vs. $\sqrt{A_0}$ invariance (§3.2, `appendix2.tex`).
- Explicit Gaussian non-vacuity witnesses jointly inhabiting all PDE regularity, balance, and normalization hypotheses, plus compiling counterexamples for eight compiled-source discrepancies logged in `## Formalization Notes`.

Empirical Direct Numerical Simulation datasets and numerical plots (`fig4_flow_stats.pdf`, `StCompare.pdf`, `ParticleStructureFunctions_heightCompare.pdf`, `eta_heightCompare.pdf`, `Fluxterms.pdf`, `AnisoComponents.png`) report computational simulation data outside the scope of formal mathematical proof.

## Module Map

| Module | Contents |
|:--- |:--- |
| [`Papers/arxiv-2607.03455.lean`](Papers/arxiv_2607_03455/) | Root umbrella re-exporting all modules |
| [`MaxeyRiley.lean`](Papers/arxiv_2607_03455/MaxeyRiley.lean) | Single-particle & relative Maxey–Riley ODEs, viscous rescaling, cylindrical frame |
| [`Defs.lean`](Papers/arxiv_2607_03455/Defs.lean) | Phase-space moments, PDE operators (`𝒟_i`, `ℳ_i`, `ℱ_i`), regularity, `η^{(p)}`, `η_C`, `η_F` |
| [`StructureFunctionPDE.lean`](Papers/arxiv_2607_03455/StructureFunctionPDE.lean) | Dominated differentiation, slice IBP, `zeroth_moment_conservation` |
| [`SecondOrderBalance.lean`](Papers/arxiv_2607_03455/SecondOrderBalance.lean) | Fluctuating-coordinate chain rules, `second_order_balance_dimensional` |
| [`ViscousScaling.lean`](Papers/arxiv_2607_03455/ViscousScaling.lean) | Viscous scaling `jpdfPlus`, `second_order_balance_viscous`, `η^{(p)} = η_C + η_F` |
| [`FlowPhaseScaling.lean`](Papers/arxiv_2607_03455/FlowPhaseScaling.lean) | Channel Navier–Stokes Poiseuille model, `flowAniso` scaling limits & variance identity |
| [`AsymptoticFlux.lean`](Papers/arxiv_2607_03455/AsymptoticFlux.lean) | Power-law moments, Appendix B closed forms, `O((r/z)^{2/3})` remainders & plateaus |
| [`Witnesses.lean`](Papers/arxiv_2607_03455/Witnesses.lean) | Non-vacuous Gaussian steady/unsteady master PDE witnesses & plateau decay |
| [`Errata.lean`](Papers/arxiv_2607_03455/Errata.lean) | Compiling counterexamples for compiled-source discrepancies (see `## Formalization Notes`) |

## Selected Main Theorems (`namespace Papers.arxiv_2607_03455`)

- `maxeyRiley_relative_motion`, `maxeyRiley_viscous_scaling`, `cylindrical_velocity_decomposition`, `cylindrical_planar_decomposition_iff`
- `zeroth_moment_conservation`, `second_order_balance_dimensional`, `second_order_balance_viscous`, `particleSoSF_sub_fluidParticleCov_eq`
- `particleAniso_eq_anisoCorr_add_anisoFlux`, `particleAniso_eq_zero_iff`, `tendsto_particleAniso_one_of_ratio_zero`, `tendsto_particleAniso_neg_one_of_ratio_zero`
- `isClassicalNavierStokesOn_channelPoiseuille`, `tendsto_flowAniso_zero_dissipative`, `tendsto_flowAniso_zero_inertial`, `flowAniso_logRange_strictMonoOn`, `tendsto_flowAniso_logRange_atTop`, `integralAniso_lt_one`, `integral_sub_sq_eq_two_mul_of_uncorrelated`
- `powMeanCouplingPar_eq`, `powMeanCouplingVert_eq`, `powTransport_eq`, `powFluxParOp_eq`, `powFluxVertOp_eq`, `viscousFluxContribPar_sub_plateau_isBigO`, `viscousFluxContribVert_sub_plateau_isBigO`, `viscousFluxContribPar_sqrt_invariance`, `viscousFluxContribVert_sqrt_invariance`
- `exists_nonvacuous_second_order_balance`, `isNormalizedJPDF_normFullJpdf`, `isUnsteadyFullMasterPDE_normFullJpdf`, `tendsto_viscousFluxPlateauPar_atTop`, `tendsto_viscousFluxPlateauVert_atTop`

## Verification

From repository root:

```bash
lake build
lake exe runLinter --no-build
lake exe module-system 'Papers.arxiv_2607_03455'
lake exe axioms --module 'Papers.arxiv_2607_03455'
```
