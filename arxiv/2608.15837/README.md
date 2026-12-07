# Formalization of `arXiv:2608.15837`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *A Structure- and Pressure-Positivity-Preserving Semi-implicit IMEX Finite Volume Scheme for Ideal MHD at All Acoustic Mach and Alfvén Mach Numbers with Generic Equation of State*
- **Author(s)**: Zefeng Chen, Riccardo Demattè, Walter Boscheri, Stephen Millmore
- **Copyright**: Copyright © 2026 Zefeng Chen, Riccardo Demattè, Walter Boscheri, Stephen Millmore (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2608.15837 (`arXiv:2608.15837v1`); arXiv math.NA (2026), submitted 2026-08-16.
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint (`main.tex`). No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Mathematical Scope

All declarations in this formalization live inside `namespace Papers.arxiv_2608_15837` and are proved `sorry`-free **under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`)**, with zero imported external axiom pillars and zero conditional conjecture assumptions.

The formalization covers all analytical, algebraic, structural, and numerical-analysis definitions and results in Sections 2 and 3 of `arXiv:2608.15837`, together with the analytic smooth MHD vortex equilibrium formulas in Sections 4.1 and 4.3:

1. **Governing Equations, Thermodynamics, and Fambri Splitting (`§2`, `§2.1–§2.3`)**:
   - Ideal MHD primitive and conserved state variables and exact round-trip conversions.
   - Characteristic wave speeds (`soundSpeedSq`, `alfvenSpeedSq`, `magSpeedSq`, `fastMagnetosonicSpeedSq`, `slowMagnetosonicSpeedSq`), Vieta identities, and speed orderings (`0 ≤ c_s^2 ≤ c_a^2 ≤ c_f^2`, `c_a^2 ≤ c_B^2`).
   - Thermodynamic closures for ideal gas, general cubic EOS, and Redlich–Kwong EOS, including exact partial derivatives and thermodynamic sound-speed consistency (with `rkSoundSpeedSq` reproducing `main.tex:517–533` verbatim using parameter `c_v` rather than `(∂e/∂T)_{v_sp}`).
   - Three-way Fambri flux-vector splitting `F_1D = F^c + F^p + F^B` in both primitive and conserved variables, exact Fréchet derivatives (`HasFDerivAt`), characteristic polynomials and spectra of `J^c`, `J^p`, `J^B`, exact kernel nullities (with the §2.3 defectivity-label and non-ideal pressure-wave-speed repairs documented in [Formalization Notes](#formalization-notes)), and the complete 8-eigenvalue 1D ideal MHD spectrum `{0, u, u ± c_a, u ± c_f, u ± c_s}`.
2. **Semi-Implicit IMEX Scheme, Stabilisation, and Steps 1–7 (`§3.1–§3.4`, `§3.7–§3.8`)**:
   - Advective explicit update with projected Rusanov flux, minmod MUSCL edge reconstruction, and purely velocity-based CFL time step.
   - Algebraic elimination of the semi-implicit magnetic sub-system (`equ:discreteofB` → `equ:mag-sub`, repairing three typographical sign/time-level discrepancies noted in [Formalization Notes](#formalization-notes)), semi-discrete pressure wave derivation (`eq:energy_discrete`, `equ:finalrhou` → `eq:wave`), and exact flux-form energy balance of the two-stage pressure solve.
   - Balsara MHD shock flattener, shock-activated viscosity `κ̃`, conservative discrete Laplacian on periodic and reflective 2D Cartesian grids, and the fully discrete Steps 1–7 update equations.
   - Second-order LSDIRK2 IMEX Runge–Kutta tableau: DIRK–explicit coupling, node consistency, stiff accuracy of the implicit tableau, algebraic order-2 IMEX conditions, and stage readout identity.
3. **Conservative Pressure Positivity & Nested Newton Solver (`§3.4–§3.5`)**:
   - Continuous steep-slope internal-energy modification `vMod` (`V_mod`), strong monotonicity, branch derivatives, and integral representation.
   - Pressure coupling matrix `T` (Lemma 1, `lem:pos_T`): equivalence to `-discreteLaplacian`, symmetry, Z-matrix and M-matrix structure, zero row and column sums, diagonal positivity, quadratic form, and positive semidefiniteness.
   - Well-posedness (Proposition 1, `prop:pos_wellposed`): unique solvability for general strongly monotone continuous EOS via Browder–Minty and via strict minimization of the strongly convex primitive variational potential.
   - Global positivity bound (Theorem 1, `thm:pos_global`, including an asymptotic-limit counterexample and sharp `liminf ≥ p_ε` / floored-regime repairs documented in [Formalization Notes](#formalization-notes)), prior slope selection for strict positivity (Corollary 1, `cor:pos_strict`), exact global discrete energy conservation under periodic and impermeable reflective walls (Theorem 2, `thm:conservation`), and strictly positive energy injection under a-posteriori clipping (Proposition 2, `prop:pos_clip`).
   - Nested Newton iteration (Proposition 3, `prop:pos_newton`): M-matrix/PosDef invertibility of every generalized Clarke-selection Jacobian, single-branch one-step exactness, Brugnano–Casulli finite termination in at most `|ι| + 2` steps for piecewise-linear `V_mod` (concave and convex regimes, and ideal gas), and local Qi–Sun semismooth Q-superlinear convergence for general `C¹` EOS (including at degenerate kink roots `p* = p_ε`), accompanied by non-vacuity witnesses for both ideal-gas and nonlinear Redlich–Kwong closures.
4. **Constrained Transport Divergence-Free Projections & Analytic Vortex (`§3.6`, `§4.1`, `§4.3`)**:
   - Staggered CT: flux-consistent electric-field duality, Gardiner–Stone corner electric field, discrete Faraday induction update, exact face-based divergence preservation, cell-centered averaging recovery, and Tóth cell-centered divergence preservation.
   - Unstaggered CT: wave-propagation potential transport, limited upwind fluctuations, gauge-shift equivariance, discrete curl recovery, and exact wide-stencil divergence-free identity.
   - Analytic smooth MHD vortex equilibrium (`eq:vortex_vel`–`eq:vortex_dp`) and stationary vortex initial condition (`eq:vortex_ic`), verifying `∇ × (δA_z e_z) = δB`, `∇ · δB = 0`, and the radial force-balance ODE.

**Empirical numerical tests (`§4.1`–`§4.10`):** Computational convergence tables (`tab:vortex_mach`, `tab:vortex_eoc`) and PDE simulation figures/benchmarks (1D Riemann shock tubes, rotor, Orszag–Tang vortex, blast wave, field loop advection, Kelvin–Helmholtz instability, shock–cloud interaction, and MHD jets) in Section 4 are empirical numerical experiments rather than mathematical theorems; the formalization verifies their analytical equilibrium inputs (`SmoothVortex.lean`) and the discrete structural/positivity/conservation theorems realized by the scheme.

## Module Map

| Module | Paper Sections / Labels | Key Formalized Contents |
| :--- | :--- | :--- |
| [Papers/arxiv_2608_15837.lean](Papers/arxiv_2608_15837/) | Umbrella export | Re-exports all 13 modules in `Papers.arxiv_2608_15837` |
| [Defs.lean](Papers/arxiv_2608_15837/Defs.lean) | `§2` (`equ:defofU`), `§3` | `MHDPrim`, `MHDConserved`, conversions, `Grid2D`, periodic/reflective shifts |
| [EOSAndWaves.lean](Papers/arxiv_2608_15837/EOSAndWaves.lean) | `§2`, `§2.1–§2.2` | Wave speed identities & inequalities; Ideal Gas, Cubic, and Redlich–Kwong EOS |
| [FluxSplitting.lean](Papers/arxiv_2608_15837/FluxSplitting.lean) | `§2.3` (`equ:1DMHD`, `equ:3_split`) | `flux1D`, Fambri splitting, conserved fluxes, `8×8` Jacobians `J^c, J^p, J^B` |
| [FluxDerivatives.lean](Papers/arxiv_2608_15837/FluxDerivatives.lean) | `§2.3` | Exact `HasFDerivAt` proofs linking conserved fluxes to `J^c, J^p, J^B, J` |
| [SubsystemSpectra.lean](Papers/arxiv_2608_15837/SubsystemSpectra.lean) | `§2.3` (`equ:advective/pressure/magnective`) | Characteristic polynomials, spectra, exact kernel nullities, `§2.3` repair |
| [Full1DSpectrum.lean](Papers/arxiv_2608_15837/Full1DSpectrum.lean) | `§2` (`equ:1DMHD`) | Similarity reduction & 8-eigenvalue factorization `charpoly_jacobian1D` |
| [SmoothVortex.lean](Papers/arxiv_2608_15837/SmoothVortex.lean) | `§4.1`, `§4.3` | Smooth vortex vector potential, divergence-free field, radial equilibrium ODE |
| [SchemeDefs.lean](Papers/arxiv_2608_15837/SchemeDefs.lean) | `§3.1`, `§3.3–§3.4`, `§3.7` | Rusanov flux, minmod MUSCL, Balsara flattener, `discreteLaplacian`, `vMod`, `lsdirk2Tableau` |
| [PressureWellPosedness.lean](Papers/arxiv_2608_15837/PressureWellPosedness.lean) | `§3.5` (Lemma 1, Proposition 1) | Coupling matrix `T`, M-matrix/PosDef shift, Browder–Minty & variational uniqueness |
| [ConstrainedTransport.lean](Papers/arxiv_2608_15837/ConstrainedTransport.lean) | `§3.6` (`chp:divfree_CT`) | Staggered Gardiner–Stone/Faraday/Tóth CT & unstaggered potential/curl CT |
| [SemiImplicitSteps.lean](Papers/arxiv_2608_15837/SemiImplicitSteps.lean) | `§3.2`, `§3.8` (`equ:mag-sub`, `eq:wave`) | Magnetic substitution (+ `§3.2` counterexamples/repair), pressure wave eq, Steps 1–7 |
| [PositivityAndConservation.lean](Papers/arxiv_2608_15837/PositivityAndConservation.lean) | `§3.5` (Theorem 1, Corollary 1, Theorem 2, Proposition 2) | Global/strict positivity (+ `§3.5` limit counterexample/repairs), conservation, clipping, RK witnesses |
| [NestedNewton.lean](Papers/arxiv_2608_15837/NestedNewton.lean) | `§3.5` (Proposition 3) | Clarke M-matrix/PosDef Jacobians, 1-step exactness, Brugnano–Casulli, Qi–Sun convergence |

## Upstream Dependencies

- **Mathlib**: real analysis, multivariable calculus (`HasFDerivAt`, mean value theorems), matrices/determinants/characteristic polynomials (`PosDef`, `Matrix.charpoly`), `EuclideanSpace ℝ ι`, finite sums/extrema, and filters/topology.
- **PaperLib**:
  - `PaperLib.LinearAlgebra.Matrix.MMatrix` and `PaperLib.LinearAlgebra.Matrix.InverseMMatrix` (Z-matrix, M-matrix, nonsingular M-matrix inverse nonnegativity).
  - `PaperLib.Optimization.MonotoneOperator.BrowderMinty` and `PaperLib.Optimization.FirstOrder.ConvexGradient` (monotone-operator coercivity & strongly convex gradient optimality).
  - `PaperLib.Optimization.SemismoothRoot.Basic` and `PaperLib.Optimization.FirstOrder.SemismoothCalculus` (Qi–Sun semismooth Newton Q-superlinear convergence).
  - `PaperLib.NumericalAnalysis.TimeIntegration.DIRKTableaus`, `PaperLib.NumericalAnalysis.TimeIntegration.OperatorSplitting`, and `PaperLib.NumericalAnalysis.FiniteVolume.SlopeLimiter` (LSDIRK2 order-2 IMEX conditions, Rusanov flux, minmod MUSCL limiter).

## Verification

Run the following scoped commands from the repository root:

```bash
lake build
lake exe runLinter --no-build
lake exe module-system Papers.arxiv_2608_15837
lake exe axioms --module Papers.arxiv_2608_15837
```

## Formalization Notes

All notes below refer to compiled text in `main.tex` (`arXiv:2608.15837v1`, submitted 2026-08-16). Each discrepancy is accompanied by a `sorry`-free Lean 4 verification and/or counterexample together with a sharp repair in `namespace Papers.arxiv_2608_15837` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

---

### 1. §2.3 Sub-System Eigenvalues and Eigenvector Deficiencies (`main.tex:625–626, 641, 663–664`)

- **Source statements (`equ:advective sub-system`, `equ:pressure sub-system`, `equ:magnective sub-system`)**:
  1. At `main.tex:625–626`, after listing the eigenvalues $\lambda^c_{1,2,3,4}=0$ and $\lambda^c_{5,6,7,8}=u$ of the advective Jacobian $J^c$, the text states: *"Thus, the sub-system is weakly hyperbolic, since one eigenvector associated with $\lambda^c = 0$ is missing."*
  2. At `main.tex:641`, after listing $\lambda^p_{1,\dots,6} = 0$, the text prints $\lambda^p_{7,8} = \frac{1}{2}\bigl(u \pm \sqrt{u^2 + 4a^2}\bigr)$ in terms of the adiabatic sound speed $a$.
  3. At `main.tex:663–664`, after listing the eigenvalues $\lambda^{\mathbf{B}}_{1,2,3,4}=0$, $\lambda^{\mathbf{B}}_{5,6}=\frac{1}{2}(u\pm\sqrt{u^2+4c_a^2})$, and $\lambda^{\mathbf{B}}_{7,8}=\frac{1}{2}(u\pm\sqrt{u^2+4c_{\mathbf{B}}^2})$ of the magnetic Jacobian $J^{\mathbf{B}}$, the text states: *"Similarly, associated with the eigenvalue $\lambda^{\mathbf{B}}=0$ there are two eigenvectors missing, so the magnetic sub-system is weakly hyperbolic."*
- **Discrepancies**:
  1. For $u \neq 0$, the zero eigenvalue $\lambda^c = 0$ of $J^c$ has both algebraic multiplicity $4$ and geometric multiplicity $4$, so no eigenvector is missing at $\lambda^c = 0$. The defect occurs instead at $\lambda^c = u$, which has algebraic multiplicity $4$ and geometric multiplicity $3$. (When $u = 0$, $\lambda^c = 0 = u$ has algebraic multiplicity $8$ and geometric multiplicity $7$, again missing $1$ eigenvector.)
  2. For a generic EOS $p(\rho, e)$, the characteristic polynomial of $J^p$ gives $\lambda^p_{7,8} = \frac{1}{2}\bigl(u \pm \sqrt{u^2 + 4 c_p^2}\bigr)$ with $c_p^2 = \frac{1}{\rho}(e + p/\rho)\frac{\partial p}{\partial e}$, whereas $a^2 = \frac{\partial p}{\partial \rho} + \frac{p}{\rho^2}\frac{\partial p}{\partial e}$. While $c_p^2 = a^2 = \gamma p / \rho$ holds identically for an ideal gas, $c_p^2 \neq a^2$ for general non-ideal equations of state (for example $p(\rho, e) = \rho^2 + e$ at $\rho = 1, e = 1$, where $c_p^2 = 3 \neq 4 = a^2$).
  3. For $\rho \neq 0$ and $B_x \neq 0$, $\lambda^{\mathbf{B}} = 0$ has algebraic multiplicity $4$ and geometric multiplicity $3$, so only $1$ eigenvector is missing at $\lambda^{\mathbf{B}} = 0$ (not $2$). Similarly, when $\rho \neq 0$, $B_x = 0$, $u \neq 0$, and $(B_y, B_z) \neq (0, 0)$, the eigenvalue $0$ has algebraic multiplicity $5$ and geometric multiplicity $4$, again missing $1$ eigenvector.
- **Lean verification and repair (`SubsystemSpectra.lean`)**:
  - `Papers.arxiv_2608_15837.charpoly_jacobianAdvective`: proves `(jacobianAdvective u v w).charpoly = X ^ 4 * (X - C u) ^ 4`.
  - `Papers.arxiv_2608_15837.finrank_ker_jacobianAdvective`: proves `Module.finrank ℝ (LinearMap.ker (jacobianAdvective u v w).mulVecLin) = 4` for `u ≠ 0` (contradicting a missing eigenvector at `λ^c = 0`), plus the explicit witness `advectiveSub_eigenspace_at_zero_counterexample`.
  - `Papers.arxiv_2608_15837.finrank_ker_jacobianAdvective_sub_u`: proves `Module.finrank ℝ (LinearMap.ker (jacobianAdvective u v w - u • 1).mulVecLin) = 3` for `u ≠ 0` (the true defective eigenspace `λ^c = u`), plus `finrank_ker_jacobianAdvective_zero` for `u = 0` (`finrank = 7`).
  - `Papers.arxiv_2608_15837.charpoly_jacobianPressure`, `isRoot_charpoly_jacobianPressure_iff`, `idealPressure_waveSpeedSq`, and `pressureSub_soundSpeed_nonIdeal_counterexample`: establish the exact generic EOS pressure-wave speed `(e + p/ρ) * dp_de / ρ`, prove ideal-gas equivalence with `soundSpeedSq`, and refute the literal non-ideal `λ^p_{7,8}` formula on $p(\rho,e) = \rho^2 + e$.
  - `Papers.arxiv_2608_15837.charpoly_jacobianMagnetic`: proves `(jacobianMagnetic ρ u v w Bx By Bz).charpoly = X ^ 4 * (X ^ 2 - C u * X - C (c_a^2)) * (X ^ 2 - C u * X - C (c_B^2))`.
  - `Papers.arxiv_2608_15837.finrank_ker_jacobianMagnetic_of_Bx_ne_zero`: proves `Module.finrank ℝ (LinearMap.ker (jacobianMagnetic ρ u v w Bx By Bz).mulVecLin) = 3` for `ρ ≠ 0`, `Bx ≠ 0` (`4 - 3 = 1` missing eigenvector, not `2`), witnessed by `magneticSub_eigenspace_at_zero_counterexample`.
  - `Papers.arxiv_2608_15837.finrank_ker_jacobianMagnetic_of_Bx_eq_zero`: proves `finrank = 4` vs algebraic multiplicity `5` when `ρ ≠ 0`, `Bx = 0`, `u ≠ 0`, `By ≠ 0 ∨ Bz ≠ 0` (again `1` missing eigenvector).

---

### 2. §3.2 Sign and Time-Level Discrepancies in `equ:mag-sub` (`main.tex:1194, 1197–1199`)

- **Source statement (`equ:discreteofB` → `equ:mag-sub`, lines 1159–1202)**: Formal substitution of the semi-implicit momentum updates (`main.tex:1161–1163`) into the magnetic induction equations (`main.tex:1164–1166`) is written out componentwise in `equ:mag-sub` (`main.tex:1192–1200`).
- **Discrepancies**: Comparing the expanded system in `equ:mag-sub` directly against `equ:discreteofB` reveals three typographical errors in the printed expansion:
  1. **Line 1194 ($B_y^{n+1}$ equation, first inner bracket)**: prints $\partial_y(B_x^n B_y^{n+1})$ instead of $\partial_y(B_x^{n+1} B_y^n)$ (matching the $(\rho u)^{n+1}$ update's $-\Delta t\,\partial_y(-B_y^n B_x^{n+1})$ term).
  2. **Lines 1197 and 1199 ($B_z^{n+1}$ equation, second inner bracket of both the $x$- and $y$-outer derivatives)**: prints an extra minus sign $-\partial_x(-B_x^n B_z^{n+1})$ inside the $(\rho w)^{n+1}$ substitution, whereas $(\rho w)^{n+1} = (\rho w)^* - \Delta t\,\partial_x(-B_x^n B_z^{n+1}) - \Delta t\,\partial_y(-B_y^n B_z^{n+1})$ yields a minus sign before the whole $(\rho w)^{n+1}$ contribution: $-\frac{B_x^n}{\rho^{n+1}}(\rho w)^{n+1} = -\frac{B_x^n}{\rho^{n+1}}(\rho w)^* - \Delta t\frac{B_x^n}{\rho^{n+1}}(-\partial_x(B_x^n B_z^{n+1}) - \partial_y(B_y^n B_z^{n+1}))$.
  3. **Line 1198 ($B_z^{n+1}$ equation, first inner bracket of the $y$-outer derivative)**: prints $-\partial_x(B_x^n B_y^{n+1})$ instead of $+\partial_x(B_x^n B_y^{n+1})$.
- **Lean counterexamples and repairs (`SemiImplicitSteps.lean`)**:
  - **Counterexamples**: On concrete positive-pressure (`0 < p0`) polynomial fields over $\mathbb{R} \times \mathbb{R}$ satisfying `MagneticMomentumCoupling fwdDiffX fwdDiffY 1 1 ...` (`equ:discreteofB`):
    - `Papers.arxiv_2608_15837.equ_mag_sub_line1194_counterexample` proves `By1 ≠ litBy` for the literal line-1194–1195 formula.
    - `Papers.arxiv_2608_15837.equ_mag_sub_sign_counterexample` (isolating lines 1197/1199 with `By1 = 0`) and `Papers.arxiv_2608_15837.equ_mag_sub_line1198_counterexample` (with active `By1` and `Bz1`) both refute the exact simultaneous literal lines-1196–1199 `B_z^{n+1}` RHS (`Bz1 ≠ litBz`).
  - **Exact repaired derivation**: For any commutative `ℝ`-algebra `A` and any linear difference operators `Dx Dy : A →ₗ[ℝ] A`, `Papers.arxiv_2608_15837.magneticSub_Bx_eq`, `magneticSub_By_eq`, and `magneticSub_Bz_eq` derive the exact repaired `equ:mag-sub` equations from `MagneticMomentumCoupling`.

---

### 3. §3.5 High-Slope Limit `min_i p_i → p_ε` Without a Flooring Hypothesis (Theorem 1, `thm:pos_global`, `main.tex:1704–1705, 1731`)

- **Source statement (Theorem 1, `thm:pos_global`, lines 1695–1732)**: Theorem 1 proves the global discrete lower bound
  $$\min_i p_i \ge p_\varepsilon - \frac{|b_{\min} - V(p_\varepsilon)|}{M},$$
  and concludes both in the theorem statement (`main.tex:1705`) and at the end of the proof (`main.tex:1731`): *"In particular $\min_i p_i \to p_\varepsilon$ as $M \to \infty$."*
- **Discrepancy**: The lower bound holds unconditionally, but the limit $\min_i p_i(M) \to p_\varepsilon$ as $M \to \infty$ fails whenever the unmodified physical system already admits a solution strictly above the floor ($\min_i p_i > p_\varepsilon$). In that regime, $V_{\mathrm{mod}}(p_i) = V(p_i)$ independently of $M$, so the unique solution is constant in $M$ and stays strictly above $p_\varepsilon$. (For example, on a $2\times 2$ periodic ideal-gas grid with $\gamma = 5/3$, $p_\varepsilon = 1$, and $b \equiv 3$, the unique solution for every $M > 0$ is $p \equiv 2$, so $\min_i p_i(M) = 2 \not\to 1 = p_\varepsilon$.)
- **Lean counterexample and sharp repairs (`PositivityAndConservation.lean`)**:
  - **Counterexample**: `Papers.arxiv_2608_15837.exists_unmodified_pressure_not_tendsto_pEps` constructs the `2×2` periodic ideal-gas pressure system above, proves uniqueness of `p M ≡ 2` for every `M > 0`, and proves `¬ Filter.Tendsto (fun M ↦ Finset.univ.inf' ... (p M)) Filter.atTop (𝓝 pEps)`.
  - **Unconditional sharp bound & asymptotic lower bound**: `Papers.arxiv_2608_15837.pressure_global_min_bound_sharp` and `pressure_global_min_bound` prove the lower bound; `Papers.arxiv_2608_15837.pressure_min_eventually_ge_sub` proves the unconditional sharp asymptotic conclusion `∀ ε > 0, ∀ᶠ M in Filter.atTop, pEps - ε ≤ min_i p_i(M)` (i.e. $\liminf_{M\to\infty} \min_i p_i(M) \ge p_\varepsilon$).
  - **Conditional / data-driven limit repairs**: `Papers.arxiv_2608_15837.pressure_min_tendsto_pEps_of_eventually_floored` proves `min_i p_i(M) → pEps` whenever the solution eventually reaches or drops below the floor (`∀ᶠ M, min_i p_i(M) ≤ pEps`), and `pressure_min_lt_pEps_of_sum_lt` together with `pressure_min_tendsto_pEps_of_sum_lt` prove `min_i p_i < pEps` and `min_i p_i(M) → pEps` from the data-level energy-deficit condition $\sum_i b_i < \sum_i V_i(p_\varepsilon)$ (when $T$ has zero column sums and each $V_i$ is nondecreasing on $[p_\varepsilon, \infty)$).
