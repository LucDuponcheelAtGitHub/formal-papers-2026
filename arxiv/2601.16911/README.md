# Cell-Vertex WENO Schemes with Shock-Capturing Quadrature (`arXiv:2601.16911v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

All items below refer to the compiled source `cell_vertex_weno_arxiv.tex` of Joshua Vedral and Dmitri Kuzmin, *Cell-vertex WENO schemes with shock-capturing quadrature for high-order finite element discretizations of hyperbolic problems* (`arXiv:2601.16911v1`).

### 1. Solid-Body Rotation Period with Unscaled Velocity Field (Section 5.1)

- **Source location**: `cell_vertex_weno_arxiv.tex`, Section 5.1, line 454.
- **Note**: The preprint states the linear advection equation on $\Omega = (0, 1)^2$ with velocity field $\mathbf{v}(x, y) = (0.5 - y, x - 0.5)^\top$ and asserts that *"the exact solution is periodic in time, it coincides with the initial condition after each full revolution $t \in \mathbb{N}$, and we stop computations at the final time $t = 1$."* With unscaled angular velocity $1$, a full revolution takes time $2\pi$ rather than $1$, so $u(\cdot, 1) \ne u_0$ in general (e.g. a $2\pi$ factor in $\mathbf{v}$, as in LeVeque's standard formulation $\mathbf{v}_{2\pi}(x, y) = 2\pi(0.5 - y, x - 0.5)^\top$, is required for period $1$).
- **Formal counterexample**: `Papers.arxiv_2601_16911.sbr_unscaled_not_periodic_at_one` ([Benchmarks.lean](Papers/arxiv_2601_16911/Benchmarks.lean)) constructs a $C^\infty$ compactly supported initial profile `sbrCounterexampleInit` supported inside $B((0.5, 0.5), 2/5) \subset (0, 1)^2$, proves that its exact flow solution vanishes on $\partial \Omega$ for all time and satisfies `IsClassicalLinearAdvectionSol` for `sbrVelocity`, and proves $u(\mathbf{x}, 1) = 0 \ne 1 = u_0(\mathbf{x})$ at $\mathbf{x} = (0.7, 0.5)$.
- **Amended theorems**: `Papers.arxiv_2601_16911.sbrExactSol_unscaled_periodic_two_pi_nat` proves $u(\mathbf{x}, 2\pi n) = u_0(\mathbf{x})$ for the unscaled field `sbrVelocity`, and `Papers.arxiv_2601_16911.sbrExactSol_twoPi_periodic_nat` proves $u(\mathbf{x}, n) = u_0(\mathbf{x})$ for all $n \in \mathbb{N}$ under `sbrVelocityTwoPi`.

### 2. Linear Finite Element ($p = 1$) Formula for Preliminary Quadrature Weights (Section 4, Remark 6)

- **Source location**: `cell_vertex_weno_arxiv.tex`, Section 4, Remark 6, line 417.
- **Note**: Remark 6 states that for linear finite elements ($p = 1$), *"the preliminary weights (34) are all equal to $\tilde{\alpha}_q = 1/|K_e|$ and the WENO weights (33) are all equal to unity."* The second conclusion ($\alpha_q = 1$, no redistribution for $p = 1$) is true because $\tilde{\alpha}_q$ is independent of $q$, provided $\nabla u_h \ne \mathbf{0}$. However, by Eq. (14) and Eqs. (25) and (34), for $p = 1$ with non-constant affine $u_h(\mathbf{x}) = c_0 + \langle \mathbf{g}, \mathbf{x} \rangle$ ($\mathbf{g} \ne \mathbf{0}$), $\|u_h\|_{\mathbf{x}_q} = h_e \|\mathbf{g}\|$ and $\|u_h\|_e = h_e^{1 - d/2} |K_e|^{1/2} \|\mathbf{g}\|$, so the exact value is $\tilde{\alpha}_q = h_e^{d/2} / |K_e|^{1/2} = (|K_e|/h_e^d)^{-1/2}$, which equals $1/|K_e|$ if and only if $h_e^d |K_e| = 1$. (Remark 6 line 424 also refers to $\|u_h\|_e / |K_e|$ in prose when comparing $\|u_h\|_{\mathbf{x}_q}$ to the element norm.)
- **Formal counterexample**: `Papers.arxiv_2601_16911.scQuadPrelimWeight_one_halfInterval_erratum_witness` ([ShockCapturingQuadrature.lean](Papers/arxiv_2601_16911/ShockCapturingQuadrature.lean)) proves on the 1D element $K_e = [0, 1/2] \subset \mathbb{R}^1$ ($d = 1$, $h_e = 1/2$, $|K_e| = 1/2$) with $u_h(x) = x$ that $\tilde{\alpha}_q = 1 \ne 2 = 1/|K_e|$.
- **Amended theorems**: `Papers.arxiv_2601_16911.scQuadPrelimWeight_one_affine` establishes the exact $p = 1$ identity $\tilde{\alpha}_q = (|K_e| / h_e^d)^{-1/2}$, `Papers.arxiv_2601_16911.one_div_sqrt_vol_div_pow_eq_inv_vol_iff` characterizes exact agreement with $1/|K_e|$ as $h_e^d |K_e| = 1$, and `Papers.arxiv_2601_16911.scQuadScalingFactor_one_affine_eq_one` proves that $\alpha_q = 1$ holds unconditionally whenever $\nabla u_h \ne \mathbf{0}$ and $\sum_r \omega_r f_r \ne 0$.

### 3. Blending Parameter Value Recovering Low-Order Artificial Diffusion (Section 5.2 vs Section 2.2)

- **Source location**: `cell_vertex_weno_arxiv.tex`, Section 5.2, line 607 (compared against Eq. (9) at line 169 and Section 2.2 at line 195).
- **Note**: Section 5.2 states that *"the uniform choice $\gamma_e = 1$ in (9), which corresponds to a low-order Lax-Friedrichs-type scheme, yields satisfactory results."* However, by Eq. (9), $s_h^e(u_h, v_h) = \gamma_e s_h^{e,H}(u_h, v_h) + (1 - \gamma_e) s_h^{e,L}(u_h, v_h)$, and as correctly stated at line 195, the low-order Lax–Friedrichs-type operator $s_h^{e,L}$ is recovered at $\gamma_e = 0$, whereas $\gamma_e = 1$ gives the high-order antidiffusive operator $s_h^{e,H}$.
- **Formal counterexample**: `Papers.arxiv_2601_16911.blendedStabElem_one_ne_lowOrderStabElem_witness` and `Papers.arxiv_2601_16911.blendedStabElem_one_ne_lowOrderStabElem_id_witness` ([StabilizedGalerkin.lean](Papers/arxiv_2601_16911/StabilizedGalerkin.lean)) prove for $d \ge 1$, $\nu_e > 0$, $u(\mathbf{x}) = x_0$ on $K_e = [0, 1]^d$, and any projection $P_h$ reproducing the constant gradient $\mathbf{e}_0$ on $K_e$ that $s_h^e(u, u) = 0 \ne \nu_e = s_h^{e,L}(u, u)$ when $\gamma_e = 1$.
- **Amended theorems**: `Papers.arxiv_2601_16911.blendedStabElem_zero_gamma` and `Papers.arxiv_2601_16911.blendedStabElem_one_gamma` ([Foundations.lean](Papers/arxiv_2601_16911/Foundations.lean)) establish $s_h^e(\gamma_e = 0) = s_h^{e,L}$ and $s_h^e(\gamma_e = 1) = s_h^{e,H}$ unconditionally.

## Source & Attribution

- **Title**: *Cell-vertex WENO schemes with shock-capturing quadrature for high-order finite element discretizations of hyperbolic problems*
- **Author(s)**: Joshua Vedral, Dmitri Kuzmin
- **Copyright**: Copyright © 2026 Joshua Vedral, Dmitri Kuzmin (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2601.16911 (`arXiv:2601.16911v1`); arXiv math.NA (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This formalization translates the analytical and algebraic theory of Vedral and Kuzmin (`arXiv:2601.16911v1`, `cell_vertex_weno_arxiv.tex`) into Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero additional axioms and zero `sorry`s.

**Formalized scope**:
- **Section 2**: Classical scalar/system hyperbolic conservation-law and linear-advection IVPs, CG/DG broken $\mathbb{P}_p$ and $\mathbb{Q}_p$ finite element spaces ($V_{h,p}^d \supseteq V_{h,p}^c$), nodal basis expansions, semi-discrete Galerkin inner product and convective operator, CG interior flux cancellation, LLF and HLL Riemann solvers, scaled element Sobolev semi-norm $\|v\|_e$, smoothness sensor $\gamma_e \in [0, 1]$, artificial viscosity $\nu_e$, low-/high-order and blended stabilization operators $s_h^{e,L}, s_h^{e,H}, s_h^e$, discrete conservation on constants, DG specialization, global symmetry and positive semi-definiteness of consistent-mass $L^2$-projection high-order stabilization, and the density-sensor hyperbolic system extension.
- **Section 3**: Simplicial/tensor-product stencil dimensions $\binom{d+p_r}{p_r}$ and $(p_r+1)^d$, exact multivariate Taylor representations on $\mathbb{P}_p$ and $\mathbb{Q}_p$, cell-cell HWENO candidates with cell-average and $D^{\mathbf{k}}$ matching, pointwise vertex semi-norm $\|v\|_{\mathbf{x}_i}$, Stage 1 vertex-patch WENO weights and polynomials $u_{h,i}^*, \bar{u}_{h,i}^*$, Stage 2 linear weights $\gamma_l^e$, nonlinear weights $\omega_l^e$, and cell-vertex WENO reconstruction $u_h^{e,\ast}$ (weight positivity for $v_e < 1000$, partition of unity, polynomial closure, exact reproduction, smoothness sensor $\gamma_e = 1$ on coincident/shifted candidates, cell-average preservation, and constant-shift equivariance).
- **Section 4**: DG/CG elementwise dissipation rates $D_e^{\text{DG}}, D_e^{\text{CG}}$, quadrature dissipation $D_e^{\text{orig}}$, preliminary smoothness weights $\tilde{\alpha}_q$, WENO quadrature scaling factors $\alpha_q$, exact dissipation rate preservation $D_e^{\text{scaled}} = D_e^{\text{orig}}$, discrete conservation of scaled DG/CG quadrature stabilization, monotonicity in $\|u_h\|_{\mathbf{x}_q}$, cutoff activation switching ($\gamma_e < 0.9$), exact $p = 1$ affine scaling ($\alpha_q = 1$), and an explicit two-stage quadratic ($p = 2$) end-to-end CV-WENO-SC non-vacuity witness.
- **Section 5**: Analytical problem statements and exact mathematical properties of all benchmark test problems — solid-body rotation zero-divergence flow and exact solution periodicity, 1D inviscid Burgers pre-shock classical solution on $[0, t_c)$ and shock formation at $t_c = 1/(2\pi)$, KPP nonconvex flux and sharp wave-speed bound $\lambda_e = 1$, and polytropic Euler pressure, normal flux, admissibility, and Mach-$10$ double Mach reflection Rankine–Hugoniot / Lax entropy / top-boundary shock relations.

**Out-of-scope numerical experiments**: Empirical C++ / MFEM / GLVis PDE simulations, experimental orders of convergence (EOC) tables, and floating-point solution plots (`Fig. 3`–`Fig. 9`, `Table 1`–`Table 3`) are numerical experiments rather than mathematical theorems and are not reproduced numerically; the mathematical problem formulations and exact analytical properties underlying every benchmark are formalized in `Papers/arxiv_2601_16911/Benchmarks.lean`.

## Module Map

- [Papers/arxiv_2601_16911.lean](Papers/arxiv_2601_16911/) — Root umbrella re-exporting all five paper modules inside `namespace Papers.arxiv_2601_16911`.
- [Papers/arxiv_2601_16911/Foundations.lean](Papers/arxiv_2601_16911/Foundations.lean) — Differential operators on `EuclideanSpace ℝ (Fin d)`, $\mathbb{P}_p$/$\mathbb{Q}_p$ polynomial spaces and Taylor expansions, scaled Sobolev and vertex semi-norms, smoothness sensor, and local stabilization operators.
- [Papers/arxiv_2601_16911/StabilizedGalerkin.lean](Papers/arxiv_2601_16911/StabilizedGalerkin.lean) — DG/CG spaces, nodal expansions, Galerkin convective operator, CG flux cancellation, LLF/HLL Riemann solvers, global stabilization symmetry/PSD, hyperbolic systems, and Section 5.2 $\gamma_e = 1$ formalization note witness.
- [Papers/arxiv_2601_16911/CellVertexWENO.lean](Papers/arxiv_2601_16911/CellVertexWENO.lean) — Cell-cell HWENO candidates, Stage 1 vertex-patch WENO candidates ($u_{h,i}^*, \bar{u}_{h,i}^*$), and Stage 2 cell-vertex WENO reconstruction ($u_h^{e,\ast}$).
- [Papers/arxiv_2601_16911/ShockCapturingQuadrature.lean](Papers/arxiv_2601_16911/ShockCapturingQuadrature.lean) — Dissipation rates $D_e^{\text{DG}}, D_e^{\text{CG}}, D_e^{\text{orig}}, D_e^{\text{scaled}}$, quadrature scaling factors $\tilde{\alpha}_q, \alpha_q$, conservation, monotonicity, cutoff switching, $p = 1$ invariance, Remark 6 formalization note witness, and end-to-end CV-WENO-SC non-vacuity.
- [Papers/arxiv_2601_16911/Benchmarks.lean](Papers/arxiv_2601_16911/Benchmarks.lean) — Hyperbolic conservation-law IVP predicates and analytical properties of the solid-body rotation, 1D Burgers, KPP, and compressible Euler benchmarks.
- `## Formalization Notes` — Formalized statement discrepancies in `arXiv:2601.16911v1` with Lean counterexamples and amended theorems.

## Verification

All modules compile under standard Lean axioms with zero `sorry`s; verified on the submission `HEAD` with `lake build`, `lake exe runLinter --no-build`, `lake exe module-system Papers.arxiv_2601_16911`, and `lake exe axioms --module Papers.arxiv_2601_16911`.
