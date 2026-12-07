# Invading and Receding Travelling Waves of the Fisher–KPP Equation with a Mass-Conserving, Moving Boundary

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Invading and receding travelling waves of the Fisher-KPP equation with a mass-conserving, moving boundary*
- **Author(s)**: Georgia R. Weatherley, Adrianne L. Jenner, Michael C. Dallaston
- **Copyright**: Copyright © 2026 Georgia R. Weatherley, Adrianne L. Jenner, Michael C. Dallaston (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2607.02779 (`arXiv:2607.02779v1`); arXiv math.AP
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` (`## Formalization Notes`) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

---

## Overview & Scope

This directory contains a Lean 4 formalization of the mathematical definitions, analytical results,
asymptotic expansions, coordinate transformations, and linear stability theory in
`arXiv:2607.02779v1` (`manuscript.tex`). All declarations reside in `namespace Papers.arxiv_2607_02779`
and are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

### Mathematical Scope

- **Sections 1 and 2.1–2.2 (PDE model, nondimensionalization, and phase plane)**: Classical
  dimensional and nondimensional free-boundary Fisher–KPP PDEs, the Leibniz mass-conservation law,
  exact nondimensionalization equivalence, autonomous phase-plane reduction, equilibrium
  classification (saddle at $(1, 0)$ and five-regime classification of $(0, 0)$), the invading
  speed barrier $c < 2$, unique normalized travelling-wave profiles for every $c < 2$, the
  strictly decreasing continuous bijection $U^* : (-\infty, 2) \to (0, \infty)$ with
  $\lim_{c \to 2^-} U^*(c) = 0$, $\lim_{c \to -\infty} U^*(c)/(-c) = \sqrt{2}$, $U^*(0) = 1$,
  $(U^*)'(0) = -1$, and explicit analytic envelopes (including $1 - c < U^*(c)$ for $c \neq 0$ and
  $U^*(c) < 1 - c/2$ for $0 < c < 2$).
- **Sections 2.3–2.4 (Perturbation expansions)**: The $c \to -\infty$ expansion through
  $\mathcal{O}(c^{-3})$ ($W_0$–$W_4$), its $\mathcal{O}(c^{-4})$ ODE residual, front-density root
  $U^* = -\sqrt{2} c + \frac{1}{3} + \mathcal{O}(c^{-1})$, and inversion; the $|c| \ll 1$ expansion
  ($W_0$, $W_1$), smoothness and Taylor asymptotics at $U = 1$, front-density root
  $U^* = 1 - c + \frac{1}{6} c^2 + \mathcal{O}(c^3)$, and inversion.
- **Sections 3, 4.2–4.4, 5, and 6 (Linear boundary velocity law $f(U) = \alpha U + \beta$)**:
  Analytic regime boundaries ($\beta = 2$, $\alpha = -1/\sqrt{2}$, $\alpha = -\beta$), uniqueness
  and speed-sign characterization for $\alpha \ge 0$, existence and multi-wave coexistence regimes
  (one receding + one invading, two receding, two invading), concrete parameter regimes from Figs.
  5 and 9, complete travelling-wave bifurcation classification along the steady-state line
  $\alpha = -\beta$ (including branch convergence to $c = 0$, $c \to 2^-$, and $c \to -\infty$),
  and Section 6 stable linear parameterizations for arbitrary $c < 2$ or $u^* > 0$.
- **Section 4.1 (Landau front-fixing transformation and spatial discretization)**: Exact PDE and
  boundary-condition equivalence under $\rho = x / L(t)$, the uniform mesh and central
  finite-difference semidiscrete RHS with ghost-node boundary stencils, quadratic exactness, and
  $\mathcal{O}(h^2)$ truncation error bounds.
- **Section 5 (Linearized stability around $u \equiv 1$ along $\alpha = -\beta$)**: Linearized
  reaction-diffusion PDE with Robin boundary condition $\tilde{u}_x(0, t) + \alpha \tilde{u}(0, t) = 0$,
  generalized Robin Fourier transform and half-line inversion (supported by reusable modules in
  `PaperLib/Analysis/Fourier/`), continuous-spectrum exponential decay for $\alpha \neq 0$,
  orthogonal bound-state mode for $\alpha < 0$, and the linear stability trichotomy across
  $\alpha = -1$ (decay for $-1 < \alpha < 0$, stationary mode at $\alpha = -1$, exponential growth
  for $\alpha < -1$).

### Numerical Simulation Figures

Sections 4.2–4.4 and the first half of Section 5 also present MATLAB (`ode15s`) time-integration
plots of the nonlinear PDE (Figs. 7–10), numerical root-finding approximations of front densities
and wave speeds (Figs. 3, 5, 6), and numerical basin-of-attraction scans. Those empirical PDE
simulations, floating-point approximations, and the global nonlinear stability / fold-curve plots
(which the paper explicitly notes are determined numerically and leaves outside its analytical
scope) are not proved theorems in the preprint; all analytical statements supporting those sections
(existence, multiplicity, regime boundaries, Landau transformation, discretization accuracy, and
linearized stability around $u \equiv 1$) are formalized.

---

## Formalization Notes

Five minor mathematical discrepancies in `arXiv:2607.02779v1` (`manuscript.tex`) were identified
during formalization; each is accompanied by a verified counterexample on the paper's actual
PDE/ODE/boundary-value carrier in `Papers.arxiv_2607_02779` under standard Lean axioms and a
repaired formulation used downstream:

1. **Diffusivity factor $D$ in the dimensional mass-conserving boundary condition** (Section 1,
   Eq. `\label{1.4}`, `manuscript.tex:99`, `arXiv:2607.02779v1`): Eq. `\label{1.4}` writes
   $\frac{\partial u}{\partial x}(L(t), t) = -u(L(t), t)\frac{\mathrm{d}L}{\mathrm{d}t}$ for the
   dimensional equation $u_t = D u_{xx} + \lambda u(1 - u/K)$ (Eq. `\label{Our model dimen}`). By
   the Leibniz rule on $\int_a^{L(t)} u(x, t)\,\mathrm{d}x$, mass conservation requires the
   diffusivity factor $D$ on the left-hand side:
   $D\frac{\partial u}{\partial x}(L(t), t) = -u(L(t), t)\frac{\mathrm{d}L}{\mathrm{d}t}$.
   - **Counterexample**: `Papers.arxiv_2607_02779.unscaledDimBC_fails_nondim`
     (`Papers/arxiv_2607_02779/Basic.lean`), on the exact classical Ablowitz–Zeppetella solution
     with $D = 1/24$, $\lambda = 1$, $K = 1$, and $f \equiv 5/12$.
   - **Repaired formulation**: `HasDimFisherKPPPDE`, `boundaryMassFlux_eq_zero_iff`, and
     `hasDimFisherKPPPDE_iff_nondim`.

2. **Diffusivity factor in the boundary-velocity rescaling** (Section 2.1, `manuscript.tex:107`,
   `arXiv:2607.02779v1`): Under $x \mapsto x\sqrt{\lambda/D}$, $t \mapsto \lambda t$,
   $u \mapsto u/K$, $L(t) \mapsto L(t)\sqrt{\lambda/D}$, the text writes
   $f \mapsto \sqrt{D/\lambda}\,f$. By the chain rule on $\hat{L}(T) = \sqrt{\lambda/D}\,L(T/\lambda)$,
   $\frac{\mathrm{d}\hat{L}}{\mathrm{d}T} = \frac{1}{\sqrt{D\lambda}}\,f(u(L(t), t))$, so the
   consistent rescaling is $\hat{f}(U) = f(KU) / \sqrt{D\lambda}$.
   - **Counterexamples**: `Papers.arxiv_2607_02779.paperVelocityRescaling_fails_nondim_witness`
     and `Papers.arxiv_2607_02779.paperVelocityRescaling_fails_nondim`
     (`Papers/arxiv_2607_02779/Basic.lean`).
   - **Repaired formulation**: `nondimF` and `hasDimFisherKPPPDE_iff_nondim`.

3. **Sign typo for $\alpha$ in Section 4.3 prose** (Section 4.3, `manuscript.tex:352`,
   `arXiv:2607.02779v1`; cf. Fig. 8 caption, `manuscript.tex:348`): Referring to Fig. 8(a,b), the
   prose states "where $\alpha = 2$ and $\beta = 1.6$" while describing coexistence of two invading
   travelling waves, whereas the caption of Fig. 8(a,b) gives the intended parameters
   $\alpha = -2$, $\beta = 1.6$. Because $U^*(c)$ is strictly decreasing on $(-\infty, 2)$, any
   pair with $\alpha \ge 0$ and $\beta < 2$ admits a unique travelling-wave speed.
   - **Counterexample**: `Papers.arxiv_2607_02779.sec43_alpha_two_beta_one_point_six_unique_tw`
     (`Papers/arxiv_2607_02779/LinearVelocity.lean`).
   - **Repaired formulation**: $(\alpha, \beta) = (-2, 1.6)$ (matching the Fig. 8 caption), with
     general coexistence of two invading travelling waves proved in
     `exists_two_invading_tw_of_mem_Ioo`.

4. **Pointwise exponential bound $e^{-t}\tilde{u}(x, 0)$ for the linearized Robin solution**
   (Section 5, `manuscript.tex:408`, `arXiv:2607.02779v1`): For $\alpha > 0$, the manuscript states
   that the continuous-spectrum solution $\tilde{u}(x, t)$ "will decay as it is bounded by
   $e^{-t}\tilde{u}(x, 0)$." Because diffusion redistributes mass across $(-\infty, 0]$, a
   pointwise inequality $\tilde{u}(x, t) \le e^{-t}\tilde{u}(x, 0)$ fails in general (for instance,
   at $x = 0$ when $u_0(x) = x^2 e^x \ge 0$ vanishes at $0$).
   - **Counterexample**: `Papers.arxiv_2607_02779.pointwiseExpBound_fails_witness`
     (`Papers/arxiv_2607_02779/LinearStability.lean`), with $\alpha = 1$ and $u_0(x) = x^2 e^x$.
   - **Repaired formulation**: Uniform-in-space exponential decay $|\tilde{u}(x, t)| \le M e^{-t}$
     (`abs_robinContSol_le_exp_neg_of_spectralIntegrable`, `abs_robinContSol_le_exp_neg_of_ge`,
     and `tendsto_robinContSol_atTop`).

5. **Sign of the bound-state projection coefficient for $\alpha < 0$** (Section 5,
   `manuscript.tex:420`, `arXiv:2607.02779v1`): In Eq. `\label{SS final eq}` for $\alpha < 0$, the
   projection coefficient is written as $C = 2\alpha \int_{-\infty}^0 e^{-\alpha x}\tilde{u}(x, 0)\,\mathrm{d}x$.
   Since $\int_{-\infty}^0 e^{-2\alpha x}\,\mathrm{d}x = -1/(2\alpha) > 0$, the $L^2$-orthogonal
   projection coefficient carries a minus sign:
   $C = -2\alpha \int_{-\infty}^0 e^{-\alpha x}\tilde{u}(x, 0)\,\mathrm{d}x$.
   - **Counterexample**: `Papers.arxiv_2607_02779.paperBoundCoeff_sign_fails_witness`
     (`Papers/arxiv_2607_02779/LinearStability.lean`), evaluating the unnegated formula on the
     bound state $u_0(x) = e^{-\alpha x}$ for any $\alpha < 0$.
   - **Repaired formulation**: `Fourier.robinBoundCoeff`, verified in `robinGeneralSol_zero_eq` and
     `Fourier.robinSpectralExpansion_of_neg`.

---

## Module Map

Root re-export: [`Papers/arxiv_2607_02779.lean`](Papers/arxiv_2607_02779/)

| Module | Paper Section(s) | Main Contents |
| --- | --- | --- |
| [`Basic.lean`](Papers/arxiv_2607_02779/Basic.lean) | Sec. 1, Sec. 2.1–2.2, Table 1 | Dimensional/nondimensional PDEs, mass conservation, nondimensionalization equivalence & scaling counterexample witnesses, travelling-wave reduction, Fisher–KPP bridges, Table 1 BCs |
| [`Equilibria.lean`](Papers/arxiv_2607_02779/Equilibria.lean) | Sec. 2.2 | Equilibria $(0, 0)$ and $(1, 0)$, Jacobian linearization, saddle instability, five-regime classification of $(0, 0)$, $c = 0$ Hamiltonian |
| [`PhasePlane.lean`](Papers/arxiv_2607_02779/PhasePlane.lean) | Sec. 2.2 | Normalized profiles, speed barrier $c < 2$, $c = 0$ steady-state classification, monotonicity, cutoff ODE systems |
| [`TravellingWaveExistence.lean`](Papers/arxiv_2607_02779/TravellingWaveExistence.lean) | Sec. 2.2 | Existence & uniqueness of normalized profiles for $c < 2$, `frontDensity`, explicit analytic upper/lower bounds |
| [`WaveSpeedCurve.lean`](Papers/arxiv_2607_02779/WaveSpeedCurve.lean) | Sec. 2.2, 3, 6 | Strict antitonicity, continuity, limits as $c \to 2^-$ and $c \to -\infty$, bijection `bijOn_frontDensity`, tangent line $1 - c < U^*(c)$, $(U^*)'(0) = -1$ |
| [`NegSpeedPerturbation.lean`](Papers/arxiv_2607_02779/NegSpeedPerturbation.lean) | Sec. 2.3 | $c \to -\infty$ perturbation hierarchy $W_0$–$W_4$, $\mathcal{O}(c^{-4})$ ODE residual, front-density root & inversion |
| [`SmallSpeedPerturbation.lean`](Papers/arxiv_2607_02779/SmallSpeedPerturbation.lean) | Sec. 2.4 | $|c| \ll 1$ perturbation expansion $W_0, W_1$, Taylor expansions at $U = 1$, front-density root & inversion |
| [`LinearVelocity.lean`](Papers/arxiv_2607_02779/LinearVelocity.lean) | Sec. 3, 4.2–4.4, 5, 6 | Linear velocity law $f(U) = \alpha U + \beta$, sharp invading bound $U^*(c) < 1 - c/2$, single/multi-wave regimes, Fig. 5 & 9 cases, Sec. 4.3 typo witness, $\alpha = -\beta$ bifurcation, Sec. 6 parameterization |
| [`LandauTransform.lean`](Papers/arxiv_2607_02779/LandauTransform.lean) | Sec. 4.1 | Landau front-fixing coordinate transform $\rho = x / L(t)$, BC equivalences, central FD scheme, quadratic exactness, $\mathcal{O}(h^2)$ bounds |
| [`LinearStability.lean`](Papers/arxiv_2607_02779/LinearStability.lean) | Sec. 5 | Linearized Robin PDE, modal ODE, continuous-spectrum decay, bound-state mode, $\alpha = -1$ stability trichotomy, Sec. 5 discrepancy witnesses |

Supporting paper-independent Robin Fourier transform and half-line inversion infrastructure was
added to `PaperLib`:

- `PaperLib/Analysis/Fourier/RobinHalfLine.lean`
- `PaperLib/Analysis/Fourier/RobinInversion.lean`
