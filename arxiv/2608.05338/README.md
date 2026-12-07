# Transparent Boundary Conditions for the Spatially Discrete Schrödinger Equation (`arXiv:2608.05338v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Mashrab E. Akramov, Jambul R. Yusupov, Matthias Ehrhardt, and Davron U. Matrasulov, *"Transparent boundary conditions for the spatially discrete Schrödinger equation: Reflectionless quantum transport in 1D lattices"*, [`arXiv:2608.05338v1`](https://arxiv.org/abs/2608.05338).

## Formalization Notes

This document records four mathematical statement discrepancies identified in the compiled LaTeX source of `arXiv:2608.05338v1` (*"Transparent boundary conditions for the spatially discrete Schrödinger equation: Reflectionless quantum transport in 1D lattices"*, `paper.tex`). For each discrepancy, the formalization in `Papers/arxiv_2608_05338/` supplies both a machine-checked counterexample under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) refuting the literal source statement under all standing and local hypotheses, and a amended statement under which all downstream results hold.

---

### Note #1: Omitted Boundary Time-Derivative Terms in Eq. (7) and `\eqref{tbc1}` (`paper.tex:211-214, 286-290`)

- **Compiled source lines**: `paper.tex:211-214` (Eq. (7)) and `paper.tex:286-290` (`\eqref{tbc1}`).
- **Note**: The preprint equates the interior backward difference to the exterior forward difference at the right boundary node ($D_x^- \Psi_J(t) = D_x^+ \Phi_J(t)$, `paper.tex:212`) and symmetrically at the left boundary node ($D_x^+ \Psi_0(t) = D_x^- \Phi_0(t)$, `paper.tex:213`), and consequently states `\eqref{tbc1}` (`paper.tex:286-290`) without a time-derivative term:
  $$D_x^- \Psi_J(t) = -\frac{1}{h}\Psi_J(t) + \frac{\mathrm{i}}{h}\int_0^t K_h(t-\tau)\Psi_J(\tau)\,\mathrm{d}\tau.$$
  However, for a whole-lattice solution $\Psi$ satisfying `\eqref{sdse}` (`paper.tex:169`) at the boundary sites $j = J$ and $j = 0$, the discrete Laplacian satisfies
  $$\frac{1}{2h}(D_x^+ \Psi_j(t) - D_x^- \Psi_j(t)) = -\mathrm{i}\frac{d\Psi_j}{dt}(t),$$
  so $D_x^- \Psi_J(t) - D_x^+ \Phi_J(t) = 2\mathrm{i} h\,\frac{d\Psi_J}{dt}(t)$ and $D_x^+ \Psi_0(t) - D_x^- \Phi_0(t) = -2\mathrm{i} h\,\frac{d\Psi_0}{dt}(t)$. Note that a commented-out draft in `paper.tex:288` (`% - \iu h\,\frac{d}{dt} \Psi_J(t)`) reflects an earlier partial form of this term.
- **Formal disproofs (`BesselGreenErrata.lean`, standard Lean axioms)**:
  - `Papers.arxiv_2608_05338.not_backwardDiff_eq_forwardDiff_right`: refutes `paper.tex:212` using the whole-lattice Bessel Green's function `Papers.arxiv_2608_05338.besselGreenFun 1` at $h = 1$, $J = 2$, $t = 1$.
  - `Papers.arxiv_2608_05338.not_tbc1_literal_for_backwardDiff`: provides a counterexample to the literal `\eqref{tbc1}` formula (`paper.tex:286-290`) for $D_x^- \Psi_J(t)$ on bounded whole-lattice solutions with compactly supported interior initial data.
  - `Papers.arxiv_2608_05338.not_forwardDiff_zero_eq_backwardDiff_left`: refutes `paper.tex:213` at $h = 1$, $J = 2$, $t = 1$.
  - Standing-hypothesis non-vacuity witness: `Papers.arxiv_2608_05338.besselGreenFun_joint_nonvacuity_witness` verifies that `besselGreenFun 1` jointly satisfies `IsWholeLatticeSchrodingerSol 1`, `IsInteriorSchrodingerSol 1 2`, `IsRightExteriorSol 1 2`, compactly supported interior initial data (`j ≤ 0` and `2 ≤ j`), and uniform $\ell^\infty$ / exponential bounds.
- **Amended statements (`ExteriorTBC.lean`, `ContinuumLimit.lean`)**:
  - `Papers.arxiv_2608_05338.forwardDiff_rightExterior_eq_exteriorForwardDtN` proves the exact time-domain relation for the exterior forward difference $D_x^+ \Phi_J(t) = \mathrm{exteriorForwardDtN}\ h\ \Psi_J\ t$.
  - `Papers.arxiv_2608_05338.backwardDiff_wholeLattice_eq_repairedRightTBC` and `Papers.arxiv_2608_05338.forwardDiff_wholeLattice_zero_eq_repairedLeftTBC` establish the exact repaired boundary conditions `repairedRightTBC` and `repairedLeftTBC` including $\pm 2\mathrm{i} h\,\frac{d\Psi_{J,0}}{dt}(t)$.
  - In the continuum limit $h \to 0^+$, the $\pm 2\mathrm{i} h\,\Psi'(t)$ correction vanishes, so `repairedRightTBC` and `repairedLeftTBC` still recover the continuous TBCs (`tendsto_repairedRightTBC_nhdsGT_zero`, `tendsto_repairedLeftTBC_nhdsGT_zero`).

---

### Note #2: Principal-Branch Sign Discrepancy in the Square-Root Transformation (`paper.tex:274, 278`)

- **Compiled source lines**: `paper.tex:274` and `paper.tex:278` (unnumbered displays).
- **Note**: In Laplace space, the outgoing symbol in `\eqref{eq1}` (`paper.tex:252`) contains $\mathrm{i}\sqrt{2\mathrm{i} s + h^2 s^2}$. At `paper.tex:274` and `paper.tex:278`, the preprint writes
  $$\sqrt{-2\mathrm{i} s - h^2 s^2} = \mathrm{i} h \sqrt{\Bigl(s + \frac{\mathrm{i}}{h^2}\Bigr)^2 + \frac{1}{h^4}} = \mathrm{i} h s - \frac{1}{h} + \frac{\mathrm{i}}{h}\,\mathcal{L}[K_h](s).$$
  Under the principal complex square root (`Complex.sqrt`, nonnegative real part), both displays fail for $\mathrm{Re}(s) > 0$: e.g. at $h = 1$, $s = 1$, the LHS $\sqrt{-1 - 2\mathrm{i}}$ has strictly negative imaginary part while $\mathrm{i}\sqrt{1 + 2\mathrm{i}}$ has strictly positive imaginary part. The branch-consistent identity corresponding to `\eqref{eq1}` is instead
  $$\mathrm{i}\sqrt{2\mathrm{i} s + h^2 s^2} = \mathrm{i} h \sqrt{\Bigl(s + \frac{\mathrm{i}}{h^2}\Bigr)^2 + \frac{1}{h^4}} = \mathrm{i} h s - \frac{1}{h} + \frac{\mathrm{i}}{h}\,\mathcal{L}[K_h](s).$$
- **Formal disproofs (`BesselGreenErrata.lean`, standard Lean axioms)**:
  - `Papers.arxiv_2608_05338.not_sqrt_neg_eq_i_mul_sqrt_shift` (counterexample to `paper.tex:274` at $h = 1$, $s = 1$).
  - `Papers.arxiv_2608_05338.not_sqrt_neg_eq_laplace_shift` (counterexample to `paper.tex:278` via `exteriorDtNSymbol_eq_laplace_tbcKernel` and `complex_I_mul_sqrt_two_mul_I_mul_add_sq`).
- **Amended statements (`ExteriorCharRoots.lean`, `ExteriorTBC.lean`)**:
  - `Papers.arxiv_2608_05338.complex_I_mul_sqrt_two_mul_I_mul_add_sq` proves the principal-branch square-root identity for $\mathrm{i}\sqrt{2\mathrm{i} s + h^2 s^2}$.
  - `Papers.arxiv_2608_05338.xiPlus_eq_I_mul_complexLaplace_tbcKernel` and `Papers.arxiv_2608_05338.exteriorDtNSymbol_eq_laplace_tbcKernel` establish $\xi_+(h, s) = \mathrm{i}\,\mathcal{L}[K_h](s)$ and $D_x^+ \hat{\Phi}_J(s) / \hat{\Psi}_J(s) = -\frac{1}{h} + \frac{\mathrm{i}}{h}\mathcal{L}[K_h](s)$ for all $h > 0$ and $\mathrm{Re}(s) > 0$.

---

### Note #3: Continuum-Limit Decomposition, Singularity Subtraction, Prefactor, and Fractional IBP (`paper.tex:399-451`)

- **Compiled source lines**: `paper.tex:399-403` (`\eqref{I2}`), `paper.tex:420, 426, 451` (unsubtracted $v^{-3/2}$ integrals and `\eqref{limint1}`), and `paper.tex:446` (Riemann–Liouville / Caputo boundary identity).
- **Source discrepancies**:
  - **(3a) `\eqref{I2}` sign and integration domain (`paper.tex:399-403`)**: after changing variables $u = (t - \tau)/h^2$, `\eqref{I2}` writes the full integral as $\psi(t)\int_0^\infty \mathrm{e}^{-\mathrm{i} u}\frac{J_1(u)}{u}\,\mathrm{d}u + \int_0^t K_h(v)\psi(t - v)\,\mathrm{d}v$, double-counting the $(0, t)$ contribution and omitting the subtraction needed to cancel the $1/h$ singularity. Subtracting $\psi(t)$ inside the $(0, t)$ integral yields the exact identity
    $$I = -\mathrm{i}\psi(t) - \psi(t)\int_{t/h^2}^\infty \mathrm{e}^{-\mathrm{i} u}\frac{J_1(u)}{u}\,\mathrm{d}u + \int_0^t K_h(v)(\psi(t - v) - \psi(t))\,\mathrm{d}v.$$
  - **(3b) Non-integrability of unsubtracted $v^{-3/2}$ integrals (`paper.tex:420, 426, 451`)**: for generic $C^1$ boundary traces with $\psi(0) = 0$ and $\psi(t) \ne 0$ (e.g., $\psi(\tau) = \tau$ at $t = 1$), $\psi(t - v) v^{-3/2}$ is not integrable on $(0, t)$. Subtracting $\psi(t)$ yields the convergent integral $\int_0^t (\psi(t - v) - \psi(t)) v^{-3/2}\,\mathrm{d}v$, whose boundary correction $-\psi(t)/\sqrt{t}$ cancels the Hankel Bessel tail integral over $(t/h^2, \infty)$.
  - **(3c) Missing factor of $\mathrm{i}$ in `\eqref{limint1}` (`paper.tex:426`)**: multiplying the $h/2$ prefactor in `paper.tex:420` by $\mathrm{i}/h$ yields $\frac{\mathrm{i}}{2}\sqrt{\frac{2}{\pi}}\mathrm{e}^{-\mathrm{i}\frac{3\pi}{4}} = \frac{1}{2}\sqrt{\frac{2}{\pi}}\mathrm{e}^{-\mathrm{i}\frac{\pi}{4}}$, whereas `\eqref{limint1}` omits $\mathrm{i}$. Even when $\psi(t) = 0$ so the unsubtracted integral converges (e.g., $\psi(\tau) = \tau(1 - \tau)$ at $t = 1$), literal `\eqref{limint1}` disagrees with `continuousRightTBC 0 ψ 1` because of this missing $\mathrm{i}$.
  - **(3d) Unsubtracted singularity and RL-vs-Caputo boundary discrepancy in `paper.tex:446`**: while Eq. (24) (`paper.tex:436-439`) already retains the factor $-2$, the unnumbered identity at `paper.tex:446` equates $\frac{1}{\Gamma(1/2)}\int_0^t \Psi_J(\tau)\frac{d}{dt}(t-\tau)^{-1/2}\,d\tau$ to $\frac{1}{\Gamma(1/2)}\frac{d}{dt}\int_0^t \frac{\Psi_J(\tau)}{\sqrt{t-\tau}}\,d\tau - \frac{\Psi_J(0)}{\Gamma(1/2)\sqrt{t}}$. First, when $\Psi_J(t) \ne 0$ (even with $\Psi_J(0) = 0$), the LHS integrand $-\frac{1}{2}\Psi_J(\tau)(t-\tau)^{-3/2}$ is non-integrable at $\tau = t$ (covered by `not_integrableOn_unsubtracted_kernel`), whereas the RHS is finite for $C^1$ traces. Second, when $\Psi_J(t) = 0$ so the LHS converges, integration by parts shows the LHS equals the Riemann–Liouville half-derivative $D_{0^+}^{1/2}\Psi_J(t)$, whereas the RHS subtracts $\frac{\Psi_J(0)}{\Gamma(1/2)\sqrt{t}}$ to give the Caputo half-derivative ${}^C D_{0^+}^{1/2}\Psi_J(t)$; retaining general $\Psi_J(0)$ as written in `paper.tex:446` before imposing $\Psi_J(0) = 0$ at `paper.tex:448`, the two sides disagree by $\frac{\Psi_J(0)}{\Gamma(1/2)\sqrt{t}}$ whenever $\Psi_J(0) \ne 0$ (evaluating to $-1/\sqrt{\pi}$ versus $-2/\sqrt{\pi}$ for $\psi(\tau) = 1 - \tau$ at $t = 1$).
- **Formal disproofs (`ContinuumErrata.lean`, standard Lean axioms)**:
  - `Papers.arxiv_2608_05338.not_I2_literal` (Formalization note #3a, `paper.tex:399-403`, witnessed at $h = 1$, $t = 1$, $\psi(\tau) = \tau$ satisfying $\psi(0) = 0$).
  - `Papers.arxiv_2608_05338.not_integrableOn_unsubtracted_kernel` (Formalization note #3b, `paper.tex:420, 426, 451`).
  - `Papers.arxiv_2608_05338.not_limint1_literal_when_integrable` (Formalization note #3c, `paper.tex:426`).
  - `Papers.arxiv_2608_05338.not_caputo_rl_ibp_literal_L446` (Formalization note #3d, `paper.tex:446`).
- **Amended statements (`ContinuumTail.lean`, `ContinuumSubtracted.lean`, `ContinuumLimit.lean`)**:
  - `tbcConv_eq_subtracted_add_tail`, `tendsto_bessel_tail_nhdsGT_zero`, `integrableOn_sub_div_rpow_three_halves`, `tendsto_subtracted_tbcConv_nhdsGT_zero`, `integral_sub_div_rpow_three_halves_eq_riemannLiouvilleDeriv`, `tendsto_exteriorForwardDtN_nhdsGT_zero`, `tendsto_repairedRightTBC_nhdsGT_zero`, `tendsto_repairedLeftTBC_nhdsGT_zero`, and `continuousRightTBC_zero_eq_caputo_of_init_zero`.

---

### Note #4: Extraneous $1/h$ Factor in $\mathcal{I}(t)$ and $\mathcal{I}_n$ (`paper.tex:487, 505, 535`)

- **Compiled source lines**: `paper.tex:487`, `paper.tex:505`, compared with `paper.tex:483`, Eq. (31) (`paper.tex:510-514`), and `\eqref{tbc_discrete}` (`paper.tex:535`).
- **Note**: Starting from the unshifted approximation $D_x^- \Psi_J(t) = (\Psi_J(t) - \Psi_{J-1}(t))/h \approx -\frac{1}{h}\Psi_J(t) + \frac{\mathrm{i}}{h}\int_0^t K_h(t - \tau)\Psi_J(\tau)\,\mathrm{d}\tau$, multiplying through by $h$ cancels the $1/h$ factors to yield $2\Psi_J(t) - \Psi_{J-1}(t) = \mathrm{i}\int_0^t K_h(t - \tau)\Psi_J(\tau)\,\mathrm{d}\tau$. However, `paper.tex:487` and `paper.tex:505` retain an extraneous factor of $1/h$ in $\mathcal{I}(t)$ and $\mathcal{I}_n$, which disagrees with both Eq. (31) (`paper.tex:510-514`) and the explicit scheme `\eqref{tbc_discrete}` (`paper.tex:535`, where $K_h(0) = 1/(2 h^2)$ yields the denominator $2 - \mathrm{i}\frac{\Delta t}{4 h^2}$ rather than $2 - \mathrm{i}\frac{\Delta t}{4 h^3}$).
- **Formal disproofs (`Discretization.lean`, standard Lean axioms)**:
  - `Papers.arxiv_2608_05338.not_trap_1_div_h_eq_explicitDiscreteTBC` proves the incompatibility between `\eqref{tbc_discrete}` (`paper.tex:535`) and the $1/h$-scaled formula (`paper.tex:505`) at the Section 3 discretization parameters $h = 0.025$, $\Delta t = 6.25 \times 10^{-6}$, $n = 1$.
  - Non-vacuity companion: `Papers.arxiv_2608_05338.exists_explicitDiscreteTBC_ne_trap_1_div_h`.
- **Amended statement (`Discretization.lean`)**:
  - `Papers.arxiv_2608_05338.explicitDiscreteTBC_iff_trap` proves the exact equivalence between `explicitDiscreteTBC` (`\eqref{tbc_discrete}`) and `2 * ψ_J n - ψ_prev = Complex.I * discreteConvTrap h dt ψ_J n` without the extraneous $1/h$ factor.

## Source & Attribution

- **Title**: *Transparent boundary conditions for the spatially discrete Schrödinger equation: Reflectionless quantum transport in 1D lattices*
- **Author(s)**: Mashrab E. Akramov, Jambul R. Yusupov, Matthias Ehrhardt, Davron U. Matrasulov
- **Copyright**: Copyright © 2026 Mashrab E. Akramov, Jambul R. Yusupov, Matthias Ehrhardt, Davron U. Matrasulov (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2608.05338 (`arXiv:2608.05338v1`); arXiv math-ph (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Formalized version**: `arXiv:2608.05338v1` (`paper.tex`, English).
- **Statement discrepancies and repairs (see `## Formalization Notes`)**: Four repairable statement discrepancies in the compiled preprint (`paper.tex:212-213, 274, 278, 286-290, 399-451, 487, 505`) are each shown not to hold as stated via counterexample under standard Lean axioms and repaired so that every downstream theorem across Sections 2.1–2.4 and Section 3 holds on the amended statements.
- **Numerical simulation figures**: Figure 1 (`xi.pdf`, trajectories of $\xi_\pm(s)$ inside and outside the unit circle) is formalized analytically for all $h > 0$ and $\mathrm{Re}(s) > 0$ in `ExteriorCharRoots.lean`. Section 3 numerical simulation snapshots (`profile.pdf`, Fig. 2) and time-series norm plot (`norm.pdf`, Fig. 3) are empirical numerical illustrations in the preprint; all governing analytical properties of the Section 3 experiment—Crank–Nicolson norm balance, Dirichlet and whole-lattice norm conservation, invertibility/uniqueness of the coupled Crank–Nicolson and right time-discretized TBC step, $\ell^2(\mathbb{Z})$ unit-norm Gaussian wave packet initialization at $L = 10, J = 400, h = 0.025, \Delta t = 6.25 \times 10^{-6}$, continuous-time norm conservation, and finite-box evacuation $M(t) \to 0$ for the lattice Bessel Green's function—are proved in `Discretization.lean` and `NormEvolution.lean`.

## Module Overview

### Shared Library Module

- `PaperLib/Analysis/LaplaceTransform/BesselKernel.lean` (`Real.besselJOneDiv`, `LaplaceTransform.complexLaplace_shift`, `complexLaplace_causalConvolution`, `complexLaplace_besselJOneDiv`, `integral_cexp_neg_I_mul_besselJ_one_div`): paper-independent development of the regularized Bessel kernel $t \mapsto J_1(a t)/t$, first shifting and Volterra causal convolution rules for `LaplaceTransform.complexLaplace`, the complex Laplace pair $(-s + \sqrt{s^2 + a^2})/a$ on $\mathrm{Re}(s) > 0$, and the boundary integral $\int_0^\infty \mathrm{e}^{-\mathrm{i} u} J_1(u)/u\,\mathrm{d}u = -\mathrm{i}$.

### Paper Modules (`Papers/arxiv_2608_05338.lean`)

| Module | Lines | Mathematical Scope |
|:--- |:--- |:--- |
| `Papers/arxiv_2608_05338/Defs.lean` | 566 | Lattice coordinates, `forwardDiff`/`backwardDiff`, `discreteLaplacian`, whole-lattice/interior/exterior problems on $\ell^2(\mathbb{Z})$, `exteriorCharPoly`, `xiPlus`/`xiMinus`, `tbcKernel`/`tbcConv`, `exteriorForwardDtN`, repaired TBCs, continuous fractional TBCs, trapezoidal discretization, Crank–Nicolson step, Gaussian wave packet, and discrete norms. |
| `Papers/arxiv_2608_05338/ContinuousTBC.lean` | 576 | Section 2.1 Laplace transform of $t^{-1/2}$, outgoing-wave real-part sign condition, and Laplace-domain verification of `continuousRightTBC` ($V_L = 0$ and general $V_L \in \mathbb{R}$) and `continuousLeftTBC`. |
| `Papers/arxiv_2608_05338/ExteriorCharRoots.lean` | 372 | Vieta formulas, quadratic factorization, branch-safe square-root identity, $\xi_+(h, s) = \mathrm{i}\,\mathcal{L}[K_h](s)$, open-unit-disk / upper-half-plane containment of $\xi_+$, and exterior / lower-half-plane containment of $\xi_-$ (Fig. 1). |
| `Papers/arxiv_2608_05338/ExteriorTBC.lean` | 647 | Laplace-transformed exterior difference system, decaying recurrence $\hat{\Phi}_{J+k} = \xi_+^k \hat{\Phi}_J$, DtN symbol `\eqref{eq1}`, time-domain `\eqref{tbc1}` via Lerch uniqueness, and repaired right/left TBCs `repairedRightTBC`/`repairedLeftTBC`. |
| `Papers/arxiv_2608_05338/BesselGreenErrata.lean` | 500 | Bounded $\ell^2(\mathbb{Z})$ lattice Bessel Green's function `besselGreenFun` as a joint standing-hypothesis witness, plus formal disproofs for Notes #1 and #2. |
| `Papers/arxiv_2608_05338/ContinuumTail.lean` | 586 | First-order Hankel asymptotic remainder bound for $J_1$, repaired `\eqref{I2}` decomposition `tbcConv_eq_subtracted_add_tail`, and oscillatory integration-by-parts limit of the Bessel tail integral as $h \to 0^+$. |
| `Papers/arxiv_2608_05338/ContinuumSubtracted.lean` | 615 | Left-truncated integral limits, $C^1$ Lipschitz integrability on $(0, t)$, and subtracted convolution continuum limit as $h \to 0^+$. |
| `Papers/arxiv_2608_05338/ContinuumLimit.lean` | 335 | Riemann–Liouville / Caputo integration by parts, $h \to 0^+$ convergence of `exteriorForwardDtN`, `repairedRightTBC`, and `repairedLeftTBC` to the continuous TBCs, and Caputo reduction when $\psi(0) = 0$. |
| `Papers/arxiv_2608_05338/ContinuumErrata.lean` | 361 | Four formal counterexamples (Note #3) refuting literal `\eqref{I2}`, unsubtracted $v^{-3/2}$ integrability, literal `\eqref{limint1}`, and the unnumbered fractional IBP display at `paper.tex:446`. |
| `Papers/arxiv_2608_05338/Discretization.lean` | 600 | Origin limit $K_h(t) \to 1/(2 h^2)$, non-vanishing denominator and trapezoidal equivalence for `\eqref{tbc_discrete}`, Note #4 disproof, Crank–Nicolson norm balance and unitarity, and uniqueness of the coupled Crank–Nicolson + TBC step. |
| `Papers/arxiv_2608_05338/NormEvolution.lean` | 589 | Square-summability and unit-norm initialization of `gaussianWavePacket`, $M(t) \le M_{\mathbb{Z}}(t)$, continuous-time whole-lattice norm conservation, and $M_{\mathbb{Z}}(t) = h$ alongside $M(t) \to 0$ as $t \to \infty$ for the lattice Bessel Green's function. |

## Source Correspondence

| Paper Reference | Formal Declarations (`Papers.arxiv_2608_05338.*`) |
|:--- |:--- |
| Section 2.1, step 4 & Eqs. `\eqref{tbcconR}`–`\eqref{tbcconL}` (`paper.tex:139-158`) | `continuousRightTBC`, `continuousRightTBC_eq_deriv_integral`, `continuousLeftTBC`, `continuousLeftTBC_eq_neg_continuousRightTBC`, `complexLaplace_inv_sqrt`, `cexp_neg_I_pi_div_four_sq`, `re_continuousRightSymbol_neg`, `complexLaplace_continuousRightTBC_zero`, `complexLaplace_continuousLeftTBC`, `complexLaplace_continuousRightTBC` |
| Eq. `\eqref{sdse}` (`paper.tex:169-176`) | `discreteLaplacian`, `IsDiscreteSchrodingerAt`, `IsWholeLatticeSchrodingerSol`, `besselGreenFun_isWholeLatticeSchrodingerSol` |
| Eqs. `\eqref{interior}`–`\eqref{exterior}` (`paper.tex:187-209`) | `latticeCoord`, `forwardDiff`, `backwardDiff`, `IsInteriorSchrodingerSol`, `IsRightExteriorSol`, `IsLeftExteriorSol`, `besselGreenFun_isRightExteriorSol` |
| Repaired boundary flux & `\eqref{tbc1}` (`paper.tex:212-213, 286-290`) | `tbcKernel`, `tbcConv`, `exteriorForwardDtN`, `repairedRightTBC`, `repairedLeftTBC`, `forwardDiff_rightExterior_eq_exteriorForwardDtN`, `backwardDiff_wholeLattice_eq_repairedRightTBC`, `forwardDiff_wholeLattice_zero_eq_repairedLeftTBC`; disproofs `not_backwardDiff_eq_forwardDiff_right`, `not_tbc1_literal_for_backwardDiff`, `not_forwardDiff_zero_eq_backwardDiff_left`, witness `besselGreenFun_joint_nonvacuity_witness` |
| Eqs. `\eqref{exterior_laplace}`–`\eqref{eq1}` & Fig. 1 (`paper.tex:221-264`) | `exteriorCharPoly`, `xiPlus`, `xiMinus`, `exteriorDtNSymbol`, `xiPlus_add_xiMinus`, `xiPlus_mul_xiMinus`, `exteriorCharPoly_eq_mul`, `exteriorCharPoly_eq_zero_iff`, `norm_xiPlus_lt_one`, `im_xiPlus_pos`, `one_lt_norm_xiMinus`, `im_xiMinus_neg`, `xiPlus_ne_xiMinus`, `exterior_laplace_of_sol`, `eq_xiPlus_pow_mul_of_recurrence`, `complexLaplace_forwardDiff_rightExterior` |
| Eq. `\eqref{bessel}` & repaired shift (`paper.tex:267-279`) | `LaplaceTransform.complexLaplace_besselJOneDiv`, `LaplaceTransform.complexLaplace_shift`, `LaplaceTransform.complexLaplace_causalConvolution`, `complex_I_mul_sqrt_two_mul_I_mul_add_sq`, `xiPlus_eq_I_mul_complexLaplace_tbcKernel`, `exteriorDtNSymbol_eq_laplace_tbcKernel`; disproofs `not_sqrt_neg_eq_i_mul_sqrt_shift`, `not_sqrt_neg_eq_laplace_shift` |
| Section 2.3 continuum limit (`paper.tex:382-470`) | `exists_abs_besselJ_one_sub_hankel_le`, `tbcConv_eq_subtracted_add_tail`, `tendsto_bessel_tail_nhdsGT_zero`, `integrableOn_sub_div_rpow_three_halves`, `tendsto_subtracted_tbcConv_nhdsGT_zero`, `integral_sub_div_rpow_three_halves_eq_riemannLiouvilleDeriv`, `tendsto_exteriorForwardDtN_nhdsGT_zero`, `tendsto_repairedRightTBC_nhdsGT_zero`, `tendsto_repairedLeftTBC_nhdsGT_zero`, `continuousRightTBC_zero_eq_caputo_of_init_zero`; disproofs `not_I2_literal`, `not_integrableOn_unsubtracted_kernel`, `not_limint1_literal_when_integrable`, `not_caputo_rl_ibp_literal_L446` |
| Section 2.4 & Eq. `\eqref{tbc_discrete}` (`paper.tex:474-543`) | `discreteConvTrap`, `explicitDiscreteTBC`, `tendsto_tbcKernel_nhdsNE_zero`, `tendsto_tbcKernel_zero`, `tendsto_cexp_mul_besselJ_div_zero`, `explicitDiscreteTBC_denom_ne_zero`, `explicitDiscreteTBC_iff_trap`; disproof `not_trap_1_div_h_eq_explicitDiscreteTBC`, witness `exists_explicitDiscreteTBC_ne_trap_1_div_h` |
| Section 3 Crank–Nicolson, Gaussian data & `\eqref{norm}` (`paper.tex:556-600`) | `IsCrankNicolsonStep`, `norm_sq_sub_norm_sq_crankNicolson_at`, `crankNicolson_interior_norm_balance`, `crankNicolson_dirichlet_box_norm_eq`, `crankNicolson_wholeLattice_norm_eq`, `crankNicolson_tbc_step_unique`, `gaussianWavePacket`, `discreteNorm`, `wholeLatticeNorm`, `summable_norm_sq_gaussianWavePacket`, `memℓp_gaussianWavePacket`, `discreteNorm_le_wholeLatticeNorm`, `exists_unit_norm_gaussianWavePacket_of_pos`, `exists_unit_norm_gaussianWavePacket`, `hasDerivAt_norm_sq_discreteSchrodingerAt`, `wholeLatticeNorm_const_of_sol`, `wholeLatticeNorm_const_of_bounded_sol`, `bessel_green_wholeLatticeNorm_eq_and_box_tendsto_zero` |
