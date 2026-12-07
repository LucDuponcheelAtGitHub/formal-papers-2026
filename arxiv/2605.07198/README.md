# Formalization of `arXiv:2605.07198v1`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Yu Ichida's preprint *"Minimal speed of unbounded traveling wave solutions
for a 1D reaction-diffusion equation and their relationship with the dynamics at infinity"*
(`arXiv:2605.07198v1`), investigating unbounded and sign-changing traveling wave profiles for the
one-dimensional reaction-diffusion equation

$$u_t = u_{xx} + \frac{u^3}{1 + s u^2}, \qquad s > 0,$$

via energy dissipation, center-manifold analysis at the origin, Poincaré-type sphere
compactification at infinity, and directional blow-up desingularization.

## Formalization Notes

The notes below record minor statement and formula discrepancies encountered while formalizing
`arXiv-ichidayu.tex` (`arXiv:2605.07198v1`, submitted 2026-05-08)
in Lean 4. None of these items alters the qualitative phase-portrait conclusions or the minimal
speed threshold $c_* = 2 / \sqrt{s}$; each is resolved consistently with the author's proofs and
paired with a compiling Lean witness inside `namespace Papers.arxiv_2605_07198`.

---

### 1. Theorem 2(ii-2) (`\label{thm:UBTW2}`, `arXiv-ichidayu.tex` line 288): $\phi(\xi^*) = 0$ vs. $\phi'(\xi^*) = 0$

- **Compiled source (`arXiv:2605.07198v1`, Theorem 2(ii-2), line 288)**: For $c \ge c_*$, the
  single-turning-point sign-changing profile is stated to satisfy the existence of a unique
  $\xi^* \in \mathbb{R}$ such that
  $$\phi'(\xi) < 0 \;\; (\xi \in (-\infty, \xi^*)), \qquad \phi(\xi^*) = 0, \qquad
    \phi'(\xi) > 0 \;\; (\xi \in (\xi^*, +\infty)),$$
  together with the boundary condition $\lim_{\xi \to +\infty} \phi(\xi) = 0$ from (1.6).
- **Note**: Any differentiable function $\phi : \mathbb{R} \to \mathbb{R}$ with
  $\phi(\xi^*) = 0$ and $\phi'(\xi) > 0$ on $(\xi^*, +\infty)$ is strictly increasing on
  $[\xi^*, +\infty)$, so $\phi(\xi^* + 1) > 0$, contradicting $\lim_{\xi \to +\infty} \phi(\xi) = 0$.
  In the proof of Theorem 2 in Subsection 4.2 (`\label{sub:UBTW-pro2}`, line 765), $\xi^*$ is
  explicitly identified as the unique point where the trajectory crosses the negative $\phi$-axis
  $\{(\phi, \psi) \mid \phi < 0, \psi = 0\}$, i.e., where $\phi'(\xi^*) = \psi(\xi^*) = 0$ and
  $\phi(\xi^*) < 0$ (after passing through the unique zero crossing $\phi(\xi_0) = 0$ at an earlier
  coordinate $\xi_0 < \xi^*$).
- **Formalization & witness (`SignChangingWaves.lean`)**:
  - `not_exists_literal_turning_zero` and `sourceThmUBTW2TurningPointErratum_witness` prove that
    at valid parameters $s = 1 > 0$ and $c = 2 \ge c_* = 2$, no solution of (1.3) converging to $0$ at $+\infty$ can satisfy the literal printed
    condition $\phi(\xi^*) = 0$ together with $\phi'(\xi) > 0$ for $\xi > \xi^*$.
  - `existsUnique_turningPoint_signChangingWave` and `sign_changing_unbounded_waves` formalize the
    intended condition $\phi'(\xi^*) = 0$ with $\phi(\xi^*) < 0$ alongside the unique zero crossing
    $\phi(0) = 0$ ($\xi_0 = 0 < \xi^*$).

---

### 2. Equation (3.4) (`\label{eq:UBTW-dyn4}`, `arXiv-ichidayu.tex` lines 393–394): Diagonalized System at $E_0$

- **Compiled source (`arXiv:2605.07198v1`, Subsection 3.1, Equation (3.4), lines 393–394)**: Under
  $(\tilde{\phi}, \tilde{\psi})^T = P^{-1}(\phi, \psi)^T$ with
  $P = \begin{pmatrix} 1 & 1 \\ 0 & -c \end{pmatrix}$, the transformed system is printed with a
  double minus sign $--c^{-1}\tilde{\phi}^3$ in the first component and with coefficients
  $(c^{-1} - 2cs)\tilde{\psi}^3$ and $(3c^{-1} - cs)\tilde{\phi}\tilde{\psi}^2$ in the second
  component.
- **Note**: Direct computation of $P^{-1} F(P(\tilde{\phi}, \tilde{\psi}))$ for (3.2) gives
  $$\tilde{\phi}_{\tilde{s}} = -c^{-1}(\tilde{\phi} + \tilde{\psi})^3,$$
  $$\tilde{\psi}_{\tilde{s}} = -c\tilde{\psi} + c^{-1}\tilde{\phi}^3 + (c^{-1} - cs)\tilde{\psi}^3
    + (3c^{-1} - cs)\tilde{\phi}^2\tilde{\psi} + (3c^{-1} - 2cs)\tilde{\phi}\tilde{\psi}^2,$$
  so the printed formula has a typographical double minus on $\tilde{\phi}^3$ and swaps $-cs$ and
  $-2cs$ between $\tilde{\psi}^3$ and $\tilde{\phi}\tilde{\psi}^2$. Because
  $\tilde{\psi} = O(\tilde{\phi}^3)$ on the center manifold, neither coefficient affects the
  leading cubic center-manifold term $h(\tilde{\phi}) = c^{-2}\tilde{\phi}^3 + O(\tilde{\phi}^4)$
  in the center-manifold displays (`\label{eq:UBTW-dyn5}`–`\label{eq:UBTW-dyn8}`, lines 398–419).
- **Formalization & witness (`PlanarODE.lean`, `OriginCenterManifold.lean`)**:
  - `diagTransform_desingField_diagInv` proves that `diagDesingField` is the exact conjugate of
    `desingField`, while `sourceDiagDesingErratum_witness` witnesses that the literal printed
    expression `sourceDiagDesingField` differs from the exact conjugate at $c = 1, s = 1$,
    $q = (0, 1)$.
  - `exists_localCenterManifold` constructs the local $C^1$ center manifold directly for the exact
    conjugate `diagDesingField` and pulls invariance back to `desingField`.

---

### 3. Subsection 3.3 (`\label{sub:UBTW-dyn3}`, `arXiv-ichidayu.tex` lines 529–540): Missing Factor $s$ in Jacobians $J_1, J_2$

- **Compiled source (`arXiv:2605.07198v1`, Subsection 3.3, lines 529–540)**: At the equilibria
  $E_1 = (0, M_-)$ and $E_2 = (0, M_+)$ of the $\overline{U}_1$ system (3.6) for $c > 2/\sqrt{s}$, lines 529–533 print the $(1, 1)$-entries of the
  Jacobian matrices $J_1, J_2$ as $-M_-$ and $-M_+$ (while lines 536–540 deduce the eigenvalue
  signs from $M_\pm < 0$).
- **Note**: The first component of (3.6) is
  $\lambda_{1,\tau} = -\lambda_1\lambda_2(\lambda_1^2 + s)$, whose partial derivative with respect
  to $\lambda_1$ at $(0, \lambda_2)$ is $-s\lambda_2$. Hence the $(1, 1)$-entries of $J_1$ and
  $J_2$ are $-s M_- > 0$ and $-s M_+ > 0$ rather than $-M_-$ and $-M_+$. Since $s > 0$ and
  $M_\pm < 0$, the signs $-s M_\pm > 0$ are unchanged, so $E_1$ remains a hyperbolic source and
  $E_2$ remains a hyperbolic saddle.
- **Formalization & witness (`PoincareChartU1.lean`)**:
  - `hasFDerivAt_poincareU1Field_inf` proves the exact Jacobian `u1InfJacobian` with $(1, 1)$-entry
    $-s\lambda_2$, used in `u1Equilibrium1_isSource` and `u1Equilibrium2_localManifolds`.
  - `sourceU1JacobianErratum_witness` exhibits $s = 4 > 0, c = 5/2 > c_* = 1$, verifying that the
    Fréchet derivatives at $E_1$ and $E_2$ evaluate $(1, 0)$ to $-s M_\mp \ne -M_\mp$.

---

### 4. Subsections 3.2 & 3.3 (`\label{sub:UBTW-dyn2}`–`3`, `arXiv-ichidayu.tex` lines 457–465 & 556–560): Sign Convention on Chart $\overline{V}_1$

- **Compiled source (`arXiv:2605.07198v1`, Subsection 3.2 lines 457–465 vs. Subsection 3.3 lines 556–560)**:
  Subsection 3.2 defines the central projection onto $\overline{V}_k$ as
  $g_k^-(y_1, y_2, y_3) = -(y_m/y_k, y_n/y_k)$, under which
  $(g_1^- \circ f^+)(\phi, \psi) = (-\psi/\phi, -1/\phi)$, corresponding to
  $(\lambda_1, \lambda_2) = (-1/\phi, -\psi/\phi)$, i.e.,
  $(\phi, \psi) = (-1/\lambda_1, +\lambda_2/\lambda_1)$. By contrast, Subsection 3.3
  (`\label{eq:UBTW-dyn14}`, lines 556–560) introduces the $\overline{V}_1$ coordinate transformation
  $\phi = -1/\lambda_1, \psi = -\lambda_2/\lambda_1$ — i.e.,
  $(\lambda_1, \lambda_2) = (-1/\phi, +\psi/\phi)$ — and states that this transformation yields
  (3.5) (`\label{eq:UBTW-dyn9}`, hence (3.6) after $d\tau/d\tilde{s} = \lambda_1^{-2} > 0$) via the
  odd symmetry (3.3).
- **Note**: Under the Subsection 3.3 convention $(\phi, \psi) = (-1/\lambda_1, -\lambda_2/\lambda_1)$
  (i.e., $(\lambda_1, \lambda_2) = (-1/\phi, +\psi/\phi)$), odd symmetry $(\phi, \psi) \mapsto (-\phi, -\psi)$
  indeed yields `poincareU1Field` identically with no time reversal. Under the Subsection 3.2
  central-projection convention $(g_1^- \circ f^+)(\phi, \psi) = (-\psi/\phi, -1/\phi) = (\lambda_2, \lambda_1)$
  (i.e., $(\lambda_1, \lambda_2) = (-1/\phi, -\psi/\phi)$ and $(\phi, \psi) = (-1/\lambda_1, +\lambda_2/\lambda_1)$),
  `poincareU1Field` is instead conjugated by the reflection $\lambda_2 \mapsto -\lambda_2$.
- **Formalization & witness (`PoincareChartU1.lean`)**:
  - `hasDerivAt_v1Chart_of_desing` and `hasDerivAt_desing_of_v1Chart` formalize the exact orbit
    correspondence for $(\lambda_1, \lambda_2) = (-1/\phi, +\psi/\phi)$ (`\label{eq:UBTW-dyn14}`,
    also used in `v1ToU2_preserves_plane_coords`), while `sourceV1SignDiscrepancy_witness` proves
    both `(poincareProjMinus 0 ∘ poincareLiftPlus) (φ, ψ) = (-(ψ / φ), -(1 / φ))` and the
    $\lambda_2 \mapsto -\lambda_2$ conjugation of `poincareU1Field` under
    $(\lambda_1, \lambda_2) = (-1/\phi, -\psi/\phi)$.

---

### 5. Subsection 3.4.1 (`\label{sub:UBTW-dyn4-1}`, `arXiv-ichidayu.tex` line 630): Blow-Up Derivative Variable on $\{r = 0\}$

- **Compiled source (`arXiv:2605.07198v1`, Subsection 3.4.1, line 630)**: After introducing the
  directional blow-up $\lambda_1 = r, \lambda_2 = r\bar{\lambda}_2$ and time rescaling
  $d\eta/d\tau = r$ yielding the blown-up system on $\{\bar{\lambda}_1 = 1\}$
  (`\label{eq:UBTW-dyn18}`, lines 623–627), line 630 remarks that "$d\lambda_2/d\tau > 0$ holds on
  $\{r = 0\}$".
- **Note**: In the un-rescaled $\overline{U}_2$ coordinates (3.7),
  $\{r = 0\}$ collapses to the degenerate equilibrium $E_6 = (\lambda_1, \lambda_2) = (0, 0)$ where
  $d\lambda_2/d\tau = 0$. In the blown-up system, however,
  $d\bar{\lambda}_2/d\eta = 1 + s\bar{\lambda}_2^2 > 0$ holds everywhere along $\{r = 0\}$, which
  is the intended statement ruling out equilibria on $\{r = 0\}$.
- **Formalization & witness (`PoincareChartU2.lean`)**:
  - `blowupU2Lambda1Field_snd_pos_at_r_zero` proves $d\bar{\lambda}_2/d\eta = 1 + s\bar{\lambda}_2^2 > 0$
    at $r = 0$, and `sourceBlowupLambda1DerivErratum_witness` records simultaneously that
    `(poincareU2Field c s (0, 0)).2 = 0` while `0 < (blowupU2Lambda1Field c s (0, b2)).2`.

---

### 6. Subsection 3.4.2 (`\label{sub:UBTW-dyn4-2}`, `arXiv-ichidayu.tex` lines 650 & 662): Sign of $\lambda_2$ and Equilibria in $\{r > 0\}$ on $\{\bar{\lambda}_2 = -1\}$

- **Compiled source (`arXiv:2605.07198v1`, Subsection 3.4.2, lines 650 & 662)**: Before the
  $\{\bar{\lambda}_2 = -1\}$ blown-up system (`\label{eq:UBTW-dyn20}`, lines 655–659), line 650
  prints the blow-up substitution as $\lambda_1 = r\bar{\lambda}_1, \lambda_2 = r$ (omitting the
  minus sign in $\lambda_2 = -r$, although `\label{eq:UBTW-dyn20}` itself is derived from
  $\lambda_2 = -r$ with $d\eta/d\tau = r$). Line 662 then states that $(0, 0)$ is the only
  equilibrium of `\label{eq:UBTW-dyn20}` in $\{r \ge 0\}$.
- **Note**: On the invariant axis $\{\bar{\lambda}_1 = 0\}$ (corresponding to
  $\{\lambda_1 = 0, \lambda_2 = -r\}$), `\label{eq:UBTW-dyn20}` gives $\bar{\lambda}_{1,\eta} = 0$
  and $r_\eta = r(r^2 - c s r + s)$. For $0 < c < 2/\sqrt{s}$, $r^2 - c s r + s > 0$ so $(0, 0)$ is
  indeed the unique equilibrium in $\{r \ge 0\}$; however, for $c \ge 2/\sqrt{s}$, the equilibria
  $E_4, E_5$ (or $E_7$ when $c = 2/\sqrt{s}$) on $\{\lambda_1 = 0, \lambda_2 < 0\}$ appear in this
  directional chart at $r = -\lambda_2 > 0, \bar{\lambda}_1 = 0$. On the blow-up divisor
  $\{r = 0\}$ itself (and in a neighborhood of $E_6$), $(0, 0)$ is the unique equilibrium and is a
  hyperbolic saddle, so the local blow-up analysis of $E_6$ is unaffected.
- **Formalization & witness (`PoincareChartU2.lean`)**:
  - `hasDerivAt_blowupU2Lambda2Neg_of_u2Chart` and `hasDerivAt_u2Chart_of_blowupU2Lambda2Neg`
    verify the exact orbit equivalence between `poincareU2Field` and `blowupU2Lambda2NegField`
    under $\lambda_1 = r\bar{\lambda}_1, \lambda_2 = -r$, `blowupU2Lambda2NegField_on_r_zero` shows
    $(0, 0)$ is the unique equilibrium on $\{r = 0\}$, and `blowupU2Lambda2Neg_origin_localManifolds`
    proves local saddle hyperbolicity at $(0, 0)$.
  - `sourceBlowupLambda2NegEqErratum_witness` exhibits $s = 1 > 0, c = 2 \ge c_* = 2$, verifying
    that $(r, \bar{\lambda}_1) = (1, 0) \ne (0, 0)$ with $r = 1 > 0$ satisfies
    `blowupU2Lambda2NegField 2 1 (1, 0) = (0, 0)`.

## Source & Attribution

- **Title**: *Minimal speed of unbounded traveling wave solutions for a 1D reaction-diffusion equation and their relationship with the dynamics at infinity*
- **Author(s)**: Yu Ichida
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2605.07198 (`arXiv:2605.07198v1`); arXiv math.DS (2026)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All declarations live in `namespace Papers.arxiv_2605_07198` and are verified under **standard
Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero additional axioms or
unproved conjecture hypotheses.

The formalization covers Sections 1–5 of `arXiv:2605.07198v1`:

1. **Reaction nonlinearity, PDE reduction, and global ODE flow** (`PlanarODE.lean`):
   smoothness, global Lipschitz bound $0 \le f'(u) \le \frac{9}{8s}$, degenerate origin derivative
   $f'(0) = 0$, asymptotic linearity $f(u)/u \to 1/s$, equivalence between traveling-wave solutions
   $u(t, x) = \phi(x - ct)$ ($\xi = x - ct$) of $u_t = u_{xx} + f(u)$ and global $C^2$ profile
   solutions of $-c\phi' = \phi'' + f(\phi)$, global well-posedness and absence of finite-time
   blowup, time-rescaled desingularization $d\tilde{s}/d\xi = (1 + s\phi^2)^{-1}$, quadrant flow
   signs, and diagonalization at $E_0 = (0, 0)$.
2. **Mechanical energy, forward convergence, and backward unboundedness**
   (`EnergyConvergence.lean`): explicit logarithmic potential $F(u) = \int_0^u f(\sigma)\,d\sigma$,
   mechanical energy dissipation $\frac{d}{d\xi}E(\phi, \phi') = -c(\phi')^2 \le 0$, forward
   convergence $(\phi(\xi), \phi'(\xi)) \to (0, 0)$ as $\xi \to +\infty$ for $c > 0$, backward
   unboundedness as $\xi \to -\infty$ of every nontrivial profile, and non-existence of nontrivial
   globally bounded or front-type ($\phi(-\infty) = 1, \phi(+\infty) = 0$) traveling waves.
3. **Local center manifold at the origin** (`CenterManifoldBounds.lean`,
   `OriginCenterManifold.lean`): Perron $C^1$ contraction proof of a local invariant center
   manifold $h(\tilde{\phi}) = c^{-2}\tilde{\phi}^3 + O(\tilde{\phi}^4)$ around $E_0$, reduced
   center dynamics $\tilde{\phi}_{\tilde{s}} = -c^{-1}\tilde{\phi}^3 + O(\tilde{\phi}^4)$, and
   slow-wedge algebraic decay $\tilde{s}\,\phi(\tilde{s})^2 \to c/2$ as $\tilde{s} \to +\infty$.
4. **Poincaré-type compactification and directional blow-up at infinity**
   (`CompactificationGeometry.lean`, `PoincareChartU1.lean`, `PoincareChartU2.lean`): central
   projections onto local charts $\overline{U}_k, \overline{V}_k$ ($k = 1, 2$), equilibrium
   classifications $E_1, E_2, E_3$ in $\overline{U}_1$ and $E_4, E_5, E_6, E_7$ in
   $\overline{U}_2$ relative to the critical speed $c_* = 2/\sqrt{s}$, Jacobians and local
   hyperbolic/center manifolds, directional blow-ups on $\{\bar{\lambda}_1 = 1\}$ and
   $\{\bar{\lambda}_2 = \pm 1\}$ resolving the doubly degenerate equilibrium $E_6 = (0, 0)$, and
   proof that no interior orbit approaches $E_6$.
5. **Minimal speed of positive unbounded waves and sign-changing waves**
   (`PositiveUnboundedWaves.lean`, `SignChangingWaves.lean`): Definition 1, Theorem 1, and
   Theorem 2 (with the turning-point condition in Theorem 2(ii-2) repaired from the printed
   $\phi(\xi^*) = 0$ to $\phi'(\xi^*) = 0$ with $\phi(\xi^*) < 0$, matching the proof in
   Subsection 4.2; see `## Formalization Notes`).

## Module Architecture

| File | Description |
|:--- |:--- |
| `Papers/arxiv_2605_07198.lean` | Public umbrella module re-exporting all nine leaf modules |
| `Papers/arxiv_2605_07198/PlanarODE.lean` | Reaction nonlinearity, PDE reduction, global planar ODE flow, desingularized system, quadrant signs, and origin diagonalization |
| `Papers/arxiv_2605_07198/EnergyConvergence.lean` | Potential, mechanical energy dissipation, Barbalat convergence to $(0, 0)$ at $+\infty$, and backward unboundedness |
| `Papers/arxiv_2605_07198/CompactificationGeometry.lean` | Bivariate polynomial representation and Poincaré sphere, hemisphere, and chart projection maps |
| `Papers/arxiv_2605_07198/PoincareChartU1.lean` | Chart $\overline{U}_1$ and $\overline{V}_1$ vector fields, equilibria $E_1, E_2, E_3$, Jacobians, local manifolds, and center reduction |
| `Papers/arxiv_2605_07198/PoincareChartU2.lean` | Chart $\overline{U}_2$ vector field, equilibria $E_4, E_5, E_6, E_7$, overlap transition $\overline{V}_1 \to \overline{U}_2$, directional blow-up of $E_6$, and non-sinking theorems |
| `Papers/arxiv_2605_07198/CenterManifoldBounds.lean` | Smooth radial cutoff, Perron $C^1$ candidate graph set, reduced flow, and Lipschitz/variational bounds |
| `Papers/arxiv_2605_07198/OriginCenterManifold.lean` | Perron fixed-point theorem `exists_localCenterManifold` at $E_0$ and slow-wedge center-equation asymptotics |
| `Papers/arxiv_2605_07198/PositiveUnboundedWaves.lean` | `IsPositiveUnboundedTravelingWave`, minimal speed $c_* = 2/\sqrt{s}$, Riccati slope classification, uniqueness modulo translation of $E_2 \to E_0$, and `minimal_speed_positive_unbounded_waves` |
| `Papers/arxiv_2605_07198/SignChangingWaves.lean` | Underdamped infinite oscillation as $\xi \to -\infty$, single-turning-point sign-changing waves, symmetric negative waves in $\overline{U}_2$, and `sign_changing_unbounded_waves` |

## Main Declarations & Source Correspondence

| Paper item (`arXiv:2605.07198v1`) | Lean declaration (`Papers.arxiv_2605_07198`) |
|:--- |:--- |
| Equations (1.1)–(1.3), (1.8) (`eq:UBTW-int1`–`3`, `eq:UBTW-int10`): reaction-diffusion PDE & profile ODE | `reaction`, `IsTravelingWavePDE`, `IsProfileSolution`, `isTravelingWavePDE_comp_iff`, `planarField`, `planarSol` |
| Energy display (`eq:UBTW-int5`) & Section 5 (`sec:UBTW-di`): energy dissipation & absence of bounded/front waves | `potential`, `energy`, `hasDerivAt_energy_planarSol`, `isProfileSolution_tendsto_zero_atTop`, `not_exists_front_traveling_wave`, `no_nontrivial_bounded_traveling_wave` |
| Definition 1 (`def:UBTW1`): positive unbounded traveling wave | `IsPositiveUnboundedTravelingWave` |
| Theorem 1 (`thm:UBTW1`): minimal speed $c_* = 2/\sqrt{s}$ and classification of positive unbounded waves | `minimalSpeed`, `minimal_speed_positive_unbounded_waves`, `exists_unique_mod_translate_type2_of_gt_minimalSpeed` |
| Theorem 2 (`thm:UBTW2`): oscillatory vs. single-turning-point sign-changing unbounded waves | `sign_changing_unbounded_waves`, `oscillating_atBot_of_isProfileSolution_ne_zero`, `existsUnique_turningPoint_signChangingWave` |
| Subsection 3.1, Equations (3.1)–(3.4) & center-manifold displays (`eq:UBTW-dyn1`–`8`): desingularization & center manifold at $E_0$ | `desingField`, `exists_desingTime_reparam`, `diagDesingField`, `exists_localCenterManifold`, `tendsto_mul_sq_of_positive_slowWedge` |
| Subsections 3.2–3.3, Equations (3.5)–(3.6) (`eq:UBTW-dyn9`–`14`): Poincaré compactification & chart $\overline{U}_1$ | `poincareLiftPlus`, `poincareProjPlus`, `poincareU1Field`, `poincareU1Field_inf_equilibria_cases`, `u1Equilibrium1_isSource`, `u1Equilibrium2_localManifolds`, `u1Equilibrium3_charRoots` |
| Subsections 3.4–3.5, Equations (3.7)–(3.8) (`eq:UBTW-dyn15`–`20`, `sub:UBTW-dyn6`): chart $\overline{U}_2$, blow-up of $E_6$, & symmetry | `poincareU2Field`, `poincareU2Field_inf_equilibria_cases`, `blowupU2Lambda1Field`, `blowupU2Lambda2Pos_origin_localManifolds`, `blowupU2Lambda2Neg_origin_localManifolds`, `not_tendsto_E6_of_u2_orbit`, `exists_negative_unbounded_waves_chartU2` |
