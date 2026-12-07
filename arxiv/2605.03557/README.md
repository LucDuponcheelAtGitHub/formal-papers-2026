# Local Interaction of Two Systems with Saddle-Node Bifurcations: Mutualistic and Mixed Cases (`arXiv:2605.03557v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the analytical normal-form theory, parameter symmetries and degeneracies,
equilibrium structure, local codimension-one and codimension-two bifurcations, periodic-orbit
branches, transient phase-plane geometry, and Appendix A boundary-value defining systems from
`arXiv:2605.03557v1`.

## Formalization Notes

The notes below record mathematical boundary conditions, missing normalization factors, interval-sign
conventions, typographical slips, and real cube-root power encodings identified during the Lean 4
formalization of

- Peter Ashwin, Claire Postlethwaite, and Jan Sieber, *"Local interaction of two systems with
  saddle-node bifurcations: mutualistic and mixed cases"*, `arXiv:2605.03557v1`
  (<https://arxiv.org/abs/2605.03557>, DOI: <https://doi.org/10.1088/1361-6544/ae788a>).

Items 1–8 below cite the compiled location in `arXiv:2605.03557v1` (`main-new.tex`), explain the
mathematical discrepancy on the paper's domain, point to a counterexample proved under standard Lean
axioms in `Papers/arxiv_2605_03557/Errata.lean`, and list the corresponding repaired statements;
Item 9 documents the Lean `Real.rpow` encoding preserving the real cube-root-squared formula Eq. (13)
for negative $\beta$.

---

### 1. Condition $\alpha + \beta \ne 0$ in the trace-zero equilibrium locus Eq. (5) (Section 2, lines 158–162 & Section 2.3, lines 241–245)

1. **Compiled location** (`arXiv:2605.03557v1`, Section 2, Eq. (5), lines 157–162):
   > We show in Section 2.3 that if we define
   > $$\lambda_{{\mathrm{Tr}}0}(\gamma,\alpha,\beta):=\frac{\gamma(\gamma+\alpha^2-\beta^2)}{(\alpha+\beta)^2}$$
   > then (4) has an equilibrium with trace zero precisely when
   > $\lambda=\lambda_{{\mathrm{Tr}}0}$.

   and Section 2.3 (lines 241–245):
   > First, we compute the parameter values required to have $\mathrm{Tr}(J)=0$. This requires
   > $x=-y$ at the equilibrium. It is straightforward to show that this occurs when
   > $x=-\gamma/(\alpha+\beta)$, and so $\lambda=\lambda_{{\mathrm{Tr}}0}$ where
   > $\lambda_{{\mathrm{Tr}}0}$ is given in (5).

2. **Mathematical explanation**:
   Subtracting the two equilibrium equations $x^2 - \lambda - \gamma + 2\alpha y = 0$ and
   $y^2 - \lambda + \gamma + 2\beta x = 0$ along the trace-zero line $y = -x$ gives the linear
   relation $(\alpha + \beta) x = -\gamma$. Solving for $x = -\gamma / (\alpha + \beta)$ requires
   $\alpha + \beta \ne 0$, which fails along the anti-diagonal $\alpha + \beta = 0$ inside the mixed
   regime $\alpha\beta < 0$. At $(\alpha, \beta) = (1, -1)$ (`IsMixed 1 (-1)`, $\alpha + \beta = 0$),
   no single value $L \in \mathbb{R}$ can characterize trace-zero equilibrium existence via
   $\lambda = L$:
   - For $\gamma = 1$, the compatibility condition $(\alpha + \beta)x = -\gamma$ becomes $0 = -1$,
     so **no** trace-zero equilibrium exists for any $\lambda \in \mathbb{R}$.
   - For $\gamma = 0$, the point $(1 + \sqrt{\lambda + 1},\, -(1 + \sqrt{\lambda + 1}))$ is a
     trace-zero equilibrium for **every** $\lambda \ge -1$ (so the trace-zero parameter locus in
     $\lambda$ is the half-line $[-1, \infty)$ rather than a single value).

3. **Lean counterexamples** (`Papers/arxiv_2605_03557/Errata.lean`):
   - `Papers.arxiv_2605_03557.erratum_lambdaTr0_none_at_gam_one`
   - `Papers.arxiv_2605_03557.erratum_lambdaTr0_continuum_at_gam_zero`

4. **Amended theorems** (`Papers/arxiv_2605_03557/NormalForm.lean`):
   - `Papers.arxiv_2605_03557.isEquilibrium_and_trace_zero_algebraic_iff` (division-free
     characterization for all $\alpha, \beta, \lambda, \gamma \in \mathbb{R}$)
   - `Papers.arxiv_2605_03557.isEquilibrium_and_trace_zero_iff` (under $\alpha + \beta \ne 0$)
   - `Papers.arxiv_2605_03557.exists_isEquilibrium_and_trace_zero_iff` (under
     $\alpha + \beta \ne 0$)
   - `Papers.arxiv_2605_03557.isEquilibrium_mu_and_trace_zero_iff` (under $\alpha + \beta \ne 0$)

---

### 2. Boundary $|\alpha| = |\beta|$ in canonical parameter-wedge reductions (Section 2.1, line 195)

1. **Compiled location** (`arXiv:2605.03557v1`, Section 2.1, line 195):
   > In the case $\alpha\beta>0$ we can thus further assume that $\alpha>\beta>0$. When
   > $\alpha\beta<0$, we can assume that $\alpha>0>\beta$ and $\alpha>|\beta|$.

2. **Mathematical explanation**:
   The discrete symmetries $(\alpha, \beta) \mapsto (-\alpha, -\beta)$ and
   $(\alpha, \beta) \mapsto (\beta, \alpha)$ together with positive isotropic rescaling
   $(\alpha, \beta) \mapsto (\rho\alpha, \rho\beta)$ ($\rho > 0$) generate the orbit
   `paramSymmetryOrbit α β`, which preserves the ratio $|\alpha| / |\beta|$ and hence leaves the
   locus $|\alpha| = |\beta|$ invariant:
   - At $(\alpha, \beta) = (1, 1)$ (`IsMutualistic 1 1`), every $(\alpha', \beta')$ in
     `paramSymmetryOrbit 1 1` satisfies $\alpha' = \beta'$, so $0 < \beta' < \alpha'$ cannot hold.
   - At $(\alpha, \beta) = (1, -1)$ (`IsMixed 1 (-1)`), every $(\alpha', \beta')$ in
     `paramSymmetryOrbit 1 (-1)` satisfies $|\alpha'| = |\beta'|$, so $\beta' < 0 < \alpha'$ with
     $|\beta'| < \alpha'$ cannot hold.

   On the full regimes $\alpha\beta > 0$ and $\alpha\beta < 0$, the canonical wedges are non-strict
   ($0 < \beta \le \alpha$, and $\beta < 0 < \alpha$ with $|\beta| \le \alpha$), becoming strict
   precisely when $|\alpha| \ne |\beta|$ (whose $\gamma = 0$ symmetries are analyzed in Section 2.2).

3. **Lean counterexamples** (`Papers/arxiv_2605_03557/Errata.lean`):
   - `Papers.arxiv_2605_03557.erratum_mutualistic_strict_wedge_counterexample`
   - `Papers.arxiv_2605_03557.erratum_mixed_strict_wedge_counterexample`

4. **Amended theorems** (`Papers/arxiv_2605_03557/SymmetryAndDegeneracy.lean`):
   - `Papers.arxiv_2605_03557.paramSymmetryOrbit`
   - `Papers.arxiv_2605_03557.exists_mem_paramSymmetryOrbit_mutualistic`
   - `Papers.arxiv_2605_03557.exists_mem_paramSymmetryOrbit_mutualistic_lt_iff`
   - `Papers.arxiv_2605_03557.exists_mem_paramSymmetryOrbit_mixed`
   - `Papers.arxiv_2605_03557.exists_mem_paramSymmetryOrbit_mixed_lt_iff`

---

### 3. Omitted $/ |\alpha + \beta|$ factor in the Hopf frequency $\omega$ and first Lyapunov coefficient $\ell_1$ (Section 2.3, Eq. (11), line 257)

1. **Compiled location** (`arXiv:2605.03557v1`, Section 2.3, Eq. (11), lines 255–260):
   > The criticality of the Hopf bifurcation can be computed using the first Lyapunov coefficient
   > $\ell_1$ [Kuznetsov 2004], which equals
   > $$\ell_1=\frac{4\beta\gamma}{\omega^3}\mbox{,\quad where\quad}\omega=\sqrt{\det(J)}=2\sqrt{-\gamma^2-\alpha\beta(\alpha+\beta)^2},$$
   > for the parameter range $\alpha>|\beta|>0>\beta$ we consider (see [Ashwin et al.] for computer
   > algebra script). ... We used the eigenvector basis
   > $((\omega,0)^\mathsf{T},J(\omega,0)^\mathsf{T})$ for (11), where $\omega$ is the imaginary part
   > of the critical eigenvalues at the Hopf bifurcation.

2. **Mathematical explanation**:
   At the trace-zero equilibrium $p_0 = (-\gamma / (\alpha + \beta),\, \gamma / (\alpha + \beta))$
   ($\alpha + \beta \ne 0$), the Jacobian determinant is
   $$\det(J) = 4(x_0 y_0 - \alpha\beta) = \frac{4\bigl(-\gamma^2 - \alpha\beta(\alpha + \beta)^2\bigr)}{(\alpha + \beta)^2},$$
   so its positive square root is
   $$\omega_{\mathrm{true}} = \sqrt{\det(J)} = \frac{2\sqrt{-\gamma^2 - \alpha\beta(\alpha + \beta)^2}}{|\alpha + \beta|} = \frac{\omega_{\mathrm{paper}}}{|\alpha + \beta|}.$$
   Equation (11) omits the factor $1 / |\alpha + \beta|$ whenever $|\alpha + \beta| \ne 1$. At
   $(\alpha, \beta, \gamma) = (31/10, -13/10, 1)$ inside the canonical mixed wedge
   ($\alpha + \beta = 9/5 \ne 1$), the trace-zero equilibrium $p_0 = (-5/9, 5/9)$ has
   $\omega_{\mathrm{true}} = \sqrt{30143}/45 \ne \sqrt{30143}/25 = \omega_{\mathrm{paper}}$, and
   `ODE.firstLyapunovKuznetsov` evaluated at `(1, 0)` (defined as
   $2\omega_{\mathrm{true}}\,\mathrm{Re}(c_1)$ in the `(1, 0)` basis, matching
   $2\omega_{\mathrm{true}}^{-1}\mathrm{Re}(c_1)$ in the rescaled $(\omega_{\mathrm{true}}, 0)$
   basis) equals $4\beta\gamma / \omega_{\mathrm{true}}^3$, differing
   from $4\beta\gamma / \omega_{\mathrm{paper}}^3$ by $|\alpha + \beta|^3 = 729 / 125$ while
   preserving the sign of $\ell_1$ (and thus the criticality characterization in line 262).

3. **Lean counterexample** (`Papers/arxiv_2605_03557/Errata.lean`):
   - `Papers.arxiv_2605_03557.erratum_hopf_frequency_and_l1_counterexample`

4. **Amended theorems** (`Papers/arxiv_2605_03557/HopfAndBautin.lean`):
   - `Papers.arxiv_2605_03557.hopfOmega` and `Papers.arxiv_2605_03557.isHopfLinear_traceZeroEq_iff`
   - `Papers.arxiv_2605_03557.firstLyapunov_traceZeroEq_unit`,
     `Papers.arxiv_2605_03557.firstLyapunov_traceZeroEq_omega_basis`, and
     `Papers.arxiv_2605_03557.firstLyapunov_traceZeroEq_arbitrary_basis`

---

### 4. Sign-reversed Takens–Bogdanov interval $(\gamma_{\mathrm{TB}-}, \gamma_{\mathrm{TB}+})$ when $\alpha + \beta < 0$ and Bautin point $\gamma = 0$ (Section 2.3, lines 250–253 & 272)

1. **Compiled location** (`arXiv:2605.03557v1`, Section 2.3, Eq. (10) and line 272):
   > $$\gamma=\gamma_{TB\pm}\equiv \pm\sqrt{-\alpha\beta}(\alpha+\beta),$$
   > ... In these new parameters $\mu,\gamma,\alpha,\beta$ there is a Hopf bifurcation at $\mu=0$ for
   > any $\alpha\beta<0$ and any $\gamma_{TB-}<\gamma<\gamma_{TB+}$.

2. **Mathematical explanation**:
   Because $\gamma_{\mathrm{TB}\pm} = \pm\sqrt{-\alpha\beta}(\alpha + \beta)$ carries the signed
   factor $\alpha + \beta$, whenever $\alpha\beta < 0$ and $\alpha + \beta < 0$ we have
   $\gamma_{\mathrm{TB}+} < 0 < \gamma_{\mathrm{TB}-}$, making the open interval
   $\{\gamma \in \mathbb{R} \mid \gamma_{\mathrm{TB}-} < \gamma < \gamma_{\mathrm{TB}+}\}$ empty.
   For instance, at $(\alpha, \beta) = (1, -2)$ (`IsMixed 1 (-2)`, $\alpha + \beta = -1 < 0$),
   $\gamma_{\mathrm{TB}+} = -\sqrt{2} < \sqrt{2} = \gamma_{\mathrm{TB}-}$, even though
   `vectorFieldMu 1 (-2) 0 0` has a trace-zero Hopf equilibrium at $(0, 0)$ with frequency
   $\omega = 2\sqrt{2}$. Across all $\alpha\beta < 0$ with $\alpha + \beta \ne 0$, the sign-invariant
   Hopf linear-center range is $|\gamma| < \sqrt{-\alpha\beta}|\alpha + \beta|$ (which coincides with
   $\gamma_{\mathrm{TB}-} < \gamma < \gamma_{\mathrm{TB}+}$ when $\alpha + \beta > 0$). Moreover, at
   $\gamma = 0$ inside this range (e.g., at $(\alpha, \beta) = (31/10, -13/10)$), $\ell_1 = 0$
   vanishes (the codimension-two Bautin point noted in line 263), so non-degenerate codimension-one
   Andronov–Hopf bifurcation additionally requires $\gamma \ne 0$.

3. **Lean counterexample** (`Papers/arxiv_2605_03557/Errata.lean`):
   - `Papers.arxiv_2605_03557.erratum_gammaTB_interval_empty_of_add_neg`

4. **Amended theorems** (`Papers/arxiv_2605_03557/SaddleNodeAndCusp.lean`,
   `Papers/arxiv_2605_03557/HopfAndBautin.lean`, and
   `Papers/arxiv_2605_03557/HopfPeriodicOrbits.lean`):
   - `Papers.arxiv_2605_03557.gammaTB_ordering_of_add_pos`,
     `Papers.arxiv_2605_03557.gammaTB_ordering_of_add_neg`, and
     `Papers.arxiv_2605_03557.abs_lt_gammaTB_iff_sq_lt`
   - `Papers.arxiv_2605_03557.isHopfLinear_traceZeroEq_iff`,
     `Papers.arxiv_2605_03557.bautin_at_zero`,
     `Papers.arxiv_2605_03557.bautin_traceZeroEq_at_zero`, and
     `Papers.arxiv_2605_03557.bautinSecondLyapunov_ne_zero_iff`
   - `Papers.arxiv_2605_03557.exists_hopf_periodic_branch_vectorFieldMu`,
     `Papers.arxiv_2605_03557.supercritical_hopf_periodic_orbits_of_gam_pos`, and
     `Papers.arxiv_2605_03557.subcritical_hopf_periodic_orbits_of_gam_neg`

---

### 5. Typographical slip $\mu > 0$ for $\gamma > 0$ in the supercritical Hopf discussion (Section 4.2, line 442)

1. **Compiled location** (`arXiv:2605.03557v1`, Section 4.2, line 442):
   > For $\mu>0$, the Hopf bifurcation is supercritical.

2. **Mathematical explanation**:
   In context with line 439 (*"We begin with those that occur for $\gamma<0$"*) and Section 2.3
   lines 262 & 272 (*"the Hopf bifurcation is supercritical for $\gamma>0$ and subcritical for
   $\gamma<0$"*, *"there is a Hopf bifurcation at $\mu=0$"*), $\mu > 0$ in line 442 is a
   typographical slip for $\gamma > 0$ (at $\mu = 0$). Whenever $\alpha + \beta \ne 0$ and $\mu > 0$,
   `vectorFieldMu α β mu gam` has no equilibrium with zero Jacobian trace, and therefore no Hopf
   equilibrium (`ODE.IsHopfLinear`) exists at any $\mu > 0$.

3. **Lean counterexample** (`Papers/arxiv_2605_03557/Errata.lean`):
   - `Papers.arxiv_2605_03557.erratum_no_hopf_for_mu_pos`

4. **Amended theorems** (`Papers/arxiv_2605_03557/NormalForm.lean` and
   `Papers/arxiv_2605_03557/HopfPeriodicOrbits.lean`):
   - `Papers.arxiv_2605_03557.isEquilibrium_mu_and_trace_zero_iff`
   - `Papers.arxiv_2605_03557.supercritical_hopf_periodic_orbits_of_gam_pos` and
     `Papers.arxiv_2605_03557.subcritical_hopf_periodic_orbits_of_gam_neg`

---

### 6. Sign convention in the departure angle expression $4\psi/\pi - 1$ (Section 5, line 528)

1. **Compiled location** (`arXiv:2605.03557v1`, Section 5, line 528):
   > We use this exit position to define an `departure angle' for each trajectory, which varies
   > linearly from $-1$ to $0$ from left to right along the top of the box, and from $0$ to $+1$ from
   > top to bottom along the right-hand side of the box. More precisely, we measure the angle $\psi$
   > from the bottom left corner to the exit point of each trajectory on the right or top side of the
   > box and characterise each trajectory that exits these sides with the scalar quantity
   > $4\psi/\pi-1$ which is in the interval $[-1,1]$.

2. **Mathematical explanation**:
   Measuring the polar angle $\psi(x, y) = \arg((x + 10) + i(y + 10)) \in [0, \pi/2]$ from the
   bottom-left corner $(-10, -10)$ of $[-10, 10]^2$ gives $\psi(-10, 10) = \pi/2$ at the top-left
   corner, $\psi(10, 10) = \pi/4$ at the top-right corner, and $\psi(10, -10) = 0$ at the
   bottom-right corner. Consequently, $4\psi/\pi - 1$ evaluates to $+1$ (rather than $-1$) at
   $(-10, 10)$, decreases strictly from $+1$ to $0$ from left to right along the top edge, and
   evaluates to $-1$ (rather than $+1$) at $(10, -10)$. Reversing the sign to $1 - 4\psi/\pi$
   restores the stated corner values $(-10, 10) \mapsto -1$, $(10, 10) \mapsto 0$,
   $(10, -10) \mapsto +1$ and strict monotonicity along both exit faces (affine-linear in $\psi$ and
   strictly monotone in the edge coordinate).

3. **Lean counterexample** (`Papers/arxiv_2605_03557/Errata.lean`):
   - `Papers.arxiv_2605_03557.erratum_departureAngle_paper_sign_reversed`

4. **Amended theorems** (`Papers/arxiv_2605_03557/PhasePlaneDynamics.lean`):
   - `Papers.arxiv_2605_03557.departurePsi` and `Papers.arxiv_2605_03557.departureAngle`
   - `Papers.arxiv_2605_03557.departureAngle_top_left`,
     `Papers.arxiv_2605_03557.departureAngle_top_right`,
     `Papers.arxiv_2605_03557.departureAngle_bottom_right`
   - `Papers.arxiv_2605_03557.strictMonoOn_departureAngle_top_edge`,
     `Papers.arxiv_2605_03557.strictAntiOn_departureAngle_right_edge`,
     `Papers.arxiv_2605_03557.departureAngle_mem_exit_edges`

---

### 7. Omitted time-derivative overdot $\dot u_{\mathrm{r}}(t)$ in the integral phase conditions (Appendix A, Eq. (21) & SNICeroclinic phase condition, lines 759–761, 780, & 806)

1. **Compiled location** (`arXiv:2605.03557v1`, Appendix A, Eq. (21) and its SNICeroclinic
   counterpart, lines 759–761, 780, & 806):
   > $$0=\int_0^1 u_{\mathrm{r}}(t)^\mathsf{T} u(t)\,\mathrm{d}t + u_+^\mathsf{T}\left[\frac{u_+}{2}-u_{\mathrm{r},+}\right] - u_-^\mathsf{T}\left[\frac{u_-}{2}-u_{\mathrm{r},-}\right].$$
   > In (21) the variables $[0,1]\ni t\mapsto u_{\mathrm{r}}(t)\in\mathbb{R}^{n_u}$ and
   > $u_{\mathrm{r},\pm}\in\mathbb{R}^{n_u}$ are reference solutions. At the initial step of the
   > continuation they are equal to the initial guess ... The initial values for the orbit segment
   > $u(\cdot)$ and all variables are extracted from a periodic orbit of moderately large period ...

2. **Mathematical explanation**:
   Equation (21) and the corresponding SNICeroclinic integral phase condition omit the
   time-derivative overdot on $\dot u_{\mathrm{r}}(t)$ inside the integral. When
   $(u_{\mathrm{r}}, u_{\mathrm{r},\pm})$ is set equal to a periodic initial guess $(u, u_\pm)$
   ($u_{\mathrm{r}}(0) = u_{\mathrm{r}}(1)$, as described in lines 761 and 780), the boundary terms
   in the printed expression cancel identically and leave
   $\int_0^1 \|u_{\mathrm{r}}(t)\|_2^2\,\mathrm{d}t > 0$ for every continuous nonzero periodic orbit
   (for example, evaluating to $1 \ne 0$ on $u_{\mathrm{r}}(t) = (\cos(2\pi t), \sin(2\pi t))$).
   Restoring the time derivative $\dot u_{\mathrm{r}}(t)$ yields, via integration by parts on
   $[0, 1]$,
   $$\int_0^1 \dot u_{\mathrm{r}}(t)^\mathsf{T} u(t)\,\mathrm{d}t + u_+^\mathsf{T}\left[\frac{u_+}{2}-u_{\mathrm{r},+}\right] - u_-^\mathsf{T}\left[\frac{u_-}{2}-u_{\mathrm{r},-}\right] = \int_0^1 \bigl(u(t)-u_{\mathrm{r}}(t)\bigr)^\mathsf{T}\dot u(t)\,\mathrm{d}t,$$
   which vanishes identically at $u = u_{\mathrm{r}}$ and has derivative
   $\int_0^1 \|\dot u_{\mathrm{r}}(t)\|_2^2\,\mathrm{d}t > 0$ along autonomous time shifts.

3. **Lean counterexample** (`Papers/arxiv_2605_03557/Errata.lean`):
   - `Papers.arxiv_2605_03557.erratum_phaseConditionPrinted_periodic_self_nonzero`

4. **Amended definitions and theorems** (`Papers/arxiv_2605_03557/DefiningBVP.lean`):
   - `Papers.arxiv_2605_03557.phaseConditionPrinted` and
     `Papers.arxiv_2605_03557.phaseConditionRef`
   - `Papers.arxiv_2605_03557.phaseConditionRef_eq_integral` and
     `Papers.arxiv_2605_03557.phaseConditionRef_self_eq_zero`
   - `Papers.arxiv_2605_03557.hasDerivAt_phaseConditionRef_shift` and
     `Papers.arxiv_2605_03557.integral_euclidDot_deriv_pos`
   - `Papers.arxiv_2605_03557.phaseConditionPrinted_periodic_self_eq_norm_sq` and
     `Papers.arxiv_2605_03557.phaseConditionPrinted_periodic_self_pos`

---

### 8. Reversed Hopf existence inequality $x^2 > -\alpha\beta$ and $\gamma^2 > -\alpha\beta(\alpha+\beta)^2$ (Section 2.3, line 245)

1. **Compiled location** (`arXiv:2605.03557v1`, Section 2.3, line 245):
   > In the mixed case $\alpha\beta<0$, Hopf bifurcations will occur when $x^2>-\alpha\beta$, that
   > is, when $\gamma^2>-\alpha\beta(\alpha+\beta)^2$.

2. **Mathematical explanation**:
   Along the trace-zero line $y = -x$, the Jacobian determinant is
   $\det(J) = 4(xy - \alpha\beta) = -4(x^2 + \alpha\beta)$. Hence Hopf linearizations
   ($\det(J) > 0$) occur when $x^2 < -\alpha\beta$, i.e.,
   $\gamma^2 < -\alpha\beta(\alpha + \beta)^2$ (when $\alpha + \beta \ne 0$), whereas the printed
   reversed inequalities $x^2 > -\alpha\beta$ and $\gamma^2 > -\alpha\beta(\alpha + \beta)^2$
   correspond to $\det(J) < 0$ (a Lyapunov-unstable neutral saddle). For instance, at
   $(\alpha, \beta, \gamma) = (31/10, -13/10, 4)$ inside the canonical mixed wedge
   ($\alpha > |\beta| > 0 > \beta$), the trace-zero equilibrium $p_0 = (-20/9, 20/9)$ satisfies
   $x_0^2 = 400/81 > 403/100 = -\alpha\beta$ and
   $\gamma^2 = 16 > 32643/2500 = -\alpha\beta(\alpha + \beta)^2$, yet
   $\det(J) = -7357/2025 < 0$, so $p_0$ is an unstable neutral saddle rather than a Hopf point.
   (Note that line 253 immediately thereafter states the correct characterization in terms of
   $\gamma_{\mathrm{TB}-} < \gamma < \gamma_{\mathrm{TB}+}$, subject to Item 4 when
   $\alpha + \beta < 0$.)

3. **Lean counterexample** (`Papers/arxiv_2605_03557/Errata.lean`):
   - `Papers.arxiv_2605_03557.erratum_hopf_inequality_reversed_counterexample`

4. **Amended theorems** (`Papers/arxiv_2605_03557/HopfAndBautin.lean`):
   - `Papers.arxiv_2605_03557.isNeutralSaddle_traceZeroEq_iff`
   - `Papers.arxiv_2605_03557.isHopfLinear_traceZeroEq_iff`

---

### 9. Real cube-root-squared encoding $|\alpha|^{2/3}, |\beta|^{2/3}$ in the cusp locus Eq. (13) (Section 2.4, line 285)

1. **Compiled location** (`arXiv:2605.03557v1`, Section 2.4, Eq. (13), lines 284–286):
   > $$(\lambda_C,\gamma_C)=\left(\frac{3}{2}\alpha^{2/3}\beta^{2/3}(\alpha^{2/3}+\beta^{2/3}),\, \frac{3}{2}\alpha^{2/3}\beta^{2/3}(\alpha^{2/3}-\beta^{2/3})\right).$$

2. **Mathematical explanation**:
   In the mixed regime ($\alpha > 0 > \beta$), $\alpha^{2/3}$ and $\beta^{2/3}$ denote the squared real
   cube roots $(\sqrt[3]{\alpha})^2$ and $(\sqrt[3]{\beta})^2$, which are positive for both signs
   of $\alpha$ and $\beta$ and solve the cusp condition $x^3 = \alpha^2 \beta$ via
   $x_C = \mathrm{sgn}(\beta)\,|\alpha|^{2/3}|\beta|^{1/3}$ and
   $y_C = \alpha\beta / x_C = \mathrm{sgn}(\alpha)\,|\alpha|^{1/3}|\beta|^{2/3}$. In Mathlib,
   `Real.rpow r (2 / 3 : ℝ)` evaluates negative bases $r < 0$ via the principal complex branch
   $\cos(2\pi/3)|r|^{2/3} = -\tfrac{1}{2}|r|^{2/3}$ rather than $(\sqrt[3]{r})^2$. Encoding
   $(\sqrt[3]{\alpha})^2$ and $(\sqrt[3]{\beta})^2$ as `|α| ^ (2 / 3 : ℝ)` and `|β| ^ (2 / 3 : ℝ)`
   preserves the real cube-root-squared semantics across the entire mixed regime $\beta < 0$ while
   coinciding with `α ^ (2 / 3 : ℝ)` and `β ^ (2 / 3 : ℝ)` for $\alpha, \beta \ge 0$.

3. **Formalized definitions and theorems** (`Papers/arxiv_2605_03557/SaddleNodeAndCusp.lean`):
   - `Papers.arxiv_2605_03557.cuspX`, `Papers.arxiv_2605_03557.cuspLambda`, and
     `Papers.arxiv_2605_03557.cuspGamma`
   - `Papers.arxiv_2605_03557.cuspLambda_of_nonneg` and
     `Papers.arxiv_2605_03557.cuspGamma_of_nonneg`
   - `Papers.arxiv_2605_03557.cuspX_pow_three`,
     `Papers.arxiv_2605_03557.snParam_cuspX`,
     `Papers.arxiv_2605_03557.deriv_snParam_eq_zero_iff_cuspX`, and
     `Papers.arxiv_2605_03557.eqQuarticX_triple_root_iff_cusp`

## Source & Attribution

- **Title**: *Local interaction of two systems with saddle-node bifurcations: mutualistic and mixed cases*
- **Author(s)**: Peter Ashwin, Claire Postlethwaite, Jan Sieber
- **Copyright**: Copyright © 2026 Peter Ashwin, Claire Postlethwaite, Jan Sieber (retained under CC BY 4.0).
- **Source**: <https://arxiv.org/abs/2605.03557> (`arXiv:2605.03557v1`); DOI: <https://doi.org/10.1088/1361-6544/ae788a>; *Nonlinearity*
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (<https://creativecommons.org/licenses/by/4.0/>, legal code: <https://creativecommons.org/licenses/by/4.0/legalcode>)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see <https://creativecommons.org/licenses/by/4.0/legalcode>).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Foundations

- **Axioms**: Every declaration in `Papers.arxiv_2605_03557` and in the supporting planar normal-form modules under `PaperLib/Analysis/ODE/PlanarNormalForm/` is proved under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with no external megatheorems and no unproved conjecture hypotheses.
- **Formalized content**:
  - **Section 1 & Section 2 (Normal Form, Symmetries, & Degeneracies)**: scalar saddle-node (`\dot x = x^2 + \lambda`, Eq. (1)) and circle SNIC (`\dot x = (\cos x + 1) + \lambda`, Eq. (2)) normal forms; geometric-multiplicity dichotomy for `2 \times 2` Jacobians with double eigenvalue zero; full perturbed normal form Eq. (3), quadratic normal form Eq. (4), and trace-shifted form Eq. (6); mutualistic (`\alpha\beta > 0`), mixed (`\alpha\beta < 0`), and degenerate (`\alpha\beta = 0`) regimes; polar/isotropic rescaling Eq. (7), space-time negation, coordinate swap conjugacy, and canonical parameter wedges; skew-product decoupling (`\alpha\beta = 0`), anti-diagonal reversing symmetry Eq. (8) (resonant saddles, symmetric attractor/repellor pairs, neutrally stable periodic-orbit families), and diagonal swap symmetry Eq. (9) (including cubic symmetry persistence vs. quartic breaking).
  - **Sections 2.3–2.4, Section 3, & Section 4 (Equilibria & Local Codimension-1/2 Bifurcations)**: degree-four polynomial reduction `eqQuarticX` / `eqQuarticY`, equilibrium bound `\le 4` and even parity `\{0, 2, 4\}` away from saddle-node curves, concrete `0`-, `2`-, and `4`-equilibrium witnesses across mutualistic and mixed regimes; mutualistic exclusion of Hopf and Takens–Bogdanov bifurcations; Takens–Bogdanov locus Eq. (10) with rank-one nilpotent Jordan blocks and tangency of the saddle-node curve to `\mu = 0`; saddle-node locus parametrization `(snLambda, snGamma, snY)` on `x \ne 0` with global injectivity and strict disjointness of the `x > 0` and `x < 0` curves; cusp locus Eq. (13) (encoding real cube-root-squared powers as `|\alpha|^{2/3}, |\beta|^{2/3}`) characterizing singular points of the saddle-node curve and non-degenerate triple roots of `eqQuarticX`; repaired Hopf frequency `\omega` and first Lyapunov coefficient Eq. (11), crossing speed `-2(\alpha + \beta)/\omega^2`, supercritical (`\gamma > 0 \implies \mu(r) < 0`, `0 < \det M(r) < 1`) and subcritical (`\gamma < 0 \implies \mu(r) > 0`, `\det M(r) > 1`) periodic-orbit branches via the general-coordinate planar Poincaré–Andronov–Hopf theorem, and exact Bautin second Lyapunov coefficient `-(\alpha + \beta) / (64 \alpha^3 \beta)` at `\gamma = \lambda = 0` (coinciding with `\gamma = \mu = 0` when `\alpha + \beta \ne 0`; nonzero for `\alpha\beta < 0` iff `\beta \ne \pm\alpha`, i.e., `\alpha + \beta \ne 0`).
  - **Section 5 (Phase-Plane Geometry & Transients)**: Bendixson obstruction showing every periodic orbit crosses `x + y = 0`; strict outward flux along the left/bottom vs. top/right faces of `[-10, 10]^2` forcing escape trajectories to exit through the top or right edges; departure-angle geometry and strict monotonicity on both exit faces; local Hurwitz trapping neighborhoods inside `[-10, 10]^2`; and explicit finite-time Riccati blow-up above the threshold `x + y`.
  - **Section 4.3 & Appendix A (Defining BVP Systems)**: autonomous `[0, 1]` orbit segments Eq. (15) and flow/physical-time equivalences; existence and uniqueness of the oriented right/left saddle-node nullvectors Eq. (22) (plus sharpness of transversal non-degeneracy `\mathrm{Tr}(J) \ne 0` against Takens–Bogdanov points); existence and uniqueness of the oriented stable saddle eigenvector in Appendix A; integration-by-parts identity and time-shift transversality for the derivative-weighted reference phase conditions (Appendix A, Eq. (21) and its SNICeroclinic counterpart); structural properties of the non-central SNIC (`s_- > 0`, `s_+ = 0 \iff u_+ - u_{\mathrm{sn}} \in \mathrm{range}(J)`, endpoint distance `|s_-| + \|u_+ - u_{\mathrm{sn}}\|_2`) and SNICeroclinic (`s_\pm > 0`, endpoint distance `s_- + s_+`) defining systems; and mixed-regime coexistence, SNIC, and SNICeroclinic defining-system witnesses at `(\alpha, \beta) = (31/10, -13/10)`.
- **Numerical continuation & empirical figures**: Global homoclinic, SNIC, and saddle-node-of-periodic-orbits (SNPO) curves in Figures 1–7 are explicitly described in `arXiv:2605.03557v1` (Sections 4–5 and Appendix A) as numerical `COCO` continuation branches and grid integrations without closed-form analytical expressions (including the informal numerical observation in Section 4.1 regarding termination of the SNPO branch at the SNICeroclinic point); their mathematical boundary-value defining equations (`Appendix A`) and qualitative phase-plane constraints (`Section 5`) are formalized in `DefiningBVP.lean` and `PhasePlaneDynamics.lean`.
- **Statement discrepancies**: Minor missing hypotheses, normalization factors, interval-sign conventions, and typographical slips in `arXiv:2605.03557v1` are documented with counterexamples and amended statements in `## Formalization Notes` and `Papers/arxiv_2605_03557/Errata.lean`.

## Module Map

| Module | Contents |
|:--- |:--- |
| `Papers/arxiv_2605_03557/NormalForm.lean` | Scalar/circle motivating normal forms (Eqs. (1)–(2)), double-zero eigenvalue dichotomy, planar vector fields Eqs. (3)–(6), regime predicates, smoothness, Jacobian, and trace-zero curve Eq. (5). |
| `Papers/arxiv_2605_03557/Equilibria.lean` | Quartic equilibrium reduction, `≤ 4` bound and even count `{0, 2, 4}`, Hurwitz stability vs. saddle instability, and concrete mutualistic/mixed regime witnesses. |
| `Papers/arxiv_2605_03557/SymmetryAndDegeneracy.lean` | Rescaling Eq. (7), discrete space-time negation and coordinate swap symmetries, canonical parameter wedges, skew-product `αβ = 0`, reversing symmetry Eq. (8), and swap symmetry Eq. (9). |
| `Papers/arxiv_2605_03557/SaddleNodeAndCusp.lean` | Mutualistic no-Hopf/no-TB theorem, Takens–Bogdanov locus Eq. (10) & nilpotent Jordan blocks, saddle-node locus injectivity & branch disjointness, TB tangency, and cusp locus Eq. (13). |
| `Papers/arxiv_2605_03557/HopfAndBautin.lean` | Hopf vs. neutral-saddle classification, repaired `ω` and Eq. (11), basis-scaling sign invariance, crossing speed, equilibrium stability transition, and Bautin second Lyapunov coefficient at `γ = λ = 0` (and `γ = μ = 0` when `α + β ≠ 0`). |
| `Papers/arxiv_2605_03557/HopfPeriodicOrbits.lean` | General mixed-regime Hopf periodic-orbit branch theorem, canonical-wedge supercritical (`γ > 0`) and subcritical (`γ < 0`) Floquet stability theorems, and `(31/10, -13/10, ±1)` witnesses. |
| `Papers/arxiv_2605_03557/PhasePlaneDynamics.lean` | Bendixson `x + y = 0` crossing, `[-10, 10]^2` boundary flux and top/right exit faces, departure angle monotonicity, local trapping balls, and finite-time Riccati blow-up. |
| `Papers/arxiv_2605_03557/DefiningBVP.lean` | Appendix A orbit segments Eq. (15), unique saddle-node nullvectors Eq. (22) and saddle stable eigenvector, integration-by-parts phase condition (Eq. (21)), non-central SNIC / SNICeroclinic defining systems, and mixed-case witnesses. |
| `Papers/arxiv_2605_03557/Errata.lean` | Counterexamples under standard Lean axioms for Items 1–8 recorded in `## Formalization Notes`. |

### Supporting `PaperLib` Modules

- `PaperLib/Analysis/ODE/PlanarNormalForm/Basic.lean`: planar Hopf eigenbasis, directional jets, Guckenheimer–Holmes & Kuznetsov first Lyapunov coefficients, and complex Taylor jet bridge.
- `PaperLib/Analysis/ODE/PlanarNormalForm/Bautin.lean`: fifth-order Poincaré–Birkhoff Bautin second Lyapunov coefficient `ODE.bautinSecondLyapunov` (`ODE.bautinSecondLyapunov_quadratic`, `ODE.bautinSecondLyapunov_quintic`) and benchmark oscillator witnesses.
- `PaperLib/Analysis/ODE/PlanarNormalForm/Symmetry.lean`: planar time-reversing symmetries, Floquet monodromy invariants (`det = 1`, `trace = 2`), symmetric periodic-orbit continuation, quadratic rescaling, and `[0, 1]` orbit segments.
- `PaperLib/Analysis/ODE/PlanarNormalForm/CrossingSpeed.lean`: Hopf eigenvalue real-part crossing speed `ODE.hopfCrossSpeed` and affine eigenbasis invariance of `ODE.firstLyapunovGH` and `ODE.hopfCrossSpeed`.
- `PaperLib/Analysis/ODE/PlanarNormalForm/Variational.lean`: variation-of-constants integral identity `ODE.integral_eq_of_hasDerivAt_stdHopfMatrix`, second-order variational solution `ODE.u2HopfSol`, and third-variation radial integral `ODE.integral_hopf_third_variation_fst` for normalized planar Hopf families.
- `PaperLib/Analysis/ODE/PlanarNormalForm/ReturnMap.lean`: Hadamard division, blown-up Poincaré return map, and `C^3` periodic-orbit branch `ODE.exists_canonicalHopf_return_branch`.
- `PaperLib/Analysis/ODE/PlanarNormalForm/HopfBifurcation.lean`: period-integrated trace jet formula `I''(0) = (8π/ω) Re(c₁)`, general-coordinate planar Poincaré–Andronov–Hopf theorem `ODE.exists_planar_hopf_bifurcation` with Floquet determinant stability exchange, and supercritical/subcritical/linear-center witnesses.
