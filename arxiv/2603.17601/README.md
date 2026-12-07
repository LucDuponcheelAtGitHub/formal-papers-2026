# An Optimal Control Approach to Nonlinear Wave Speed Selection in Reaction–Diffusion Equations

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the analytical theory, variational bounds, optimality systems, asymptotic
expansions, and model benchmarks of `arXiv:2603.17601v1` inside `namespace Papers.arxiv_2603_17601`.

## Formalization Notes

The notes below record mathematical statement and display discrepancies encountered while formalizing
Rebecca M. Crossley, Carles Falcó, and Ruth E. Baker, *"An Optimal Control Approach to Nonlinear
Wave Speed Selection in Reaction–Diffusion Equations"*, `arXiv:2603.17601v1`
(https://arxiv.org/abs/2603.17601; `main.tex`). Each item below
pertains to compiled LaTeX prior to `\end{document}` and pairs a counterexample in
`namespace Papers.arxiv_2603_17601` (under the paper's standing assumptions) with the repaired
statement proved under standard Lean axioms.

---

### 1. Section 2: Omitted Square on $D(\boldsymbol{u})$ in the Intermediate $\partial \mathcal{H}/\partial v$ Display

- **Compiled location**: `main.tex`, line 348 (unnumbered display
  immediately preceding `\label{eq:v3}` on line 352) in `arXiv:2603.17601v1`.
- **Printed statement**: Differentiating the Hamiltonian
  $$\mathcal{H}[u_1, v; \tilde{\boldsymbol{u}}, \boldsymbol{\omega}] = -\tfrac{1}{2}\phi(u_1) D(\boldsymbol{u})^2 v(u_1)^2 + c v(u_1) D(\boldsymbol{u}) \varphi(u_1) - D(\boldsymbol{u}) f(\boldsymbol{u}) \varphi(u_1) + \frac{\boldsymbol{\omega}^\top \cdot \mathbf{g}(\boldsymbol{u})}{c v(u_1)}$$
  with respect to $v$, line 348 writes
  $$\frac{\partial \mathcal{H}}{\partial v} = -\phi(u_1) D(\boldsymbol{u}) v(u_1) + c D(\boldsymbol{u}) \varphi(u_1) - \frac{\boldsymbol{\omega}^\top \cdot \mathbf{g}(\boldsymbol{u})}{c v(u_1)^2} = 0,$$
  omitting the exponent $2$ on $D(\boldsymbol{u})$ in the first term (whereas multiplying by $v^2$
  in `\label{eq:v3}` on line 352 restores $-\phi(u_1) D(\boldsymbol{u})^2 v(u_1)^3$).
- **Counterexample and amended statement (`OptimalControl.lean`)**:
  - Disproved whenever $c \neq 0$, $v \neq 0$, $\phi(u_1) \neq 0$, $D(u_1, u_2) \neq 0$, and
    $D(u_1, u_2) \neq 1$ in `waveHamiltonian_deriv_control_ne_linear_D`, and refuted on positive
    data ($c = 1, v = 1, \phi = 1, D = 2$) in `not_forall_deriv_waveHamiltonian_control_eq_linear_D`.
  - Repaired derivative $-\phi(u_1) D(u_1, u_2)^2 v + c D(u_1, u_2)\varphi(u_1) - \langle \omega, g(u_1, u_2)\rangle / (c v^2)$
    and equivalence with `\label{eq:v3}` proved in `hasDerivAt_waveHamiltonian_control`,
    `deriv_waveHamiltonian_control`, and `waveHamiltonian_deriv_control_eq_zero_iff_cubic`.

---

### 2. Section 3: Back-Edge Integration Anchor $\bar{u} = 1$ in $\hat{\varphi}$

- **Compiled location**: `main.tex`, line 441 (referring to
  `\label{eq:hat_varphi}` on line 417) in `arXiv:2603.17601v1`.
- **Printed statement**: Substituting the linear back-edge ansatz $p(u) = r(1 - u)$ ($r > 0$) into
  `\label{eq:hat_varphi}`, $\hat{\varphi}(u) = \exp\bigl(-c \int_{\bar{u}}^u \frac{\mathrm{d}q}{D(q)v(q)}\bigr)$,
  line 441 states that setting $\bar{u} = 1$ gives $\hat{\varphi}(u) = (1 - u)^{c/r}$. Because
  $(r(1 - q))^{-1}$ has a non-integrable simple pole at $q = 1$, anchoring the integral literally at
  $\bar{u} = 1$ diverges on $[u, 1]$ for every $u < 1$.
- **Counterexample and amended statement (`VariationalPrinciple.lean`)**:
  - Non-integrability on $u..1$ for $r \neq 0$ and $u < 1$ proved in
    `not_intervalIntegrable_backEdge_at_one`.
  - For any anchor $\bar{u} < 1$ (including any interior point $\bar{u} \in (0, 1)$ as specified in
    line 419, or $\bar{u} = 0$) and any $u < 1$ with $r \neq 0$,
    $\exp\bigl(-c \int_{\bar{u}}^u (r(1 - q))^{-1}\,\mathrm{d}q\bigr) = ((1 - u)/(1 - \bar{u}))^{c/r}$
    is proved in `exp_neg_mul_integral_backEdge_eq` (recovering $(1 - u)^{c/r}$ at $\bar{u} = 0$).

---

### 3. Subsection 3.2: First Argument of the Second Beta Term in $F(\beta)$

- **Compiled location**: `main.tex`, line 521 (first line of
  `\label{eq:F_wound}`) in `arXiv:2603.17601v1`.
- **Printed statement**: For $D(u) = u^m$ and $f(u) = u(1 - u^n)$, line 521 writes
  $$F(\beta) = \frac{\beta}{\mathrm{B}(2 - \beta, 2 + \beta)}\Bigl[\mathrm{B}(m - \beta + 2, \beta + 1) - \mathrm{B}(m + n - \beta + 1, \beta + 1)\Bigr],$$
  whereas expanding $D(u)f(u)u^{-\beta}(1 - u)^\beta = u^{m + 1 - \beta}(1 - u)^\beta - u^{m + n + 1 - \beta}(1 - u)^\beta$
  gives $\mathrm{B}(m + n - \beta + 2, \beta + 1)$ for the second term (matching
  $\Gamma(m + n - \beta + 2)/\Gamma(m + n + 3)$ on line 522). At $n = 1$ (Porous–Fisher), the
  printed line-521 expression vanishes identically.
- **Counterexample and amended statement (`ScalarModels.lean`)**:
  - Identical vanishing at $n = 1$ and strict inequality for all $m \in \mathbb{N}$, $n \ge 1$, and
    $\beta \in (0, 2)$ proved in `woundPrintedBetaFormula_one_right`,
    `woundPrintedBetaFormula_lt_betaVariationalFunctional`, `betaVariationalFunctional_wound_ne_printed`,
    and `not_forall_betaVariationalFunctional_wound_eq_printed`.
  - Repaired Beta difference and Gamma closed form proved in `betaVariationalFunctional_wound_eq_beta`
    and `betaVariationalFunctional_wound_eq_woundVariationalFormula`.

---

### 4. Subsection 3.2: Factor of $2$ in the $m = 2$ Porous–Fisher Wave-Speed Bound

- **Compiled location**: `main.tex`, line 552 in `arXiv:2603.17601v1`.
- **Printed statement**: For the $n = 1, m = 2$ Porous–Fisher equation ($D(u) = u^2$,
  $f(u) = u(1 - u)$), line 552 reports the explicit variational bound
  $c \ge \sqrt{(10 + 7\sqrt{7})/270}$. Here $(10 + 7\sqrt{7})/270$ is the exact supremum
  $\sup_{\beta \in [0, 2)} F(\beta)$ attained at $\beta^* = (5 - \sqrt{7})/3$; because
  `\label{eq: bound one species F}` reads $\frac{1}{2} c^2 \ge \sup_{\beta \in [0, 2)} F(\beta)$,
  solving for $c \ge 0$ multiplies by $2$ and gives the sharp variational bound
  $c \ge \sqrt{(10 + 7\sqrt{7})/135}$.
- **Counterexample and amended statement (`ScalarModels.lean`)**:
  - Exact supremum $\sup_{\beta \in [0, 2)} F(\beta) = (10 + 7\sqrt{7})/270$ and strict inequality
    $\sqrt{(10 + 7\sqrt{7})/270} < \sqrt{2 \sup_{\beta \in [0, 2)} F(\beta)} = \sqrt{(10 + 7\sqrt{7})/135}$
    proved in `sSup_betaVariationalFunctional_porousFisher_two`,
    `sqrt_two_mul_sSup_porousFisher_two`, `sqrt_printed_lt_sqrt_two_mul_sSup_porousFisher_two`, and
    `sqrt_two_mul_sSup_porousFisher_two_ne_printed`.
  - Sharp lower bound $c \ge \sqrt{(10 + 7\sqrt{7})/135}$ proved in `sqrt_porousFisher_two_le_speed`
    (with the weaker printed inequality recorded as a corollary in
    `sqrt_printed_porousFisher_two_le_speed`).

---

### 5. Subsection 3.2: Effective Exponent $m = p + q - 1$ for $D(u) = u^p$, $f(u) = u^q(1 - u)$

- **Compiled location**: `main.tex`, line 553 in `arXiv:2603.17601v1`.
- **Printed statement**: Line 553 remarks that the Porous–Fisher analysis (`\label{eq:F_n1}`, where
  $D(u) = u^m$ and $f(u) = u(1 - u)$) applies to $D(u) = u^p$ and $f(u) = u^q(1 - u)$ by defining
  $m = p + q$. Since $D(u)f(u) = u^{p + q}(1 - u) = u^{p + q - 1} \cdot u(1 - u)$, the effective
  Porous–Fisher parameter is $m = p + q - 1$ (or $m = p + q$ if $f(u) = u^{q + 1}(1 - u)$). For
  instance, $p = 1, q = 1$ gives $D(u) = u, f(u) = u(1 - u)$, which is $m = 1$ rather than $m = 2$.
- **Counterexample and amended statement (`ScalarModels.lean`)**:
  - Disproved for all $p + q \ge 1$ and $\beta \in (0, 2)$ (and concretely at $p = 1, q = 1, \beta = 1$)
    in `betaVariationalFunctional_rpow_sum_lt`, `betaVariationalFunctional_rpow_ne_sum`,
    `betaVariationalFunctional_rpow_one_one_ne_porousFisher_two`, and
    `not_forall_betaVariationalFunctional_rpow_eq_sum`.
  - Repaired reductions proved in `betaVariationalFunctional_rpow_eq_sub_one`,
    `betaVariationalFunctional_rpow_add_one_eq`, and `betaVariationalFunctional_rpow_eq_gamma`.

---

### 6. Subsection 3.4: Denominator Sign $2 - e^{-\kappa}$ vs. $2 + e^{-\kappa}$

- **Compiled location**: `main.tex`, line 624 in `arXiv:2603.17601v1`.
- **Printed statement**: Evaluating the Fisher–Stefan variational bound at $\varphi(u) = e^{-\kappa u}$
  ($\phi(u) = \kappa e^{-\kappa u}$), line 624 writes
  $$\frac{1}{2} c^2 \ge \frac{\int_0^1 u(1 - u)e^{-\kappa u}\,\mathrm{d}u}{1/\kappa^2 + \int_0^1 e^{-\kappa u}/\kappa\,\mathrm{d}u} = \frac{\kappa - 2 + e^{-\kappa}(2 + \kappa)}{\kappa(2 + e^{-\kappa})}.$$
  Since $\frac{1}{\kappa^2} + \int_0^1 \frac{e^{-\kappa u}}{\kappa}\,\mathrm{d}u = \frac{1}{\kappa^2} + \frac{1 - e^{-\kappa}}{\kappa^2} = \frac{2 - e^{-\kappa}}{\kappa^2}$,
  the exact denominator is $\kappa(2 - e^{-\kappa})$. Moreover, as $\kappa \to 0^+$, the printed
  expression gives $\sqrt{2 \cdot \mathrm{RHS}} \sim \kappa / 3$, whereas the repaired denominator
  gives $\kappa / \sqrt{3}$, matching line 628 of the paper.
- **Counterexample and amended statement (`FisherStefan.lean`)**:
  - Disproved for every $\kappa > 0$ in `fisherStefanPrintedRHS_lt_fisherStefanExpBound`,
    `fisherStefanBoundQuotient_exp_ne_printedRHS`, and
    `not_forall_fisherStefanBoundQuotient_exp_eq_printedRHS`, with the incompatible small-$\kappa$
    limit $1/3 \neq 1/\sqrt{3}$ proved in
    `tendsto_sqrt_two_mul_fisherStefanPrintedRHS_div_nhdsGT_zero`.
  - Exact evaluation, repaired wave-speed bound, and $\kappa / \sqrt{3}$ small-$\kappa$ scaling
    proved in `fisherStefan_exp_denominator_sum`, `fisherStefanBoundQuotient_exp`,
    `fisherStefanExpBound_le_half_sq_speed`, and
    `tendsto_sqrt_two_mul_fisherStefanExpBound_div_nhdsGT_zero`.

---

### 7. Section 4: $\varphi D v^2$ vs. $\phi D v^2$ in the Integrated Adjoint Identity

- **Compiled location**: `main.tex`, line 694 (unnumbered display) in
  `arXiv:2603.17601v1`.
- **Printed statement**: Line 690 computes
  $\frac{\mathrm{d}}{\mathrm{d}u_1}(u_2 \omega) = u_2[\phi D v^2 - c v \varphi]\partial_2 D + u_2 \partial_2(D f)\varphi$,
  and line 694 integrates over $[u_1, 1]$ using $u_2(1) = 0$ but prints $\varphi D v^2 - c v \varphi$
  in place of $\phi D v^2 - c v \varphi$:
  $$u_2(u_1)\omega(u_1) = -\int_{u_1}^1 \Bigl(u_2[\varphi D v^2 - c v \varphi]\partial_2 D + u_2 \partial_2(D f)\varphi\Bigr)\,\mathrm{d}q.$$
- **Counterexample and amended statement (`TwoSpeciesWeakCoupling.lean`)**:
  - Disproved on smooth positive solutions of the state and costate ODEs satisfying $u_2(1) = 0$ and
    $\varphi(1) = 0$ in `mul_adjoint_ne_printed_varphi_integral` and
    `not_forall_mul_adjoint_eq_printed_varphi_integral`.
  - Repaired integral representation with $\phi D v^2 - c v \varphi$ proved in
    `mul_adjoint_eq_neg_integral`.

---

### 8. Subsection 4.1: Denominator of the Colson ECM Numerator $M_C(\beta)$

- **Compiled location**: `main.tex`, line 753 in
  `arXiv:2603.17601v1`.
- **Printed statement**: Substituting $1 - u_2(u_1) = \bigl(1 + \frac{\nu}{1 - \nu}(1 - u_1)^{\kappa \beta / c^2}\bigr)^{-1}$
  and $f_C(u_1) = u_1(1 - u_1)$ into `\label{eq:N}`, line 753 writes
  $$M_C(\beta) = \int_0^1 \frac{u^{1 - \beta}(1 - u)^{1 + \beta}}{\frac{\nu}{1 - \nu}(1 - u)^{\kappa\beta/c^2 + 1}}\,\mathrm{d}u,$$
  placing $+ 1$ inside the exponent and omitting the leading $1 + \cdots$ in the denominator
  (compare the squared denominator $(1 + \gamma(1 - u_1)^\eta)^2$ in `\label{eq:N2}` five lines
  below).
- **Counterexample and amended statement (`CellInvasionECM.lean`)**:
  - Disproved on positive physical parameters ($\nu = 1/2, \kappa = c^2, c \neq 0, \beta = 1$) in
    `twoSpeciesBetaNumerator_colson_ne_printed` and
    `not_forall_twoSpeciesBetaNumerator_colson_eq_printed`.
  - Repaired integral formula with denominator $1 + \frac{\nu}{1 - \nu}(1 - u)^{\kappa\beta/c^2}$
    proved in `twoSpeciesBetaNumerator_colson_eq`.

---

### 9. Subsection 4.1: Third Numerator Term of the Browning ECM Numerator $M_B(\beta)$

- **Compiled location**: `main.tex`, line 758 in
  `arXiv:2603.17601v1`.
- **Printed statement**: Expanding $(1 - u_2(u_1))(1 - u_1 - u_2(u_1)) u_1^{1 - \beta}(1 - u_1)^\beta$
  over $(1 + \gamma(1 - u_1)^\eta)^2$ with $\gamma = \nu/(1 - \nu)$ and $\eta = \kappa\beta/c^2$,
  line 758 writes the third numerator term as $-\gamma (1 - u_1)^{1 - \beta}(1 - u_1)^{\beta + \eta}$
  instead of $-\gamma u_1^{2 - \beta}(1 - u_1)^{\beta + \eta}$.
- **Counterexample and amended statement (`CellInvasionECM.lean`)**:
  - Disproved for all $\nu \in (0, 1)$ and $\eta \ge 0$ at $\beta = 1$ (and shown to take the
    negative value $-1/24$ vs. $+1/24$ at $\nu = 1/2, \eta = 0, \beta = 1$) in
    `ecmBrowningPrintedNumerator_lt_twoSpeciesBetaNumerator_one`,
    `ecmBrowningPrintedNumerator_half_zero_one`, `twoSpeciesBetaNumerator_browning_ne_printed`, and
    `not_forall_twoSpeciesBetaNumerator_browning_eq_printed`.
  - Repaired single-fraction integral formula proved in
    `twoSpeciesBetaNumerator_browning_ecmLeadingOrderProfile_eq`.

---

### 10. Subsection 4.3: Swapped Far-Field Limits for Decreasing Taxis Wave Fronts

- **Compiled location**: `main.tex`, lines 851–854 and 859–862 in
  `arXiv:2603.17601v1`.
- **Printed statement**: Lines 851–854 and 859–862 write $\rho_1(x, t) \to 0$ as $x \to -\infty$,
  $\rho_1(x, t) \to 1$ as $x \to +\infty$ and $u_1(z) \to 0$ as $z \to -\infty$, $u_1(z) \to 1$ as
  $z \to +\infty$, while lines 857 and 865–866 require $u_1$ to be monotonically decreasing in $z$
  with $\mathrm{d}u_1/\mathrm{d}z = -v$ ($v \ge 0$). No non-increasing profile can tend to $0$ at
  $-\infty$ and $1$ at $+\infty$.
- **Counterexample and amended statement (`TaxisModels.lean`)**:
  - Incompatibility proved in `not_antitone_tendsto_zero_atBot_one_atTop` and
    `not_exists_taxis_decreasing_front_zero_to_one`.
  - Under the paper's decreasing-front boundary conditions $u_1(-\infty) = 1$, $u_1(+\infty) = 0$
    (Section 2, lines 278–281), the phase-plane reduction and taxis variational wave-speed bound are
    proved in `isTaxisTravellingWaveODE_comp_iff` and `taxisSpeedBoundQuotient_le_half_sq_speed`.

---

### 11. Appendix A: Upper Bound on $\phi = -\varphi'$ for $\beta \in (0, 1)$

- **Compiled location**: `main.tex`, line 911 in `arXiv:2603.17601v1`.
- **Printed statement**: For the admissible power-ratio test functions $\varphi_\beta(u_1) = ((1 - u_1)/u_1)^\beta$
  with $\phi_\beta(u_1) = -\varphi_\beta'(u_1) = \beta u_1^{-\beta - 1}(1 - u_1)^{\beta - 1}$ and
  $\beta \in (0, 2)$, line 911 assumes a global upper bound $\phi(u_1) \le a_4 u_1^{-\beta - 1}$ on
  $(0, 1)$. When $\beta \in (0, 1)$, the factor $(1 - u_1)^{\beta - 1}$ diverges as $u_1 \to 1^-$,
  so no constant $a_4$ satisfies $\phi_\beta(u_1) \le a_4 u_1^{-\beta - 1}$ across $(0, 1)$.
- **Counterexample and amended statement (`AdjointRegularity.lean`)**:
  - Divergence $\phi_\beta(u_1) / u_1^{-\beta - 1} \to +\infty$ as $u_1 \to 1^-$ for every
    $\beta \in (0, 1)$ proved in `tendsto_powerRatioTestNegDeriv_div_rpow_atTop_of_lt_one`, while
    the pointwise bound on $\beta \ge 1$ is proved in
    `powerRatioTestNegDeriv_le_mul_rpow_neg_of_one_le`.
  - Because endpoint-compatible slope perturbations satisfy $|\delta v(q)| \le M_\delta \varepsilon q(1 - q)$,
    the quadratic factor $q^2(1 - q)^2$ combines with $\phi_\beta(q)$ to yield
    $\phi_\beta(q) q^2(1 - q)^2 = \beta q^{1 - \beta}(1 - q)^{1 + \beta} \le \beta q^{-\beta}$ for
    all $\beta \in (0, 2)$, establishing the uniform $\mathcal{O}(\nu)$ adjoint and $\mathcal{O}(\varepsilon)$
    cubic residual bounds across the entire interval $\beta \in (0, 2)$ in
    `powerRatioTestNegDeriv_mul_sq_le_mul_rpow_neg`, `abs_mul_adjoint_le_of_perturbation`, and
    `abs_twoSpeciesCubicResidual_le_of_perturbation`.

## Source & Attribution

- **Title**: *An Optimal Control Approach to Nonlinear Wave Speed Selection in Reaction-Diffusion Equations*
- **Author(s)**: Rebecca M. Crossley, Carles Falcó, Ruth E. Baker
- **Copyright**: Copyright © 2026 Rebecca M. Crossley, Carles Falcó, Ruth E. Baker (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2603.17601 (`arXiv:2603.17601v1`); DOI: https://doi.org/10.1137/26m186345x; *SIAM Journal on Applied Mathematics*
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. Mathematical statements and proofs have been translated and formalized in Lean 4; no endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Analytical coverage**: Covers all mathematical formulations, phase-plane reductions, optimal
  control and variational principles, nonlinear wave-speed selection criteria, closed-form Beta /
  Gamma / polynomial evaluations, leading-order weak-coupling reductions, taxis extensions, and
  uniform adjoint regularity bounds across Sections 2–4 and Appendix A of `arXiv:2603.17601v1`.
- **Empirical / numerical plot boundary**: Finite-difference PDE simulations and numerical curves in
  Figures 1–5 (such as front-tracking speeds at $u(X(t), t) = 0.1$ and numerical supremum plots) are
  empirical illustrations rather than mathematical theorem statements and are not formalized.
- **Statement & display discrepancies**: Display typos and statement discrepancies in
  `arXiv:2603.17601v1` are documented with counterexamples and amended theorems in
  `## Formalization Notes`.

## Module Map

| Module | Paper Section | Mathematical Content |
|:--- |:--- |:--- |
| `Papers/arxiv_2603_17601.lean` | Umbrella | Exports all ten modules of `Papers.arxiv_2603_17601`. |
| `OptimalControl.lean` | Section 2 | Multispecies reaction–diffusion PDE on $x \in \mathbb{R}, t \ge 0$ with secondary state space $E$, travelling-wave and phase-plane reductions, integration-by-parts identity $\mathcal{I}_c[v; \tilde{\boldsymbol{u}}] = 0$, Pontryagin Hamiltonian $\mathcal{H}$ (`Dynamics.pontryaginHamiltonian`), fixed-endpoint maximization sufficiency, strict concavity in $v > 0$, existence and uniqueness of the positive root $v^*$ of the cubic stationarity equation `\label{eq:v3}`, Hilbert-space costate evolution $-\nabla_{\tilde{\boldsymbol{u}}}\mathcal{H}$, and specialization to `EuclideanSpace ℝ (Fin m)`. |
| `VariationalPrinciple.lean` | Section 3 | Single-species reaction–diffusion PDE and equivalence with the $m = 0$ multispecies system, quadratic completion-of-square bound and Benguria–Depassier lower bound $\frac{1}{2}c^2 \ge \frac{\int_0^1 D f \varphi}{\int_0^1 \varphi^2 / \phi}$, power-ratio test family $\varphi_\beta(u) = ((1 - u)/u)^\beta$ and Euler Beta functional $F(\beta)$, attaining test function $\hat{\varphi}$, flux ODE in $p(u) = D(u)v(u)$, and leading-edge / back-edge linear decay rates. |
| `PushedCriterion.lean` | Subsection 3.1 | Pole-subtraction limits of $\mathrm{B}(2 - \beta, 2 + \beta)$ and $\mathrm{B}(2 - \beta, 1 + \beta)$ as $\beta \nearrow 2$, leading-edge limit $\lim_{\beta \nearrow 2} F(\beta) = 2 D(0) f'(0)$ recovering $c \ge c_L = 2\sqrt{D(0)f'(0)}$, negative left-derivative criterion $F'(2^-) < 0$ with concavity converse, zero-linearization nonlinear selection ($D(0)f'(0) = 0$), explicit Dini-integrable per-capita criterion $\int_0^1 \frac{D(u)R(u) - D(0)R(0)}{u}(1 - u)^2\,\mathrm{d}u > \frac{1}{6}D(0)R(0)$, and exact $\delta < 1/2$ threshold for $D(u) = u + \delta$, $f(u) = u(1 - u)$. |
| `ScalarModels.lean` | Subsections 3.2 & 3.3 | Epidermal wound-healing model $D(u) = u^m$, $f(u) = u(1 - u^n)$, Porous–Fisher special case $n = 1$ with exact suprema and speed bounds for $m = 0$ ($c \ge 2$), $m = 1$ ($c \ge 1/\sqrt{2}$ with Aronson–Newman attainment witness), and $m = 2$ ($c \ge \sqrt{(10 + 7\sqrt{7})/135}$), repaired $(p, q)$ power-law reduction ($m = p + q - 1$), and degenerate Allee model $D(\rho) = \alpha\rho + \rho^2$, $f(\rho) = \rho(1 - \rho)(\rho - a)$. |
| `FisherStefan.lean` | Subsection 3.4 | Moving-boundary Fisher–Stefan PDE, co-moving ODE and phase-plane equivalence, interface compatibility $\varphi(0) = \phi(0)/\kappa$, repaired exponential variational bound $\frac{1}{2}c^2 \ge \frac{\kappa - 2 + e^{-\kappa}(2 + \kappa)}{\kappa(2 - e^{-\kappa})}$, small-$\kappa$ scaling $c \sim \kappa/\sqrt{3}$ and large-$\kappa$ limit $1 < 2$, and Banach fixed-point existence of a classical Fisher–Stefan travelling wave. |
| `TwoSpeciesWeakCoupling.lean` | Section 4 | Mass-action degradation $g(\rho_1, \rho_2) = -\kappa\rho_1\rho_2$, exact secondary profile $u_2(u_1) = \nu\exp\bigl(-\frac{\kappa}{c}\int_0^{u_1}\frac{q\,\mathrm{d}q}{v(q)}\bigr)$ and ODE uniqueness, weak-coupling parameter $\varepsilon = \kappa\nu/c$, two-species optimality system (`\label{eq: oc 2species v}`–`\label{eq:omega_u1}`), cancellation in $(u_2\omega)'$ and integral formula for $u_2\omega$, and leading-order variational bound. |
| `CellInvasionECM.lean` | Subsection 4.1 | Volume-filling cell–ECM invasion $D(\rho_1, \rho_2) = 1 - \rho_2$ with Colson ($f_C$) and Browning ($f_B$) kinetics, exact leading-order ECM profile and ODE uniqueness, repaired integral formulas for $M_C(\beta)$ and $M_B(\beta)$, $\beta \to 2^-$ recovery of linear marginal speeds $2\sqrt{1 - \nu}$ and $2(1 - \nu)$, and strict nonlinear speed selection for sufficiently large $\kappa$. |
| `CellDifferentiation.lean` | Subsection 4.2 | Landman–Trewenack cell invasion with differentiation, steady-state classification and affine reduction $\rho_2 = 1 - K n$, closed-form Gamma variational functional $G(\beta)$, linear marginal recovery $G(2) = 2(1 - \lambda)$, strict pushed-regime improvement, and large-$\kappa$ Laplace asymptotics and uniform $\mathcal{O}(c\lambda)$ adjoint residual bounds. |
| `TaxisModels.lean` | Subsection 4.3 | Two-species reaction–diffusion-taxis PDE, moving-frame and phase-plane reductions with effective diffusivity $D(u_1, u_2) - \chi(u_1, u_2)\frac{\mathrm{d}u_2}{\mathrm{d}u_1}$, variational wave-speed lower bound and exact attainment, and secondary-cue ODE constraint. |
| `AdjointRegularity.lean` | Appendix A | Power-ratio test bounds and uniform kernel estimates on $(0, 1)$, uniform $\mathcal{O}(\nu)$ bounds on $|u_1 u_2 \omega|$ across $(\beta, u_1) \in (0, 2) \times (0, 1)$, and uniform $\mathcal{O}(\varepsilon)$ cubic stationarity residual bounds for $v = \frac{c\varphi}{D\phi} + \delta v$. |
