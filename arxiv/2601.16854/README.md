# Stochastic Analysis of Fifth-Order KdV Soliton in Damping Regime and Reduction to Painlevé Second Equation (`arXiv:2601.16854v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of `arXiv:2601.16854v1` (`main.tex`). All
declarations live inside `namespace Papers.arxiv_2601_16854`, are exported via
`Papers/arxiv_2601_16854.lean`, and are proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) with no additional axioms or unproved hypotheses. Zero sections
or downstream results are omitted: while several literal identities in Section 1 of the preprint—
starting with the claim that the ansatz `\ref{3}` solves the unperturbed KK-I PDE `\ref{eq:KK1}`
and yields $P = -\frac{8}{3} k$ (`\ref{Q1}`, `\ref{P1}`, `\ref{b}`, `\ref{c}`, `\ref{Q2}`,
`\ref{T3}`)—do not hold literally on `Papers.arxiv_2601_16854.paperSolitonAnsatz`, this
formalization proves standard-Lean-axiom disproofs and exact corrected identities for those
PDE-to-Riccati steps, takes `\ref{T3}` independently via
`Papers.arxiv_2601_16854.IsMomentumRiccatiSolution`, and proves (or refutes and repairs) every
downstream construction and equation across Sections 2–4 without conditional wrappers.

## Formalization Notes

- **Paper**: Irfan Mahmood, Adeena Iqbal, and Sohail Mumtaz, *Stochastic Analysis of Fifth-Order KdV
  Soliton in Damping Regime and Reduction to Painlevé Second Equation*, `arXiv:2601.16854v1`
  (2026).
- **Compiled TeX source**: `main.tex`.

Several literal equations in `main.tex` do not hold as stated under
the paper's standing assumptions. Each item below documents the compiled source location, explains
the mathematical discrepancy, lists the formal standard-Lean-axiom disproof theorems (and
standing-hypothesis non-vacuity witnesses) in `Papers/arxiv_2601_16854/`, and records the
corresponding exact or amended statements proved alongside them.

---

### 1. Unperturbed KK-I Soliton Ansatz (`\ref{eq:KK1}` and `\ref{3}`)

- **Compiled location**: Eq. `\ref{eq:KK1}` (`main.tex:108`, `arXiv:2601.16854v1`) and Eq. `\ref{3}` (`main.tex:124`, `arXiv:2601.16854v1`).
- **Statement in `arXiv:2601.16854v1`**: Eq. `\ref{3}` states that
  $$u(t,x) = A(t)\,\mathrm{sech}^2[\chi(t)(x + Vt)], \qquad A(t) = -2 k(t)^{3/2}, \quad
  V = \frac{k^2}{4}, \quad \chi(t) = k^{1/3}$$
  is a one-soliton solution of the unperturbed KK-I equation
  $u_t + 4 u^2 u_x - \frac{75}{2} u_x u_{xx} - 15 u u_{xxx} + u_{xxxxx} = 0$.
- **Mathematical note**: Substituting a constant-parameter traveling profile
  $u(t,x) = A\,\mathrm{sech}^2(\chi(x + Vt))$ into `kkIResidual` factors out
  $A \chi \tanh(\chi(x+Vt))\,\mathrm{sech}^2(\chi(x+Vt))$ times a quadratic polynomial in
  $\mathrm{sech}^2(\chi(x+Vt))$ whose $\mathrm{sech}^4$ coefficient is $420 A \chi^2 + 480 \chi^4$
  and whose $\mathrm{sech}^6$ coefficient is $-8 A^2 - 810 A \chi^2 - 720 \chi^4$. Vanishing of
  the $\mathrm{sech}^4$ term forces $A = -\frac{8}{7}\chi^2$, which makes the $\mathrm{sech}^6$
  coefficient strictly nonzero for any $\chi \ne 0$. Hence no nonzero constant-parameter
  $\mathrm{sech}^2$ profile solves `\ref{eq:KK1}`.
- **Verified refutations (`SolitonMomentum.lean`, standard Lean axioms)**:
  - `Papers.arxiv_2601_16854.not_isKKISolution_sechSqProfile`: refutes `IsKKISolution` for any
    constant `sechSqProfile` with `A ≠ 0` and `χ ≠ 0`.
  - `Papers.arxiv_2601_16854.not_isKKISolution_paperSolitonAnsatz_const`: refutes `IsKKISolution`
    for `paperSolitonAnsatz (fun _ ↦ k₀)` for all `k₀ > 0`.
- **Standing-hypothesis non-vacuity (`SolitonMomentum.lean`)**:
  `Papers.arxiv_2601_16854.standingHypotheses_nonvacuous_solitonMomentum` verifies smoothness,
  rapid spatial decay of derivatives up to order 5, and positive $L^2$-momentum for
  `paperSolitonAnsatz`.

---

### 2. Soliton Momentum Value and PDE-to-Riccati Derivation (`\ref{Q1}`, `\ref{P1}`, `\ref{b}`, `\ref{c}`, `\ref{Q2}`, `\ref{T3}`)

- **Compiled location**: momentum expression (`main.tex:151`), Eq. `\ref{Q1}` (`main.tex:155`),
  Eq. `\ref{P1}` (`main.tex:164`), Eq. `\ref{b}` (`main.tex:168`), Eq. `\ref{c}` (`main.tex:173`),
  Eq. `\ref{Q2}` (`main.tex:179`), and Eq. `\ref{T3}` (`main.tex:183`).
- **Statement in `arXiv:2601.16854v1`**: Using the change of variable $\eta = \chi(t)(x + Vt)$
  (printed with a typographical slip as $\eta = x(t)(x + \chi(t))$ at line 149), the preprint
  evaluates $P = \int_{-\infty}^\infty u^2\,dx = -\frac{8}{3} k$, differentiates to obtain
  $\frac{dP}{dt} = -\frac{8}{3}\frac{dk}{dt}$ (`\ref{Q1}`), and substitutes Eq. `\ref{2}` into
  Eq. `\ref{a}` to write `\ref{P1}`–`\ref{Q2}` and deduce the momentum Riccati equation
  $\frac{dk}{dt} = \alpha(t) k - \frac{4}{5}\beta k^2$ (`\ref{T3}`).
- **Mathematical note**:
  1. Since $\int_{-\infty}^\infty \mathrm{sech}^4 \eta\,d\eta = \frac{4}{3}$
     (`integral_sechSq_sq`), the $L^2$-momentum of `paperSolitonAnsatz k` for $k(t) > 0$ is
     $P(t) = \frac{4}{3}\frac{A(t)^2}{\chi(t)} = \frac{16}{3} k(t)^{8/3} > 0$, never $-\frac{8}{3}
     k(t)$, and its derivative is $\frac{128}{9} k(t)^{5/3} k'(t)$.
  2. Solving the damped KK-I PDE `\ref{2}` for $u_t$ and integrating by parts against $2u$ yields
     $$\frac{dP}{dt} = 2\alpha(t) P - 2\beta \int_{\mathbb{R}} u_x^2\,dx - \frac{15}{2}
     \int_{\mathbb{R}} u_x^3\,dx$$
     (`dampedKKISolution_momentum_deriv`). In `\ref{P1}` (line 164), the sign on $\alpha(t)$ is
     reversed and $\beta^2$ appears in place of $\beta$. In `\ref{c}` (lines 173–174), the
     integrand is written $u_\eta u_{\eta\eta}$ (whose integral over $\mathbb{R}$ vanishes) while
     an extra factor of $\chi(t)$ appears and the sign of the $\mathrm{sech}^6$–$\mathrm{sech}^4$
     difference is inverted.
  3. On `paperSolitonAnsatz` with $k(t) > 0$, oddness kills $\int u_x^3\,dx$, giving the true
     spatial momentum balance rate $\frac{32}{3}\alpha(t)k(t)^{8/3} -
     \frac{128}{15}\beta k(t)^{10/3}$ (`integral_dampedKKI_paperSolitonAnsatz`), which equates to
     $\frac{dP}{dt}$ iff $k'(t) = \frac{3}{4}\alpha(t)k(t) - \frac{3}{5}\beta k(t)^{5/3}$
     (`paperSolitonAnsatz_momentum_deriv_iff`), rather than `\ref{T3}`.
- **Verified refutations (`SolitonMomentum.lean`, standard Lean axioms)**:
  - `Papers.arxiv_2601_16854.not_paperSolitonAnsatz_momentum_neg_eight_thirds`: disproves
    $P(t) = -\frac{8}{3} k(t)$ for all $k(t) > 0$.
  - `Papers.arxiv_2601_16854.not_paperSolitonAnsatz_momentum_deriv_eq_Q1`: disproves `\ref{Q1}`
    whenever $k(t) > 0$ and $k'(t) \neq 0$.
  - `Papers.arxiv_2601_16854.not_dampedKKI_momentum_balance_P1`: disproves both the
    $\eta$-scaled and $x$-scaled forms of `\ref{P1}` on the smooth rapidly decaying soliton profile
    at $k_0 = 1, \alpha = 1, \beta = 1, t = 0$.
  - `Papers.arxiv_2601_16854.not_paperSolitonAnsatz_dampedKKI_gives_Q2_T3`: disproves `\ref{b}`,
    literal `\ref{c}`, the corrected-integrand variant of `\ref{c}`, `\ref{Q2}`, and `\ref{T3}`
    for `paperSolitonAnsatz`.
- **Exact proved results (`SolitonMomentum.lean`)**: `sechSqProfile_momentum`,
  `paperSolitonAnsatz_momentum`, `hasDerivAt_paperSolitonAnsatz_momentum`,
  `solitonMomentum_deriv_changeVar` (`\ref{a}`), `integral_dampedKKI_momentum_parts`,
  `integral_dampedKKI_momentum_rhs`, `dampedKKISolution_momentum_deriv`,
  `integral_dampedKKI_paperSolitonAnsatz`, and `paperSolitonAnsatz_momentum_deriv_iff`.

---

### 3. Missing Initial Factor $k_0$ in the Riccati Solution (`\ref{T4}`, Eq. (11))

- **Compiled location**: Eq. `\ref{T4}` (Eq. (11), `main.tex:187`, `arXiv:2601.16854v1`).
- **Statement in `arXiv:2601.16854v1`**: Eq. `\ref{T4}` writes
  $$k(t) = k_0 e^{\int \alpha(t)\,dt} \left[1 + \frac{4}{5}\beta F(t)\right]^{-1}, \qquad
  F(t) = \int e^{\int \alpha(t)\,dt}\,dt.$$
- **Mathematical note**: Applying the Bernoulli substitution $u = 1/k$ to `\ref{T3}`
  ($k' = \alpha(t)k - \frac{4}{5}\beta k^2$) with $k(0) = k_0$ yields the denominator
  $1 + \frac{4}{5}\beta k_0 F(t)$ with $k_0$ present (matching the factor $k_0$ appearing in the
  binomial expansion `\ref{T5}`, Eq. (12) on line 191).
- **Verified refutation (`SolitonMomentum.lean`)**:
  `Papers.arxiv_2601_16854.not_isMomentumRiccatiSolution_riccatiBernoulliLiteral` refutes
  `riccatiBernoulliLiteral` as an `IsMomentumRiccatiSolution` on $(-1/2, 1)$ at $\alpha = 0,
  \beta = 1, k_0 = 2$.
- **Amended statements (`SolitonMomentum.lean`)**:
  `Papers.arxiv_2601_16854.isMomentumRiccatiSolution_riccatiBernoulliRepaired` proves that
  `riccatiBernoulliRepaired` (restoring $k_0$ in the denominator) solves
  `IsMomentumRiccatiSolution`, and `Papers.arxiv_2601_16854.riccatiBinomialApprox_sub_repaired_bound`
  establishes the quadratic $O(\beta^2)$ error bound for `\ref{T5}` (Eq. (12)) whenever
  $\lvert \frac{4}{5}\beta k_0 F(t)\rvert \le \frac{1}{2}$.

---

### 4. Stochastic Second-Moment Evaluation and Noise Normalization (Section 3, Eqs. (13)–(16))

- **Compiled location**: Section 3 (`main.tex:202`, `main.tex:206` Eq. (13), `main.tex:210` Eq. (14),
  `main.tex:223` Eq. (15), `main.tex:235` Eq. (16)).
- **Statement in `arXiv:2601.16854v1`**: Line 202 sets
  $\langle \overline{\alpha}(t_1)\overline{\alpha}(t_2)\rangle = 2\alpha^2 \delta(t_1 - t_2)$
  (denoted $\sigma^2$ in Eqs. (13)–(16)); Eq. (13) writes
  $\langle k^2 \rangle = k_0^2 e^{2\sigma^2 t}[1 - \frac{4}{5}\beta k_0 \int e^{2\sigma^2 t}\,dt]$;
  Eq. (14) writes
  $\langle k^2 \rangle = k_0^2 e^{2\sigma^2 t}[1 - \frac{4}{5}\frac{\beta k_0}{\sigma^2}(e^{2\sigma^2 t} - 1)]$;
  Eq. (15) writes $\langle k^2 \rangle = k_0^2 e^{2\sigma^2 t}$ at $\beta = 0$; and Eq. (16) writes
  the small-$t$ ($\sigma^2 t < 1$) linear approximation
  $\langle k^2 \rangle = k_0^2[1 + 2(\sigma^2 - \frac{4}{5}\beta k_0)t]$.
- **Mathematical note**:
  1. Under literal covariance $2\sigma^2\delta$, the integrated driver has variance $2\sigma^2 t$
     ($c = \sqrt{2}\sigma$ in `stochNoiseDriver`), so at $\beta = 0$ the exact second moment is
     $k_0^2 e^{4\sigma^2 t}$ (`Papers.arxiv_2601_16854.integral_sq_stochRiccati_zero_damping_sqrt_two`),
     whereas $c = \sigma$ (covariance $\sigma^2\delta$) gives $k_0^2 e^{2\sigma^2 t}$
     (`Papers.arxiv_2601_16854.integral_sq_stochRiccati_zero_damping`), matching Eq. (15).
  2. Evaluating the integral in Eq. (13) (`main.tex:206`) literally introduces a factor of $1/2$,
     giving coefficient $\frac{2}{5}$ instead of $\frac{4}{5}$
     (`Papers.arxiv_2601_16854.repairedPaperMomentIntegral_eq`).
  3. Computing the exact Brownian expectation of the squared first-order approximation `\ref{T5}`
     (Eq. (12)) by independent increments and Fubini
     (`Papers.arxiv_2601_16854.integral_sq_stochRiccatiApprox_eq`) accounts for the correlation
     between $e^{2c B_t}$ and $\int_0^t e^{c B_s}\,ds$, giving the true linear-in-$\beta$ term
     $-\frac{16}{25}\frac{\beta k_0}{c^2}(e^{\frac{5}{2}c^2 t} - 1)$ plus a nonnegative $O(\beta^2)$
     remainder. At $c = \sigma$, both `paperMomentApprox` and the exact first-order Gaussian
     expectation share the same Maclaurin derivative $2 k_0^2(\sigma^2 - \frac{4}{5}\beta k_0)$ at
     $t = 0$ (`Papers.arxiv_2601_16854.hasDerivAt_paperMomentApprox_zero`,
     `Papers.arxiv_2601_16854.hasDerivAt_trueLinearMoment_zero`), justifying Eq. (16) as the
     small-$t$ tangent line.
- **Verified refutations (`StochasticMoments.lean`)**:
  - `Papers.arxiv_2601_16854.not_expectation_sqrt_two_zero_damping_eq_paper` (for $c =
    \sqrt{2}\sigma$, $k_0 \ne 0$, $\sigma \ne 0$, $t > 0$).
  - `Papers.arxiv_2601_16854.not_integral_exp_two_sigma_sq_eq_paper` (literal integration step
    from Eq. (13) to Eq. (14)).
  - `Papers.arxiv_2601_16854.expectation_stochRiccatiApprox_lt_paper` and
    `Papers.arxiv_2601_16854.not_expectation_stochRiccatiApprox_eq_paper` (exact expectation vs
    Eq. (14) at $k_0 = 1, c = \sigma = 1, t = 1, \beta = 1/1000$).
  - `Papers.arxiv_2601_16854.not_paperMomentLinear_eq_paperMomentApprox` (confirming Eq. (16)
    is strictly a small-$t$ linearization rather than an identity with Eq. (14) for $t > 0$).
- **Non-vacuity & exact results (`StochasticMoments.lean`)**:
  `Papers.arxiv_2601_16854.stochMoments_nonvacuous_witness`,
  `Papers.arxiv_2601_16854.integral_sq_stochRiccati_zero_damping`,
  `Papers.arxiv_2601_16854.integral_sq_stochRiccatiApprox_eq`,
  `Papers.arxiv_2601_16854.hasDerivAt_trueLinearMoment_zero`.

---

### 5. Taylor Shift, $\tau$-ODE Exponent, and Painlevé II Scaling Notation (Section 4, `\ref{r2}`, Eq. (18))

- **Compiled location**: Section 4 (`main.tex:253`, `main.tex:280`, `main.tex:287`, `main.tex:290`
  `\ref{r2}`, Eq. (18)).
- **Statement in `arXiv:2601.16854v1`**: Line 253 writes the Taylor approximation
  $g(t) = g(t_0) + g'(t_0) t + \dots\,\mathrm{Negl.}$; line 280 writes
  $m^2 \frac{d^2 k}{d\tau^2} = m + 2\lambda k \tau^2 + 2\lambda^2 k^3$ (corrected to $\tau$ on
  line 284); lines 287–288 write $k \to (\frac{2m}{\lambda^2})^{1/3} q$,
  $\gamma \to (\frac{m^2}{2\tau})^{1/3} z$; and `\ref{r2}` (line 290, Eq. (18)) prints
  $\frac{d^2 k}{dz^2} = q z + 2 q^3 + \delta$.
- **Mathematical note**: In line 253, linearizing around $t_0$ uses $t - t_0$ (with remainder when
  $g'' \ne 0$). Line 280 contains a typographical exponent $\tau^2$ for $\tau$. Under the corrected
  scaling $k = A q$ with $A = (2m/\lambda^2)^{1/3}$ and $\tau = B z$ with
  $B = (m^2/(2\lambda))^{1/3}$ ($m \ne 0, \lambda \ne 0$) using `Real.signedCbrt`, the left-hand
  side of `\ref{r2}` is $\frac{d^2 q}{dz^2}$ (not $\frac{d^2 k}{dz^2}$) and $\delta = \frac{1}{2}$,
  which matches the preprint's remark on odd half-integer Airy solutions (`main.tex:292`).
- **Verified refutations (`PainleveReduction.lean`)**:
  - `Papers.arxiv_2601_16854.not_taylor_linear_approx_exact` and
    `Papers.arxiv_2601_16854.not_taylor_linear_approx_exact_at_zero` (exactness fails without
    remainder and shift).
  - `Papers.arxiv_2601_16854.not_riccatiTauProfile_line280_tau_sq` (counterexample to the $\tau^2$ typo on
    `airyBiPainleveHalf` at $\tau = -1$).
  - `Papers.arxiv_2601_16854.not_painleveII_literal_lhs_unscaled` and
    `Papers.arxiv_2601_16854.not_painleveII_without_scaleA_inv` (counterexample to unscaled
    $d^2 k / dz^2$ on the $(0, -1/2, 1)$ Airy pullback where $A = -1$).
- **Amended theorems & witnesses (`PainleveReduction.lean`)**:
  `Papers.arxiv_2601_16854.riccatiQuadratic_tau_ode`,
  `Papers.arxiv_2601_16854.riccatiQuadratic_reduces_to_painleveII`,
  `Papers.arxiv_2601_16854.airyBi_coleHopf_isPainleveIIOn`,
  `Papers.arxiv_2601_16854.airyBiPullbackRiccati_three_negTwo_four_isRiccatiQuadraticOn`, and
  `Papers.arxiv_2601_16854.airyBiPullbackRiccati_three_negTwo_four_painleveIIOn`.

## Source & Attribution

- **Title**: *Stochastic Analysis of Fifth-Order KdV Soliton in Damping Regime and Reduction to Painlevé Second Equation*
- **Author(s)**: Irfan Mahmood, Adeena Iqbal, Sohail Mumtaz
- **Copyright**: Copyright © 2026 Irfan Mahmood, Adeena Iqbal, Sohail Mumtaz (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2601.16854 (`arXiv:2601.16854v1`); arXiv math-ph (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Notes & Refutations

All literal discrepancies in `main.tex` (`arXiv:2601.16854v1`, which
contains 18 numbered `\begin{equation}` environments and no theorem/lemma environments) are
formally refuted under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with
standing-hypothesis non-vacuity verified in
`Papers.arxiv_2601_16854.standingHypotheses_nonvacuous_solitonMomentum` and
`Papers.arxiv_2601_16854.stochMoments_nonvacuous_witness`, and detailed mathematical notes in
`## Formalization Notes`. **Omitted downstream results: None.** Taking the momentum Riccati ODE
`\ref{T3}` (`Eq. (10)`) independently via `Papers.arxiv_2601_16854.IsMomentumRiccatiSolution`,
all downstream constructions and results in Sections 2–4 (repaired `\ref{T4}` (`Eq. (11)`),
`\ref{T5}` (`Eq. (12)`), Section 3 stochastic second-moment analysis on `IsPreBrownianReal` /
`IsBrownianReal` (`Eqs. (13)–(16)`), and Section 4 Painlevé II reduction (`Eqs. (17)–(18)`) with
$\delta = 1/2$ and `Real.airyBi` Cole–Hopf witnesses) are formalized directly without conditional
wrappers:

- **Eq. `\ref{3}` for `\ref{eq:KK1}` (`main.tex:108`, `main.tex:124`, `arXiv:2601.16854v1`)**: Disproved for any constant nonzero `sech^2` profile and for `Papers.arxiv_2601_16854.paperSolitonAnsatz` (`k₀ > 0`) in `Papers.arxiv_2601_16854.not_isKKISolution_sechSqProfile` and `Papers.arxiv_2601_16854.not_isKKISolution_paperSolitonAnsatz_const` (`## Formalization Notes` §1).
- **Momentum $P = -\frac{8}{3} k$ and `\ref{Q1}` (`main.tex:151`, `main.tex:155`, `arXiv:2601.16854v1`)**: Disproved in `Papers.arxiv_2601_16854.not_paperSolitonAnsatz_momentum_neg_eight_thirds` and `Papers.arxiv_2601_16854.not_paperSolitonAnsatz_momentum_deriv_eq_Q1`, alongside the exact momentum $P = \frac{16}{3} k^{8/3}$ in `Papers.arxiv_2601_16854.paperSolitonAnsatz_momentum` (`## Formalization Notes` §2).
- **Damped KK-I balance `\ref{P1}`, `\ref{b}`, `\ref{c}`, `\ref{Q2}`, and `\ref{T3}` (`main.tex:164`, `main.tex:168`, `main.tex:173`, `main.tex:179`, `main.tex:183`, `arXiv:2601.16854v1`)**: Disproved in `Papers.arxiv_2601_16854.not_dampedKKI_momentum_balance_P1` and `Papers.arxiv_2601_16854.not_paperSolitonAnsatz_dampedKKI_gives_Q2_T3`, alongside the true damped KK-I momentum balance `Papers.arxiv_2601_16854.dampedKKISolution_momentum_deriv` and exponent-`5/3` ODE equivalence `Papers.arxiv_2601_16854.paperSolitonAnsatz_momentum_deriv_iff` (`## Formalization Notes` §2).
- **Literal Riccati solution `\ref{T4}` (`main.tex:187`, `arXiv:2601.16854v1`)**: Disproved in `Papers.arxiv_2601_16854.not_isMomentumRiccatiSolution_riccatiBernoulliLiteral` and repaired in `Papers.arxiv_2601_16854.isMomentumRiccatiSolution_riccatiBernoulliRepaired` (`## Formalization Notes` §3).
- **Literal stochastic moment Eqs. (13)–(16) (`main.tex:202`, `main.tex:206`, `main.tex:210`, `main.tex:223`, `main.tex:235`, `arXiv:2601.16854v1`)**: Disproved in `Papers.arxiv_2601_16854.not_integral_exp_two_sigma_sq_eq_paper` (Eq. (13) to Eq. (14) integration step, repaired by `Papers.arxiv_2601_16854.repairedPaperMomentIntegral_eq`), `Papers.arxiv_2601_16854.expectation_stochRiccatiApprox_lt_paper` and `Papers.arxiv_2601_16854.not_expectation_stochRiccatiApprox_eq_paper` (Eq. (14) vs exact coupled expectation `Papers.arxiv_2601_16854.integral_sq_stochRiccatiApprox_eq`), `Papers.arxiv_2601_16854.not_expectation_sqrt_two_zero_damping_eq_paper` (Eq. (15) at $\beta = 0$ under literal $2\sigma^2\delta$ covariance $c = \sqrt{2}\sigma$, alongside $c = \sigma$ in `Papers.arxiv_2601_16854.integral_sq_stochRiccati_zero_damping`), and `Papers.arxiv_2601_16854.not_paperMomentLinear_eq_paperMomentApprox` (Eq. (16) strict inequality vs Eq. (14) for $t > 0$ at $\beta = 0$, alongside small-$t$ tangent slope matching at $t = 0$ in `Papers.arxiv_2601_16854.hasDerivAt_paperMomentApprox_zero` and `Papers.arxiv_2601_16854.hasDerivAt_trueLinearMoment_zero`) (`## Formalization Notes` §4).
- **Literal Taylor linear truncation (`main.tex:253`, `arXiv:2601.16854v1`)**: Disproved in `Papers.arxiv_2601_16854.not_taylor_linear_approx_exact` and `Papers.arxiv_2601_16854.not_taylor_linear_approx_exact_at_zero` (`## Formalization Notes` §5).
- **Literal $\tau$-ODE exponent typo (`main.tex:280`, `arXiv:2601.16854v1`) and unscaled Painlevé II scaling/LHS `\ref{r2}` (`main.tex:287`, `main.tex:290`, Eq. (18), `arXiv:2601.16854v1`)**: Disproved in `Papers.arxiv_2601_16854.not_riccatiTauProfile_line280_tau_sq`, `Papers.arxiv_2601_16854.not_painleveII_literal_lhs_unscaled`, and `Papers.arxiv_2601_16854.not_painleveII_without_scaleA_inv`, and repaired in `Papers.arxiv_2601_16854.riccatiQuadratic_tau_ode` and `Papers.arxiv_2601_16854.riccatiQuadratic_reduces_to_painleveII` (`## Formalization Notes` §5).

## Mathematical Scope & Verification

- **PDE definitions, hyperbolic integrals, and soliton momentum (`Defs.lean`,
  `SolitonMomentum.lean`)**: Formalizes the unperturbed and damped fifth-order KK-I PDEs
  (`\ref{eq:KK1}`, `\ref{2}`), the `sechSq` ansatz (`\ref{3}`), exact $\mathrm{sech}^4$ ($4/3$) and
  $\mathrm{sech}^6$ ($16/15$) integrals built on `TauCeti.MeasureTheory.Integral.Cosh`,
  change-of-variables differentiation under the integral sign (`\ref{a}`), true spatial integration
  by parts for damped KK-I solutions, the exact momentum balance for `paperSolitonAnsatz`, the
  canonical `ODE.IsRiccatiSolOn` bridges (`PaperLib.Analysis.ODE.Riccati`), the repaired
  Bernoulli Riccati solution (`\ref{T4}`, Eq. (11)), the $O(\beta^2)$ binomial approximation bound
  (`\ref{T5}`, Eq. (12)), and the formal refutations listed above.
- **Stochastic second-moment analysis (`StochasticMoments.lean`)**: Formalizes Section 3 on
  canonical `ProbabilityTheory.IsPreBrownianReal` and `IsBrownianReal` processes using
  `TauCeti.Probability.BrownianMotion.ExponentialMartingale` and
  `PaperLib.Probability.FunctionalLimit.Donsker` (`exists_standard_brownian_motion`). Proves the
  Gaussian law and variance of the integrated noise driver, exact zero-damping second moments (for
  both $c = \sigma$ and $c = \sqrt{2}\sigma$, Eq. (15)), the exact coupled Fubini expectation of
  `stochRiccatiApprox` (`integral_sq_stochRiccatiApprox_eq`) with linear-in-$\beta$ term and
  $O(\beta^2)$ remainder, and the shared Maclaurin tangent slope at $t = 0$ matching Eq. (16).
- **Painlevé II reduction (`PainleveReduction.lean`)**: Formalizes Section 4 using the signed real
  cube root `Real.signedCbrt` (`PaperLib.Analysis.Real.CardanoCubic`) and
  `PaperLib.Analysis.SpecialFunctions.Airy` (`Real.airyBi`). Proves the logarithmic-derivative
  specialization (`\ref{r1}`, Eq. (17)), automatic $C^2$ regularity and second-order ODE for
  `IsRiccatiQuadraticOn`, the $\tau = n + m t$ reduction, the repaired scaling reduction to Painlevé
  II (`IsPainleveIIOn (1 / 2)`, `\ref{r2}`, Eq. (18)), explicit `Real.airyBi` Cole–Hopf and
  pullback witnesses, and refutations of the literal Taylor truncation and scaling/LHS typos.
- **Graphical plots**: Figures 1–5 (`graph3.jpg`–`graph11.jpg`, `main.tex:128-242`, `293-294`)
  are Python numerical visualizations of soliton profiles and the Section 3 moment formulas rather
  than formal theorems, while the underlying analytic exponential growth and small-$t$ tangent
  properties are verified formally in `StochasticMoments.lean`.

## Module Map

| Module | Contents |
|:--- |:--- |
| `Papers/arxiv_2601_16854/Defs.lean` | KK-I and damped KK-I PDE residuals, `sechSq` calculus and $\mathrm{sech}^4$/$\mathrm{sech}^6$ integrals, momentum Riccati ODE and `ODE.IsRiccatiSolOn` equivalences, integrating-factor and binomial formulas, `IsRiccatiQuadraticOn`, `IsPainleveIIOn` |
| `Papers/arxiv_2601_16854/SolitonMomentum.lean` | Sections 1–2 exact $L^2$-momentum and time derivatives, change-of-variables Leibniz rule (`\ref{a}`), damped KK-I integration by parts, repaired Riccati solution (`\ref{T4}`, Eq. (11)), $O(\beta^2)$ error bound (`\ref{T5}`, Eq. (12)), non-vacuity witness, and literal PDE-to-Riccati refutations |
| `Papers/arxiv_2601_16854/StochasticMoments.lean` | Section 3 `IsPreBrownianReal` white-noise driver, exact zero-damping and coupled first-order damped second moments (Eqs. (13)–(16)), Maclaurin tangent slope matching Eq. (16), `IsBrownianReal` non-vacuity witness, and Eqs. (13)–(16) counterexamples |
| `Papers/arxiv_2601_16854/PainleveReduction.lean` | Section 4 `\ref{r1}` (Eq. (17)) logarithmic derivative, $C^2$ regularity, $\tau$-substitution ODE, repaired Painlevé II ($\delta = 1/2$, Eq. (18)) reduction via `Real.signedCbrt`, `Real.airyBi` Cole–Hopf witnesses, and scaling/typo counterexamples |
| `Papers/arxiv_2601_16854.lean` | Umbrella module re-exporting all four formalization modules |
