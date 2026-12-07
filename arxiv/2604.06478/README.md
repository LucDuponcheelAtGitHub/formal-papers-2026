# On the blow-up of solutions to scale-invariant wave equations with damping and mass: Beyond the positive discriminant restriction (`arXiv:2604.06478v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The following minor expression discrepancies were identified while formalizing `Hamza_ARxiv1.tex` (`arXiv:2604.06478v2`). None of these affects the validity of the main theorem or auxiliary lemmas.

1. **Algebraic expansion of $\lambda(\eta, t)$ in the proof of Lemma 3.5 (`Hamza_ARxiv1.tex`, lines 564–566, equation (3.49))**:
   - **Source statement**: When reorganizing (3.47) into (3.48) with $\Sigma(t) = \left(\frac{\eta}{2} - \frac{\mu + d}{4(1 + t)}\right)\left(\mathcal{G}_d^\eta(t) + \gamma_1(t)\mathcal{F}_d^\eta(t)\right)$, the coefficient of $\mathcal{F}_d^\eta(t)$ is written in (3.49) as
     $$\lambda(\eta, t) := \frac{\eta^2}{2} + \frac{2d - \mu}{4(1 + t)}\eta - \frac{\nu^2}{(1 + t)^2} + \frac{(d - 2\mu)(3d - \mu - 8)}{8(1 + t)^2}.$$
   - **Formalized correction**: Expanding the $(1 + t)^{-2}$ terms from $\left(\eta - \frac{d}{2(1 + t)}\right)\gamma_1(t) + \frac{2\mu - d}{2(1 + t)^2} - \mathcal{K}_d^\eta(t) - \left(\frac{\eta}{2} - \frac{\mu + d}{4(1 + t)}\right)\gamma_1(t)$ cancels the $d - 2$ factors and leaves $-\frac{(d - 2\mu)(d + \mu)}{8(1 + t)^2}$:
     $$\lambda_{\mathrm{exact}}(\eta, t) = \frac{\eta^2}{2} + \frac{2d - \mu}{4(1 + t)}\eta - \frac{\nu^2}{(1 + t)^2} - \frac{(d - 2\mu)(d + \mu)}{8(1 + t)^2}.$$
     Since $0 < \mu < d$ implies $(d - 2\mu)(d + \mu) \le d^2$, the lower bound $\lambda_{\mathrm{exact}}(\eta, t) \ge \frac{\eta^2}{2} - \nu^2 - d \ge 0$ used in (3.50) (`Hamza_ARxiv1.tex`, line 572) remains valid.
   - **Lean verification**: `coeffLambda`, `coeffLambdaPaper`, `coeffLambda_algebraic_identity`, `coeffLambda_nonneg`, and the counterexample `coeffLambda_ne_coeffLambdaPaper_counterexample` at $(\mu, \nu, d, t) = (1, 1, 4, 0)$ in [`TestFunctions.lean`](Papers/arxiv_2604_06478/TestFunctions.lean).

2. **Sign convention on $\nu$ in the definition of $\eta_1$ (`Hamza_ARxiv1.tex`, lines 193 and 510–512, equation (3.41))**:
   - **Source statement**: Theorem 2.2 assumes $\nu^2 > 0$, while Lemma 3.5 (line 496) states $\eta_1(d, \mu, \nu) \ge 2$ with (3.41) defining
     $$\eta_1 := \max\left(2d + 2\mu + 2\nu + 2, \frac{4\nu^2 + (d - 2\mu)(d - 2)}{4(d - \mu)}\right).$$
     When $\nu < 0$ (which satisfies $\nu^2 > 0$), $2d + 2\mu + 2\nu + 2$ can fall below $2$ (for example, at $\mu = 1/8$, $d = 5/8$, $\nu = -7/8$, where the first branch evaluates to $7/4 < 2$ and the second branch evaluates to $163/128 < 2$, so their maximum is $7/4 < 2$).
   - **Formalized correction**: Using $|\nu|$ in `etaOne` gives
     $$\eta_1(d, \mu, \nu) := \max\left(2d + 2\mu + 2|\nu| + 2, \frac{4\nu^2 + (d - 2\mu)(d - 2)}{4(d - \mu)}\right),$$
     which coincides with the paper's formula whenever $\nu \ge 0$ (`etaOne_eq_etaOnePaper_of_nonneg`) and guarantees $\eta_1(d, \mu, \nu) \ge 2$ for all $\nu \in \mathbb{R}$ with $\nu^2 > 0$ (`two_le_etaOne`).
   - **Lean verification**: `etaOne`, `etaOnePaper`, `etaOne_eq_etaOnePaper_of_nonneg`, `two_le_etaOne`, and the counterexample `etaOnePaper_lt_two_counterexample` at $(\mu, d, \nu) = (1/8, 5/8, -7/8)$ in [`TestFunctions.lean`](Papers/arxiv_2604_06478/TestFunctions.lean).

3. **Boundary strict positivity of $\mathcal{F}_d^\eta(0)$ in Lemma 3.3 (`Hamza_ARxiv1.tex`, lines 193, 354–356, and 433, equation (3.16))**:
   - **Source statement**: Theorem 2.2 states that non-negative data $(f, g)$ "do not vanish identically" (which could be read as $f \ne 0 \lor g \ne 0$ or $f \not\equiv 0 \land g \not\equiv 0$), while Lemma 3.3 (3.16) asserts $\mathcal{F}_d^\eta(t) > 0$ for all $t \in [0, T)$, invoking $\mathcal{F}_d^\eta(0) = \varepsilon \int_{\mathbb{R}^n} f(x)\phi^\eta(x)\,dx > 0$ at line 433.
   - **Formalized distinction**: When $f = 0$ and $g \ne 0$, $(f, g)$ satisfies $f \ne 0 \lor g \ne 0$ and $C_0^\eta(f, g) > 0$, yet $\mathcal{F}_d^\eta(0) = 0$ (so strict positivity $\mathcal{F}_d^\eta(t) > 0$ holds on $(0, T)$ under $f \ne 0 \lor g \ne 0$, and on the full closed-left interval $[0, T)$ under $f \ne 0$). Lemma 3.3 (3.17), Lemma 3.5, and Theorem 2.2 all hold under the weaker condition $f \ne 0 \lor g \ne 0$.
   - **Lean verification**: `functionalF_pos` on $(0, T)$ for `f ≠ 0 ∨ g ≠ 0`, `functionalF_pos_of_f_ne_zero` on $[0, T)$ for `f ≠ 0`, and the $t = 0$ boundary witness `functionalF_zero_eq_zero_of_initial_f_zero` in [`BlowupTheorem.lean`](Papers/arxiv_2604_06478/BlowupTheorem.lean).

## Source & Attribution

- **Title**: *On the blow-up of solutions to scale-invariant wave equations with damping and mass: Beyond the positive discriminant restriction*
- **Author(s)**: Mohamed Ali Hamza
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2604.06478v2 (`arXiv:2604.06478v2`); arXiv math.AP (2026)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` form an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Overview & Scope

This formalization establishes in Lean 4, **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), all definitions, auxiliary lemmas, remarks, and the main finite-time blow-up lifespan theorem of `arXiv:2604.06478v2` (`Hamza_ARxiv1.tex`).

Consider the Cauchy problem for the scale-invariant semilinear wave equation with damping, mass, and time-derivative nonlinearity on $\mathbb{R}^n \times [0, T)$ ($n \ge 1$):

$$\partial_t^2 u - \Delta u + \frac{\mu}{1 + t} \partial_t u + \frac{\nu^2}{(1 + t)^2} u = |\partial_t u|^p, \qquad (u(x, 0), \partial_t u(x, 0)) = \varepsilon (f(x), g(x)),$$

where $\mu > 0$, $\nu^2 > 0$, $1 < p < p_{\mathrm{Gla}}(n + \mu) := 1 + \frac{2}{n + \mu - 1}$, and $(f, g) \in H^1(\mathbb{R}^n) \times L^2(\mathbb{R}^n)$ are non-negative, non-trivial, and compactly supported in $B(0, R)$. Unlike earlier test-function arguments restricted to non-negative discriminant $\delta(\mu, \nu) := (\mu - 1)^2 - 4\nu^2 \ge 0$, the separable subsolution test function $\psi_d^\eta(x, t) = (1 + t)^{d / 2} e^{-\eta t} \phi^\eta(x)$ with $d \in (\mu, \frac{p + 1}{p - 1} - n)$ yields finite-time blow-up and the lifespan upper bound

$$T \le C_d \, \varepsilon^{-\frac{2(p - 1)}{2 - (n + d - 1)(p - 1)}}$$

for small $\varepsilon \in (0, \varepsilon_0]$ regardless of the sign of $\delta(\mu, \nu)$, including the oscillatory regime $\delta(\mu, \nu) < 0$.

All proofs are carried out unconditionally on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers (`EuclideanSpace ℝ (Fin n)`, `TauCeti.W1p`, `MeasureTheory.Lp`, `InnerProductSpace.Laplacian`, and `TauCeti.sphericalHelmholtzScaled`) without assuming extra $C^1$ time regularity on the velocity functional $\mathcal{G}_d^\eta(t)$ when $\partial_t u \in L^p_{\mathrm{loc}}(\mathbb{R}^n \times (0, T))$.

## Module Map

- [`Papers/arxiv_2604_06478.lean`](Papers/arxiv_2604_06478/): Root umbrella module exporting all paper declarations under `Papers.arxiv_2604_06478`.
- [`Papers/arxiv_2604_06478/Defs.lean`](Papers/arxiv_2604_06478/Defs.lean): Ambient spaces `Space`, `H1Space`, `L2Space`; `glasseyExponent`, `blowUpTheta`, `waveDiscriminant`; $C^2$ scaling covariance of `linearWaveOp` (`linearWaveOp_scale_mul`, `linearWaveOp_scale_eq_zero_iff`); smooth test functions `IsAdmissibleTestFunction`; weak energy solutions `EnergySolution` (Definition 2.1); forward light-cone support `HasConeSupport` and its propagation to $\nabla u$ and $\partial_t u$; non-negative compactly supported initial data `IsNonnegCompactInitialData`.
- [`Papers/arxiv_2604_06478/TestFunctions.lean`](Papers/arxiv_2604_06478/TestFunctions.lean): Unnormalized spherical Helmholtz eigenfunction `spatialPhi`, temporal factor `temporalRho`, separable test function `testPsi`, formal adjoint operator `adjointWaveOp`, residual kernel `kernelK`, threshold `etaTilde` and adjoint subsolution inequality `kernelK_nonpos` (Lemma 3.1), thresholds `etaZero` and `etaOne`, algebraic ODE identities (`coeffLambda_algebraic_identity`, `shifted_ode_reorganization`), initial-data integrals `initConstC0` and `initConstC1`, and Yordanov–Zhang closed-ball $L^r$ estimates (`exists_integral_closedBall_spatialPhi_rpow_le_of_one_lt`, `exists_rpow_integral_closedBall_testPsi_ge`, Lemma 3.6).
- [`Papers/arxiv_2604_06478/FunctionalIdentities.lean`](Papers/arxiv_2604_06478/FunctionalIdentities.lean): Spatial integration by parts in $H^1(\mathbb{R}^n)$ (`integral_inner_w1pGradient_gradient_eq_neg_integral_value_laplacian`), equivalence of weak formulations (`EnergySolution.weak_eq_bis_iff`), localization to $\psi_d^\eta$ under light-cone support (`EnergySolution.weak_eq_bis_testPsi_of_hasConeSupport`), weighted functionals `functionalF` ($\mathcal{F}_d^\eta$), `functionalG` ($\mathcal{G}_d^\eta$), and `nonlinearSlice`, time derivative `hasDerivWithinAt_functionalF`, differential-integral identities `functional_integral_eq09`, `functional_diff_integral_eq6`, and `functional_volterra_eq5bis`, and localized Hölder lower bound `exists_nonlinearSlice_ge_rpow_functionalG`.
- [`Papers/arxiv_2604_06478/IntegralInequalities.lean`](Papers/arxiv_2604_06478/IntegralInequalities.lean): First-order integrating factor `intFactorGamma`, Volterra comparison principle `pos_of_volterra_strict_ineq`, and positivity and coercive lower bounds for $\mathcal{F}_d^\eta$ (`first_functional_nonneg`, `first_functional_pos_of_pos_init`, `first_functional_ge_const_on_Ico_one`, Lemma 3.3).
- [`Papers/arxiv_2604_06478/NonlinearBlowupODE.lean`](Papers/arxiv_2604_06478/NonlinearBlowupODE.lean): Second-order integrating factor `intFactorM`, weak-derivative shifted balance `intFactorM_mul_sub_eq_integral`, coercive lower bounds for $\mathcal{G}_d^\eta$ (`second_functional_nonneg`, `second_functional_ge_const_on_Ico_one`, Lemma 3.5), comparison functional `functionalL` ($L_d^\eta \le \mathcal{G}_d^\eta$), and weak chain-rule power-law lifespan bounds (`functionalL_rpow_sub_ge`, `eps_rpow_neg_ge_growth`, `lifespan_upper_bound_of_functional_system`).
- [`Papers/arxiv_2604_06478/BlowupTheorem.lean`](Papers/arxiv_2604_06478/BlowupTheorem.lean): Instantiated lower bounds `functionalF_nonneg`, `functionalF_pos`, `functionalF_pos_of_f_ne_zero`, `functionalF_zero_eq_zero_of_initial_f_zero`, `functionalF_ge_const_on_Ico_one`, `functionalG_nonneg`, and `functionalG_ge_const_on_Ico_one`; main finite-time blow-up theorems `blowup_lifespan_upper_bound`, `blowup_lifespan_upper_bound_forall_shift`, and `blowup_lifespan_upper_bound_of_discriminant_neg` (Theorem 2.2); perturbation exponent monotonicity remarks (`lifespanExponent_strictMonoOn`, `lifespanExponent_gt_damping_exponent`, `Ioo_damping_shift_eq_empty_at_glasseyExponent`, Remarks 2.3–2.4); and the negative-discriminant non-vacuity witness `exists_joint_negative_discriminant_blowup_data`.
- `## Formalization Notes`: Formalization notes on minor algebraic, sign-convention, and $t = 0$ positivity boundary details in the source TeX.
