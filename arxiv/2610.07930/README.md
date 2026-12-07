# Adaptive Average Current-Mode Control of a Buck Converter Supplying Plasma Arc Loads (`arXiv:2610.07930v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: Adaptive Average Current-Mode Control of a Buck Converter Supplying Plasma Arc Loads
- **Authors**: Lukas Ecker and Thomas Voglhuber-Brunnmaier (Johannes Kepler University Linz, Institute of Control Systems & Institute for Microelectronics and Microsensors)
- **Copyright**: Copyright © 2026 Lukas Ecker and Thomas Voglhuber-Brunnmaier, retained under the Creative Commons Attribution 4.0 International license.
- **Source**: https://arxiv.org/abs/2610.07930 (`arXiv:2610.07930v1`, submitted 2026-10-06, `math.OC`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`), https://creativecommons.org/licenses/by/4.0/ (full legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Pursuant to Section 5 of `CC BY 4.0`, the original work is provided "as-is" and "as-available" without warranties or representations of any kind (see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: The Lean 4 modules in `Papers/arxiv_2610_07930.lean` and `Papers/arxiv_2610_07930/*.lean`, together with `README.md`, constitute an AI-generated formal mathematical adaptation and translation of the definitions, circuit equations, stability statements, and proofs from the source preprint `arXiv:2610.07930v1`. No endorsement by, or affiliation with, the original authors or their institutions is implied.

## Scope & Foundations

All mathematical definitions, circuit and error-system derivations, stability theorems, LaSalle parameter-convergence corollaries, and analytical benchmark properties in `arXiv:2610.07930v1` are formalized in **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with **zero** `sorry`s, **zero** imported `megatheorem` axioms, and **zero** open-conjecture hypotheses:

- **Sections 2.1–2.4 & 3.1 (`Defs.lean`, `ArcAndConverterModel.lean`)**: Formalizes the Andrea static electric-arc model (`\alpha(\ell_{\mathrm{arc}})`, `\beta(\ell_{\mathrm{arc}})`, pure-arc voltage `U_{\mathrm{arc}}`, effective arc resistance `R_{\mathrm{arc}}`, and combined non-arcing/arcing discharge characteristic), proving positivity, strict monotonicity of `\alpha` and monotonicity of `\beta` in `\ell_{\mathrm{arc}}`, negative-resistance strict anti-monotonicity of the pure-arc voltage on `(0, \infty)`, parallel-resistance equivalence, zero-current slope `R_c`, and high-current convergence to `\alpha(\ell_{\mathrm{arc}}) / (\pi / 2)`. Formalizes the continuous-conduction-mode averaged PWM buck-converter equations, output-node Kirchhoff current balance, adaptive current-mode control law with measured arc-voltage feedforward, online adaptation laws for `\hat{R}_L` and `\hat{L}`, and the exact bidirectional equivalence between physical trajectories `(I_L, \hat{R}_L, \hat{L})` and solutions of the closed-loop error ODE on `EuclideanSpace ℝ (Fin 3)`.
- **Section 3.2 (`Stability.lean`, `PhysicalWitnesses.lean`)**: Formalizes Theorem 1 and Corollary 1 on `EuclideanSpace ℝ (Fin 3)` and in physical variables `(I_L, \hat{R}_L, \hat{L})`:
  - Positive definiteness and orbital derivative `\dot{V}(e(t)) = -K_e e_I(t)^2 \le 0` of the quadratic Lyapunov candidate `V(e) = \frac{1}{2} L e_I^2 + \frac{1}{2\gamma_R} e_{R_L}^2 + \frac{1}{2\gamma_L} e_L^2`.
  - Global forward existence and uniqueness on `[0, \infty)` for arbitrary initial conditions under continuous bounded `(I_{L,\mathrm{ref}}, \dot{I}_{L,\mathrm{ref}})` (`existsUnique_closedLoopErrorSolOn`, `existsUnique_physicalAdaptiveSolOn`).
  - Uniform error bounds on `(e_I, e_{R_L}, e_L)`, square-integrability `\int_0^\infty e_I(t)^2\,\mathrm{d}t \le V(e(0)) / K_e`, and Barbalat asymptotic current tracking `\lim_{t \to \infty} e_I(t) = 0` (`errorSystem_lyapunov_convergence`, `physicalAdaptive_tracking_convergence`).
  - LaSalle convergence `\lim_{t \to \infty} e_{R_L}(t) = 0`, `\lim_{t \to \infty} \hat{R}_L(t) = R_L`, and constancy `\hat{L}(t) = \hat{L}(0)` under constant nonzero current references `\bar{I}_{L,\mathrm{ref}} \neq 0` (`errorSystem_constantRef_convergence`, `physicalAdaptive_constantRef_convergence`), paired with sharpness counterexamples showing that `\bar{I}_{L,\mathrm{ref}} \neq 0` is necessary for `\hat{R}_L \to R_L` and that `\hat{L}` need not converge to `L` when `\dot{I}_{L,\mathrm{ref}} \equiv 0`.
- **Section 4 (`ArcAndConverterModel.lean`, `PhysicalWitnesses.lean`)**: Formalizes inductor-current and magnetic-energy decay `\frac{\mathrm{d}}{\mathrm{d}t}\bigl(\frac{1}{2} L I_L^2\bigr) \le (U_{\mathrm{lim}} - U_{\mathrm{arc}}) I_L \le 0` under converter output-voltage saturation (`inductorEnergy_decay_of_voltage_limit`), and instantiates the concrete experimental parameters from Table 1 and the argon arc setup for Scenario A (`15` A contact-opening ignition setpoint) and Scenario B (`[10, 20]` A time-varying reference tracking). Laboratory hardware descriptions, camera setups, and empirical oscillograms in Section 4 are experimental measurements outside formal theorem statements.

## Module Guide

| Module | Contents & Source Sections (`arXiv:2610.07930v1`) |
|:--- |:--- |
| `Papers/arxiv_2610_07930.lean` | Paper umbrella re-exporting all submodules |
| `Papers/arxiv_2610_07930/Defs.lean` | Parameter structures (`AndreaArcParams`, `BuckConverterParams`, `AdaptiveCurrentGains`), static arc equations, adaptive control law, error vector field on `EuclideanSpace ℝ (Fin 3)`, `lyapunovCandidate`, `zeroErrorSubspace`, and ODE solution predicates (Sections 2 & 3.1) |
| `Papers/arxiv_2610_07930/ArcAndConverterModel.lean` | Static arc monotonicity and asymptotic limits (`I_{\mathrm{arc}} \to 0` and `I_{\mathrm{arc}} \to +\infty`), duty-cycle bounds, output-node balance, physical-to-error ODE equivalence, and voltage-limited magnetic-energy decay (Sections 2, 3.1, & 4) |
| `Papers/arxiv_2610_07930/Stability.lean` | Quadratic Lyapunov derivative, global forward existence and uniqueness on `[0, \infty)`, Theorem 1 (`L^\infty` bounds, `L^2` integrability, Barbalat tracking convergence), and Corollary 1 (LaSalle convergence of `\hat{R}_L \to R_L` for constant nonzero reference) (Section 3.2) |
| `Papers/arxiv_2610_07930/PhysicalWitnesses.lean` | Physical-variable closed-loop corollaries, Table 1 and argon-setup parameter instantiations, Scenario A & B intended-domain non-vacuity witnesses, and excitation-sharpness counterexamples (Sections 2.1, 3.2, & 4) |
