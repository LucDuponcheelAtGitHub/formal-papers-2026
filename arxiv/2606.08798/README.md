# State-Feedback Control of Logistic-Based Gene Regulatory Networks (`arXiv:2606.08798`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

Source: Ismail Belgacem, *"State-Feedback Control of Logistic-Based Gene Regulatory Networks: Closed-Form Lyapunov Certificates, Monostabilization, and Delay-Uniform Stability"*, `arXiv:2606.08798` (`2026-06-07`), `Paper_StateFeedback_arxiv.tex`.

### 1. Delay Dependence of the Exponential Decay Rate in Theorem 4

- **Source location**: Section 6, Theorem 4 (`\label{thm:halanay}`, `Paper_StateFeedback_arxiv.tex`, lines 1194–1215 of `arXiv:2606.08798`).
- **Note**: Lines 1205–1212 state:
  > *"Explicitly, there exist $C, \beta > 0$ depending only on $(\kappa, \gamma, K, \lambda)$ such that for every initial history $\varphi \in C([-\tau, 0]; [0, \infty))$ and every $\tau \ge 0$, $|x(t) - x_K^*| \le C e^{-\beta t} \sup_{-\tau \le s \le 0} |\varphi(s) - x_K^*|$, $t \ge 0$, where $\beta > 0$ is the unique positive solution of the transcendental equation $\beta = (\gamma + K) - (\kappa \lambda / 4) e^{\beta \tau}$."*

  As the defining equation on lines 1213–1214, the proof via Halanay's inequality (lines 1234–1237, citing A. Halanay, *Differential Equations: Stability, Oscillations, Time Lags*, Academic Press, 1966), and Corollary 4 (`\label{cor:halanay_rate}`, lines 1255–1273) show, the exponential rate $\beta = \beta(\tau) > 0$ depends on the delay $\tau$ and satisfies $\beta(\tau) \le \tau^{-1} \ln\bigl((\gamma + K) / (\kappa \lambda / 4)\bigr) \to 0$ as $\tau \to \infty$. What holds uniformly across all finite delays $\tau \ge 0$ is the stability threshold $\gamma + K > \kappa \lambda / 4$ (together with the prefactor $C = 1$ and strict positivity $\beta(\tau) > 0$ at each finite $\tau \ge 0$), rather than a single delay-independent decay rate $\beta > 0$.
- **Counterexample on genuine carriers**: In `Papers/arxiv_2606_08798/DelayStability.lean`:
  - `Papers.arxiv_2606_08798.LogisticGRN.counterexample_params_satisfy_hypotheses` verifies that the concrete activating parameters $(\kappa, \gamma, \theta, \lambda, K, x^d) = (2, 2, 1, 1, 1, 2)$ satisfy all positivity hypotheses and the strict Halanay condition $\gamma + K = 3 > 1 / 2 = \kappa \lambda / 4$, with unique equilibrium $x_K^* = 1 \in [0, \infty)$.
  - `Papers.arxiv_2606_08798.LogisticGRN.exists_tau_halanayRate_lt` and `Papers.arxiv_2606_08798.LogisticGRN.exists_tau_halanayRate_counterexample_lt` prove that for every candidate $\beta > 0$, there exists $\tau \ge 0$ such that the transcendental root $\beta(\tau) = \mathrm{ODE.halanayRate}\;(\gamma + K)\;(\kappa \lambda / 4)\;\tau\;0$ satisfies $\beta(\tau) < \beta$.
  - `Papers.arxiv_2606_08798.LogisticGRN.thm_halanay_uniform_rate_counterexample` proves directly on solutions (`ODE.IsGlobalRetardedSol`) of `Papers.arxiv_2606_08798.LogisticGRN.scalarDelayedField true 2 2 1 1 1 2 τ` starting from continuous nonnegative histories $\varphi \in C([-\tau, 0]; [0, \infty))$ that no delay-independent constants $C > 0$ and $\beta > 0$ satisfy $|x(t) - 1| \le C e^{-\beta t} \sup_{-\tau \le s \le 0} |\varphi(s) - 1|$ across all $\tau \ge 0$ and $t \ge 0$.
- **Amended formalization**: `Papers.arxiv_2606_08798.LogisticGRN.halanay_delay_convergence_of_cond` and `Papers.arxiv_2606_08798.LogisticGRN.halanay_delay_convergence_of_cond_nonneg` (`Papers/arxiv_2606_08798/DelayStability.lean`) prove that whenever $\gamma + K > \kappa \lambda / 4$, for every fixed delay $\tau \ge 0$, the rate $\beta(\tau) = \mathrm{ODE.halanayRate}\;(\gamma + K)\;(\kappa \lambda / 4)\;\tau\;0$ is strictly positive, uniquely solves $\beta = (\gamma + K) - (\kappa \lambda / 4) e^{\beta \tau}$, and bounds every trajectory from $\varphi \in C([-\tau, 0]; [0, \infty))$ with prefactor $C = 1$:
  $$|x(t) - x_K^*| \le e^{-\beta(\tau) t} \sup_{-\tau \le s \le 0} |\varphi(s) - x_K^*|, \qquad t \ge 0.$$

## Source & Attribution

- **Title**: *State-Feedback Control of Logistic-Based Gene Regulatory Networks: Closed-Form Lyapunov Certificates, Monostabilization, and Delay-Uniform Stability*
- **Author(s)**: Ismail Belgacem
- **Copyright**: Copyright © 2026 Ismail Belgacem (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2606.08798 (`arXiv:2606.08798v1`, `2026-06-07`); arXiv math.DS (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This repository formalizes all mathematical definitions, theorems, propositions, corollaries, and
analytical remarks from `Paper_StateFeedback_arxiv.tex` under
**standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero
imported megatheorems. All project declarations live inside
`namespace Papers.arxiv_2606_08798.LogisticGRN`.

- **Numerical ODE simulation / R plotting exclusions**: Section 7 (`\label{sec:control_example}`,
  Figure 1 trajectories and root approximations) and Section 8 (`\label{sec:numerical}`, Table 1
  LSODA integrations and parameter-scan figures 2–5) report numerical R/LSODA simulations, which
  are outside theorem-proving scope; every exact algebraic and stability property of the T-cell
  switch (`K* = 6.5`, cusp window membership `φ₋(30) < 6 < φ₊(30)`, Halanay brackets) and
  two-gene benchmark (`(γ₁ + K₁)(γ₂ + K₂) = 9/4 > 25/64`, `globalRate = 7/8`, Hurwitz stability,
  Gershgorin dominance) is proved formally in `Papers/arxiv_2606_08798/Examples.lean`.
- **Statement discrepancy in Theorem 4**: See
  `## Formalization Notes` for the quantifier discrepancy regarding delay dependence of the
  exponential decay rate `β(τ)` as `τ → ∞`, together with a formal counterexample and repaired
  delay-dependent formulation.

## Modules

- [`Papers/arxiv_2606_08798/Model.lean`](Papers/arxiv_2606_08798/Model.lean) — Logistic and Hill regulatory functions,
  multi-gene products, Architectures A/B and output-multiplicative control, two-gene benchmark
  (Section 2).
- [`Papers/arxiv_2606_08798/LyapunovCertificates.lean`](Papers/arxiv_2606_08798/LyapunovCertificates.lean) — Closed-form
  diagonal Lyapunov certificate `P = diag(B, A)` for `2 × 2` sign-structured systems, tightness,
  diagonal uniqueness, spectrum, settling-time bound, and ISS perturbation bounds (Section 4).
- [`Papers/arxiv_2606_08798/CuspBistability.lean`](Papers/arxiv_2606_08798/CuspBistability.lean) — Scalar logistic
  self-activation vector fields, forward invariance, dimensionless cusp bifurcation curves, and
  open-loop three-equilibrium characterization (Section 5 background).
- [`Papers/arxiv_2606_08798/Monostabilization.lean`](Papers/arxiv_2606_08798/Monostabilization.lean) — Critical
  monostabilization gain `K* = κλ/4 - γ`, global asymptotic/exponential stability for `K ≥ K*`,
  subcritical bistability persistence and minimality of `K*`, and Hill maximum slope (Section 5).
- [`Papers/arxiv_2606_08798/DelayStability.lean`](Papers/arxiv_2606_08798/DelayStability.lean) — Delayed scalar feedback
  loop, global well-posedness, Halanay convergence, uniform-rate counterexample, and closed-form
  rate bounds/asymptotics (Section 6).
- [`Papers/arxiv_2606_08798/StateFeedback.lean`](Papers/arxiv_2606_08798/StateFeedback.lean) — Feedforward-plus-proportional
  state-feedback law, global ODE well-posedness, local Gershgorin Hurwitz & nonlinear exponential
  stability, global two-gene quadratic Lyapunov dissipation/decay & equilibrium uniqueness, global
  settling time, and time-varying reference tracking (Sections 3.0–3.2).
- [`Papers/arxiv_2606_08798/NGeneMetzler.lean`](Papers/arxiv_2606_08798/NGeneMetzler.lean) — Local vs. global stability
  comparison, canonical `Matrix.IsMetzler` comparison matrix, and general `n`-gene global
  exponential stability under Hurwitz stability and row diagonal dominance (Section 3.2).
- [`Papers/arxiv_2606_08798/LogisticAdvantage.lean`](Papers/arxiv_2606_08798/LogisticAdvantage.lean) — Logistic vs. Hill
  decoupling & controllability analysis across control architectures, and closed-form local Lyapunov
  / parametric model-mismatch robustness bounds (Sections 3.3, 4).
- [`Papers/arxiv_2606_08798/Examples.lean`](Papers/arxiv_2606_08798/Examples.lean) — Analytical worked-example and
  benchmark instantiations, including concrete non-equilibrium global trajectories (Sections 5, 7, 8).
