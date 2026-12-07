# Formalization of `arXiv:2608.02419`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

Source checked: `GPI_Scheme.tex` (`arXiv:2608.02419`, dated 2026-08-03).

1. **Case I positive real boundary root count (`\label{subsubsec:Uni_R_nm}`, `GPI_Scheme.tex:1196-1202`)**
   - *Discrepancy*: For even $l_n$ in `\eqref{eqn:Stability_Uniform_Root_Finding_Equations_LR1}`, $\frac{1}{\rho^{\mathfrak{M}_n}} = (-1)^{l_n} [(R^n + 1)\rho - R^n]^{l_n}$, the text notes that $\rho = 1$ is always a root for all $R^n > 0$ and $\mathfrak{M}_n \in \mathbb{N}$, and subsequently writes that there are "no positive real roots" for $R < R_{\text{critical}}$ and "two positive real roots" for $R^n > R^n_{\text{critical}}$. Those counts describe only the subinterval $(0, R^n / (R^n + 1))$, omitting $\rho = 1 \in (R^n / (R^n + 1), \infty)$ (which is nonetheless counted when concluding that the equation has at most four real roots for even $\mathfrak{M}_n$ and at most three for odd $\mathfrak{M}_n$).
   - *Counterexamples and repair (`Papers/arxiv_2608_02419/UniformThreshold.lean`)*:
     - `caseI_below_crit_positive_root_counterexample` proves that at $l = 2$, $\mathfrak{M} = 2$, $R = 1$, we have $1 < R_{\text{critical}}$, yet $\{ \rho \in \mathbb{R} \mid 0 < \rho \land \text{LR1}(2, 2, 1, \rho) \} = \{1\}$ has cardinality $1 \ne 0$.
     - `caseI_above_crit_three_positive_roots_counterexample` proves that at $l = 2$, $\mathfrak{M} = 2$, $R = 10 > R_{\text{critical}}$, `LR1` admits three distinct positive roots $0 < \rho_a < \rho_b < 1$.
     - `caseI_positive_root_classification_repaired` formalizes the sharp classification on $(0, \infty)$: 1 positive root for $R < R_{\text{critical}}$, 2 at $R = R_{\text{critical}}$, and 3 for $R > R_{\text{critical}}$.

2. **Intermediate discriminant line for $l_n = 2$ non-uniform splitting (`\label{subsubsec:Non_Uni_R_nm}`, `GPI_Scheme.tex:1611`)**
   - *Discrepancy*: In the three-line expansion of the quadratic discriminant $(\mathfrak{M}_n + 1)^2 S^2 - 4\mathfrak{M}_n(\mathfrak{M}_n + 2)\mathcal{B}$, the middle line prints $(R^{n,1} + 2)$ as the last factor of $4 R^{n,0} R^{n,1} (R^{n,0} + 1)(R^{n,1} + 2)$, whereas the definition $\mathcal{B} := R^{n,0} R^{n,1}(R^{n,0}+1)(R^{n,1}+1)$ and the concluding line $(\mathfrak{M}_n + 1)^2 \mathcal{A}^2 + 4\mathcal{B}$ require $(R^{n,1} + 1)$.
   - *Counterexample and repair (`Papers/arxiv_2608_02419/NonUniformTwoStep.lean`)*:
     - `nonUniformDisc_intermediate_discrepancy` proves that at $\mathfrak{M}_n = 1, R^{n,0} = 1, R^{n,1} = 1$, the printed intermediate expression evaluates to $24 \ne 16$ (and strictly exceeds `nonUniformDisc` by $4 R^{n,0} R^{n,1} (R^{n,0} + 1) > 0$ for all $R^{n,0}, R^{n,1} > 0$), while replacing $(R^{n,1} + 2)$ with $(R^{n,1} + 1)$ agrees with `nonUniformDisc` for all $\mathfrak{M}_n, R^{n,0}, R^{n,1}$.

3. **Slow eigenvalue expression in the nonlinear stiff ODE (`\label{subsec:Non_Linear_Stiff_variable_Stiffness}`, `GPI_Scheme.tex:2159`)**
   - *Discrepancy*: For the Jacobian of `\eqref{eqn:NonLinear_Stiff_ODE_Increase_Stiffness}`, the text writes $\lambda_{\text{fast}} \approx -f(t)$ and $\lambda_{\text{slow}} = -(u_2 + 2\alpha u_1 + u_1 \sin(2u_1))$ with an equality sign. The formula for $\lambda_{\text{slow}}$ is the $f \to +\infty$ asymptotic limit of the slow eigenvalue rather than an exact eigenvalue of the $2 \times 2$ Jacobian for finite stiffness $f$.
   - *Counterexample and repair (`Papers/arxiv_2608_02419/StiffODEModel.lean`)*:
     - `stiff_asymptotic_eig_ne_exact_at_init` evaluates at the initial condition $(u_1, u_2) = (1, 0)$ with $\alpha = 1/5$ and shows $\det(\lambda_0 I - J) = (2/5 + \sin 2)\sin 2 > 0$ for every finite $f \in \mathbb{R}$.
     - `stiffEigSlow_charPoly` and `tendsto_stiffEigSlow` prove that the exact slow eigenvalue branch satisfies the finite-$f$ characteristic equation and converges to $-(u_2 + 2\alpha u_1 + u_1 \sin(2 u_1))$ as $f \to +\infty$.

4. **Finite-$\mathfrak{M}_n = 20$ splitting thresholds in Tables 5 and 6 (`\label{table:Stability_Numerical_Validation_Non_Uni_l2_Example1}`, `GPI_Scheme.tex:1707`; `\label{table:Stability_Numerical_Validation_Non_Uni_l2_Example2}`, `GPI_Scheme.tex:1725`)**
   - *Discrepancy*: For $\mathfrak{M}_n = 20$ and $l_n = 2$, Table 5 ($c^{n,0} = 0.4, c^{n,1} = 0.6$) prints $R_s^n = 76.3380$ and $R_d^n = 76.3383$, and Table 6 ($c^{n,0} = 0.2, c^{n,1} = 0.8$) prints $R_s^n = 19.7919$ and $R_d^n = 19.7920$ as single and two-component values, respectively. Exact evaluation gives critical splitting thresholds $\approx 76.34071$ (Table 5) and $\approx 19.79222$ (Table 6), so both printed $R_d^n$ entries remain single connected intervals.
   - *Counterexamples and repairs (`Papers/arxiv_2608_02419/NonUniformAsymptotics.lean`)*:
     - `nonUniform_table5_M20_counterexample` proves `76.3383 / 20 < nonUniformCritGamma 20 (2 / 5) (3 / 5)` and `IsConnected (nonUniformRealStabilityRegion 2 20 ![2 / 5 * 76.3383, 3 / 5 * 76.3383])`.
     - `nonUniform_table6_M20_counterexample` proves `19.792 / 4 < nonUniformCritGamma 20 (1 / 5) (4 / 5)` and `IsConnected (nonUniformRealStabilityRegion 2 20 ![19.792, 4 * 19.792])`.
     - `nonUniform_table5_M20` and `nonUniform_table6_M20` establish sharp two-sided brackets confirming transition to two disconnected components strictly below $76.3408$ and $19.7923$.

5. **Time-dependent relaxation-time sufficiency condition (`\label{sec:Relaxation_Time}`, `GPI_Scheme.tex:1858, 2049-2086`; `\label{subsec:Pure_Diff}`, `GPI_Scheme.tex:2547-2550`)**
   - *Discrepancy*: Starting from `\eqref{eqn:Relax_stability_Inequality}`, $\lambda_*(\bar{t})\,\bar{\partial T}^{n,m} \exp(-\int_{T^{n,m}}^{T^{n,m}+\tau^{n,m}} \lambda_*(s)\,ds) \le 1$ with $\bar{t} = T^{n,m} + \tau^{n,m}$, Section 4 derives the necessary lower bound $\tau^{n,m} \ge \frac{1}{\lambda_*^{\min}} \log(\bar{\partial T}^{n,m}\lambda_*^{\min})$ and subsequently uses `\eqref{eqn:Relaxation_Bound_Stiffness_General}` and `\eqref{eqn:Relaxation_Bound_Increasing_Stiffness}` ($\tau^{n,m} \ge \frac{1}{\lambda_*(T^{n,m})} \log(\partial T^{n,m}\lambda_*(T^{n,m}))$, i.e. $\beta = 1$ in `\label{subsec:Pure_Diff}`) as a sufficient relaxation-time criterion. When $\lambda_*$ increases on $[T^{n,m}, T^{n,m}+\tau^{n,m}]$, saturating the $\beta = 1$ lower bound does not in general compensate the endpoint factor $\lambda_*(T^{n,m}+\tau^{n,m})$.
   - *Counterexamples and repairs (`Papers/arxiv_2608_02419/AdaptiveStrategies.lean`, `Papers/arxiv_2608_02419/DiffusionAndAiryModels.lean`)*:
     - `relax_increasing_bound_insufficient` constructs `lam t = 1/100 + t`, `dT = 101`, and `τ = Real.log (lam 0 * dT) / lam 0` satisfying monotonicity, positivity, and `Real.log (lam 0 * dT) / lam 0 ≤ τ` (with `0 < τ < 1`, `0 < dT - τ`), yet `¬ relaxStability (dT - τ) lam 0 τ`.
     - `diffBurstLength_beta_one_not_relaxStability` shows that `β = 1` in `diffBurstLength` violates `relaxStability` evaluated at `T + τ` both at the Section 6.2 benchmark parameters (`lamTilde = 2500`, `ω = 1/20`, `dx = π/20`, `T = 0`) with remainder `diffMacroStep` and for the projective remainder `dT - τ` at `ω = 101, dx = 1, lamTilde = 1/100, T = 0`.
     - `relaxStability_of_min_le` and `relaxStability_of_monotoneOn` prove the repaired sufficient criterion `Real.log (lam (T + τ) * dT) / lam_min ≤ τ`, while `diffBurstLength_relaxStability` and `diff_paper_params_relaxStability` prove that `1 < β` with `β / (β - 1) ≤ lamTilde * exp T` (in particular the Section 6.2 choice `β = 2`) restores `relaxStability`.

6. **Burst-decrease threshold rounding (`\label{subsubsec:Non_Linear_Increasing_Stiffness}`, `GPI_Scheme.tex:2185`)**
   - *Discrepancy*: For $\Delta T = 5\mathrm{e}{-2} = 1/20$, the text states $\lambda_* > \frac{\exp(1)}{\Delta T} \approx 54.35$, whereas $\exp(1)/(1/20) = 20 \exp(1) \approx 54.3656$.
   - *Witness (`Papers/arxiv_2608_02419/StiffODEModel.lean`)*: `stiffBurstThreshold_bounds` proves `54.365 < Real.exp 1 / (1 / 20 : ℝ) < 54.366`, and `stiffBurstThreshold_printed_lt` proves `54.35 < Real.exp 1 / (1 / 20 : ℝ)`.

## Source & Attribution

- **Title**: *Generalised projective integration scheme in equation-free multiscale modelling*
- **Author(s)**: Tanay Kumar Karmakar, Durga Charan Dalal
- **Copyright**: Copyright © 2026 Tanay Kumar Karmakar, Durga Charan Dalal (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2608.02419 (`arXiv:2608.02419v1`); arXiv math.NA (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This directory formalizes the mathematical definitions, analytical derivations, stability theory, asymptotic threshold limits, adaptive strategies, and analytical benchmark models from `GPI_Scheme.tex` (arXiv preprint `arXiv:2608.02419`, dated 2026-08-03) inside `namespace Papers.arxiv_2608_02419`, using **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero external axioms.

All schemes and stability predicates are stated directly on canonical upstream carriers (`ButcherTableau`, `forwardEulerStep`, `forwardEulerTableau`, `Dahlquist.stabilityRegion`, `Dahlquist.expTaylorPoly`, `Real.airyAi`, `Real.airyBi`).

All mathematical definitions, analytical derivations, stability criteria, threshold equations, adaptive bounds, and Section 6 differential-equation and finite-difference benchmark models (together with concrete stability-splitting brackets and Figures 2–3, 5, and 7 regime witnesses) are proved in Lean 4; the MATLAB CPU timing, memory usage, and floating-point solver error tables/plots in Section 6 report numerical simulation outputs.

Six minor source discrepancies identified during formalization (with verified Lean counterexamples and amended theorems) are documented in `## Formalization Notes`.

## Module Inventory & Source Mapping

| Module | Paper Section(s) | Main Contents |
|:--- |:--- |:--- |
| [`Scheme.lean`](Papers/arxiv_2608_02419/Scheme.lean) | Section 2 | Three-scale GPI micro/meso/macro/outer rollout (`gpiMesoStep`, `gpiMacroStep`, `gpiOuterRollout`), explicit `ButcherTableau` equivalence (`gpiButcherTableau`, `gpiMesoStep_euler_eq_nonAutExplicitStep`), final micro-step independence (`gpiMesoStep_euler_independent_of_last`), and Table 2 reductions (`PI`, `PD`, `GPD-I`, `PRK1`, `HMM`, `FLAVORS`, `VSHMM`, `BA`). |
| [`LinearStability.lean`](Papers/arxiv_2608_02419/LinearStability.lean) | Section 3.0 | Non-autonomous Dahlquist linear rollout, mesoscopic/macroscopic amplification factors, `ButcherTableau.stabilityFunction` bridge, `Dahlquist.stabilityRegion` degree and boundedness in the $\rho$-plane, $2\pi i$-periodicity/unboundedness in the $\Theta$-plane for `Complex.exp` vs. boundedness/non-$A$-stability for explicit RK inner integrators (`Dahlquist.expTaylorPoly`, Euler), and non-vacuity witness `gpiNonVacuityWitness`. |
| [`UniformSplitting.lean`](Papers/arxiv_2608_02419/UniformSplitting.lean) | Section 3.1.1 | Uniform extrapolation ratio `uniformMacroAmp`, boundary equations `uniformLR1`/`uniformLR2`, interior derivative and critical point `uniformCritRho`, and Case I–IV real root counts (`≤ 4` distinct real roots). |
| [`UniformThreshold.lean`](Papers/arxiv_2608_02419/UniformThreshold.lean) | Section 3.1.1 | Exact critical peak amplitude, unique finite-$M$ threshold `uniformRCrit`, 1- vs. 2-component stability transitions, and amended Case I positive-root classification with `l = 2, M = 2` counterexamples. |
| [`UniformAsymptotics.lean`](Papers/arxiv_2608_02419/UniformAsymptotics.lean) | Section 3.1.1 | $M \to \infty$ scaling $R = \gamma M$, transcendental equation $l^l \gamma^l = \exp(l + 1/\gamma)$, universal base constant $w_* \in (3.5911, 3.5912)$, strict monotonicity of $\gamma_*(l)$, convergence `uniformRCrit l M / M → uniformSplittingGamma l`, Table 3 ($l = 1..4$) & Table 4 ($M = 20$) brackets, and $l = 4, M = 8$ cases. |
| [`NonUniformSplitting.lean`](Papers/arxiv_2608_02419/NonUniformSplitting.lean) | Section 3.1.2 | Non-uniform macroscopic amplification `nonUniformMacroAmp`, logarithmic critical equations, negative-axis root uniqueness, and the `≤ 4` boundary-root bound outside `[rhoHatMin, rhoHatMax]`. |
| [`NonUniformTwoStep.lean`](Papers/arxiv_2608_02419/NonUniformTwoStep.lean) | Section 3.1.2 | Two-meso-step ($l = 2$) critical quadratic, discriminant identity and intermediate-display discrepancy repair, strict interleaving $\rho_- < r_{\min} < \rho_+$, `≤ 6` real roots, 1/2/3-interval characterizations, and Figures 2–3, 5, and 7 witnesses. |
| [`NonUniformAsymptotics.lean`](Papers/arxiv_2608_02419/NonUniformAsymptotics.lean) | Section 3.1.2 | $M \to \infty$ limits under $R^{n,m} = \gamma c^{n,m} M$, elimination of the $+$-branch, unique splitting parameter `nonUniformSplittingGamma`, reduction `nonUniformSplittingGamma 1 1 = uniformSplittingGamma 2`, finite-$M$ threshold `nonUniformCritGamma` convergence, Table 5/6 brackets at $M = \infty$ and $M = 20$, and $M = 20$ printed-$R_d^n$ counterexamples. |
| [`AdaptiveStrategies.lean`](Papers/arxiv_2608_02419/AdaptiveStrategies.lean) | Sections 4–5 | Exact damping ODE solution, endpoint-coupled `relaxStability` estimates for constant, bounded, and monotone spectra (including `relax_increasing_bound_insufficient` counterexample and `lam(T + τ)` repair), Forward Euler step-stability equivalence, and adaptive micro step-size recurrence (`adaptiveMicroTimes`, `adaptiveMicroSteps`). |
| [`StiffODEModel.lean`](Papers/arxiv_2608_02419/StiffODEModel.lean) | Section 6.1 | Nonlinear stiff ODE vector field, Jacobian, exact/asymptotic eigenvalues (`tendsto_stiffEigSlow`, `tendsto_stiffEigFast_add`, `tendsto_stiffEigFast_div`), finite-$f$ eigenvalue witness, reduced slow manifold ODE, $[0, 1]^2$ invariant box, burst threshold $\exp(1)/\Delta T \in (54.365, 54.366)$ (`stiffBurstThreshold_printed_lt`), and $f(t) = 10^t$ micro-step bounds. |
| [`DiffusionAndAiryModels.lean`](Papers/arxiv_2608_02419/DiffusionAndAiryModels.lean) | Sections 6.2–6.3 | Diffusion PDE exact solution (`diffExactSol`), boundary/initial conditions, semidiscrete spectrum scaling, concrete 4th/2nd-order finite-difference matrix `diffFDMatrix` (`μ.re < 0`, `‖μ‖ < 2500` for `Δx = π/20`), exponential cancellation in `diffBurstLength`, $\beta = 1$ counterexamples and $\beta = 2$ relaxation/micro-step bounds; non-autonomous Airy companion matrix eigenvalues ($\pm i\sqrt{t}$ / $\pm\sqrt{-t}$), exact `Real.airyAi`/`Real.airyBi` solution, uniqueness, and $l=1, M_0=0$ GPI Forward Euler reduction. |
