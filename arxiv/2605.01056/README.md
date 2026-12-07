# `arXiv:2605.01056v2` — Numerical Reliability of Logistic Gene Regulatory Network Models

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 (`v4.36.0`, module system) of Ismail Belgacem's paper on the numerical reliability of logistic vs. Hill gene regulatory network (GRN) models, covering every mathematical definition, analytical theorem, bifurcation classification, singularity/branch-cut obstruction, biological case study, and *a priori* Runge–Kutta error bound from `paper2.tex` (`arXiv:2605.01056v2`).

## Source & Attribution

- **Title**: *Numerical Reliability of Logistic Gene Regulatory Network Models: Preventing Expression Shutdown and Robust Integration of Boolean-Derived ODE Systems*
- **Author(s)**: Ismail Belgacem
- **Copyright**: Copyright © 2026 Ismail Belgacem (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2605.01056 (`arXiv:2605.01056v2`); arXiv q-bio.MN (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope Notes

- **Empirical simulations and plots:** Numerical software experiments and trajectory/slope plots in Sections 3–4 (R/`deSolve` runs in `fig:Oscillateur_original_l_H`, `fig:autoreg_sim`, `fig:boolean_motif`; the 80-gene Mathematica `NDSolve` notebooks `S1`/`S2` in `fig:hill_full`, `fig:hill_zoom`, `fig:logistic`; and R/Python convergence slope fits in `fig:convergence`) are computational illustrations rather than mathematical theorems; all underlying analytical identities, ODE well-posedness and stability theorems, regularity/complex-branch obstructions, patch counterexamples, and *a priori* convergence bounds are formalized.

## Module Map

All declarations reside strictly in `namespace Papers.arxiv_2605_01056` and are re-exported by [`Papers/arxiv-2605.01056.lean`](Papers/arxiv_2605_01056/).

1. [`Kernels.lean`](Papers/arxiv_2605_01056/Kernels.lean) — Logistic (`logisticPos`, `logisticNeg`) and Hill (`hillPos`, `hillNeg`) regulatory kernels; self-referential derivatives; global $C^\infty$ smoothness and $|\lambda|/4$-Lipschitz bounds; threshold slope matching ($\lambda = n/\theta$); `0 < n < 1` non-Lipschitzness; $C^{\lfloor n \rfloor}$ origin regularity breakdown; complex principal-branch non-realness for $x < 0, n \notin \mathbb{Z}$; and odd-integer negativity.
2. [`PlanarDynamics.lean`](Papers/arxiv_2605_01056/PlanarDynamics.lean) — Planar matrix continuous linear maps (`prodMatrixCLM`), local and basin-wide asymptotic stability (`IsLyapunovStable`, `IsGloballyAsymptoticallyStableIn`), uniqueness for linear scalar ODEs, Hurwitz quadratic Lyapunov exponential/asymptotic stability, Chetaev saddle instability (`det M < 0`), and `2 × 2` stable-focus spectral formulas.
3. [`TwoGeneOscillator.lean`](Papers/arxiv_2605_01056/TwoGeneOscillator.lean) — Two-gene negative-feedback logistic oscillator (`oscillatorField`) and Hill counterpart (`oscillatorHillField`), global Lipschitz flow, forward-invariant box $[0, \kappa_1/\gamma_1] \times [0, \kappa_2/\gamma_2]$, strict positivity for $t > 0$, unique equilibrium, Routh–Hurwitz local stability, absence of Hopf bifurcations and closed orbits (Bendixson), LaSalle global asymptotic stability (`isGloballyAsymptoticallyStableIn_oscillatorField`), and Example 1 basal-trap contrast.
4. [`BooleanDeMorgan.lean`](Papers/arxiv_2605_01056/BooleanDeMorgan.lean) — Recursive De Morgan Boolean-to-logistic translation (`deMorganEval`, `deMorganPhi`) on `PropositionalLogic.PropFormula`, $[0, 1]$ boundedness, multi-gene ODE systems (`multiGeneField`, `multiGeneFlow`), product-of-logistics system (`parallelRegField`, `parallelRegLip`, `parallelRegFlow`), sharp ceiling (`multiGeneFlow_le_sharp_ceiling`), and compact invariant boxes $[0, \kappa_i/\gamma_i]$ and $\prod_i [0, \max\{x_{0,i}, \kappa_i/\gamma_i\}]$.
5. [`AutoregulationHill.lean`](Papers/arxiv_2605_01056/AutoregulationHill.lean) — Positive autoregulation ODEs (`autoregLogisticField`, `autoregHillField`), loop gain `autoregGain`, global flow and invariant box, Hill origin asymptotic stability for $n > 1$, Hill tangency and three fixed points, separatrix/high-root bounds (`x^* ≈ 0.041`), nonlinear Hill trapping from `(0.01, 0.01)`, and joint trajectory existence witness.
6. [`Autoregulation.lean`](Papers/arxiv_2605_01056/Autoregulation.lean) — Logistic positive-autoregulation saddle-node characterization and asymptotic widening (Theorem 3.1 / `thm_bistability` with sharp cusp `2 * θ`), numerical critical amplification brackets (`tab:alpha_crit_logistic`, `λ = 3, 4, 5`), equilibrium sign/slope classification, and full nonlinear logistic escape (`1 < x(t)` for all $t \ge 4500$) with joint witness.
7. [`AutoregulationStability.lean`](Papers/arxiv_2605_01056/AutoregulationStability.lean) — Stability classification and global phase portrait for the autoregulation model (Corollary 3.2 / `cor:autoreg_stability`): finite-time entry into $\mathcal{B}_{\mathrm{auto}}$, Bendixson non-existence of closed orbits, Jacobian local stability and saddle equivalences (`cor_autoreg_stability_local_iff`, `cor_autoreg_stability_saddle_iff`), degenerate-cusp stability counterexample, monostable global asymptotic stability, and bistable 3-basin partition with 1D $C^\infty$ local stable manifold of the saddle.
8. [`SixGeneMotif.lean`](Papers/arxiv_2605_01056/SixGeneMotif.lean) — Minimal Boolean-derived 6-gene motif (`SixGene`, `sixGeneRules`, Section 3.3 / `subsec:minimal_boolean`), global flows for domain-guarded Hill and slope-matched logistic systems, exact $g_1$ exponential decay, basal equilibrium contrast (`0` vs. `(1 + exp 3.50918)⁻¹ ∈ (0.02905, 0.02906)`), and convergence contrast on $g_2$.
9. [`NumericalReliability.lean`](Papers/arxiv_2605_01056/NumericalReliability.lean) — Boolean minimization invariants (`PropositionalLogic.SemEquiv`), additive duplicate inflation vs. De Morgan boundedness, non-integrality of `3.50918` and zero Lebesgue measure of integers on $(1, 5)$, slope-matched multi-gene logistic vs. Hill systems, $0 < n < 1$ derivative blow-up, $C^{\lfloor n \rfloor}$ breakdown, complex branch corruption, failure of all ad-hoc Hill patches, and the Table 1 unguarded-ceiling counterexample (`multiGeneFlow_tabParams_unguarded_ceiling_false`).
10. [`RungeKuttaStability.lean`](Papers/arxiv_2605_01056/RungeKuttaStability.lean) — Contraction-regime `rkStepFamily` increment-Lipschitz convergence bounds (`multiGeneLogisticMatched_rk_convergence`, Forward Euler, Shu–Osher RK3), exact-$L$ discrete Grönwall bound (`norm_iterate_sub_flowOfLipschitz_le_exactLip`), and exact $e^{Lh}$ step-Lipschitz stability for Forward Euler, Explicit Midpoint, Explicit Heun, Shu–Osher RK3, and Classical RK4.
11. [`HillAprioriBreakdown.lean`](Papers/arxiv_2605_01056/HillAprioriBreakdown.lean) — Proposition 4.1(ii) (`prop:apriori`): exact-trajectory $C^{\lfloor n \rfloor + 2}$ regularity loss at the orthant boundary (`prop_apriori_hill_exactSol_not_contDiff`), non-vacuous RK4 order-4 failure witness at `n = 3.50918` (`prop_apriori_hill_rk4_error_fails_example`), and bundled breakdown theorem (`prop_apriori_hill_breakdown`).
12. [`AprioriConvergence.lean`](Papers/arxiv_2605_01056/AprioriConvergence.lean) — Proposition 4.1(i) (`prop:apriori`) and Section 4.7 (`subsec:convergence_check`): Faà-di-Bruno/Taylor local truncation error bounds on compact forward-invariant sets, global order-$p$ convergence with explicit `parallelRegLip` and `multiGeneLip` constants, and six-gene motif verification (`T = 6`, `h = 6 / 2^k`) for Euler, Midpoint, and RK4 (`sixGene_convergence_check`).

## Formalization Notes

Source: `paper2.tex` (`arXiv:2605.01056v2`, CC BY 4.0).

### 1. Degenerate Cusp Amplification in Theorem 3.1(ii)(b) (`thm:bistability`)

- **Location**: `paper2.tex`, line 710.
- **Statement in preprint**: Theorem 3.1(ii)(b) writes *"a single double root $z = 0$ at $\lambda\theta = 2$ (degenerate cusp at $\alpha = 2$)"*.
- **Issue**: From Theorem 3.1(i), $\alpha_{\mathrm{crit}}(0) = 4/\lambda = 2\theta$ when $\lambda\theta = 2$; hence $\alpha = 2$ holds only under the normalization $\theta = 1$ of Table `tab:alpha_crit_logistic`, and fails whenever $\theta \neq 1$.
- **Formalization & Repair (`Papers/arxiv-2605.01056/Autoregulation.lean`)**:
  - `thm_bistability_cusp_alpha_ne_two_of_theta_ne_one` exhibits the Case-1 counterexample at $\theta = 2$, $\lambda = 1$ ($\lambda\theta = 2$, unique saddle-node cusp at $\alpha = 4 = 2\theta \neq 2$, unique equilibrium and no tangency at $\alpha = 2$).
  - `logistic_saddleNode_root_trichotomy` and `thm_bistability` state and prove the sharp general cusp value `2 * theta`.

### 2. Degenerate Cusp Stability in Corollary 3.2(ii) (`cor:autoreg_stability`)

- **Location**: `paper2.tex`, line 817.
- **Statement in preprint**: Corollary 3.2(ii) writes *"An equilibrium $(m^*, x^*)$ with $x^* = \alpha f(x^*)$ is locally asymptotically stable iff $\alpha f'(x^*) < 1$, and is a saddle iff $\alpha f'(x^*) > 1$"*.
- **Issue**: At the degenerate cusp $\lambda\theta = 2, \alpha = 2\theta$, the equilibrium $(k_m/(2 k_{dm}), \theta)$ satisfies $\alpha f'(\theta) = 1$, yet $x - \alpha f(x)$ still crosses $0$ from negative to positive, making the equilibrium locally (and globally) asymptotically stable rather than unstable. (For $\lambda\theta > 2$, every tangent equilibrium with $\alpha f'(x^*) = 1$ is indeed unstable.)
- **Formalization & Repair (`Papers/arxiv-2605.01056/AutoregulationStability.lean`)**:
  - `cor_autoreg_stability_cusp_counterexample` proves that at $k_m = 2$, $k_{dm} = k_p = k_{dp} = \theta = 1$, $\lambda = 2$, the equilibrium $(1, 1)$ satisfies $\alpha f'(1) = 1$ yet is locally asymptotically stable (`ODE.IsAsympStableOn`).
  - `autoregLogistic_saddleNode_not_isLyapunovStable` proves instability when $\lambda\theta > 2$ and $\alpha f'(x^*) = 1$, and `cor_autoreg_stability_local_iff` proves the sharp equivalence `ODE.IsAsympStableOn ... ↔ α f'(x*) < 1 ∨ (λ * θ = 2 ∧ α = 2 * θ)`.

### 3. Unguarded Trajectory Ceiling in Section 4.1.2 (`subsec:protocol`, `tab:params`)

- **Location**: `paper2.tex`, line 1243 (with `tab:params` at lines 1278–1282).
- **Statement in preprint**: *"By construction, all variables satisfy $x_i(t) \leq \kappa_i/\gamma_i$ for all $t \geq 0$."*
- **Issue**: As in Proposition 4.1(i) (`paper2.tex`, line 1590), where the paper uses the initial-state ceiling $b_i = \max\{x_{0,i}, \kappa_i/\gamma_i\}$, the bound $x_i(t) \le \kappa_i/\gamma_i$ requires $x_i(0) \le \kappa_i/\gamma_i$. Table 1 (`tab:params`) allows $\kappa_i \in [53.2, 99.6]$, $\gamma_i \in [0.28, 1.98]$, and $x_i(0) \in [0.47, 99.3]$, where $x_i(0) = 99.3 > 53.2 / 1.98 \approx 26.87$.
- **Formalization & Repair (`NumericalReliability.lean`, `BooleanDeMorgan.lean`)**:
  - `multiGeneFlow_tabParams_unguarded_ceiling_false` proves that on the Table 1 realization $(\kappa_i, \gamma_i, x_i(0)) = (53.2, 1.98, 99.3)$ with $\Phi_i \equiv 0$, $x_i(t) > \kappa_i/\gamma_i$ persists on a nondegenerate initial interval $[0, 0.25]$.
  - `multiGeneFlow_le_sharp_ceiling` proves the sharp unconditional ceiling $x_i(t) \le \kappa_i/\gamma_i + \max(0, x_i(0) - \kappa_i/\gamma_i)e^{-\gamma_i t}$ for all $t \ge 0$, and `multiGeneFlow_box_invariant` / `multiGeneFlow_max_box_invariant` prove positive invariance of $[0, \kappa_i/\gamma_i]$ (when $x_i(0) \in [0, \kappa_i/\gamma_i]$) and of $\prod_i [0, \max\{x_{0,i}, \kappa_i/\gamma_i\}]$.
