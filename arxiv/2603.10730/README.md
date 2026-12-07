# Efficient Design of Continuation Methods for Hyperbolic Transport Problems in Porous Media

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical theory, discretization analysis, homotopy continuation designs, curve traceability metrics, and Riemann benchmark symmetries from Peter von Schultzendorff, Jakub Wiktor Both, Jan Martin Nordbotten, and Tor Harald Sandve, *Efficient design of continuation methods for hyperbolic transport problems in porous media* (`arXiv:2603.10730v1`, 2026). All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

The following sign discrepancies appear in the compiled LaTeX source of Peter von Schultzendorff, Jakub Wiktor Both, Jan Martin Nordbotten, and Tor Harald Sandve, *Efficient design of continuation methods for hyperbolic transport problems in porous media* (`arXiv:2603.10730v1`, 2026):

1. **Upwind finite-volume flux difference sign (`model.tex`, Eq. (3), line 22; `hc.tex`, Eqs. (9a) and (10a), lines 62 and 72)**:
   - **Printed formula**: For the scalar conservation law $\partial_t S + \partial_x f(S) = 0$ (Eq. (1a)) with monotone increasing fractional flow $f'(S) \ge 0$, Eq. (3) prints the implicit-Euler upwind cell-centered finite-volume equation as
     $$\frac{S_k^n - S_k^{n-1}}{\tau^n} + \frac{f(S_{k-1}^n) - f(S_k^n)}{\Delta x} = 0.$$
   - **Note**: Because $f'(S) \ge 0$ transports information from left to right ($k - 1 \to k$), the net outflow minus inflow across cell $K_k = (x_{k-1/2}, x_{k+1/2})$ is $(f(S_k^n) - f(S_{k-1}^n)) / \Delta x$. With the reversed sign $(f(S_{k-1}^n) - f(S_k^n)) / \Delta x$, the discrete system can fail to have a solution (for example, when $N = 1$, $f(S) = S$, $\tau = \Delta x = 1$, $S_{\mathrm{in}} = 0$, and $S^0 = 1$, the printed residual evaluates identically to $(S_1 - 1) + (0 - S_1) = -1 \ne 0$ for all $S_1 \in \mathbb{R}$, as verified in `ccfvmLiteralSignResidual_no_root_counterexample` in `Papers/arxiv_2603_10730/Discretization.lean`) and has Jacobian diagonal $1/\tau - f'(S_k)/\Delta x$, which can vanish or become negative rather than satisfying $1/\tau + f'(S_k)/\Delta x \ge 1/\tau > 0$.
   - **Formalization resolution**: `ccfvmUpwindResidual` (`Discretization.lean`) and `ccfvmResidual` (`ContinuationDesigns.lean`) use the outflow-minus-inflow sign $(f(S_k) - f(S_{k-1})) / \Delta x$, while `ccfvmLiteralSignResidual` and `ccfvmUpwindResidual_sub_literalSignResidual` record the exact algebraic relationship to the printed expression.

2. **Artificial diffusion operator sign (`hc.tex`, Eq. (8b), line 51)**:
   - **Printed formula**: For the vanishing artificial diffusion homotopy $\mathbf{H}_{\mathrm{d}}(\mathbf{X}) = \mathbf{F}(\mathbf{X}) + \lambda \mathbf{D}(\mathbf{X})$ (Eq. (8a)), Eq. (8b) writes the discrete artificial diffusion term as
     $$\beta \frac{\tau^n}{\Delta x} \left(S_{i-1}^{n+1} - 2 S_i^{n+1} + S_{i+1}^{n+1}\right)$$
     without a leading minus sign.
   - **Note**: In residual form $\mathbf{F}(\mathbf{S}) + \lambda \mathbf{D}(\mathbf{S}) = 0$, the discrete Laplacian $S_{k-1} - 2 S_k + S_{k+1}$ is negative semi-definite; without a leading minus sign, $\langle \mathbf{S}, \mathbf{D}(\mathbf{S}) \rangle \le 0$ (for example, for $N = 1$, $\beta = \tau = \Delta x = 1$, $S_{\mathrm{in}} = 0$, and $S_1 = 1$, the unsigned term gives $S_1 (0 - 2 S_1 + S_1) = -1 < 0$, as verified in `literalDiffusionSign_neg_energy_counterexample` in `Papers/arxiv_2603_10730/ContinuationDesigns.lean`), so adding $\lambda \mathbf{D}(\mathbf{S})$ subtracts diffusion instead of regularizing the equation.
   - **Formalization resolution**: `discreteDiffusionOp` (`ContinuationDesigns.lean`) includes the dissipative minus sign $-\beta (\tau / \Delta x)(S_{k-1} - 2 S_k + S_{k+1})$, yielding nonnegative Dirichlet energy (`sum_mul_discreteDiffusionOp_nonneg`) and strict positive-definiteness (`sum_mul_discreteDiffusionOp_pos_of_ne_zero`).

3. **Curve-tracing orientation sign in the normalized convergence metric (`hc.tex`, Eq. (12b), line 101)**:
   - **Printed formula**: Eq. (12b) writes $\tilde{r}(s) = \frac{r(s)\dot{\lambda}(s)}{\lambda(s)} \in [0, 1]$ while tracing the continuation curve from $\lambda = 1$ down to $\lambda = 0$ (`hc.tex`, line 22).
   - **Note**: When $\lambda(s)$ is parametrized monotonically from $\lambda = 1$ to $\lambda = 0$ with $\lambda(s) > 0$ and $\dot{\lambda}(s) < 0$, the unnegated product $r(s)\dot{\lambda}(s)/\lambda(s)$ is nonpositive (for example, at $\lambda(s) = 1/2$, $\dot{\lambda}(s) = -1$, and $r(s) = 1/2$, it equals $-1 \notin [0, 1]$, as verified in `literalConvRatio_neg_counterexample` in `Papers/arxiv_2603_10730/ContinuationDesigns.lean`).
   - **Formalization resolution**: `normalizedConvMetric` (`PaperLib/NumericalAnalysis/HomotopyContinuation/NewtonTraceability.lean`) defines $\tilde{r}(s) = r(s)|\dot{\lambda}(s)| / \lambda(s)$, and `fv_normalizedConvMetric_orientation_and_reachability` (`ContinuationDesigns.lean`) proves that under the decreasing-$\lambda$ orientation ($\lambda(s) > 0$, $\dot{\lambda}(s) < 0$) this equals $-r(s)\dot{\lambda}(s)/\lambda(s) \in [0, 1]$ with $\tilde{r}(s) = 1 \iff \lambda(s) + r(s)\dot{\lambda}(s) = 0$.

## Source & Attribution

- **Title**: *Efficient design of continuation methods for hyperbolic transport problems in porous media*
- **Author(s)**: Peter von Schultzendorff, Jakub Wiktor Both, Jan Martin Nordbotten, Tor Harald Sandve
- **Copyright**: Copyright © 2026 Peter von Schultzendorff, Jakub Wiktor Both, Jan Martin Nordbotten, Tor Harald Sandve (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2603.10730 (`arXiv:2603.10730v1`); arXiv math.NA (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Summary

The formalization covers all analytical models, discretization theorems, continuation formulations, traceability metrics, and benchmark invariants of the preprint (`main.tex`, `introduction.tex`, `model.tex`, `hc.tex`, `results.tex`), while leaving empirical solver wall-clock timings and plotted simulation curves outside the scope of formal proof:

1. **Continuous Buckley--Leverett PDE & Constitutive Flow Functions** (`Papers.arxiv_2603_10730.CoreyFlux`):
   - Classical solution formulation of $\partial_t S + (v/\phi)\partial_x f(S) = 0$ on $[0, L] \times [0, T]$ with initial condition $S(x, 0) = S^0$ and inlet condition $S(0, t) = S_i$, together with equivalence under the time rescaling $\tilde{t} = (v/\phi)t$ reducing $v/\phi > 0$ to unit speed $v/\phi = 1$.
   - General power-law Corey relative permeabilities $k_{r,\mathrm{w}}(S) = S^{n_w}$, $k_{r,\mathrm{n}}(S) = (1 - S)^{n_n}$ and fractional flow $f(S) = S^{n_w} / (S^{n_w} + M(1 - S)^{n_n})$, endpoint values, $[0, 1]$ invariance, and phase-relabeling symmetry $1 - f_{n_w, n_n, M}(1 - S) = f_{n_n, n_w, M^{-1}}(S)$.
   - Quadratic Corey specialization ($n_w = n_n = 2$): $C^\infty$ smoothness, closed-form first and second derivatives, immobile endpoint degeneracy $f'(0) = f'(1) = 0$, existence and uniqueness of the interior inflection point $S_{\mathrm{infl}} \in (0, 1)$ characterized by $S_{\mathrm{infl}}^2 (3 - 2 S_{\mathrm{infl}}) = M / (1 + M)$, sign of $f''$ on $(0, S_{\mathrm{infl}})$ and $(S_{\mathrm{infl}}, 1)$, and non-convexity / non-concavity on $[0, 1]$.
   - Linear relative permeability fractional flow ($n_w = n_n = 1$): strict monotonicity on $[0, 1]$, positive endpoint slopes $f_{\mathrm{lin}}'(0) = M^{-1}$ and $f_{\mathrm{lin}}'(1) = M$, identity $f_{\mathrm{lin}}(S) = S$ at $M = 1$, strict concavity for $0 < M < 1$, and strict convexity for $1 < M$.
   - Welge upper concave hull ($S_s = \sqrt{M / (1 + M)}$) and lower convex hull ($1 - \sqrt{M^{-1} / (1 + M^{-1})}$): $C^1$ smoothness across the tangency point, global concavity/convexity, extremal majorant/minorant properties, and the Rankine--Hugoniot jump condition and Oleinik entropy inequality.

2. **Implicit CCFVM Discretization & Newton Convergence Analysis** (`Papers.arxiv_2603_10730.Discretization`):
   - Implicit-Euler cell-centered finite-volume (CCFVM) upstream-mobility discretization on $N$ control volumes, unconditional existence and uniqueness of $[0, 1]$-valued discrete solutions, discrete global mass conservation, and componentwise order comparison.
   - Exact lower-bidiagonal Newton system $\mathbf{J}(S)\Delta S = -\mathbf{F}(S)$ by forward substitution, fixed-point equivalence, global geometric convergence of coupled multi-cell Newton iteration for arbitrary differentiable convex or concave monotone fluxes on $\mathbb{R}^N$, S-shaped inflection two-cycle non-convergence (via `NumericalAnalysis.HomotopyContinuation.sShapedFluxWitness`), and the one-cell-per-Newton-step immobile-front propagation barrier when $S^0 = 0$, $f(0) = 0$, and $f'(0) = 0$.

3. **Homotopy Continuation Designs & Curve Traceability Metrics** (`Papers.arxiv_2603_10730.ContinuationDesigns`, building on `NumericalAnalysis.HomotopyContinuation.Basic` and `NumericalAnalysis.HomotopyContinuation.NewtonTraceability`):
   - Convex homotopy $\mathbf{H}(\mathbf{X}; \lambda) = \lambda \mathbf{G}(\mathbf{X}) + (1 - \lambda)\mathbf{F}(\mathbf{X}) = 0$ on $\lambda \in [0, 1]$, strict positivity of the lower-bidiagonal CCFVM continuation Jacobian diagonal ($\ge 1/\tau > 0$), injectivity, and absence of turning/fold bifurcations ($\dot{\lambda}(s) \ne 0$).
   - Vanishing artificial diffusion $\mathbf{H}_{\mathrm{d}}(\mathbf{S}; \lambda) = \mathbf{F}(\mathbf{S}) + \lambda \mathbf{D}(\mathbf{S})$: discrete Dirichlet energy identity and positive-definiteness for $\beta > 0$, global tridiagonal coupling advancing saturation strictly into all $N$ cells in a single Newton step from $\mathbf{S}^{(0)} = 0$, the $\lambda \to \infty$ diffusive limit with unique constant steady state $S_k = S_i$, and CFL scaling $\beta(\omega) = \omega M_{\max}$.
   - Flux-homotopy formulations $\mathbf{H}_{\mathrm{lin}}$ and $\mathbf{H}_{\mathrm{c}}$: equivalence with the CCFVM residual for the convex-combination flux $\lambda f_{\mathrm{aux}} + (1 - \lambda) f$ and closed-form geometric multi-cell front propagation $S_k^{(1)} = (f_{\mathrm{aux}}(S_i)/\sigma_0)(c\sigma_0 / (1 + c\sigma_0))^{k+1} > 0$ in one Newton step.
   - Quantitative traceability metrics along unit-speed arclength curves $\mathbf{q}(s) = (\mathbf{X}(s), \lambda(s))$: total curvature $\kappa(s) = \|\ddot{\mathbf{q}}(s)\|_2$, first-order Euler predictor error bound $e \le \frac{1}{2} s_{\mathrm{tot}}^2 K / N^2$, longest admissible tangent predictor step size $r(s)$, normalized progress measure $\tilde{r}(s) = r(s)|\dot{\lambda}(s)|/\lambda(s) \in [0, 1]$, target reachability $\tilde{r}(s) = 1 \iff \lambda(s) + r(s)\dot{\lambda}(s) = 0$, and the curvature-controlled lower bound $\tilde{r}(s) \ge \min(1, (|\dot{\lambda}(s)|/\lambda(s))\sqrt{2\rho/K})$.

4. **Riemann Benchmark Configurations & Phase-Relabeling Symmetry** (`Papers.arxiv_2603_10730.Benchmarks`):
   - Parameter specifications and physical admissibility for `Case 1` ($M = 1$), `Case 2a` ($M = 10, S_i = 0$), `Case 2b` ($M = 10, S_i = 1$), and `Case 2c` ($M = 10, S_i = 0.8$) on $N_K = 100$ cells with $\tau^1 = 25$, safeguarded Appleyard step chopping and $[0, 1]$ projection, and vanishing diffusion scales $\omega \in \{10^{-5}, 2 \times 10^{-3}, 10^{-1}\}$.
   - Analytical flux ordering and opposite-side diagonal bending across the benchmark cases, interior non-degeneracy of `Case 2c` versus endpoint degeneracy of `Case 1`, `Case 2a`, and `Case 2b`, and the exact phase-relabeling symmetry isomorphism $(M, S_L^0, S_R^0, S_i) \mapsto (M^{-1}, 1 - S_L^0, 1 - S_R^0, 1 - S_i)$, $(S, \lambda) \mapsto (1 - S, \lambda)$ mapping `Case 2a` onto $(M = 0.1, S_L^0 = 1, S_R^0 = 0, S_i = 1)$ with identical arclength curvature $\kappa(s)$, admissible predictor step $r(s)$, and normalized convergence metric $\tilde{r}(s)$.

## Module Map

- [`Papers/arxiv_2603_10730.lean`](Papers/arxiv_2603_10730/) — Top-level umbrella exporting all four paper modules.
- [`Papers/arxiv_2603_10730/CoreyFlux.lean`](Papers/arxiv_2603_10730/CoreyFlux.lean) — Continuous Buckley--Leverett PDE, time rescaling, Corey fractional flow, linear relative permeability flow, and Welge concave/convex hulls.
- [`Papers/arxiv_2603_10730/Discretization.lean`](Papers/arxiv_2603_10730/Discretization.lean) — Implicit-Euler CCFVM upstream discretization, well-posedness, mass balance, comparison, coupled Newton convergence, and immobile-front propagation barrier.
- [`Papers/arxiv_2603_10730/ContinuationDesigns.lean`](Papers/arxiv_2603_10730/ContinuationDesigns.lean) — CCFVM continuation Jacobian injectivity, vanishing diffusion, flux-homotopy designs, and arclength curvature and tangent traceability bounds.
- [`Papers/arxiv_2603_10730/Benchmarks.lean`](Papers/arxiv_2603_10730/Benchmarks.lean) — Riemann benchmark configurations, Appleyard corrector safeguards, constitutive flow comparisons, and exact phase-relabeling symmetry.
- `## Formalization Notes` — Statement sign discrepancies and formalization notes relative to `arXiv:2603.10730v1`.
