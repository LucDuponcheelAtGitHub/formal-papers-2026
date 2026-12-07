# Well-Balanced Schemes for Hyperbolic Kinetic Relaxation

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

All section and equation references below refer to `arXiv:2605.25887v2` (*Well-Balanced Schemes for Hyperbolic Kinetic Relaxation* by León Miguel Ávila León, Manuel Jesús Castro Díaz, José María Gallardo, and Victor Michel-Dansac).

### 1. Quadrature Weight Sensitivity in Algorithm 1

- **Source location**: `arXiv:2605.25887v2`, Section 2.2, Algorithm 1, eq. (2.13).
- **Note**: In `arXiv:2605.25887v2`, Algorithm 1 contracts quadrature weights $\omega_m$ in $\sum_{m=1}^M \omega_m u_i^e(x_i^m) = \bar{u}_i$ and $v_j = \bar{u}_j - \sum_{m=1}^M \omega_m u_i^e(x_j^m)$. To verify that the well-balancedness proof is genuinely sensitive to this contraction, [`alg1_nodeWeight_erratum_counterexample`](Papers/arxiv_2605_25887/ModelEquilibria.lean) in [`ModelEquilibria.lean`](Papers/arxiv_2605_25887/ModelEquilibria.lean) instantiates [`paperBuggyQuadCellAvg`](Papers/arxiv_2605_25887/ModelEquilibria.lean) (which substitutes reference node coordinates $\alpha_m$ for weights $\omega_m$) on Burgers' equation (`burgersBalanceLaw 1`, $\alpha = 1$) with equilibrium $u^e(x) = e^x$ (`burgersStationary 1 1`), grid parameters $x_0 = 0, \Delta x = 1$, and 1-point Gauss–Legendre midpoint quadrature (`gaussLegendreUnitRule 0`, where $\alpha_0 = \frac{1}{2}$ and $\omega_0 = 1$). Under all standing assumptions:
  1. Using $\alpha_0 = \frac{1}{2}$ in the local stationary equation selects $x \mapsto 2 e^x$ (`burgersStationary 1 2`) instead of $u^e$, violating `IsWellBalancedReconstruction` on cell $0$ at $x = 0 \in (0, 1)$ for every zero-exact fluctuation reconstruction $Q$.
  2. Even with $u_i^e = u^e$, the fluctuation formula leaves $\bar{u}_j - \sum_m \alpha_m u^e(x_j^m) = \frac{1}{2} u^e(x_j) \neq 0$ for every $j \in \mathbb{Z}$.
- **Formalization**: `quadCellAvg`, `wbFluctuation`, and `wbReconstruct` in [`WellBalancedReconstruction.lean`](Papers/arxiv_2605_25887/WellBalancedReconstruction.lean) contract quadrature weights $\omega_m$ (`quad.weights`) as in eq. (2.13), under which `isWellBalancedReconstruction_wbReconstruct` holds.

### 2. Missing Minus Sign in Central Weight `γ_2` of Suzuki's Composition

- **Source location**: `arXiv:2605.25887v2`, Section 3.1.1, eq. (3.10).
- **Note**: Eq. (3.10) writes the five-stage fourth-order Suzuki splitting weights as
  $$\gamma_0 = \gamma_1 = \gamma_3 = \gamma_4 = \frac{1}{4 - 4^{1/3}}, \qquad \gamma_2 = \frac{4^{1/3}}{4 - 4^{1/3}},$$
  printing $+4^{1/3}$ rather than $-4^{1/3}$ in the numerator of $\gamma_2$.
- **Compiling counterexample**: [`suzukiGammaPaper_sum_ne_one`](Papers/arxiv_2605_25887/ExplicitFiniteVolume.lean) in [`ExplicitFiniteVolume.lean`](Papers/arxiv_2605_25887/ExplicitFiniteVolume.lean) defines the printed weights `suzukiGammaPaper` and proves $2 < \sum_{k=0}^4 \gamma_k$ and $\sum_{k=0}^4 \gamma_k \neq 1$, violating the first-order consistency condition $\sum_{k=0}^4 \gamma_k = 1$.
- **Formalization repair**: [`suzukiGamma`](Papers/arxiv_2605_25887/ExplicitFiniteVolume.lean) uses $\gamma_2 = -4^{1/3} / (4 - 4^{1/3})$, and [`sum_suzukiGamma`](Papers/arxiv_2605_25887/ExplicitFiniteVolume.lean) and [`sum_suzukiGamma_cube`](Papers/arxiv_2605_25887/ExplicitFiniteVolume.lean) prove $\sum_{k=0}^4 \gamma_k = 1$ and $\sum_{k=0}^4 \gamma_k^3 = 0$ under standard Lean axioms, while [`highOrderExplicitFVScheme_wellBalanced`](Papers/arxiv_2605_25887/ExplicitFiniteVolume.lean) proves exact well-balancedness for arbitrary stage weights $\gamma : \mathrm{Fin}\,5 \to \mathbb{R}$.

### 3. Multi-Node Quadrature Evaluation in the Crank–Nicolson Source Step

- **Source location**: `arXiv:2605.25887v2`, Section 3.1.1, eq. (3.6), and Section 3.1.2.
- **Note**: In eq. (3.6), the Crank–Nicolson macroscopic source step subtracts $2 S(u_i^{e,n}(x_i), x_i)$ using the cell-center equilibrium value $u_i^{e,n}(x_i)$. For the 1-point midpoint rule (`gaussLegendreUnitRule 0`), the cell average of $u_i^{e,n}$ coincides with $u_i^{e,n}(x_i)$; however, for general multi-node quadrature rules `avg = quadCellAvg x₀ dx quad`, the transported equilibrium state is `avg uEq i`, which need not equal $u^e(x_i)$.
- **Formalization adjustment**: `explicitFVKineticStep` in [`ExplicitFiniteVolume.lean`](Papers/arxiv_2605_25887/ExplicitFiniteVolume.lean) and `implicitFVScheme` and `implicitStrangScheme` in [`ImplicitFiniteVolume.lean`](Papers/arxiv_2605_25887/ImplicitFiniteVolume.lean) pass `avg (uLoc ... i) i` (rather than the cell-center value `uLoc ... i (cellMid x₀ dx i)`) into `crankNicolsonSourceStep` (via `relaxationSourceStep`) so that equilibrium invariance holds exactly for multi-node quadrature rules while agreeing identically with `uLoc ... i (cellMid x₀ dx i)` for midpoint quadrature (`quadCellAvg_gaussLegendreUnitRule_zero`).

## Source & Attribution

- **Title**: *Well-Balanced Schemes for Hyperbolic Kinetic Relaxation*
- **Author(s)**: León Miguel Ávila León, Manuel Jesús Castro Díaz, José María Gallardo, Victor Michel-Dansac
- **Copyright**: Copyright © 2026 León Miguel Ávila León, Manuel Jesús Castro Díaz, José María Gallardo, Victor Michel-Dansac (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2605.25887 (`arXiv:2605.25887v2`); arXiv math.NA (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All declarations live strictly inside `namespace Papers.arxiv_2605_25887` and are proved with zero `sorry`s entirely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no imported external axioms or unproved conjecture assumptions.

The formalization covers all analytical frameworks, definitions, algorithms, well-balancedness theorems, and PDE model instantiations in `arXiv:2605.25887v2`, reusing canonical `Mathlib` Euclidean/calculus/linear-algebra types and `PaperLib.NumericalAnalysis` finite-volume, quadrature, two-point flux, splitting, Runge–Kutta, and semi-Lagrangian carriers:

- **Sections 1 & 2.1 (Hyperbolic Balance Laws & D1Q2 Kinetic Relaxation)**: 1D hyperbolic balance laws on open convex state domains in `EuclideanSpace ℝ (Fin m)`, stationary solutions, D1Q2 equilibria `m_±`, Chapman–Enskog kinetic sources `g_±`, subcharacteristic stability, macroscopic balance recovery, continuous kinetic fluctuation splitting, Crank–Nicolson over-relaxation parameter `ω → 2`, and the discrete relaxation–projection operator `R_2(Δt)`.
- **Section 2.2 (Well-Balanced Reconstruction & Semi-Discrete FV)**: uniform spatial meshes, multi-node unit quadrature cell averages, open/closed/dual-cell well-balancedness (`IsWellBalancedReconstruction`), the Castro–Gallardo–Parés reconstruction (`wbReconstruct`), and equilibrium of the semi-discrete well-balanced finite volume ODE.
- **Section 3.1.1 (Explicit FV & High-Order Splittings)**: explicit kinetic fluctuation transport, macroscopic Lax–Friedrichs consistency, CFL identity, Theorem 3.1 (`explicitFV_relational_wellBalanced`, `explicitFVScheme_wellBalanced`, `explicitFVScheme_wellBalanced_Icc`), TVD-RK2 + Strang splitting, five-stage second-order splitting, and Suzuki fourth-order composition (`sum_suzukiGamma`, `sum_suzukiGamma_cube`, `highOrderExplicitFVScheme_wellBalanced`).
- **Section 3.1.2 (Implicit FV)**: backward Euler and trapezoidal kinetic fluctuation transport, unconditional open-boundary and periodic bidiagonal solvability and `ℓ^∞` stability without CFL bounds, Theorem 3.2 (`isImplicitFVStep_equilibrium`, `implicitFVScheme_wellBalanced`), and Strang implicit well-balancedness (`implicitStrangScheme_wellBalanced`).
- **Section 3.2 (Semi-Lagrangian Schemes)**: dual-mesh globally continuous reconstruction (`globalContinuousReconstruct`, proved continuous on `ℝ` when adjacent cells match on interfaces), characteristic backtracking transport, Theorem 3.3 (`isSemiLagrangianStep_equilibrium`, `semiLagrangianScheme_wellBalanced`), Strang-split iterates, and multi-node quadrature semi-Lagrangian transport (`quadSemiLagrangianScheme_wellBalanced`).
- **Section 4 (Physical Models & Test Profiles)**: Burgers' equation with quadratic source, shallow water equations with bathymetry (lake-at-rest, subcritical/supercritical Bernoulli monotonicity and unique cell-average recovery, Bernoulli cubic root existence/uniqueness, Test 10 transcritical sonic geometry), compressible ideal-gas Euler equations with gravitational potential (hydrostatic equilibrium family), Crank–Nicolson source solvability, and joint end-to-end exact well-balancedness on Burgers Test 4 (first-order explicit FV, implicit FV, midpoint SL, and multi-node quadrature SL) and across all seven schemes (`AllSchemesWellBalanced`) on SWE (Tests 8–9) and Euler (Tests 15–16).

A typographical discrepancy in eq. (3.10) (`suzukiGammaPaper_sum_ne_one`) and the multi-node quadrature source-evaluation adjustment are documented in `## Formalization Notes`. High-order non-oscillatory fluctuation reconstructors (such as MUSCL and CWENOZ3) are modeled via arbitrary zero-exact fluctuation operators `Q` (`IsZeroExactReconstruction Q`), and the numerical experiments section's underlying PDE models, stationary families, sonic geometry, and well-balancedness properties are formalized analytically alongside the simulation figures and floating-point $L^1$ error tables in Tests 1–16.

## Module Map

- [`Papers/arxiv-2605.25887.lean`](Papers/arxiv_2605_25887/): Root module re-exporting the entire formalization.
- [`Defs.lean`](Papers/arxiv_2605_25887/Defs.lean): Balance laws, stationary solutions, D1Q2 kinetic equilibria, subcharacteristic condition, and continuous moment recovery.
- [`KineticSplitting.lean`](Papers/arxiv_2605_25887/KineticSplitting.lean): Continuous kinetic fluctuation equations, Crank–Nicolson relaxation asymptotics (`ω → 2`), and operator `R_2(Δt)`.
- [`WellBalancedReconstruction.lean`](Papers/arxiv_2605_25887/WellBalancedReconstruction.lean): Uniform meshes, quadrature cell averages, well-balanced reconstruction definitions, `wbReconstruct`, and semi-discrete FV equilibrium.
- [`ExplicitFiniteVolume.lean`](Papers/arxiv_2605_25887/ExplicitFiniteVolume.lean): Explicit FV kinetic transport, Theorem 3.1, TVD-RK2, Strang splitting, five-stage composition, Suzuki weights, and high-order explicit FV well-balancedness.
- [`ImplicitFiniteVolume.lean`](Papers/arxiv_2605_25887/ImplicitFiniteVolume.lean): Implicit kinetic reconstruction, backward Euler and periodic bidiagonal solvers, `ℓ^∞` bounds, Theorem 3.2, trapezoidal transport, and Strang implicit FV well-balancedness.
- [`SemiLagrangian.lean`](Papers/arxiv_2605_25887/SemiLagrangian.lean): Globally continuous dual-mesh reconstruction, semi-Lagrangian characteristic transport, Theorem 3.3, Strang-split iteration, and multi-node quadrature semi-Lagrangian well-balancedness.
- [`PhysicalModels.lean`](Papers/arxiv_2605_25887/PhysicalModels.lean): Burgers, shallow water, and compressible Euler balance laws, subcharacteristic conditions, stationary families, unique cell-average recovery, and Crank–Nicolson source solvability.
- [`ModelEquilibria.lean`](Papers/arxiv_2605_25887/ModelEquilibria.lean): Bernoulli cubic root existence/uniqueness, Test 10 transcritical sonic geometry, `AllSchemesWellBalanced`, joint-hypothesis end-to-end well-balancedness on Tests 4, 8, 9, 15, and 16, and a quadrature node-vs-weight sensitivity counterexample (`alg1_nodeWeight_erratum_counterexample`).
