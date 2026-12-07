# On the Closed Solution of a Problem Coupling Fluid Infiltration with a Hydration Reaction (`arXiv:2608.20189`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 (`v4.36.0`, `module` system) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) of Diego Guevara, Sabrina Roscani, Piotr Rybka, and Vaughan Voller, *On the closed solution of a problem coupling fluid infiltration with a hydration reaction* (`arXiv:2608.20189`).

## Formalization Notes

The notes below record four minor statement discrepancies between the compiled LaTeX source (`main__1_.tex`, `arXiv:2608.20189`, submitted 2026-08-20) and the repaired Lean 4 formulation in `Papers/arxiv_2608_20189/`, together with formal counterexamples verified in `Papers/arxiv_2608_20189/Errata.lean`.

### 1. Sign of the Exponent in `\eqref{G-sol}` and `\eqref{p-sol}`

- **Source location**: `main__1_.tex`, Section 3, lines 324 and 329.
- **Note**: Equation `\eqref{G-sol}` writes
  $$\overline{\Gamma}(\overline{x},\overline{t}) = 1 - \exp\!\left(\overline{t} - \overline{s}^{-1}(\overline{x})\right),$$
  and `\eqref{p-sol}` correspondingly integrates $\exp(\overline{t} - \overline{s}^{-1}(z))$. Differentiating with respect to $\overline{t}$ gives $\partial_{\overline{t}}\overline{\Gamma} = -(1 - \overline{\Gamma})$ rather than `\eqref{dim-prob}`-(iii) ($\partial_{\overline{t}}\overline{\Gamma} = 1 - \overline{\Gamma}$), and as $\overline{t} \to \infty$ at fixed $\overline{x}$ the expression grows exponentially instead of approaching $1$. Reversing the exponent sign to $\exp(\overline{s}^{-1}(\overline{x}) - \overline{t})$ resolves both issues.
- **Formalization**: Amended in `explicitHydration` and `explicitPressure` (`Papers/arxiv_2608_20189/Solution.lean`). The literal formulas `literalHydration` and `literalPressure` are tested in `Papers/arxiv_2608_20189/Errata.lean` (`literalHydration_deriv_ne_ode`, `literalHydration_unbounded`, `literalPressure_at_front_neg`, `not_isDimensionlessSol_literal`).

### 2. Boundary Differentiability of $\overline{s}$ at $\overline{t} = 0$

- **Source location**: `main__1_.tex`, Section 2, line 213.
- **Note**: The problem statement writes $\overline{s} \in C^1(\mathbb{R}_0^+)$ (including the boundary point $\overline{t} = 0$). However, for every $\varphi > 0$ and $Y \in \mathbb{R}$, the explicit front behaves as $\overline{s}(\overline{t}) \sim \sqrt{\overline{t}/\varphi}$ as $\overline{t} \to 0^+$, so its right-hand difference quotient diverges at $\overline{t} = 0$ and $\overline{s}$ is $C([0, \infty)) \cap C^\infty((0, \infty))$ rather than $C^1([0, \infty))$.
- **Formalization**: `IsDimensionlessSol` (`Papers/arxiv_2608_20189/Model.lean`) requires `ContinuousOn s (Set.Ici 0)` and `ContDiffOn ℝ 1 s (Set.Ioi 0)`. Non-differentiability at $0$ is proved in `Papers/arxiv_2608_20189/Errata.lean` (`not_differentiableWithinAt_explicitFront_zero_of_hydration_zero`, `not_differentiableWithinAt_explicitFront_zero`, `not_contDiffOn_explicitFront_Ici`).

### 3. Continuity of $\overline{\Gamma}$ up to the Moving Front $\overline{x} = \overline{s}(\overline{t})$

- **Source location**: `main__1_.tex`, Section 2, lines 214 and 220.
- **Note**: The regularity specification requires $\overline{p} \in C(Q)$, $\overline{\Gamma} \in L^\infty(Q)$, and $\overline{\Gamma}(\overline{x}, \cdot) \in C^1(\overline{h}(\overline{x}), \infty)$, without explicitly stating joint continuity of $\overline{\Gamma}$ on $Q$ up to the moving boundary $\overline{x} = \overline{s}(\overline{t})$. Without continuity up to $\overline{x} = \overline{s}(\overline{t})$ (needed in the moving-domain differentiation step `\eqref{class-5}`), the triple $s(\overline{t}) = \sqrt{\overline{t}}$, $p(\overline{x}, \overline{t}) = 1 - \overline{x}/\sqrt{\overline{t}}$, and $\Gamma(\overline{x}, \overline{t}) = \mathbf{1}_{\{\overline{x} < \sqrt{\overline{t}}\}}$ satisfies all equations, boundary conditions, $L^\infty(Q)$ boundedness, and $C^1(\overline{h}(\overline{x}), \infty)$ time regularity for $\varphi = Y = 1$, yet differs from `explicitFront 1 1`.
- **Formalization**: `IsDimensionlessSol` (`Papers/arxiv_2608_20189/Model.lean`) includes `ContinuousOn (Function.uncurry Γ) (saturatedRegion s)` alongside the uniform $L^\infty$ bound. The weak predicate `IsWeakBoundaryDiscontinuousSol` and the discontinuous triple `(discontinuousFront, discontinuousPressure, discontinuousHydration)` are formalized in `Papers/arxiv_2608_20189/Errata.lean` (`discontinuousSol_satisfies_weak`, `discontinuousFront_ne_explicitFront`, `not_isDimensionlessSol_discontinuous`).

### 4. Resonant Case $\varphi + Y = 0$ in the Theorem Statement Reference to `\eqref{s-sol}`

- **Source location**: `main__1_.tex`, Section 3, Theorem `\ref{t1}` (line 244) and equation `\eqref{s-sol}` (line 308).
- **Note**: Theorem `\ref{t1}` holds for all $\varphi > 0$ and $Y \in \mathbb{R}$ and states that $(\overline{s}, \overline{\Gamma}, \overline{p})$ is given by `\eqref{s-sol}`, `\eqref{G-sol}`, and `\eqref{p-sol}`. While the proof handles the resonant line $\varphi + Y = 0$ separately via Case 2 (`\eqref{Y-PHI=0}`, lines 277–287), the displayed formula `\eqref{s-sol}` divides by $\varphi + Y$ and $(\varphi + Y)^2$, which vanish when $\varphi + Y = 0$.
- **Formalization**: `explicitJ`, `explicitFrontSq`, and `explicitFront` (`Papers/arxiv_2608_20189/ExplicitFront.lean`) branch on `φ + Y = 0` using the Case 2 formulas (`\eqref{Y-PHI=0}`), extending the solution continuously across $\varphi + Y = 0$. The vanishing denominator at $(\varphi, Y) = (1, -1)$ is recorded in `Papers/arxiv_2608_20189/Errata.lean` (`literalFrontFormula`, `critical_sum_eq_zero_and_explicitFront`).

## Source & Attribution

- **Title**: *On the closed solution of a problem coupling fluid infiltration with a hydration reaction*
- **Author(s)**: Diego Guevara, Sabrina Roscani, Piotr Rybka, and Vaughan Voller
- **Copyright**: Copyright © 2026 Diego Guevara, Sabrina Roscani, Piotr Rybka, and Vaughan Voller (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2608.20189 (`arXiv:2608.20189v1`); arXiv math.AP (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Summary

This formalization covers all mathematical models, derivations, closed-form solutions, existence and uniqueness theorems, and early/late-time crossover asymptotics in Sections 1–5 of `arXiv:2608.20189` (`main__1_.tex`), under standard Lean axioms:

- **Dimensional and dimensionless free-boundary formulation (`Papers/arxiv_2608_20189/Model.lean`)**:
  - Space-time saturated region $Q = \{(x, t) \in \mathbb{R}^2 : t > 0,\, 0 \le x \le s(t)\}$ (`saturatedRegion`), classical/quasi-steady dimensionless solution predicate (`IsDimensionlessSol`), and dimensional Darcy–Stefan–reaction solution predicate (`IsDimensionalInfiltrationSol`).
  - Characteristic length and time scales $\ell_* = \sqrt{2(\kappa/\mu)(p_0/k)}$ (`lengthScale`) and $t_* = 1/k$ (`timeScale`), invertible rescalings, and full equivalence between dimensional and dimensionless solutions for $Y = \nu C_0$ (`isDimensionalInfiltrationSol_iff_isDimensionlessSol`, `isDimensionlessSol_iff_isDimensionalInfiltrationSol`).
  - General arrival-time inverse $h(x) = s^{-1}(x)$ (`arrivalTime`) for a continuous strictly increasing front $s : [0, \infty) \to [0, \infty)$ with $s(0) = 0$ and $s(t) \to \infty$, with order, continuity, and inverse-derivative lemmas.
- **Calculus and moving-domain ODE helpers (`Papers/arxiv_2608_20189/CalculusHelpers.lean`)**:
  - Upper-triangle Fubini/integration-by-parts identity (`intervalIntegral_triangle_eq_mul`), interior $C^2$ regularity and right-endpoint derivative of the double integral (`contDiffOn_doubleIntegral_right`, `iteratedDeriv_two_doubleIntegral_right`, `hasDerivWithinAt_doubleIntegral_right`), 1D Poisson Dirichlet uniqueness (`poisson_bvp_unique_on_Icc`), moving-domain Leibniz differentiation rule for the first moment (`hasDerivAt_movingMoment`), and uniqueness for the first-order hydration ODE (`eq_one_sub_exp_sub_of_ode`).
- **Explicit auxiliary moment $J$ and free boundary $\overline{s}$ (`Papers/arxiv_2608_20189/ExplicitFront.lean`)**:
  - Closed-form auxiliary moment `explicitJ` (`\eqref{sol-J}`) and squared free boundary `explicitFrontSq` (`\eqref{Y=0}`, `\eqref{Y-PHI=0}`, `\eqref{s^2}`), extended continuously across the resonant line $\varphi + Y = 0$, together with ODE verification and uniqueness (`explicitJ_ode`, `eq_explicitJ_of_ode`, `eq_explicitFrontSq_of_ode`).
  - Explicit moving front `explicitFront` (`\eqref{s-sol}`), proving positivity for $t > 0$, $C^\infty$ smoothness on $(0, \infty)$, strict monotonicity on $[0, \infty)$, and divergence to $+\infty$ as $t \to \infty$ uniformly for all $\varphi > 0$ and $Y \in \mathbb{R}$.
- **Closed-form solution, derivation, and global uniqueness (`Papers/arxiv_2608_20189/Solution.lean`)**:
  - Explicit arrival time `explicitArrivalTime`, hydration degree `explicitHydration` (`\eqref{G-sol}`), and pressure field `explicitPressure` (`\eqref{p-sol}`), proving `isDimensionlessSol_explicit` for all $\varphi > 0$ and $Y \in \mathbb{R}$.
  - Moment-ODE derivation (`pressure_eq_integral_of_isDimensionlessSol`, `stefan_moment_eq_of_isDimensionlessSol`, `hydrationMoment_ode_of_isDimensionlessSol`) and global existence and uniqueness in both dimensionless and dimensional variables (`existsUnique_isDimensionlessSol`, `existsUnique_isDimensionalInfiltrationSol`, corresponding to Theorem `\ref{t1}`).
- **Early- and late-time crossover asymptotics (`Papers/arxiv_2608_20189/Asymptotics.lean`)**:
  - Universal early-time square-root limit $\overline{s}(\overline{t}) / \sqrt{\overline{t}/\varphi} \to 1$ as $\overline{t} \to 0^+$ for all $\varphi > 0$, $Y \in \mathbb{R}$ (`tendsto_front_div_sqrt_nhdsGT_of_isDimensionlessSol`).
  - Late-time square-root crossover $\overline{s}(\overline{t}) / \sqrt{\overline{t}/(\varphi + Y)} \to 1$ as $\overline{t} \to \infty$ when $\varphi > 0$ and $\varphi + Y > 0$ (`tendsto_front_div_sqrt_atTop_of_isDimensionlessSol`, `crossover_asymptotics_of_isDimensionlessSol`), together with prefactor and pointwise comparisons distinguishing water consumption ($Y > 0$) from water release ($Y < 0$).
  - Critical linear late-time limit $\overline{s}(\overline{t}) / \overline{t} \to 1/\sqrt{2\varphi}$ when $\varphi + Y = 0$ (`tendsto_front_div_id_atTop_of_isDimensionlessSol`) and supercritical exponential late-time limit $\overline{s}(\overline{t}) / \exp(-(1 + Y/\varphi)\overline{t}/2) \to \sqrt{-Y/(\varphi + Y)^2}$ when $\varphi + Y < 0$ (`tendsto_front_div_exp_atTop_of_isDimensionlessSol`, `tendsto_log_explicitFront_div_id_atTop`).
- **Source discrepancies (`Papers/arxiv_2608_20189/Errata.lean` and `## Formalization Notes`)**:
  - Four minor presentation discrepancies in the compiled preprint are documented with formal counterexamples in `Papers/arxiv_2608_20189/Errata.lean`.

## Module Map

- `Papers/arxiv_2608_20189.lean` — Root export importing all modules of the formalization.
- `Papers/arxiv_2608_20189/Model.lean` — Dimensional and dimensionless problem predicates, characteristic scales, scaling equivalence, and arrival-time inverse API.
- `Papers/arxiv_2608_20189/CalculusHelpers.lean` — Double-integral calculus, 1D Poisson BVP uniqueness, moving-domain Leibniz rule, and first-order ODE uniqueness.
- `Papers/arxiv_2608_20189/ExplicitFront.lean` — Explicit auxiliary moment `J`, squared front `s²`, and moving front `s` across all parameter regimes.
- `Papers/arxiv_2608_20189/Solution.lean` — Explicit hydration `Γ` and pressure `p`, moment-ODE derivation, and global existence and uniqueness theorems.
- `Papers/arxiv_2608_20189/Asymptotics.lean` — Early-time square-root limit, late-time square-root crossover, critical linear regime, and supercritical exponential regime.
- `Papers/arxiv_2608_20189/Errata.lean` — Formal counterexamples for the four source discrepancies in `## Formalization Notes`.
