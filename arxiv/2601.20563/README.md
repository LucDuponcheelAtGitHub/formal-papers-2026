# Sustainable and Optimal Harvesting in a Seasonally Harvested Fishery with a Marine Protected Area (`arXiv:2601.20563`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Dinesh Kumar, *Sustainable and Optimal Harvesting in a Seasonally Harvested Fishery with a Marine Protected Area: A Two-Patch Model with Bang-Bang and Singular Control* (`arXiv:2601.20563`).

## Formalization Notes

The notes below record mathematical statement discrepancies identified while formalizing Dinesh Kumar, *Sustainable and Optimal Harvesting in a Seasonally Harvested Fishery with a Marine Protected Area: A Two-Patch Model with Bang-Bang and Singular Control* (`arXiv:2601.20563`, `HBS.tex`).

### 1. Singular Control Algebraic Simplification and Sign (`Section 4.2`, lines 579, 583–585; `Section 6`, lines 650–668 and Table 3)

- **Source location**: `HBS.tex` (`arXiv:2601.20563`), Section 4.2 (lines 579, 583–585) and Section 6 (lines 650–668 and Table 3, lines 660–664).
- **Note**:
  1. Along a singular arc where $\Phi(t) = -C + (P - p_1) q x_1 = 0$ and $\dot{\Phi}(t) = -P q c x_1 + (P - p_1) q m (1 - R) x_2 - (P - p_2) q m R x_1 = 0$, the second derivative of the switching function is
     $$\ddot{\Phi}(t) = E \cdot \mathrm{Coeff}_E + \mathrm{Num},$$
     where $\mathrm{Coeff}_E = 2 C q m (1 - R) \frac{x_2}{x_1} > 0$ (which is correctly derived in line 568 and yields the strict Generalized Legendre–Clebsch condition in lines 569–574). Setting $\ddot{\Phi}(t) = 0$ therefore requires
     $$E^{\mathrm{sing}} = \frac{\mathrm{Num}}{-\mathrm{Coeff}_E},$$
     whereas line 583 divides by $+\mathrm{Coeff}_E = 2 C q m (1 - R) \frac{x_2}{x_1}$, inverting the overall sign.
  2. In addition, substituting $p_1 = P - \frac{C}{q x_1}$ and $p_2 = P + \frac{P c}{m R} - \frac{C (1 - R) x_2}{q R x_1^2}$ into $\mathrm{Num} = \langle (P q, 0), (D f) f \rangle + \langle p, [f, [f, g]](x) \rangle$ gives the exact algebraic identity
     $$\mathrm{Num} = P q c (c + m) x_1 + 2 C m^2 R (1 - R)\left(1 + \frac{x_2}{x_1}\right) - 2 C m^2 (1 - R)^2 \left(1 + \frac{x_2}{x_1}\right)\frac{x_2}{x_1},$$
     whereas line 579 places the trailing factor $\frac{x_2}{x_1}$ on the first migration term rather than the second.
  3. Consequently, the unique control solving $\ddot{\Phi}(t) = 0$ is
     $$E^{\mathrm{sing}}(x_1, x_2) = \frac{m (1 - R)}{q}\left(1 + \frac{x_2}{x_1}\right) - \frac{m R}{q}\left(1 + \frac{x_1}{x_2}\right) - \frac{P c (c + m)}{2 C m (1 - R)} \frac{x_1^2}{x_2},$$
     for which $\frac{\partial E^{\mathrm{sing}}}{\partial (P/C)} < 0$, $\frac{\partial E^{\mathrm{sing}}}{\partial c} < 0$, and $\frac{\partial E^{\mathrm{sing}}}{\partial R} < 0$ for $P, C, c, m, q, x_1, x_2 > 0$ and $R < 1$ (opposite to the signs and ratio order in lines 650–652 and the `+` sensitivity entries in Table 3, lines 660–661 and 664).
- **Lean counterexample & amended statements**:
  - `Papers.arxiv_2601_20563.counterexample_paperSingularControl_not_singular` (`Papers/arxiv_2601_20563/Errata.lean`) instantiates the paper's baseline parameter values $(c, m, q, R, P, C) = (1, 1, 0.7, 0.2, 5, 1)$ at state $(x_1, x_2) = (1, 1)$ with singular costate $(p_1, p_2) = (25/7, 170/7)$ satisfying $\Phi = 0$ and $\dot{\Phi} = 0$, showing that the formula in line 585 evaluates to $127/28$ and gives $\ddot{\Phi} = 254/25 \neq 0$, whereas `singularControl` evaluates to $-127/28$ and solves $\ddot{\Phi} = 0$.
  - `Papers.arxiv_2601_20563.singularControl_iff_secondDeriv_zero` (`Papers/arxiv_2601_20563/OptimalControl.lean`) proves the equivalence $\ddot{\Phi}(t) = 0 \iff E = E^{\mathrm{sing}}(x_1, x_2)$ along any singular arc.
  - `Papers.arxiv_2601_20563.singularControl_hasDerivAt_priceCostRatio`, `Papers.arxiv_2601_20563.singularControl_hasDerivAt_mortality`, and `Papers.arxiv_2601_20563.singularControl_hasDerivAt_reserve` (`Papers/arxiv_2601_20563/Errata.lean`) record the exact partial derivatives with respect to $P/C$, $c$, and $R$.

## Source & Attribution

- **Title**: *Sustainable and Optimal Harvesting in a Seasonally Harvested Fishery with a Marine Protected Area: A Two-Patch Model with Bang-Bang and Singular Control*
- **Author(s)**: Dinesh Kumar
- **Copyright**: Copyright © 2026 Dinesh Kumar (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2601.20563 (`arXiv:2601.20563v1`); arXiv math.DS (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All declarations are formalized and proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

- **Formalized analytical results (Sections 2, 3, 4, and 6)**:
  - Within-season two-patch linear ODE dynamics, matrix-exponential diagonalization, closed-form survival factor $F(c, q, E, m, R, T)$, and comparison against the non-harvested baseline ($E = 0$, $0 < F < e^{-cT}$).
  - Discrete-time inter-seasonal Beverton–Holt recruitment recurrence, closed-form iterates ($\alpha \neq 1$ and $\alpha = 1$), equilibrium classification, and necessary and sufficient persistence criterion $F r > 1$.
  - All four extreme-parameter limits in Table 1 ($R \to 0^+$, $R \to 1^-$, $E \to 0^+$, $E \to +\infty$) and the asymptotic reserve threshold guaranteeing persistence under arbitrarily large harvesting effort.
  - Infinite-horizon annually discounted objective convergence, normal Pontryagin Hamiltonian, bang-bang maximization over $[E_{\min}, E_{\max}]$, Proposition 1 Lie-bracket differentiation formula, explicit nested Lie brackets $[f, g]$, $[f, [f, g]]$, and $[g, [f, g]]$, strict first-order Generalized Legendre–Clebsch (GLC) optimality condition, exact state-feedback singular control $E^{\mathrm{sing}}(x_1, x_2)$, and composite bang–singular–bang control admissibility.
  - Formal counterexamples and exact repaired expressions for the singular-control algebraic simplification in Sections 4.2 and 6 (see `## Formalization Notes`).
- **Out of scope**: Numerical ODE trajectory plots and simulation tables in Section 5 (`Figures 1–3`) are illustrative numerical experiments and are not formalized.

## Module Structure

| Source Section | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Sections 2 & 3 (`HBS.tex` lines 86–279) | `Papers/arxiv_2601_20563/Model.lean` | `harvestMatrix`, `withinSeasonTrajectory`, `withinSeasonTrajectory_hasDerivAt`, `exp_harvestMatrix_diagonalized`, `survivalFactor`, `total_population_end_eq_survivalFactor`, `survivalFactor_zero_effort`, `survivalFactor_lt_nonHarvested` |
| Sections 2 & 3.1 (`HBS.tex` lines 184–316) | `Papers/arxiv_2601_20563/Persistence.lean` | `bevertonHoltRecurrence`, `seasonalPopulation`, `seasonalPopulation_eq_closedForm`, `bevertonHoltRecurrence_fixedPoint_iff`, `persistence_iff_survivalFactor_mul_gt_one`, `tendsto_survivalFactor_reserve_zero`, `tendsto_survivalFactor_reserve_one`, `tendsto_survivalFactor_effort_zero`, `tendsto_survivalFactor_effort_atTop`, `large_effort_persistence_of_reserve_gt_threshold` |
| Sections 4 & 6 (`HBS.tex` lines 319–596, 633–673) | `Papers/arxiv_2601_20563/OptimalControl.lean` | `summable_discountedRevenue`, `adjointField`, `fisheryHamiltonian`, `switchingFunction`, `bangBang_maximizes_hamiltonian`, `fisheryHamiltonian_hasDerivAt`, `proposition1_generalized_derivative`, `switchingFunction_hasDerivAt`, `switchingFirstDeriv_hasDerivAt`, `lieBracket_drift_control`, `lieBracket_drift_lieBracket`, `lieBracket_control_lieBracket`, `singularControlCoeff_on_singular_arc`, `glc_condition_strict`, `singularControl`, `singularControl_iff_secondDeriv_zero`, `compositeOptimalControl` |
| Sections 4.2 & 6 (`HBS.tex` lines 579–585, 650–668) | `Papers/arxiv_2601_20563/Errata.lean` | `paperSingularControl`, `counterexample_paperSingularControl_not_singular`, `singularControl_hasDerivAt_priceCostRatio`, `singularControl_hasDerivAt_mortality`, `singularControl_hasDerivAt_reserve` |
| Summary Export | `Papers/arxiv_2601_20563/Umbrella.lean` | `twoPatch_persistence_and_singular_optimality` |
