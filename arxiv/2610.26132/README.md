# Peak Estimation of Scalar Polynomial Systems via Integrability

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *On the Peak Estimation of Scalar Polynomial Systems via Integrability* (`arXiv:2610.26132`, math.OC, 2026-10-19) by Karolína Sehnalová.

All declarations in `Papers.arxiv_2610_26132` and its supporting library module `PaperLib.Optimization.SumOfSquares.LasserreConvergence` are formally verified with zero `sorry`s **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with no custom or literature axioms.

## Source & Attribution

- **Title**: *On the Peak Estimation of Scalar Polynomial Systems via Integrability*
- **Author(s)**: Karolína Sehnalová
- **Copyright**: Copyright © 2026 Karolína Sehnalová (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2610.26132 (`arXiv:2610.26132v1`, arXiv math.OC, 2026-10-19)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Formalization Notes

- **Formalized claims**: Every mathematical definition, lemma, proposition, theorem, and analytical example in `root.tex` is formalized in full:
  - Raw and bounded peak estimation problems (`problem_state_original`, `problem_state_bounded_cost`) and their exact bijection (`eq:weight_exponent`).
  - Polynomial tail growth bounds (`eq:polynomial_growth_bound`), uniform weighted mass bound `C` (`eq:explicit_weighted_mass_bound`), and Lemma 1 (`lem:uniform_integrability`) for both `deg f ≥ 3` and unconditionally for `deg f ≤ 2`.
  - State-space compactification onto `ℬ_q`, homogenized polynomial vector field `(F_z, F_w)`, continuous finite-time blow-up extension, and Definition 1 (`def:compactified_measures`) occupation measure feasibility.
  - Proposition 1 (`prop:compactified_superposition`): proved directly for all polynomial degrees `deg f ≥ 0` via the global trigonometric angle parametrization `angleParam`, smooth cutoff artificial-time flow `artFlow`, measure concentration on the reachable set, local `C^1` characteristic inverse coordinates `(B, Θ)` from the inverse function theorem, and measurable physical-time reparametrization.
  - Theorem 1 (`thm:no_relaxation_gap`): explicit tensor-product Bernstein polynomial `C^1` density on compact boxes, proving `p_c^* = p^*` (`no_relaxation_gap` and `no_relaxation_gap_of_deg_le_two`).
  - Theorem 2 (`thm:moment_convergence`): proved via our standalone Archimedean generalized moment–SOS convergence theorem (`Optimization.SumOfSquares.tendsto_momentRelaxationSup_nhds_momentMeasureSup` over truncated quadratic modules `truncatedQuadraticModule` with moment/localizing PSD duality `isTruncatedQuadraticModuleNonneg_iff_posSemidef` in `PaperLib/Optimization/SumOfSquares/LasserreConvergence.lean`, built from Putinar's Positivstellensatz, Stone–Weierstrass, Riesz–Markov–Kakutani, and Tychonoff compactness).
  - Section 7 analytical benchmark (`eq:scalar_ex`, `x' = x^3 - x`): exact closed-form maximal solution and blow-up time, exact weighted mass bound `C = 2 + √3`, strict peak separation (`p_c^* = p^* < 1`) and moment–SOS convergence on `[1.01, 1.02]`, and blow-up (`p^* = 1`, `p̄* = ⊤`, and `p_k = 1` for all `k ≥ 2`) on `[0.9, 1.2]`.
- **Numerical solver output**: Floating-point GloptiPoly/Mosek approximations in Table 1 (`tab:numerics`) are empirical numerical experiments and are not checked via solver-certificate replay; all exact algebraic and asymptotic properties of the Section 7 system (`p̂_k = 1` for all `k ≥ 2`, exact closed-form solution, and convergence `p̃_k → h(x(1; 1.02))`) are proved formally.

## Module Inventory

| Module | Contents |
|:--- |:--- |
| `Papers/arxiv-2610.26132.lean` | Root re-export of all formalized modules |
| `PaperLib/Optimization/SumOfSquares/LasserreConvergence.lean` | Reusable Lasserre moment–SOS convergence on Archimedean semialgebraic sets |
| `Papers/arxiv-2610.26132/Defs.lean` | Peak problems, tail growth bounds, compactification, homogenized Liouville operator |
| `Papers/arxiv-2610.26132/Integrability.lean` | Lemma 1 (`lem:uniform_integrability`), compactified ODE, blow-up extension, Definition 1 |
| `Papers/arxiv-2610.26132/AngleFlow.lean` | Smooth angle parametrization of `ℬ_q`, inverse angle map, angular velocity |
| `Papers/arxiv-2610.26132/ArtificialFlow.lean` | Smooth angle chart, cutoff artificial-time flow, non-return, exit time, characteristic Jacobian |
| `Papers/arxiv-2610.26132/PolynomialDensity.lean` | Polynomial-tested measure problem (`problem_measure_compact`) and `C^1` Bernstein density |
| `Papers/arxiv-2610.26132/SuperpositionCoords.lean` | Stopped trajectories, angle continuity equation, measure concentration, inverse `(B, Θ)` |
| `Papers/arxiv-2610.26132/SuperpositionReparam.lean` | Measure uniqueness from `C^1` integrals and physical-time trajectory reparametrization |
| `Papers/arxiv-2610.26132/Superposition.lean` | Proposition 1 (`prop:compactified_superposition`) and neighborhood-`C^1` continuity extension |
| `Papers/arxiv-2610.26132/NoRelaxationGap.lean` | Problem equivalence (`eq:weight_exponent`) and Theorem 1 (`thm:no_relaxation_gap`) |
| `Papers/arxiv-2610.26132/MomentConvergence.lean` | Moment–SOS hierarchy, Theorem 2 (`thm:moment_convergence`), Section 7 convergence |
| `Papers/arxiv-2610.26132/Examples.lean` | Section 7 analytical cubic ODE benchmark (`eq:scalar_ex`) |

## Formalization Notes

None.
