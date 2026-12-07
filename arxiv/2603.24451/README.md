# Stable corrections for perturbed diagonally implicit Runge--Kutta methods (`arXiv:2603.24451`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical definitions, error analysis, stabilized correction schemes, Broyden secant updates, and semi-discrete PDE linearization identities in *Stable corrections for perturbed diagonally implicit Runge--Kutta methods* (`arXiv:2603.24451v1`).

## Source & Attribution

- **Title**: *Stable corrections for perturbed diagonally implicit Runge--Kutta methods*
- **Author(s)**: John Driscoll, Sigal Gottlieb, Zachary J. Grant, César Herrera, Tej Sai Kakumanu, Michael H. Sawicki, Monica Stephens
- **Copyright**: Copyright © 2026 John Driscoll, Sigal Gottlieb, Zachary J. Grant, César Herrera, Tej Sai Kakumanu, Michael H. Sawicki, Monica Stephens (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2603.24451v1 (`arXiv:2603.24451v1`); arXiv math.NA (March 2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All declarations live strictly in `namespace Papers.arxiv_2603_24451` and are proved under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and no extra axioms, built on canonical `Mathlib` real inner-product / Fréchet calculus carriers and `PaperLib.NumericalAnalysis.TimeIntegration` Butcher tableau and algebraic-stability APIs.

- **Analytical scope**: Every theorem, lemma, proposition, scheme verification, stabilized correction bound, Broyden secant identity, and semi-discrete PDE Taylor-linearization identity in Sections 1–6 of `main.tex` is formalized.
- **Non-theorem content**: Floating-point numerical experiments, plot generation, and runtime/convergence figures in Sections 3 and 6 (Figures 1–12) are empirical simulations and are outside the formal theorem scope.
- **Discrepancies & repairs**: See [Formalization Notes](#formalization-notes) regarding the explicit-first-stage (`a_{11} = 0`) remark in Lemma 2 (`main.tex:722-723`), which requires strict diagonal positivity `HasPositiveDiag T` as proved via an explicit smooth contractive counterexample. Minor typographical index/variable slips in display equations (`main.tex:1066`, `1381-1383`, `1832`) are corrected silently to match the surrounding derivations.

## Module Map

| Module | Summary |
| :--- | :--- |
| [`Papers/arxiv_2603_24451.lean`](Papers/arxiv_2603_24451/) | Top-level umbrella module re-exporting all six formalization modules |
| [`Defs.lean`](Papers/arxiv_2603_24451/Defs.lean) | Dissipative contractivity, Fréchet bounds, DIRK coefficient conditions, perturbed DIRK stages, Lemma 1, Proposition 1 |
| [`ConcreteSchemes.lean`](Papers/arxiv_2603_24451/ConcreteSchemes.lean) | IMR (SDIRK2), Nørsett SDIRK3, and Crouzeix SDIRK4 tableaux, algebraic $B$-stability, order conditions, and stage-eliminated bounds |
| [`GeneralErrorBound.lean`](Papers/arxiv_2603_24451/GeneralErrorBound.lean) | Stage propagation matrix $P$, Neumann-series collapse, Lemma 2 (under `HasPositiveDiag`), $a_{11}=0$ counterexample, Theorem 1, multi-step rollout, and non-vacuity |
| [`StabilizedIterations.lean`](Papers/arxiv_2603_24451/StabilizedIterations.lean) | Mixed-precision reconstruction damping, explicit corrections and stiffness blowup, stabilized corrections, $O(\varepsilon \Delta t^k)$ defect decay, and Bad/Good Broyden updates |
| [`AugmentedTableau.lean`](Papers/arxiv_2603_24451/AugmentedTableau.lean) | Concrete `Θ`/`Ω` evaluations, stacked `(s * (m + 1))`-stage `augmentedTableau`, stability preservation, and $O(\varepsilon T_f L \Delta t^p)$ stabilized rollout bounds |
| [`LinearizedModels.lean`](Papers/arxiv_2603_24451/LinearizedModels.lean) | Contractive resolvent invertibility, spectral EIN operators, and exact Fréchet derivatives / Taylor perturbations / pencils for Burgers, shallow water, and porous medium PDEs |

## Verification

Verified on a frozen `HEAD` commit with scoped `lake build`, `lake exe runLinter --no-build`, `lake exe module-system Papers.arxiv_2603_24451`, `lake exe axioms --module Papers.arxiv_2603_24451`, and static/statement checks.

## Formalization Notes

Notes comparing compiled definitions and statements in `main.tex` (`arXiv:2603.24451v1`) against their Lean 4 formalizations in `Papers/arxiv_2603_24451/`.

### 1. Explicit First Stage in General DIRK Stage-Error Elimination (`main.tex:722-723`, Lemma 2 / Theorem 1)

- **Compiled source claim**: In Section 2.2 (`main.tex:229-235`, `664-803`), the coefficient hypotheses in Equation (2.3) allow $a_{ii} \ge 0$, and the parenthetical remark in the proof of Lemma 2 (`main.tex:722-723`) states: *"Note that if $a_{11} = 0$, we simply treat the first stage as explicit and proceed with the next stages."* Under this remark, Lemma 2 (Equation (2.17)) and Theorem 1 claim an $L$-independent initial-error amplification factor $K_i$ and stage bound $\lVert z^{(i)} - y^{(i)} \rVert \le K_i \lVert z_n - y_n \rVert + \Delta t C_i$.
- **Discrepancy**: When $a_{11} = 0$ (an explicit-first-stage / EDIRK scheme with $s \ge 2$ coupled stages), the Butcher matrix $A$ is singular (so $A^{-1}$ in $P = \lvert (A - \hat{A}) A^{-1} \rvert$ does not exist as a classical inverse) and the second stage receives an uncompensated term $\Delta t\, a_{21} (f(z_n) - f(y_n))$ from the explicit first stage $z^{(1)} = z_n$, $y^{(1)} = y_n$. Consequently, no $L$-independent bound $K_i$ can hold uniformly across contractive vector fields with bounded derivative $L$.
- **Compiling counterexample (`GeneralErrorBound.lean`)**:
  - `edirkCounterexampleTableau` constructs a 3-stage EDIRK tableau with $a_{00} = 0$, $a_{10} = 1$, $a_{11} = 1/4$, $a_{22} = 1$, $b = (0, 0, 1)$, and $c = (0, 5/4, 1)$ satisfying all six conditions of `HasPerturbedDIRKCoeffs` (`edirkCounterexampleTableau_hasPerturbedDIRKCoeffs`), including lower triangularity, $a_{ii} \ge 0$, $b_i \ge 0$, node consistency, distinct nodes, and positive semidefiniteness of the Burrage–Butcher matrix.
  - `edirkField L y = -(L / 2) * (y + Real.sqrt (y^2 + 1) - 1)` is smooth, globally contractive (`edirkField_isContractive`), and satisfies $\lVert f'(y) \rVert \le L$ (`edirkField_hasBoundedDerivative`) for every $L > 0$.
  - `edirk_counterexample_unbounded_stage_error` proves that for every $K \in \mathbb{R}$, choosing $L = 2\lvert K \rvert + 4$, $\Delta t = 1$, $z_n = 2$, $y_n = 0$, and zero perturbation ($f_\varepsilon = f$) yields exact stage solutions with $K \lVert z_n - y_n \rVert < \lVert z^{(1)} - y^{(1)} \rVert$. `edirk_counterexample_violates_stage_bound` specializes this to show $K_1 \lVert z_n - y_n \rVert + \Delta t C_1 < \lVert z^{(1)} - y^{(1)} \rVert$.
- **Formalized repair**: `lemma2_norm_stage_error_le` and `thm1_norm_step_error_le` (as well as `thm1_norm_step_error_le_of_mul_le`, `thm1_norm_step_error_le_of_large_dt`, and `norm_rollout_error_le` in [`GeneralErrorBound.lean`](Papers/arxiv_2603_24451/GeneralErrorBound.lean)) add the strict diagonal positivity hypothesis `HasPositiveDiag T` ($0 < a_{ii}$ for all $i$), which guarantees $\det(A) \neq 0$ (`HasPositiveDiag.isUnit_det`) and holds for all SDIRK schemes studied in the paper (`implicitMidpointTableau`, `sdirk3Tableau`, `sdirk4Tableau`, and their `augmentedTableau` extensions).
