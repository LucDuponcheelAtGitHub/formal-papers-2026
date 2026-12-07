# Ermakov–Painlevé II Symmetry Reduction of a Class of Moving Boundary Problems for a Reciprocal Extended mKdV Equation

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

1. **Omitted source-term contribution in Equation `(2.8)` (`Colin-San-22ago.tex`, lines 98–100)**:
   - **Statement in source**: Substituting the similarity ansatz $x(y, t) = (t + a)^m \Psi(\xi)$ with $\xi = y / (t + a)^n$ (Equation `(2.7)`) into the extended mKdV equation `(2.6)` with $\nu = -12$ and $\mu = -2$,
     $$x_t + x_{yyy} - 6 x^2 x_y + \lambda (t + a)^{-2} x^{-4} x_y = 0,$$
     the source writes Equation `(2.8)` as
     $$(t + a)^{-3n + 1} \Psi''' - 6 (t + a)^{2m - n + 1} \Psi^2 \Psi' + m \Psi - n \xi \Psi' = 0.$$
   - **Note**: Substituting $x = (t + a)^m \Psi(\xi)$ and $x_y = (t + a)^{m - n} \Psi'(\xi)$ into $\lambda (t + a)^{-2} x^{-4} x_y$ gives
     $$\lambda (t + a)^{-2} \bigl((t + a)^m \Psi(\xi)\bigr)^{-4} (t + a)^{m - n} \Psi'(\xi) = \lambda (t + a)^{-3m - n - 2} \Psi(\xi)^{-4} \Psi'(\xi).$$
     Dividing the PDE by $(t + a)^{m - 1}$ therefore produces the additional term $+\,\lambda (t + a)^{-4m - n - 1} \Psi(\xi)^{-4} \Psi'(\xi)$ on the left-hand side of Equation `(2.8)`, which vanishes identically only when $\lambda = 0$ or $\Psi' \equiv 0$.
   - **Impact on Equation `(2.9)`**: For $m = -1/3$ and $n = 1/3$, the exponent simplifies to $-4m - n - 1 = 0$, so the omitted term becomes $+\,\lambda \Psi(\xi)^{-4} \Psi'(\xi) = \frac{d}{d\xi}\bigl(-\frac{\lambda}{3} \Psi(\xi)^{-3}\bigr)$. Integrating directly with respect to $\xi$ recovers Equation `(2.9)` with the term $-\frac{\lambda}{3}\Psi^{-3}$ intact.
   - **Formalization**:
     - Counterexample: `Papers.arxiv_2608_00681.eq2_8_printed_form_counterexample` in [`SymmetryReduction.lean`](Papers/arxiv_2608_00681/SymmetryReduction.lean) evaluates the smooth non-vanishing profile $\Psi(\xi) = 1 + \xi$ at $a = 0$, $m = -1/3$, $n = 1/3$, $\lambda = 1$, $t = 1$, $y = 0$, showing that the left-hand side of `(2.6)` equals $-16/3$ while the printed left-hand side of `(2.8)` (multiplied by $(t + a)^{m - 1}$) equals $-19/3$. In addition, `ermakovPainleveII_disproves_printed_eq2_8` shows that every non-constant solution $\Psi$ of `(2.9)` solves `(2.6)` yet fails the un-augmented `(2.8)` expression whenever $\lambda \neq 0$.
     - Amended identity and ODE: `Papers.arxiv_2608_00681.general_similarity_reduction_identity` and `Papers.arxiv_2608_00681.third_order_similarity_ode` in [`SymmetryReduction.lean`](Papers/arxiv_2608_00681/SymmetryReduction.lean) include the exact term $+\,\lambda (t + a)^{-4m - n - 1} \Psi(\xi)^{-4} \Psi'(\xi)$.

2. **Exponent naming and $k$-indeterminacy in Equations `(3.1)`, `(3.2)`, `(3.6)`–`(3.9)` (`Colin-San-22ago.tex`, lines 116–210)**:
   - In Equations `(3.1)` and `(3.2)`, the source writes the same exponent $j$ in both $L_m \dot{S} S^j$ and $x = P_m S^j$, whereas Equation `(3.6)` writes $L_m S^i \dot{S}$ and deduces $i = -1$. `IsExtendedMKdVMovingBoundarySol` and `IsReciprocalMovingBoundarySol` follow `(3.1)`–`(3.2)` with a single exponent $j$, while `movingBoundary_flux_exponent_unique` independently establishes $i = -1$ and $L_m = \gamma \Psi(\gamma)$ for `(3.6)` whenever $L_m \neq 0$ and $\Psi(\gamma) \neq 0$.
   - At $y = 0$, the Ermakov–Painlevé II reduction `(2.9)` with $\zeta = 0$ yields $H_0 = 0$; since $0 \cdot (t + a)^k = 0$ for every $k \in \mathbb{R}$, $k = -1$ is consistent with `(3.9)` (and realized in `ermakovPainleveII_solves_extendedMKdVMovingBoundary` and `ermakovPainleveII_solves_reciprocalMovingBoundary`) rather than uniquely forced when $H_0 = 0$. Accordingly, `movingBoundary_exponents_and_params_unique` establishes $j = -1$, $L_m = P_m = \gamma \Psi(\gamma)$, and $H_0 = 0$.

3. **Reciprocal spatial domain orientation in Equations `(3.2)` and `(3.4)`–`(3.5)` (`Colin-San-22ago.tex`, lines 144, 175–185)**:
   - Equation `(3.2)` poses the reciprocal problem on $x|_{y=0} < x < x|_{y=S(t)}$ (`IsReciprocalMovingBoundarySol`). Invertibility of the similarity map `(3.5)` requires $\Psi' \neq 0$, while non-emptiness of the interior wedge $x(0, t) < x < x(S(t), t)$ requires $\Psi' > 0$ (if $\Psi' < 0$, then $x(S(t), t) < x(0, t)$ and the interior wedge is empty).
   - `ermakovPainleveII_solves_reciprocalMovingBoundary` assumes the minimal invertibility hypothesis $\Psi' \neq 0$ matching `(3.2)` verbatim; `ermakovPainleveII_solves_reciprocalMovingBoundary_of_deriv_pos` constructs a global continuous spatial inverse $Y$ directly from $\Psi' > 0$ and proves non-emptiness of $x(0, t) < x(S(t), t)$ for all $t > 0$; and `ermakovPainleveII_movingBoundary_nonvacuous` proves via Picard–Lindelöf that genuine solutions $\Psi$ of `(2.9)` with $\Psi > 0$ and $\Psi' > 0$ exist for every $\lambda \in \mathbb{R}$ and $a > 0$.

## Source & Attribution

- **Title**: *Ermakov-Painleve' II Symmetry Reduction of a Class of Moving Boundary Problems for a Reciprocal Extended mKdV Equation*
- **Author(s)**: Colin Rogers, Sandra Carillo
- **Copyright**: Copyright © 2026 Colin Rogers, Sandra Carillo (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2608.00681 (`arXiv:2608.00681v2`); arXiv nlin.SI (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This directory contains a complete, `sorry`-free Lean 4 formalization of `arXiv:2608.00681v2` (`Colin-San-22ago.tex`), verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). All declarations live inside `namespace Papers.arxiv_2608_00681` and build directly on `Mathlib` and `PaperLib.Analysis.ODE.Ermakov`.

## Module Map

- [`Equations.lean`](Papers/arxiv_2608_00681/Equations.lean): Partial derivative operators (`dt`, `dy`, `dyy`, `dyyy`, `dx`, `dxx`, `dxxx`), the nonlinear source term `Δ` (`sourceTerm`), classical solution predicates for the reciprocal extended mKdV equation `(2.1)` (`IsReciprocalExtendedMKdVSolOn`) and extended mKdV equation `(2.6)` (`IsExtendedMKdVSolOn`, `IsSpecializedExtendedMKdVSolOn`), and the Ermakov–Painlevé II ODEs `(2.9)`–`(2.10)` (`IsErmakovPainleveIIProfileOn`, `IsCanonicalWaveErmakovPainleveIIOn`) with equivalences to `ODE.IsErmakovSolOn`.
- [`Reciprocal.lean`](Papers/arxiv_2608_00681/Reciprocal.lean): The reciprocal transformation `(2.3)`–`(2.5)` (`IsReciprocalPotentialOn`, `reciprocalDensity`) and bidirectional equivalence theorems (`forward_reciprocal_extended_mkdv`, `converse_reciprocal_extended_mkdv`) between classical solutions of `(2.1)` and `(2.6)`.
- [`SymmetryReduction.lean`](Papers/arxiv_2608_00681/SymmetryReduction.lean): Similarity reduction `(2.7)` (`similarityVar`, `similarityAnsatz`), general reduction identity `(2.8)` including the missing source contribution when `λ ≠ 0` (`general_similarity_reduction_identity`, `third_order_similarity_ode`), first integral to the Ermakov–Painlevé II ODE `(2.9)` (`similarityAnsatz_solves_specialized_mkdv_of_ermakovPainleveII`, `ermakovPainleveIIProfile_of_similarityAnsatz_sol`), scaling equivalence `(2.10)` (`isErmakovPainleveIIProfileOn_zero_iff_canonicalWave`), counterexample `eq2_8_printed_form_counterexample` and general refutation `ermakovPainleveII_disproves_printed_eq2_8`, and induced reciprocal similarity profile `(3.4)`–`(3.5)` (`reciprocalSimilarityProfile_solves_pde`).
- [`MovingBoundary.lean`](Papers/arxiv_2608_00681/MovingBoundary.lean): Stefan-type moving boundary problems `(3.1)` and `(3.2)`–`(3.3)` (`movingBoundaryCurve`, `IsExtendedMKdVMovingBoundarySol`, `IsReciprocalMovingBoundarySol`), reciprocal transformation of the boundary conditions (`reciprocalStefanOperator_eq_stefanBoundaryOperator`), exact Ermakov–Painlevé II moving boundary solutions `(3.6)`–`(3.9)` (`ermakovPainleveII_solves_extendedMKdVMovingBoundary`, `ermakovPainleveII_solves_reciprocalMovingBoundary`, `ermakovPainleveII_solves_reciprocalMovingBoundary_of_deriv_pos`), exponent/parameter uniqueness (`movingBoundary_exponents_and_params_unique`, `movingBoundary_flux_exponent_unique`), algebraic witness (`movingBoundary_consistent_parameter_witness`), and full ODE-level non-vacuity via Picard–Lindelöf (`ermakovPainleveII_movingBoundary_nonvacuous`).
- `## Formalization Notes`: Documentation of the omitted source-term contribution in Equation `(2.8)` and Section 3 exponent/orientation clarifications for `arXiv:2608.00681v2`.

## Correspondence with Compiled Source (`Colin-San-22ago.tex`)

| Paper Equation / Derivation | Lean Declaration(s) |
|:--- |:--- |
| `(2.1)`–`(2.2)` Reciprocal extended mKdV PDE & source `Δ` | `sourceTerm`, `dx_sourceTerm`, `IsReciprocalExtendedMKdVSolOn` |
| `(2.3)`–`(2.6)` Reciprocal transformation to extended mKdV | `IsReciprocalPotentialOn`, `forward_reciprocal_extended_mkdv`, `converse_reciprocal_extended_mkdv` |
| `(2.7)`–`(2.8)` Similarity ansatz & reduced third-order ODE | `similarityVar`, `similarityAnsatz`, `general_similarity_reduction_identity`, `third_order_similarity_ode`, `eq2_8_printed_form_counterexample`, `ermakovPainleveII_disproves_printed_eq2_8` |
| `(2.9)` First integral to Ermakov–Painlevé II ODE | `hasDerivAt_ermakovPainleveIIIntegral`, `similarityAnsatz_solves_specialized_mkdv_of_ermakovPainleveII`, `ermakovPainleveIIProfile_of_similarityAnsatz_sol` |
| `(2.10)` Scaling to canonical wave Ermakov–Painlevé II | `IsCanonicalWaveErmakovPainleveIIOn`, `isErmakovPainleveIIProfileOn_zero_iff_canonicalWave`, `isCanonicalWaveErmakovPainleveIIOn_iff_isErmakovSolOn` |
| `(3.1)`–`(3.3)` Extended & reciprocal moving boundary problems | `movingBoundaryCurve`, `IsExtendedMKdVMovingBoundarySol`, `IsReciprocalMovingBoundarySol`, `reciprocalStefanOperator_eq_stefanBoundaryOperator` |
| `(3.4)`–`(3.5)` Induced reciprocal similarity profile | `reciprocalSimilarityProfile`, `reciprocalSimilarityProfile_solves_pde` |
| `(3.6)`–`(3.9)` Exact moving boundary solutions & parameter determination | `ermakovPainleveII_solves_extendedMKdVMovingBoundary`, `ermakovPainleveII_solves_reciprocalMovingBoundary`, `ermakovPainleveII_solves_reciprocalMovingBoundary_of_deriv_pos`, `movingBoundary_exponents_and_params_unique`, `movingBoundary_flux_exponent_unique`, `movingBoundary_consistent_parameter_witness`, `ermakovPainleveII_movingBoundary_nonvacuous` |
