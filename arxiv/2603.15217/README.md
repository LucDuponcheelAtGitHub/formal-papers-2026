# Formalization of arXiv:2603.15217 (`v3`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`, `module` system) formalization of *A multiscale discrete-to-continuum framework for structured population models* (`arXiv:2603.15217v3`) by Eleonora Agostinelli, Keith L. Chambers, Helen M. Byrne, and Mohit P. Dalwadi, verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *A multiscale discrete-to-continuum framework for structured population models*
- **Author(s)**: Eleonora Agostinelli, Keith L. Chambers, Helen M. Byrne, Mohit P. Dalwadi
- **Copyright**: Copyright © 2026 Eleonora Agostinelli, Keith L. Chambers, Helen M. Byrne, Mohit P. Dalwadi (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2603.15217 (`arXiv:2603.15217v3`); arXiv q-bio.PE (2026).
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode).
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Formalizes all mathematical constructions, ODE/PDE formulations, asymptotic expansions, matching derivations, boundary conditions, Fredholm solvability results, boundary-layer width scaling laws, steady-state formulas, and quantitative `O(N⁻¹)` `ℓ¹` discrete-to-continuum convergence theorems across Sections 2–5 and Appendix A of `main.tex` (`arXiv:2603.15217v3`). Time-dependent numerical simulation plots from Figures 3, 6, 7, 8, and 9(a)–(d) are not re-executed numerically; instead, exact closed-form analytical solutions (including Section 5.1's piecewise regional outer solutions and wavefronts, Section 5.2's outer steady divergence theorem, unimodal `O(ε^{1/2})` boundary-layer scaling theorem, and zero-removal Gaussian inner profile, and Section 5.3's steady-state error-function comparison and `O(N⁻¹)` `ℓ¹` convergence rates) are proved formally.

## Module Inventory

### `PaperLib/` Prerequisites

- [`PaperLib/Analysis/ODE/Compartmental.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Analysis/ODE/Compartmental.lean): General compartmental ODE well-posedness, orthant invariance, and total-mass conservation lemmas.
- [`PaperLib/NumericalAnalysis/FiniteDifference/PeriodicAdvection.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/NumericalAnalysis/FiniteDifference/PeriodicAdvection.lean): Periodic finite-difference advection-diffusion operators, discrete adjoints, nullspace characterization (`ker L^*`), and two-sided sequence characteristic-root classification.
- [`PaperLib/NumericalAnalysis/FiniteDifference/CompartmentalChain.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/NumericalAnalysis/FiniteDifference/CompartmentalChain.lean): General `(N + 1)`-compartment chain operator with M-matrix steady-state existence/uniqueness, nonnegativity, and `ℓ¹` residual stability.
- [`PaperLib/NumericalAnalysis/FiniteDifference/CenteredTaylor.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/NumericalAnalysis/FiniteDifference/CenteredTaylor.lean): Centered second differences, infinite convergent power-series Taylor expansions, and compact-interval Taylor remainder bounds.
- [`PaperLib/NumericalAnalysis/FiniteDifference/OuterMultiscale.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/NumericalAnalysis/FiniteDifference/OuterMultiscale.lean): Flux-form discrete advection-diffusion operator and two-scale outer residual bounds.
- [`PaperLib/NumericalAnalysis/FiniteDifference/InnerMultiscale.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/NumericalAnalysis/FiniteDifference/InnerMultiscale.lean): Moving-frame inner ansatz and `O(√ε)` discrete residuals at interior characteristic curves and wavefronts.

### `Papers/arxiv-2603.15217/` Formalization

All paper declarations live inside `namespace Papers.arxiv_2603_15217` and are re-exported by [`Papers/arxiv-2603.15217.lean`](Papers/arxiv_2603_15217/):

- [`ParadigmProblem.lean`](Papers/arxiv_2603_15217/ParadigmProblem.lean): Section 2 discrete paradigm ODE well-posedness, convergent infinite-order Taylor series, first-order inconsistency, and second-order continuum steady state.
- [`ParadigmAsymptotics.lean`](Papers/arxiv_2603_15217/ParadigmAsymptotics.lean): Section 2 exact discrete steady state, continuum vs. discrete boundary-layer decay-rate divergence and small-advection limit, oscillations when `2 * b < a`, Prandtl matching, and matched asymptotic composite error estimate.
- [`StructuredModel.lean`](Papers/arxiv_2603_15217/StructuredModel.lean): Section 3 general `(N + 1)`-compartment structured population ODE well-posedness, nonnegativity, and total mass conservation.
- [`LinearStructuredModel.lean`](Papers/arxiv_2603_15217/LinearStructuredModel.lean): Section 3 continuum grid rescaling (`gridCoord`), `N⁻¹`-scaled Riemann-sum initial mass convergence and `O(1)` boundedness, linear transition rates (Subsection 3.1), and Appendix A periodic Fredholm alternative + adjoint kernel analysis (`ker L^* = span{1, (k⁻/k⁺)ⁿ}` and `⟨1, h[u]⟩ = p * h[u]`).
- [`OuterAsymptotics.lean`](Papers/arxiv_2603_15217/OuterAsymptotics.lean): Subsections 4.2–4.5 outer two-scale expansion, advection velocity `K = k⁺ - k⁻`, hyperbolic advection-removal PDE, characteristic transport, discrete boundary layers giving effective Dirichlet conditions `u(0^+, t)` / `u(1^-, t)`, `ε⁻¹`-rescaled endpoint initial-boundary discontinuities, and interior stagnation point existence/uniqueness.
- [`InnerBoundaryLayers.lean`](Papers/arxiv_2603_15217/InnerBoundaryLayers.lean): Subsection 4.6 moving-frame characteristic inner boundary-layer coordinates (`charInnerCoord`), diffusion/velocity-gradient coefficients (`D_c`, `K'_c`), `ε`-scaled inner expansion, parabolic advection-diffusion PDEs (`IsCharacteristicInnerSol` / `IsWavefrontInnerSol`), focusing sign (`K'_c < 0`), `O(√ε)` discrete residuals, and steady-state coalescence into IN4 at the stagnation point `s_c`.
- [`AtherosclerosisModel.lean`](Papers/arxiv_2603_15217/AtherosclerosisModel.lean): Subsection 5.1 early-stage atherosclerosis rates, left/right wavefronts, exact regional outer solution across `O1`–`O3`, one-sided limit boundary conditions, and wavefront / coalesced IN4 inner PDE analysis.
- [`AtherosclerosisSteady.lean`](Papers/arxiv_2603_15217/AtherosclerosisSteady.lean): Subsections 5.2–5.3 continuum outer steady states (including divergence as `s → s_c^-` when `γ < kf + kb`), smooth steady-state inner `erfc` Fokker–Planck ODE verification and bilateral matching limits, IN4 coalescence instantiation, and composite `erfc` steady state.
- [`AtherosclerosisConvergence.lean`](Papers/arxiv_2603_15217/AtherosclerosisConvergence.lean): Subsection 5.3 unique nonnegative finite-chain discrete steady state and quantitative `O(N⁻¹)` `ℓ¹` discrete-to-continuum convergence (including the rescaled `N u_n` vs. `u^*(s_n)` comparison).
- [`AtherosclerosisBoundaryLayer.lean`](Papers/arxiv_2603_15217/AtherosclerosisBoundaryLayer.lean): Subsection 5.2 discrete `arg max` peak and `98%`-to-`2%` inner boundary-layer width diagnostics, unimodal `O(ε^{1/2})` scaling theorem, zero-removal Gaussian inner PDE instantiation (`IsWavefrontInnerSol` / `IsCharacteristicInnerSol`), and continuum plateau-threshold width.

## Formalization Notes

Verified against compiled LaTeX source `main.tex` (`arXiv:2603.15217v3`).

None.
