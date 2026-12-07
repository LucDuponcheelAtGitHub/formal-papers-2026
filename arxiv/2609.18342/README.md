# A Robust Perceptron Cycling Theorem and Applications (`arXiv:2609.18342`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *A Robust Perceptron Cycling Theorem and Applications*
- **Author(s)**: Tobias Harks
- **Copyright**: Copyright © 2026 Tobias Harks (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.18342 (`arXiv:2609.18342v2`, staged LaTeX source `Perceptron-v2.tex`); arXiv math.OC (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Formalization Scope

This folder contains a complete Lean 4 formalization of every mathematical definition, claim, lemma, proposition, theorem, corollary, generalization, and counterexample in Tobias Harks's preprint *A Robust Perceptron Cycling Theorem and Applications* (`arXiv:2609.18342`, `Perceptron-v2.tex`). All results are proved in full under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no external axioms or open-conjecture hypotheses.

All declarations live inside `namespace Papers.arxiv_2609_18342` and are exported via `Papers.arxiv_2609_18342` (`Papers/arxiv-2609.18342.lean`).

## Section-to-Module Map

| Paper section / items | Lean module | Key formalized results |
|:--- |:--- |:--- |
| Section 1 & Section 3.1 (`eq:strong-positive`, `def:B-trajectory`, `clm:H-properties`, `clm:N0-compact`, `clm:face-stability`, `clm:directional-bound`) | `Papers/arxiv-2609.18342/Defs.lean` | Coercivity, `U`-valued and `B`-approximate trajectories and segments, Lyapunov function `H`, minimizing faces, compactness of `N₀`, local face stability, directional minimizer bounds, `HasCyclingBound` |
| Section 3.2 (`lem:reduction`, `lem:trapping-condition`, `prop:trapping`, `cor:finite-cover`) | `Papers/arxiv-2609.18342/DegenerateControl.lean` | Oblique decomposition along degenerate directions, lower-dimensional face reduction, pointwise trapping, permanent trapping, finite-cover entrance bound |
| Section 3.3 (`def:interpolation`, `lem:limit`, `lem:envelope`, `eq:aprime`, `lem:block`) | `Papers/arxiv-2609.18342/LimitPaths.lean` | Piecewise affine interpolation, space-time normalized limit paths, Arzelà–Ascoli compactness and convexified differential inclusion, finite-action envelope identity, discrete segment decrease estimate |
| Section 3.4 & Section 3.5 (`thm:main`, `cor:weighted`, `cor:averaging`, `cor:polytope`) | `Papers/arxiv-2609.18342/MainTheorem.lean` | Robust perceptron cycling theorem by dimension induction, weighted updates (infinite and finite horizon), weighted and unit-weight averaging rates, vertex-returning polytope form |
| Section 3.6 & Appendix B (`thm:explicit-symmetric`, `app:bound-comparison`) | `Papers/arxiv-2609.18342/ExplicitSymmetric.lean` | Explicit symmetric positive-definite relative-inradius bound via `A^{1/2}` (`LinearMap.IsPositive.sqrt`), explicit `C_sym`, and comparison with the homogenized relaxation bound on `U_ε = {-1, 1, 1 - ε}` |
| Section 4.1 preliminaries (`eq:interior-orthogonality`, `eq:fw-reciprocal-scaling`, `eq:fw-reciprocal-growth`) | `Papers/arxiv-2609.18342/ReciprocalSchedule.lean` | Relative-interior VI orthogonality, polytope tangent-space reduction, power-law asymptotics for `γ_k = α / (k + β)` schedules, exact closed form for `γ_k = 2 / (k + 2)` |
| Section 4.1 (`thm:app-affine-fw`, `prop:affine-fw-schedules`, `ex:saddle`) | `Papers/arxiv-2609.18342/AffineFrankWolfe.lean` | `O(k⁻¹)` harmonic vertex-returning Frank–Wolfe rate for affine strongly monotone VIs on polytopes, general reciprocal schedules with exact and polynomially decaying errors, quadratic saddle-point application |
| Section 4.2 (`prop:oblique-relaxation`, `cor:coordinate-termination`, weighted/inexact extensions) | `Papers/arxiv-2609.18342/ObliqueRelaxation.lean` | Bounded oblique relaxation without feasibility, separator-based finite termination, finite coordinate correction for coercive square matrices, quantized-residual and weighted step-length extensions |
| Section 5 generalizations & Appendix C (`prop:robustness-mechanisms`, `sec:limitations`) | `Papers/arxiv-2609.18342/Extensions.lean` | Combined imperfect-oracle bounds (score errors, bounded delays, state perturbations), sublinear score perturbations `F(z) = A z + r(z)`, infinite-dimensional real Hilbert-space cycling theorem |
| Appendix A (`thm:appendix-aa`, `thm:appendix-lipschitz`, `thm:appendix-density`, `lem:appendix-finite-max`) | `Papers/arxiv-2609.18342/AppendixCalculus.lean` | Finite-dimensional Arzelà–Ascoli theorem, Rademacher differentiability and FTC for Lipschitz paths, 1D Lebesgue density and finite-partition corollaries, derivative of a finite maximum |
| Figure 1, Section 3.7, Section 4.2 sharpness & Section 5 necessity (`fig:cube-regimes`, `subsec:skew-counterexample`, `subsec:oblique-relaxation`, `sec:limitations`) | `Papers/arxiv-2609.18342/Counterexamples.lean` | Two-cycle and six-cycle planar examples, `\Theta(\sqrt{k})` cross-polytope spiral, unique-minimizer unbounded cube trajectory, oblique-relaxation and coordinate-correction sharpness counterexamples, necessity of `0 ∈ \conv U` and linear `B`-dependence |

## Mathematical & Carrier Notes

- All spaces, operators, polytopes, and variational inequalities are formalized on standard shared types: real inner product spaces (`InnerProductSpace ℝ E`), `EuclideanSpace ℝ (Fin n)`, symmetric positive-definite square roots (`LinearMap.IsPositive.sqrt`), polytopes (`Convex.IsPolytope`), relative interiors (`intrinsicInterior ℝ`), feasible-direction spaces (`vectorSpan ℝ K`), and Stampacchia variational inequalities (`GameTheory.IsVariationalInequalitySol`).
- See `## Formalization Notes` for source-statement notes (`None.`).
