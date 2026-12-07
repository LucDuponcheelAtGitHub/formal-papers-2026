# Singular Geometric Averages for Ergodic Multiflows (`arXiv:2605.12695v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete Lean 4 formalization of I. V. Bychkov and V. V. Ryzhikov, *Singular geometric averages for ergodic multiflows* (`arXiv:2605.12695v1`, `univ11111.tex`), proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Scope & Main Results

All declarations live inside `namespace Papers.arxiv_2605_12695` and are built directly on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers (`MeasureTheory.IsMeasurePreservingAddAction`, `MeasureTheory.IsErgodicAddAction`, `MeasureTheory.Measure.convolutionPower`, `MeasureTheory.Measure.toSphere`, `EuclideanSpace ℝ (Fin d)`).

| Paper Item (`univ11111.tex`) | Lean Declaration (`Papers.arxiv_2605_12695`) | Module |
|:--- |:--- |:--- |
| Ergodicity via invariant observables (lines 37–38 / 129) | `isErgodicAddAction_iff_ae_const_of_measurable`, `isErgodicAddAction_iff_ae_const_of_aestronglyMeasurable` | `UniversalAveraging.lean` |
| Dilated multiflow averages & universal measures/sequences (lines 42–61 / 133–152) | `dilatedMeasureAvg`, `IsUniversalMeasure`, `IsUniversalMeasureSeq`, `isUniversalMeasure_iff_forall_seq` | `UniversalAveraging.lean` |
| **Theorem 1**: universality of measures $\nu \ll \mathrm{volume}$ on $\mathbb{R}^d$ (lines 42–47 / 133–137) | `isUniversalMeasure_of_absolutelyContinuous`, `tendsto_dilatedMeasureAvg_l1_of_absolutelyContinuous` | `UniversalAveraging.lean` |
| **Theorem 2**: descent of universality from $\nu^{\ast n}$ to $\nu$ on $\mathbb{R}^d$ (lines 53 / 143) | `isUniversalMeasure_of_convolutionPower`, `isUniversalMeasure_dirac_zero_iff` | `ConvolutionPowers.lean` |
| **Theorem 3**: descent of universality from $\nu_j^{\ast n}$ to $\nu_j$ on commutative groups (lines 63–66 / 158–161) | `isUniversalMeasureSeq_of_convolutionPower`, `not_isUniversalMeasureSeq_dirac_zero` | `ConvolutionPowers.lean` |
| **Theorem 4**: convolution power $\nu^{\ast d} \ll \mathrm{volume}$ and universality for smooth curves in general position in $\mathbb{R}^d$ (lines 73 / 169) | `convolutionPower_absolutelyContinuous_of_curve_generalPosition`, `isUniversalMeasure_of_curve_generalPosition`, `isUniversalMeasure_of_curve_arcLength_generalPosition` | `CurveAverages.lean` |
| **Example**: moment curve $\Gamma = \{(r, r^2, \dots, r^d) : 0 < r < 1\}$ (lines 76–79 / 172–176) | `momentCurve`, `linearIndependent_momentCurveDeriv_of_injective`, `convolutionPower_absolutelyContinuous_of_momentCurve`, `isUniversalMeasure_of_momentCurve` | `CurveAverages.lean` |
| **Theorem 5**: $L^1$ convergence of uniform averages over expanding $d$-spheres in $\mathbb{R}^{d+1}$ ($d \ge 1$) (lines 84–88 / 182–186) | `unitSphereMeasure`, `sphereSurfaceMeasure`, `convolutionPower_two_unitSphereMeasure_absolutelyContinuous`, `isUniversalMeasureSeq_sphereSurfaceMeasure`, `tendsto_sphereSurfaceMeasure_l1` | `SphereAverages.lean` |

Two open problems mentioned at the end of the paper (lines 91–98 / 189–196, regarding almost-everywhere convergence along lower-dimensional submanifolds and whether a measure with all convolution powers singular can be universal on $\mathbb{R}^d$) are posed as open questions and are not claimed as theorems in the source.

## Module Map

- [`Papers/arxiv_2605_12695.lean`](Papers/arxiv_2605_12695/): root module re-exporting all submodules.
- [`Papers/arxiv_2605_12695/UniversalAveraging.lean`](Papers/arxiv_2605_12695/UniversalAveraging.lean): ergodicity characterization, dilated averages, universal measures/sequences, and Theorem 1.
- [`Papers/arxiv_2605_12695/ConvolutionPowers.lean`](Papers/arxiv_2605_12695/ConvolutionPowers.lean): operator norm power inequality and Theorems 2 and 3.
- [`Papers/arxiv_2605_12695/CurveAverages.lean`](Papers/arxiv_2605_12695/CurveAverages.lean): $C^1$ Jacobian pushforward criterion, Theorem 4, and the moment-curve example.
- [`Papers/arxiv_2605_12695/SphereAverages.lean`](Papers/arxiv_2605_12695/SphereAverages.lean): normalized spherical surface measures, hemisphere chart Jacobian analysis, and Theorem 5.
- `## Formalization Notes`: formalization note note and adjusted formulation for a minor coordinate-coefficient typo in the moment-curve example.

## Formalization Notes

1. **Last coordinate of the moment-curve tangent vector** (`univ11111.tex`, lines 78 and 174):
   - **Printed claim**: In the concrete example following Theorem 4 for the curve $\Gamma = \{(r, r^2, \dots, r^d) : 0 < r < 1\} \subset \mathbb{R}^d$, the text prints the tangent-collinear vector as $(1, 2r, \dots, (d-1)r^{d-1}$ (both missing a closing parenthesis and writing $(d-1)r^{d-1}$ instead of $d r^{d-1}$ for the $d$-th component).
   - **Counterexample**: For $d = 2$ and $r = \tfrac{1}{2} \in (0, 1)$, the curve is $\gamma(r) = (r, r^2)$ with true derivative $\gamma'(\tfrac{1}{2}) = (1, 1)$, whereas $(1, (2-1)(\tfrac{1}{2})^{2-1}) = (1, \tfrac{1}{2})$ is not a scalar multiple of $(1, 1)$. Formally verified in `Papers.arxiv_2605_12695.momentCurve_printed_vector_not_collinear` (`Papers/arxiv_2605_12695/CurveAverages.lean`).
   - **Formalization**: Differentiating $\gamma(r) = (r, r^2, \dots, r^d)$ yields $\gamma'(r) = (1, 2r, \dots, d r^{d-1})$ (`Papers.arxiv_2605_12695.hasDerivAt_momentCurve`), whose $d$-tuples at pairwise distinct points $r_1, \dots, r_d \in (0, 1)$ are linearly independent by the non-singularity of the Vandermonde matrix (`Papers.arxiv_2605_12695.linearIndependent_momentCurveDeriv_of_injective`).

## Source & Attribution

- **Title**: *Singular geometric averages for ergodic multiflows*
- **Author(s)**: I. V. Bychkov, V. V. Ryzhikov
- **Copyright**: Copyright © 2026 I. V. Bychkov, V. V. Ryzhikov (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2605.12695 (`arXiv:2605.12695v1`); arXiv math.DS (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
