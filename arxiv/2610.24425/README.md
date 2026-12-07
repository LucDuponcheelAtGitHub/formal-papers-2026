# A Note on the Rectangular Schoenberg–Whitney Theorem for Clamped B-Splines (`arXiv:2610.24425v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`, `module` system) formalization of Shutao Tang and Zixuan Zhao, *A note on the rectangular Schoenberg--Whitney theorem for clamped B-splines* (`main.tex`, `arXiv:2610.24425v1`).

## Formalization Notes

Formalization target: Shutao Tang and Zixuan Zhao, *A note on the rectangular Schoenberg--Whitney theorem for clamped B-splines*, `arXiv:2610.24425v1` (`main.tex`).

None.

## Source & Attribution

- **Title**: *A note on the rectangular Schoenberg--Whitney theorem for clamped B-splines*
- **Author(s)**: Shutao Tang, Zixuan Zhao
- **Copyright**: Copyright © 2026 Shutao Tang, Zixuan Zhao (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2610.24425 (`arXiv:2610.24425v1`); arXiv math.NA (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, counterexamples, intermediate lemmas, and main theorems of `arXiv:2610.24425v1` (Sections 2–5) are formalized in Lean 4.

## Module Map

- [`Papers/arxiv_2610_24425.lean`](Papers/arxiv_2610_24425/): Root umbrella importing all paper modules.
- [`Papers/arxiv_2610_24425/Preliminaries.lean`](Papers/arxiv_2610_24425/Preliminaries.lean): Section 2 and Figure 1 — unit-interval data sites (`IsUnitDataSites`), Kronecker-delta endpoint conventions, collocation linear system solvability (`\mathbf{A}\mathbf{P} = \mathbf{Q}`), interior knot deletion (`IsDeletedInteriorKnots`), and exact support intervals for the degree-$3$ clamped B-spline illustration.
- [`Papers/arxiv_2610_24425/Revisited.lean`](Papers/arxiv_2610_24425/Revisited.lean): Section 3 — conditions $P, Q, R, Q_{\mathrm{cl}}, R_{\mathrm{cl}}$, abstract refutation of the backward-anchor inequality, endpoint-aware shift recurrence, the concrete reachable clamped counterexample (, Table 1), discontinuous boundary examples, and the set-membership-without-multiplicity counterexample.
- [`Papers/arxiv_2610_24425/MainTheorem.lean`](Papers/arxiv_2610_24425/MainTheorem.lean): Sections 4 and 5 — support and endpoint characterization, sufficiency via spline-space inclusion and Böhm knot insertion, necessity via independent column selection and reduced knot construction, the corrected rectangular Schoenberg–Whitney theorem, affine extension to arbitrary intervals $[a, b]$, simple-knot lofting specialization, and hypothesis-essentiality theorems.
- Reusable spline collocation prerequisites in `PaperLib.NumericalAnalysis.Approximation`:
  - `PaperLib.NumericalAnalysis.Approximation.BSplineSupport`: Cox–de Boor open-support strict positivity, multiplicity-controlled continuity, finite clamped knot vectors, affine equivariance, and clamped occurrence subsequences.
  - `PaperLib.NumericalAnalysis.Approximation.SchoenbergWhitney`: finite $0$-based single-knot insertion, lower-bidiagonal Böhm refinement matrices, iterated subsequence transition factorizations, vanishing-block singularity, total nonnegativity of collocation minors, and the square clamped Schoenberg–Whitney theorem.
