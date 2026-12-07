# Data-dependent approximation through RBF (`arXiv:2603.23074`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Data-dependent approximation through RBF** by José Kuruc, David Levin,
Pep Mulet, Juan Ruiz-Álvarez, and Dionisio F. Yáñez (`arXiv:2603.23074`).

## Scope

All definitions, lemmas, propositions, and proofs in this formalization are verified under
**standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and
zero external axioms:

- **Section 1 & Section 2 (`Defs.lean`, `AdaptiveKernel.lean`)**: classical and data-dependent RBF
  interpolants (Sections 1–2), Table 1 radial profiles (`G`, `IMQ`, `M2`, `M4`, `W2`, `W4`) and
  their asymptotic decay as $r \to \infty$, rounded exponential smoothness-indicator filter
  $\psi(x) = \mathrm{round}(e^{-(Cx)^t})$, adaptive shape parameters
  $\tilde{\varepsilon}_i = \varepsilon / (c + \psi(I_i))$, smooth-zone and jump-zone kernel
  localization under Properties P1–P2 (Proposition 2.1), smooth-node interpolation preservation
  under nail elimination, and $C^\nu$ regularity preservation (Proposition 2.2).
- **Section 3 & Section 4 (`InvertibilityConditioning.lean`)**: single-column and multi-column
  modification invertibility for symmetric positive definite interpolation matrices via Laplace
  expansion and induction (Lemma 3.1, Proposition 3.2), block lower-triangular reordering
  $\mathbf{M} = \begin{bmatrix}\tilde{\mathbf{A}} & 0 \\ \mathbf{C} & \mathbf{I}\end{bmatrix}$,
  determinant identity $\det(\mathbf{M}) = \det(\tilde{\mathbf{A}})$, forward-substitution
  decoupling, explicit block inverse, and the $\ell^\infty$ condition-number bound for
  $\kappa_\infty(\mathbf{M})$ (Lemma 4.1).
- **Section 5 (`SmoothnessIndicators.lean`)**: $\mathcal{O}(h^4)$ smooth-region upper bounds (P1)
  and $\mathcal{O}(1)$ jump-discontinuity lower bounds (P2) for the 1D and 2D uniform smoothness
  indicators, symmetric positive definiteness of full-column-rank normal equations
  $\mathbf{V}^\top \mathbf{V}$ and Tikhonov-regularized systems
  $\mathbf{V}^\top \mathbf{V} + \lambda \mathbf{I}$, polynomial reproduction of the discrete
  Laplacian, and exact equivalence of the scattered polynomial-reproducing smoothness indicator
  on 3-point uniform 1D stencils and 5-point uniform 2D stencils with the uniform indicators.
- **Section 6 (`Benchmarks.lean`)**: $C^\infty$ smoothness and jump-discontinuity indicator
  asymptotics for the univariate and bivariate benchmark functions (Sections 6.1–6.3), plus a
  concrete joint instantiation of positive definiteness, modified-matrix invertibility, block
  condition-number estimation, and smooth-node interpolation. Numerical plots and condition-number
  tables from Section 6 are empirical illustrations rather than formal theorem statements.

## Module Map

- `Papers/arxiv_2603_23074.lean` — Top-level umbrella export.
- `Papers/arxiv_2603_23074/Defs.lean` — Core definitions for RBF kernels, adaptive shape
  parameters, nail-eliminated interpolants, column-modified and block lower-triangular matrices,
  smoothness indicators, and Section 6 benchmark functions.
- `Papers/arxiv_2603_23074/AdaptiveKernel.lean` — Filter threshold analysis, Proposition 2.1,
  Table 1 profile asymptotics, smooth-node interpolation preservation, and Proposition 2.2
  ($C^\nu$ regularity).
- `Papers/arxiv_2603_23074/InvertibilityConditioning.lean` — Lemma 3.1, Proposition 3.2, block
  lower-triangular reordering and decoupling, and Lemma 4.1 ($\kappa_\infty(\mathbf{M})$ bound).
- `Papers/arxiv_2603_23074/SmoothnessIndicators.lean` — 1D/2D $\mathcal{O}(h^4)$ and jump bounds,
  normal-equation and Tikhonov positive definiteness, polynomial reproduction, and 3-point 1D /
  5-point 2D uniform stencil equivalences.
- `Papers/arxiv_2603_23074/Benchmarks.lean` — Section 6 benchmark smoothness/jump theorems and
  joint instantiation witness.

## Source & Attribution

- **Title**: *Data-dependent approximation through RBF*
- **Author(s)**: José Kuruc, David Levin, Pep Mulet, Juan Ruiz-Álvarez, Dionisio F. Yáñez
- **Copyright**: Copyright © 2026 José Kuruc, David Levin, Pep Mulet, Juan Ruiz-Álvarez, Dionisio F. Yáñez (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2603.23074 (`arXiv:2603.23074v1`); arXiv math.NA
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
