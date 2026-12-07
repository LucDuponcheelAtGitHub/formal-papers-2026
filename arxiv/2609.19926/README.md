# Validating Hexahedra through their Boundaries (`arXiv:2609.19926v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Paul Zhang, *Validating Hexahedra through their Boundaries*
(`arXiv:2609.19926v1`).

## Source & Attribution

- **Title**: *Validating Hexahedra through their Boundaries*
- **Author(s)**: Paul Zhang
- **Copyright**: Copyright © 2026 Paul Zhang
- **Source**: https://arxiv.org/abs/2609.19926 (`arXiv:2609.19926v1`); arXiv math.NA (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0)
  (https://creativecommons.org/licenses/by/4.0/, legal code:
  https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of
  CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md`
  files are an AI-generated mathematical formalization adapted from the source preprint. No
  endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All mathematical definitions, intermediate sub-lemmas, derivations, theorems, and algorithmic
correctness claims in `ms.tex` (Sections 3–5 and Appendix A) are
proved unconditionally under **standard Lean axioms** (`propext`, `Classical.choice`,
`Quot.sound`). Section 6 of the preprint reports empirical C++ runtime benchmarks against HXT and
Gmsh on randomly perturbed hexahedra and contains no mathematical theorem statements.

## Module Structure

- `Papers/arxiv_2609_19926.lean`: top-level import umbrella.
- `Papers/arxiv_2609_19926/Preliminaries.lean`: reference cube $Q = [0, 1]^3$, trilinear hexahedral
  maps $F : \mathbb{R}^3 \to \mathbb{R}^3$, Jacobian matrix and determinant $J = \det(DF)$, the
  explicit counterexample $F(x, y, z) = (x(1 - y - z), y(1 - x - z), z(1 - x - y))$ to non-strict
  boundary positivity (§4.1), planar coordinate-slice positivity (Sub-lemma 1a), the derivative
  factorization $\partial_x J(p) = -2\alpha\beta\kappa$, and critical-zero planar slices
  (Sub-lemma 1b).
- `Papers/arxiv_2609_19926/KnuppConjecture.lean`: regularity and Jordan–Brouwer separation of
  connected components of $\{p \in Q : J(p) = 0\}$ (Lemma 1, building on
  `PaperLib.Geometry.Manifold.EmbeddedSubmanifold.LevelSetSeparation`), pairwise column
  independence and nonvanishing $\kappa$ on the zero set (Sub-lemmas 2a and 2b), constant nonzero
  sign of $\partial_x J$ at $y, z$-stationary points on a zero-set component (Lemma 2), and
  Knupp's conjecture (Theorem 1).
- `Papers/arxiv_2609_19926/BoundaryMinimum.lean`: common-column determinant product identity
  (Derivation 1), exact quadratic expansions of $J$ along coordinate lines, critical-point
  curvature factorizations, coordinate-line constancy through interior local minimizers, and
  boundary attainment of the global minimum Jacobian determinant for valid hexahedra (Theorem 2).
- `Papers/arxiv_2609_19926/FaceQuarticAlgorithm.lean`: biquadratic face polynomials $f(s, t) =
  a(t)s^2 + b(t)s + c(t)$ with vanishing $s^2 t^2$ term, quadratic edge minimization, the quartic
  elimination polynomial $P(t)$ of degree at most four, perimeter attainment when $P \equiv 0$
  (Lemma 3), finite edge-and-quartic candidate sets, quadratic Bernstein face lower bounds
  $\beta = T D T^{\mathsf{T}}$, and soundness of Algorithm 1 (`boundaryMinimum`).
- `Papers/arxiv_2609_19926/Validation.lean`: Theorem 2 stated directly under strict boundary
  positivity, algorithmic hexahedron validation via `boundaryMinimum`, and a concrete benchmark on
  the identity cube.
- `## Formalization Notes`: record of mathematical discrepancies checked against the
  source preprint.
