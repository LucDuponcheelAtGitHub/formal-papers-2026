# Formalization of *"The longest-edge bisection algorithm may produce degenerating tetrahedra"*

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Sergey Korotov, *"The longest-edge bisection algorithm may produce
degenerating tetrahedra"* (`arXiv:2608.23139`, submitted August 24, 2026).

## Source & Attribution

- **Title**: *The longest-edge bisection algorithm may produce degenerating tetrahedra*
- **Author(s)**: Sergey Korotov
- **Copyright**: Copyright © 2026 Sergey Korotov (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2608.23139 (`arXiv:2608.23139v1`, August 24, 2026); arXiv math.NA (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Scope**: Complete formalization covering Sections 2, 3, 4, and 5 of `arXiv:2608.23139`
  (every formalizable construction, formula, asymptotic rate, tie-breaking characterization, and
  conforming face-to-face tetrahedral partition argument in `main.tex`, including the two-step
  orbit illustrated in `fig:orbit`).

## Module Structure

All paper-specific definitions, theorems, and lemmas live in `namespace Papers.arxiv_2608_23139`
and are re-exported by `Papers/arxiv_2608_23139.lean`.

| Module | Paper Section | Key Contents |
|:--- |:--- |:--- |
| `Papers.arxiv_2608_23139.Family` | Section 2 (`\eqref{eq:family}`–`\eqref{eq:chain}`, `\ref{fig:orbit}`) | Explicit vertices `A, B, C, D` and simplices `E(a)`, `O(a)`, `F(a)` in `ℝ³`; squared edge lengths `\eqref{eq:Eedges}`, `\eqref{eq:Oedges}`; unique longest edge `AD` of `E(a)` and tied longest edges `BD = DC` of `O(a)`; congruence recurrence `F(a) ≅ E(a/2)` via a global affine isometry equivalence; admissible orbit `bisectOrbit`. |
| `Papers.arxiv_2608_23139.Degeneration` | Section 3 (`\eqref{eq:volume}`–`\eqref{eq:rates}`) | Barycentric gradients, base areas, heights, volumes `|E(a)| = (√7/12)a²`, `|O(a)| = (√7/24)a²`, diameters; mesh-quality predicates (`IsShapeRegularFamily`, `HasMinAngleBound`, `HasMaxAngleBound`) with non-vacuity witnesses; closed-form dihedral angles `\delta(a) = \arctan(√(8a/7))` and `\Theta(a) = \arccos((2a - 7) / √((4a+7)(8a+7)))`; limits `\delta(a_k) → 0`, `\Theta(a_k) → π`, simultaneous failure theorem, and `2^{-k/2}` decay equivalences. |
| `Papers.arxiv_2608_23139.OppositeEdgeRule` | Section 4 | Deterministic opposite-edge tie-breaker (`oppositeEdgeLength`, `IsSelectedByOppositeEdgeRule`) uniquely selecting `bisectOrbit` and Apollonius `(√3/2)c` contraction bound on new bisection edges (`dist_midpoint_le_sqrt_three_div_two_mul`). |
| `Papers.arxiv_2608_23139.ConformingPartition` | Sections 4–5 | Conforming edge bisection `bisectComplex` on `Geometry.SimplicialComplex ℝ Euc3` preserving polyhedral space, subdivision structure, finiteness, and pure dimensionality; finite waiting-phase termination `exists_globalLongestEdge_waiting_chain`; conforming partition sequence `partitionSeq` of `E(1)` containing congruent copies of every `E_k` and `O_k`. |
| `Papers.arxiv_2608_23139.PartitionFailure` | Section 4 | Partition-level shape-regularity and minimum/maximum-angle predicates (`IsShapeRegularPartitions`, `HasPartitionMinAngleBound`, `HasPartitionMaxAngleBound`), constant-partition non-vacuity witnesses, and simultaneous violation of all three conditions by `partitionSeq`. |
