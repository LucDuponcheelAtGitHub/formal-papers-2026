# Small lattice polytopes have few vertices

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Small lattice polytopes have few vertices*
- **Author(s)**: Travis Dillon
- **Copyright**: Copyright © 2026 Travis Dillon (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2606.30856 (`arXiv:2606.30856v1`); arXiv math.MG (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

- **Lean Namespace**: `Papers.arxiv_2606_30856`
- **Axioms**: Verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Overview

This directory contains a complete, `sorry`-free Lean 4 formalization of Travis Dillon's paper
*Small lattice polytopes have few vertices* (`arXiv:2606.30856v1`), which gives an exposition of
Konyagin and Sevast'yanov's proof of Andrews' theorem on the number of vertices of a lattice
polytope of given volume, together with its extensions to complete flags (towers) and
`k`-dimensional faces.

All formalization declarations are enclosed inside `namespace Papers.arxiv_2606_30856` and stated
on canonical `EuclideanSpace ℝ (Fin d)`, `MeasureTheory.zLattice d`, `Convex.IsPolytope`,
`Convex.affineDim`, and Euclidean Hausdorff measure carriers.

## Module and Section Mapping

| Paper Section / Result | Lean Module | Key Declarations |
|---|---|---|
| Preliminaries: lattice polytopes, facets, towers, `k`-faces | [`Basic.lean`](Papers/arxiv_2606_30856/Basic.lean) | `IsLatticePolytope`, `vertexCount`, `facetsFinset`, `vertexCount_le_sum_facets`, `IsTower`, `towerCount`, `towerCount_eq_sum_facets`, `kFaceCount`, `kFaceCount_le_towerCount` |
| Section 1 & Appendix A.1: reverse isoperimetric inequality via John's ellipsoid (Lemma 1) | [`SimplexAndReverseIso.lean`](Papers/arxiv_2606_30856/SimplexAndReverseIso.lean) | `reverseIsoperimetricConst`, `exists_volumePreserving_surfaceArea_le`, `sum_facets_hausdorffMeasure_le_frontier` |
| Section 2.1: volume bound on fundamental parallelotopes & restricted vertex sum (Lemma 3) | [`IrredundantFacets.lean`](Papers/arxiv_2606_30856/IrredundantFacets.lean), [`SortedFacetNormals.lean`](Papers/arxiv_2606_30856/SortedFacetNormals.lean) | `exists_irredundant_facets`, `exists_isFacet_mem_not_parallel`, `sum_vertices_restricted_ge`, `norm_invAdjoint_ordered_ge_of_span_top`, `SortedFacetSetup`, `exists_sorted_facet_setup` |
| Section 2.2: Hölder and integral chain (Theorem 1) | [`AndrewsTheorem.lean`](Papers/arxiv_2606_30856/AndrewsTheorem.lean) | `andrewsVertexConst`, `andrews_vertex_bound` |
| Section 3: restricted tower sum (Lemma 4), tower bound (Theorem 2), and `k`-face bound (Theorem 3) | [`RestrictedTowers.lean`](Papers/arxiv_2606_30856/RestrictedTowers.lean), [`AndrewsTheorem.lean`](Papers/arxiv_2606_30856/AndrewsTheorem.lean) | `sum_towers_restricted_ge`, `andrewsTowerConst`, `andrews_tower_bound`, `andrews_kFace_bound` |
| Appendix A.2: tightness of Theorem 1 via paraboloid polytopes & grid cube | [`Tightness.lean`](Papers/arxiv_2606_30856/Tightness.lean) | `paraboloidPolytope`, `isLatticePolytope_paraboloidPolytope`, `vertexCount_paraboloidPolytope`, `volume_paraboloidPolytope_le`, `volume_paraboloidPolytope_ge`, `andrews_theorem_tight`, `volume_convexHull_gridCubePointSet` |
| Appendix A.3: normal vector to a fundamental parallelotope (Proposition 5) & sublattice `ℤ`-basis | [`ParallelotopeNormal.lean`](Papers/arxiv_2606_30856/ParallelotopeNormal.lean) | `cofactorNormal`, `cofactorNormal_mem_zLattice`, `norm_cofactorNormal_eq_hausdorffMeasure_parallelepiped`, `geometric_normal_mem_zLattice`, `exists_facet_sublattice_basis` |
| Appendix A.4: lattice simplex volume (Lemma 6) & volume vs. lattice points (Lemma 2) | [`SimplexAndReverseIso.lean`](Papers/arxiv_2606_30856/SimplexAndReverseIso.lean) | `volume_lattice_simplex_ge`, `volume_convexHull_zLattice_ge` |
| Appendix A.5: `A^{-\top}` orthogonality and parallelotope volume (Lemmas 7–8) | [`ParallelotopeNormal.lean`](Papers/arxiv_2606_30856/ParallelotopeNormal.lean) | `invAdjoint`, `inner_invAdjoint_apply_eq_zero`, `norm_invAdjoint_eq_hausdorffMeasure_image_parallelepiped` |
