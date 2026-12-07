# Formalization of *A 21-Coloring of the Plane Without Monochromatic Unit-Area Rectangles* (`arXiv:2609.00583v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *A 21-Coloring of the Plane Without Monochromatic Unit-Area Rectangles*
- **Author(s)**: Gary Hu, Yumo Liu
- **Source**: https://arxiv.org/abs/2609.00583 (`arXiv:2609.00583v1`); arXiv math.CO (2026)
- **Copyright**: Copyright © 2026 Gary Hu, Yumo Liu (retained under CC BY 4.0).
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`, https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode).
- **Disclaimer of Warranties**: The original work is provided without warranties of any kind, as described in Section 5 of the CC BY 4.0 legal code (https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules (`Papers/arxiv_2609_00583.lean` and `Papers/arxiv_2609_00583/*.lean`) together with `README.md` constitute an AI-generated mathematical formalization adapted from the source preprint by translating and formalizing its mathematical definitions, statements, and proofs in Lean 4. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This directory contains a complete, `sorry`-free Lean 4 formalization of `arXiv:2609.00583v1` (Sections 1–3) proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), using no auxiliary axioms or open-conjecture hypotheses:

- **Theorem 1**: Construction of an explicit 21-coloring of the Euclidean plane `EuclideanSpace ℝ (Fin 2)` (both as a coloring map to `Fin 21` and as a 21-set partition) admitting no monochromatic (possibly degenerate) parallelogram whose two adjacent side lengths have product `1`, together with the unit-area and arbitrary-positive-area rectangle corollaries measured via two-dimensional Lebesgue measure `MeasureTheory.volume`.
- **Alternating Square-Sum Invariant (Equation (2.1)) and Hexagonal Voronoi Tiling**: The isometric identification `EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] ℂ`, the alternating square sum `z_A^2 - z_B^2 + z_C^2 - z_D^2 = 2 u v`, the triangular lattice `L = ℤ + ℤω` (`ω = exp(π i / 3)`), its genuine metric Voronoi cell `H₀` (proved to be a regular hexagon of inradius `1/2` and circumradius `1/√3`), the half-open Voronoi cell `V` partitioning `ℂ`, and the index-21 sublattice `αL` (`α = 4 + ω`).
- **Lemma 2.1**: Proof that `(5/6) • (αL + 4H₀)` is disjoint from the circle `‖w‖ = 2`, via `Metric.infDist α (4 • H₀) = 5/2` and `Metric.infDist (α * h) (4 • H₀) ≥ 5/2` for every nonzero `h ∈ L`.
- **Proposition 3.1, Remark 1, and Problem 1**: Exact enumeration of the 21 lattice points in `Q = 4H₀ - (1 + ω)/3`, proof that every finite-index sublattice `M ≤ L` of index at most `20` contains a nonzero `m ∈ M` with `Metric.infDist m (4 • H₀) ≤ 4/√3` (establishing `21` as the minimal separating sublattice index), proof that the constructed 21-coloring is Jordan-measurable (`MeasureTheory.volume (frontier (C j)) = 0` for every color class), and bounds `2 ≤ r ≤ 21` on the minimum number of colors `r` needed to avoid monochromatic unit-area rectangles in `ℝ²`.

## Section-to-Module Mapping

| Source section | Lean module | Main results (`namespace Papers.arxiv_2609_00583`) |
|:--- |:--- |:--- |
| Sections 1 & 2 (Equation (2.1)) | `Papers/arxiv_2609_00583/Parallelogram.lean` | `planeLinearIsometryEquiv`, `IsParallelogram`, `IsRectangle`, `volume_parallelogramRegion_plane`, `IsParallelogram.norm_altSqSum_eq_two_iff`, `exists_unit_area_parallelogram_one_lt_mul_dist` |
| Sections 2 & 3 (Triangular lattice & `αL`) | `Papers/arxiv_2609_00583/TriangularLattice.lean` | `sixthRoot`, `triangularCoordEquiv`, `triangularLattice`, `norm_eq_one_or_sqrt_three_le_of_mem_triangularLattice`, `alphaSublattice`, `relIndex_alphaSublattice` |
| Sections 2 & 3 (Hexagonal Voronoi cell `H₀`) | `Papers/arxiv_2609_00583/TriangularVoronoi.lean` | `triangularVoronoiCell`, `mem_triangularVoronoiCell_coord_iff`, `triangularVoronoiCell_subset_closedBall`, `closedBall_subset_triangularVoronoiCell` |
| Section 2 (Half-open cell `V` & tiling) | `Papers/arxiv_2609_00583/VoronoiTiling.lean` | `halfOpenVoronoiCell`, `mem_halfOpenVoronoiCell_coord_iff`, `existsUnique_vadd_halfOpenVoronoiCell`, `existsUnique_scaled_vadd_halfOpenVoronoiCell` |
| Sections 1 & 2 (Lemma 2.1, Theorem 1) | `Papers/arxiv_2609_00583/PlaneColoring.lean` | `disjoint_scaled_alphaSublattice_add_four_voronoi_sphere_two`, `huLiuPlaneColoring`, `exists_twentyOne_coloring_plane_no_unit_product_parallelogram`, `exists_twentyOne_coloring_plane_no_unit_area_rectangle`, `exists_twentyOne_coloring_plane_no_area_rectangle` |
| Section 3 (Remark 1 & Problem 1) | `Papers/arxiv_2609_00583/JordanMeasurability.lean` | `volume_frontier_huLiuColorClass`, `isJordanMeasurableColoring_huLiuPlaneColoring`, `minUnitAreaRectangleFreeColors`, `minUnitAreaRectangleFreeColors_le_twentyOne`, `two_le_minUnitAreaRectangleFreeColors` |
| Section 3 (Proposition 3.1) | `Papers/arxiv_2609_00583/LatticeSharpness.lean` | `card_shiftedHexagonLatticeCoords`, `exists_mem_ne_zero_infDist_four_voronoi_le`, `twentyOne_le_relIndex_of_isSeparatingSublattice`, `isLeast_relIndex_isSeparatingSublattice`, `relIndex_indexNineteenSublattice` |
| Umbrella | `Papers/arxiv_2609_00583.lean` | Re-exports all modules for `arXiv:2609.00583v1` |
