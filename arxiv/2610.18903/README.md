# The Diagonal of a Regular Pentagon

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Dan McQuillan's geometric proof (*"The Diagonal of a Regular Pentagon"*, `arXiv:2610.18903v1`) that the diagonal of a unit regular pentagon has length equal to the golden ratio $\varphi = \frac{1 + \sqrt{5}}{2}$, and that the diagonal-to-side ratio of any regular pentagon equals $\varphi$.

## Formalization Notes

**Source**: Dan McQuillan, *The Diagonal of a Regular Pentagon*, `arXiv:2610.18903v1` (https://arxiv.org/abs/2610.18903).

None.

## Source & Attribution

- **Title**: *The Diagonal of a Regular Pentagon*
- **Author(s)**: Dan McQuillan
- **Copyright**: Copyright © 2026 Dan McQuillan (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2610.18903 (`arXiv:2610.18903v1`); arXiv math.HO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

All statements and proofs in `arXiv:2610.18903v1` (both the main text and the geometric constructions and angle/length annotations of Figure 1) are formalized unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) and zero `sorry`s.

Rather than restricting to a fixed coordinate placement, the main results are proved in coordinate-free Euclidean affine geometry over an arbitrary oriented two-dimensional real inner product space and normed affine torsor `(E, P, o)`, alongside direct specializations to `EuclideanSpace ℝ (Fin 2)` and the complex plane `ℂ`.

## Module Structure & Main Declarations

| Module | Summary | Key Declarations |
|:--- |:--- |:--- |
| [Papers/arxiv-2610.18903.lean](Papers/arxiv_2610_18903/) | Top-level paper umbrella module | Publicly exports both submodules |
| [PentagonAnglesAndRatios.lean](Papers/arxiv_2610_18903/PentagonAnglesAndRatios.lean) | Regular pentagon angles, trisection, and diagonal-to-side scaling | `dotAngle`, `pentagonDiag`, `IsPentagonDiagIndex`, `IsUnitRegularPentagon`, `regular_pentagon_interior_angle`, `regular_pentagon_vertex_angle_trisection`, `regular_pentagon_outer_triangle_angles`, `regular_pentagon_central_triangle_angles`, `unit_regular_pentagon_diag_unique`, `regular_pentagon_diag_eq_unit_diag_mul_side`, `regular_pentagon_diag_div_side_eq_unit_diag`, `complex_posRegular_pentagon_interiorAngle` |
| [StackedPentagonsProof.lean](Papers/arxiv_2610_18903/StackedPentagonsProof.lean) | Stacked-pentagons construction, diagram verification, and golden ratio theorems | `pentagonFromEdge`, `upperStackedPentagon`, `StackedPentagons`, `stackPentagons`, `StackedPentagons.apex_sbtw_diagonal`, `StackedPentagons.blue_triangle_angles`, `StackedPentagons.blue_triangle_right_side`, `StackedPentagons.diagonal_sq_eq_add_one`, `pos_sq_eq_add_one_iff_eq_goldenRatio`, `StackedPentagons.diagonal_eq_goldenRatio`, `canonicalUnitPentagon`, `canonicalStackedPentagons`, `unit_regular_pentagon_diagonal_eq_goldenRatio`, `unit_regular_pentagon_dist_eq_goldenRatio`, `regular_pentagon_diagonal_eq_goldenRatio_mul_side`, `regular_pentagon_diagonal_div_side_eq_goldenRatio`, `euclideanSpace_unit_regular_pentagon_diagonal_eq_goldenRatio` |

## Mathematical Outline & Source Correspondence

1. **Angles and Ratios in a Regular Pentagon (Paragraphs 1–2 & Figure 1, left)**:
   - Each elementary angle dot in the paper's diagrams is `dotAngle = π / 5` (`36°`), verified in `dotAngle_eq_thirtySix_deg`.
   - Every interior angle of a nondegenerate regular pentagon equals `3 * dotAngle` (`3π / 5`, `regular_pentagon_interior_angle` and `complex_posRegular_pentagon_interiorAngle`), and the two diagonals from any vertex trisect the interior angle into three `dotAngle` sectors (`regular_pentagon_vertex_angle_trisection`).
   - The outer isosceles triangle formed by two adjacent sides and a diagonal has angles `(3 * dotAngle, dotAngle, dotAngle)` (`regular_pentagon_outer_triangle_angles`), and the central isosceles triangle formed by two diagonals and the opposite side has angles `(dotAngle, 2 * dotAngle, 2 * dotAngle)` (`regular_pentagon_central_triangle_angles`).
   - Every regular pentagon has equal edge lengths (`edgeLength_eq_of_isRegular`) and equal diagonal lengths (`pentagonDiag_eq_of_isRegular`), with `pentagonDiag poly i = (2 * Real.cos (Real.pi / 5)) * poly.edgeLength j` (`pentagonDiag_eq_two_mul_cos_mul_edgeLength`). In particular, all unit regular pentagons across arbitrary oriented two-dimensional Euclidean planes share the same diagonal length `x > 1` (`one_lt_pentagonDiag_of_unit`, `unit_regular_pentagon_diag_unique`), and every regular pentagon satisfies `diagonal = x * side` (`regular_pentagon_diag_eq_unit_diag_mul_side`).

2. **Stacked Pentagons Proof (Paragraphs 2–3 & Figure 1, right)**:
   - Given a positively oriented unit regular pentagon `lower`, `stackPentagons` constructs an upper positively oriented regular pentagon `upper` (`upperStackedPentagon`) built on the diagonal `(lower 1, lower 4)` as its edge `(upper 2, upper 3)`.
   - Consequently, `upper` has edge length `x` (`StackedPentagons.upper_edgeLength`) and diagonal length `x ^ 2` (`StackedPentagons.upper_diagLength`), including both the top horizontal diagonal `(upper 1, upper 4)` (`StackedPentagons.upper_horizontal_diag`) and the slanted diagonal `(upper 1, upper 3)` (`StackedPentagons.upper_slanted_diag`).
   - The top vertex `lower 0` of `lower` lies strictly between `upper 1` and `upper 3 = lower 4` along the slanted diagonal (`StackedPentagons.apex_sbtw_diagonal`, `StackedPentagons.slanted_diagonal_split`).
   - The blue triangle `(upper 1, upper 2, lower 0)` has angles `(dotAngle, 2 * dotAngle, 2 * dotAngle)` (`StackedPentagons.blue_triangle_angles`) and is therefore isosceles with sides `(x, x, 1)` (`StackedPentagons.blue_triangle_left_side`, `StackedPentagons.blue_triangle_right_side`, `StackedPentagons.blue_triangle_top_side`).
   - Splitting the slanted diagonal of length `x ^ 2` at `lower 0` gives `x ^ 2 = x + 1` (`StackedPentagons.diagonal_sq_eq_add_one`), and `pos_sq_eq_add_one_iff_eq_goldenRatio` concludes `x = Real.goldenRatio` (`StackedPentagons.diagonal_eq_goldenRatio`, `unit_regular_pentagon_diagonal_eq_goldenRatio`, `regular_pentagon_diagonal_eq_goldenRatio_mul_side`, `regular_pentagon_diagonal_div_side_eq_goldenRatio`).
