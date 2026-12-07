# On Ulam's Segment Motion Problem (`arxiv-2606.23268`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Dragomir Grozev and Nikolai Nikolov, *"On Ulam's Segment Motion Problem"* (`arXiv:2606.23268`).

Every compiled definition, lemma, theorem, and mathematical remark in `On_Ulam_s_segment_motion_problem.tex` is formalized and proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and no additional axioms.

## Source & Attribution

- **Title**: *On Ulam's Segment Motion Problem*
- **Author(s)**: Dragomir Grozev, Nikolai Nikolov
- **Copyright**: Copyright © 2026 Dragomir Grozev, Nikolai Nikolov (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2606.23268 (`arXiv:2606.23268v1`); arXiv math.MG
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` file are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Map

All declarations live in `namespace Papers.arxiv_2606_23268` and are re-exported from `Papers/arxiv_2606_23268.lean`.

| Module | Source Coverage | Key Public Declarations |
| --- | --- | --- |
| `Papers/arxiv_2606_23268/Defs.lean` | Section 1 (`L106-151`), Section 3 (`L269-274`), Section 4 (`L389-426, 613-623`) | `IsUnitSegment`, `trajectoryLength`, `SegmentMotion`, `SegmentMotion.dirVec`, `SegmentMotion.totalLength`, `SegmentMotion.displacement_le_totalLength`, `SegmentMotion.angle_le_totalLength`, `IsExtremalAngularMotion`, `lineDist`, `exists_unit_normal_lineDist`, `coplanar_of_lineDist_eq_zero`, `minPathLength`, `planarMinLength`, `sphericalHeightBound`, `sharperLowerBound`, `angularHeightLowerBound` |
| `Papers/arxiv_2606_23268/SlidingEquality.lean` | Section 1 (`L128-145`) & Section 2 (`L205-261`): Theorem 1 | `exists_motion_totalLength_eq_displacement_iff`, `trajectoryLength_eq_zero_imp_const`, `trajectoryLength_eq_norm_sub_imp_monotone_line` |
| `Papers/arxiv_2606_23268/MinPathLemma.lean` | Section 4 (`L590, 596-692, 718, 732-747`): Lemma 5, 2D Minkowski integral inequality, spherical height bound | `sqrt_sq_integral_add_sq_integral_le`, `minPathLength_le_trajectoryLength`, `exists_curve_trajectoryLength_eq_minPathLength`, `isLeast_trajectoryLength_outside_ball`, `minPathLength_sqrt_one_sub_sq`, `spherical_height_angle_sum_ge`, `sphericalHeightBound_le_integral_norm_deriv` |
| `Papers/arxiv_2606_23268/BoundComparison.lean` | Section 4 (`L413-577`), Remarks (`L177-180, 767-770`): $G(\theta, h) \le F(\theta, h)$ and properties of $G$ and $F$ | `angularHeightLowerBound_le_sharperLowerBound`, `angularHeightLowerBound_zero_left`, `angularHeightLowerBound_zero_right`, `angularHeightLowerBound_pi_left`, `strictMonoOn_angularHeightLowerBound_right`, `strictMonoOn_angularHeightLowerBound_left`, `not_monotoneOn_angularHeightLowerBound_left`, `not_antitoneOn_angularHeightLowerBound_left`, `exists_minimizer_sharperLowerBound`, `sharperLowerBound_zero_right`, `sharperLowerBound_zero_left`, `sharperLowerBound_pi_left`, `monotoneOn_sharperLowerBound_right`, `strictMonoOn_sharperLowerBound_right`, `strictMonoOn_sharperLowerBound_left`, `monotoneOn_sharperLowerBound_left` |
| `Papers/arxiv_2606_23268/AngularEquality.lean` | Section 1 (`L177-194`) & Section 3 (`L263-372`): Theorem 3 and rotation/sharpness remarks | `exists_extremalAngularMotion_iff`, `extremalAngularMotion_is_planar`, `extremalAngularMotion_imp_bounds`, `planarRotationMotion`, `planarRotationMotion_totalLength`, `single_rotation_extremal_iff`, `exists_two_rotation_extremalAngularMotion`, `angularHeightLowerBound_pi_sharp_iff` |
| `Papers/arxiv_2606_23268/SharperEstimate.lean` | Section 4 (`L377-408, 578-765`) & Section 1 (`L157-177`): Theorem 4, Theorem 2, coplanarity and sharpness remarks | `sharperLowerBound_le_totalLength`, `angularHeightLowerBound_le_totalLength`, `coplanar_of_isExtremalAngularMotion`, `angularHeightLowerBound_zero_right_sharp`, `angularHeightLowerBound_zero_left_sharp` |

## Scope & Modeling Notes

- Continuous rigid motions of finite total length are represented on `EuclideanSpace ℝ (Fin d)` as Lipschitz-reparametrized endpoint trajectory pairs `SegmentMotion A₀ B₀ A₁ B₁` (matching Section 1, `L117-118`), with trajectory length given by total variation `(eVariationOn X (Icc 0 1)).toReal` and identified with `∫ t in (0 : ℝ)..1, ‖deriv X t‖` via absolute continuity (`TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun`).
- Since the angle between two unit directions is symmetric in sign (`|θ| = InnerProductGeometry.angle (B₀ - A₀) (B₁ - A₁) ∈ [0, π]`), the theorems are stated using `InnerProductGeometry.angle`, matching the paper's $|\theta| \in [0, \pi]$.

## Formalization Notes

None.
