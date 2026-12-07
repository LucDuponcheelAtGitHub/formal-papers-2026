# The Probability That the Incenter of a Triangle Lies in a Random Diameter Disk

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *The Probability That the Incenter of a Triangle Lies in a Random Diameter Disk*
- **Author(s)**: Stanley Rabinowitz
- **Copyright**: Copyright © 2026 Stanley Rabinowitz (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2608.27491 (`arXiv:2608.27491v1`); arXiv math.GM (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This directory contains a complete, `sorry`-free Lean 4 formalization under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) of all sections, definitions, lemmas, propositions, corollaries, and main theorems of `arXiv:2608.27491v1`.

All declarations live in `namespace Papers.arxiv_2608_27491` and are stated directly on canonical `Mathlib`, `TauCeti`, and `PaperLib` types (`Affine.Triangle`, `Simplex.incenter`, `Simplex.inradius`, `Simplex.circumradius`, `Polygon`, `Polygon.IsStrictlyPosConvex`, `Polygon.IsSimple`, `Real.artanh`, `MeasureTheory.volume`).

## Section-to-Module Mapping

| Paper Section | Result | Lean Module & Key Declarations |
|---|---|---|
| Section 2 | Theorem 2.1: Planar directional cone-measure transfer for convex polygons | [`DirectionalConeMeasure.lean`](Papers/arxiv_2608_27491/DirectionalConeMeasure.lean): `dir`, `sideDist`, `edgeArcParam`, `uniformAreaMeasure`, `isProbabilityMeasure_uniformAreaMeasure`, `coneMeasure`, `isProbabilityMeasure_coneMeasure`, `normalizedArclengthMeasure`, `isProbabilityMeasure_normalizedArclengthMeasure`, `map_dir_uniformAreaMeasure_eq_map_dir_coneMeasure` |
| Section 2 | Corollaries 2.2–2.4: Tangential polygons, probabilistic characterization of the incenter, and multi-point i.i.d. directional transfer | [`IncenterCharacterization.lean`](Papers/arxiv_2608_27491/IncenterCharacterization.lean): `coneMeasure_eq_normalizedArclengthMeasure_iff`, `coneMeasure_eq_normalizedArclengthMeasure_iff_tangential`, `eq_incenter_iff_map_dir_eq`, `map_pi_dir_uniformAreaMeasure_eq`, `map_pi_dir_uniformAreaMeasure_eq_normalizedArclengthMeasure` |
| Sections 3–4 | Half-angle cotangent identities, cosine sum identity `cos A + cos B + cos C = 1 + r / R`, Schur's inequality, Euler's inequality, and Gerber's inequality | [`TriangleTrigonometry.lean`](Papers/arxiv_2608_27491/TriangleTrigonometry.lean): `angleA`, `angleB`, `angleC`, `cot_half_angleA_eq`, `cot_half_angleB_eq`, `cot_half_angleC_eq`, `sum_cot_half_eq_semiperimeter_div_inradius`, `prod_cot_half_eq_sum_cot_half`, `pairwise_cot_half_eq`, `sum_cos_angle_eq`, `schur_ineq_three`, `two_mul_inradius_le_circumradius`, `gerber_ineq`, `isEquilateral_iff_angles_eq_pi_div_three` |
| Sections 3–4 | Odd function `Γ(t)`, half-angle rational-logarithmic form `G(x)` (Remark 3.2), equilateral value `Γ(1/2)`, and constant `κ = 10 - 9 log 3` | [`Gamma.lean`](Papers/arxiv_2608_27491/Gamma.lean): `gamma`, `gamma_zero`, `gamma_one`, `gamma_neg_one`, `gamma_neg`, `continuousOn_gamma_Icc`, `contDiffOn_gamma_Ioo`, `hasDerivAt_gamma`, `hasSum_gamma`, `halfAngleGamma`, `gamma_cos_eq_halfAngleGamma`, `gamma_half`, `kappa`, `kappa_pos`, `kappa_lt_one_eighth` |
| Section 3 | Same-side and adjacent-side boundary arclength integrals and local side-pair measures | [`BoundaryIntegrals.lean`](Papers/arxiv_2608_27491/BoundaryIntegrals.lean), [`SidePairIntegrals.lean`](Papers/arxiv_2608_27491/SidePairIntegrals.lean): `volume_real_sameSide_favorable`, `sum_sameSide_favorable`, `two_mul_log_cot_half_sub_two_mul_gamma_cos`, `integral_JC_eq`, `adjacentSide_dot_nonpos_iff_arctan_le`, `volume_real_adjacentSide_favorable`, `sum_adjacentSide_favorable`, `sidePair_measure_eq` |
| Sections 1 & 3 | Thales' theorem, Theorem 3.1, Remark 3.2, and equilateral specialization `1 / 3 + log 3 / 6` | [`SphericalDepth.lean`](Papers/arxiv_2608_27491/SphericalDepth.lean): `mem_closedBall_midpoint_iff_inner_nonpos`, `mem_ball_midpoint_iff_inner_neg`, `sphericalDepth`, `sphericalDepth_eq_measure_ball`, `sphericalDepth_eq`, `sphericalDepth_eq_halfAngleGamma`, `sphericalDepth_eq_of_isEquilateral` |
| Appendix A | Lemmas A.1–A.3: Padé and truncated-series `artanh` bounds, `H⁽⁴⁾(u) < 0`, and `H(u) ≥ 0` | [`ArtanhBounds.lean`](Papers/arxiv_2608_27491/ArtanhBounds.lean): `artanh_gt_pade`, `artanh_gt_trunc7`, `artanh_lt_trunc7`, `auxH`, `iteratedDeriv_four_auxH_neg`, `auxH_nonneg`, `auxH_eq_zero_iff` |
| Section 4 | Lemma 4.1: Fourth-derivative Rolle interpolation bound | [`RolleFourth.lean`](Papers/arxiv_2608_27491/RolleFourth.lean): `rolle_fourth_deriv_bound`, `rolle_fourth_deriv_nonneg`, `rolle_fourth_deriv_eq_zero_iff` |
| Section 4 | Proposition 4.2 & Lemmas 4.3–4.4: Midpoint inequality, superadditivity of `f(θ)`, and triangle inequality for `Γ(cos θ)` | [`GammaSuperadditivity.lean`](Papers/arxiv_2608_27491/GammaSuperadditivity.lean): `angleExcess`, `angleExcess_two_mul_ge`, `angleExcess_two_mul_eq_iff`, `iteratedDeriv_four_angleExcess_pos`, `strictAntiOn_iteratedDeriv_four_angleExcess`, `angleExcess_add_ge`, `angleExcess_add_eq_iff`, `sum_gamma_cos_ge_of_angle_sum`, `sum_gamma_cos_eq_iff_of_angle_sum` |
| Section 4 | Theorem 4.6: Sharp upper bound `1 / 3 + log 3 / 6` with unique equilateral equality characterization and non-vacuity witnesses | [`MaxSphericalDepth.lean`](Papers/arxiv_2608_27491/MaxSphericalDepth.lean): `sphericalDepth_le`, `sphericalDepth_eq_iff_isEquilateral`, `equilateralTriangle_nonvacuous`, `scaleneTriangle_nonvacuous` |

## Formalization Notes

- `dir O X` is totalized to `0` at `X = O`, `gamma` takes its continuous values `0` at `0` and `±1` at `±1`, and `halfAngleGamma 1 = 0`. Since singleton sets have measure zero under the uniform area and normalized arclength measures, totalization does not affect any distributional equality.
- `rolle_fourth_deriv_bound` in [`RolleFourth.lean`](Papers/arxiv_2608_27491/RolleFourth.lean) strictly generalizes Lemma 4.1 by deriving the parabolic lower bound without requiring `0 ≤ φ ((α + β) / 2)`; nonnegativity (`rolle_fourth_deriv_nonneg`) and unique-zero characterization (`rolle_fourth_deriv_eq_zero_iff`) are proved as companion theorems.
- All geometric results (`map_dir_uniformAreaMeasure_eq_map_dir_coneMeasure`, `eq_incenter_iff_map_dir_eq`, `sphericalDepth_eq`, `sphericalDepth_le`, `sphericalDepth_eq_iff_isEquilateral`) are formulated over an arbitrary 2-dimensional real inner product space `E`, with explicit equilateral and scalene witnesses constructed in `EuclideanSpace ℝ (Fin 2)`.
