# Formalization of *Apollonius problem in terms of oriented circles* (`arXiv:2601.05795v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Overview

This directory formalizes Alexey Kurnosenko's paper *"Apollonius problem in terms of oriented circles"* (`ApolRE.tex`, `arXiv:2601.05795v1`) in Lean 4 on top of `Mathlib` and the canonical `PaperLib.Geometry.Euclidean.OrientedCircle` library (`OrientedCircle`, `CurvatureElement`, `inversiveInvariant`, `invertIn`, `radicalAxis`, `linComb`, and `rigidMotion`).

**Scope and axiom status.** Every compiled mathematical theorem, proposition, lemma, and corollary of the English text (`\ENGtrue`, excluding uncompiled `\ifRUS`, `\Skip{...}`, and `%`-commented draft lines) is completely proved under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero external axioms or `megatheorem`s.

## Formalization Notes

This note documents six discrepancies found in the compiled English text (`\ENGtrue`, excluding uncompiled `\ifRUS`, `\Skip{...}`, and `%`-commented draft blocks) of Alexey Kurnosenko, *"Apollonius problem in terms of oriented circles"*, `ApolRE.tex` (`arXiv:2601.05795v1`). Each item below has a verified counterexample and corrected identity formalized under standard Lean axioms in [`ErrataExamples.lean`](Papers/arxiv_2601_05795/ErrataExamples.lean) (and in the relevant domain modules).

### 1. Radical Center from Two Radical Axes When One Given Element Is a Straight Line

- **Source location**: `ApolRE.tex:1121–1123` (`arXiv:2601.05795v1`), *The suitable one defines the radical center as the intersection point of any two radical axes*.
- **Note**: When `C₂` is a straight line (`a₂ = 0`) and `C₁, C₃` are proper circles (`a₁ ≠ 0`, `a₃ ≠ 0`) with `Δ₄ ≠ 0`, the radical axis equation `aᵢ Cⱼ.eval p = aⱼ Cᵢ.eval p` reduces for both `(C₁, C₂)` and `(C₂, C₃)` to `C₂.eval p = 0`, so both radical axes coincide as point sets with the line `C₂` itself and fail to determine a unique point.
- **Correction**: Intersecting all three pairwise radical axes (`eq_radicalCenter_of_mem_three_radicalAxes`), or two radical axes whose shared circle has nonzero curvature `C₂.a ≠ 0` (`eq_radicalCenter_of_mem_two_radicalAxes`), uniquely determines `radicalCenter C₁ C₂ C₃`.
- **Lean witness**: [`errata_radicalCenter_two_axes_line`](Papers/arxiv_2601_05795/ErrataExamples.lean) (`C₁ = unitCircle`, `C₂ = xAxis`, `C₃ = (1, -1, 0, 0)` has `Δ₄ = -1 ≠ 0`, `radAxisNormSq = 1 > 0` for all three pairs, both radical axes equal to `xAxis`, and `0 ≠ radicalCenter C₁ C₂ C₃ = (1/2, 0)`).

### 2. Factor `1/4` vs `1/8` in the Triangle Area Formula

- **Source location**: `ApolRE.tex:1394` (`arXiv:2601.05795v1`).
- **Note**: The area of the triangle bounded by three pairwise non-parallel, non-concurrent lines is printed as `S = Δ₁² / (4 |sin Ψ₁ sin Ψ₂ sin Ψ₃|)`. Because the determinant of two triangle edge vectors gives twice the signed triangle area (parallelogram area), the denominator factor should be `8`, not `4`.
- **Correction**: `S = Δ₁² / (8 |sin Ψ₁ sin Ψ₂ sin Ψ₃|)` (`threeLines_triangle_area_ofLinePointAngle` in [`ThreeLinesAndRadicalCenter.lean`](Papers/arxiv_2601_05795/ThreeLinesAndRadicalCenter.lean)).
- **Lean witness**: [`errata_threeLines_triangle_area_factor`](Papers/arxiv_2601_05795/ErrataExamples.lean) and [`threeLines_triangle_area_errata_witness`](Papers/arxiv_2601_05795/ThreeLinesAndRadicalCenter.lean) on the `3-4-5` right triangle bounded by `y = 0`, `x = 0`, and `3x + 4y = 6`, where `S = 3/2` while the denominator `4` gives `3 ≠ 3/2`.

### 3. Chord Distance `2 F` vs `4 F` in the Elliptic Isogonal Pencil

- **Source location**: `ApolRE.tex:2047–2052` (`arXiv:2601.05795v1`).
- **Note**: Defining `F² = (U - 4 Q₁ Q₂ Q₃) / (4 G)`, the paper writes that *"the distance between them [the two common points of the elliptic pencil] is `2 F`"*. However, for any circle `C₀` in the pencil (`C₀.a ≠ 0`), `R₀² - d₀² = (U - 4 Q₁ Q₂ Q₃) / G = 4 F²` (`isogonal_radiusSq_sub_distSq_similarityAxis`), so the half-chord is `2 F` and the full distance between the two common points is `2 · (2 F) = 4 F`. (The sign classification into elliptic/parabolic/hyperbolic pencils is unaffected.)
- **Correction**: `dist p₁ p₂ = 4 F`, i.e. `dist p₁ p₂ ^ 2 = 4 (U - 4 Q₁ Q₂ Q₃) / G` (`isogonal_elliptic_common_points` in [`IsogonalApollonius.lean`](Papers/arxiv_2601_05795/IsogonalApollonius.lean)).
- **Lean witness**: [`errata_isogonal_elliptic_chord_distance`](Papers/arxiv_2601_05795/ErrataExamples.lean) (`C₁ = unitCircle`, `C₂ = (2, -1, 0, 0)`, `C₃ = (1, 0, -2, 3)` gives `U = 1`, `G = 1`, `Q₁ = 0`, `F = 1/2`, and `dist p₁ p₂ = 2 = 4 F ≠ 2 F = 1`).

### 4. Swapped Angles `τ₃ ± α` in Appendix Intersecting-Lines `Q₂, Q₃`

- **Source location**: `ApolRE.tex:2422–2423` (`arXiv:2601.05795v1`), proof of Statement 1.
- **Note**: With `C₁ = {0, 0, -α, 0}`, `C₂ = {0, 0, α, 0}`, and `C₃ = {-l₃ sin τ₃, l₃ cos τ₃, τ₃, k₃}`, the paper writes `2 Q₂ = 1 - (1 + k₃ l₃) cos(τ₃ + α)` and `2 Q₃ = 1 - (1 + k₃ l₃) cos(τ₃ - α)`. Under the cyclic convention `Q₂ = Q(C₂, C₃)`, `Q₃ = Q(C₃, C₁)` (`ApolRE.tex:1004`), the signs of `α` are swapped. (Because `tripleU` is symmetric in `Q₂` and `Q₃`, the resulting formula for `U` is unaffected.)
- **Correction**: `2 Q₂ = 1 - (1 + k₃ l₃) cos(τ₃ - α)` and `2 Q₃ = 1 - (1 + k₃ l₃) cos(τ₃ + α)` (`intersectingLines_two_mul_inversiveInvariant_snd`, `_thd` in [`AppendixClassification.lean`](Papers/arxiv_2601_05795/AppendixClassification.lean)).
- **Lean witness**: [`errata_appendix_intersecting_angle_swap`](Papers/arxiv_2601_05795/ErrataExamples.lean) at `α = π/4`, `τ₃ = π/4`, `l₃ = 1`, `k₃ = 1`, giving `2 Q₂ = -1 ≠ 1` and `2 Q₃ = 1 ≠ -1`.

### 5. Missing Divisor `4` in Appendix Parallel-Lines `U` Formula

- **Source location**: `ApolRE.tex:2483, 2487` (`arXiv:2601.05795v1`), proof of Statement 1.
- **Note**: For two parallel (`τ₂ = τ₁`) or counter-parallel (`τ₂ = τ₁ + π`) lines paired with a third circle of curvature `k₃`, the paper writes `U = k₃² (l₁ ± l₂)²`. In fact `4 U = Δ₂² + Δ₃² = k₃² (l₁ ± l₂)²`, so `U` has an extra factor `1/4`. (The vanishing locus `k₃ = 0` or `l₁ = ±l₂` is unaffected.)
- **Correction**: `U = k₃² (l₁ - l₂)² / 4` when `τ₂ = τ₁` (`parallelLines_tripleU_of_eq`) and `U = k₃² (l₁ + l₂)² / 4` when `τ₂ = τ₁ + π` (`parallelLines_tripleU_of_add_pi` in [`AppendixClassification.lean`](Papers/arxiv_2601_05795/AppendixClassification.lean)).
- **Lean witness**: [`errata_appendix_parallel_lines_tripleU_div_four`](Papers/arxiv_2601_05795/ErrataExamples.lean) (`τ₁ = 0`, `l₁ = 0`, `l₂ = 1`, `k₃ = 1`), giving `U = 1/4 ≠ 1`.

### 6. Negated Signs in Useful Formula 1 for Common Tangent Angle

- **Source location**: `ApolRE.tex:2773–2774` (`arXiv:2601.05795v1`), Useful Formula 1.
- **Note**: Solving for the common linear element `{x, y, τ}` of two tangent oriented circles `C₁, C₂` (`a₁ ≠ a₂`), the paper writes `cos τ = (a₂ c₁ - a₁ c₂) / (a₂ - a₁)` and `sin τ = (a₁ b₂ - a₂ b₁) / (a₂ - a₁)`. Under the paper's normalization `bᵢ = -aᵢ x + sin τ`, `cᵢ = -aᵢ y - cos τ` (`ApolRE.tex:760–762`), both expressions carry the opposite sign, shifting `τ` by `π` and reversing the common directed tangent line (which yields `-C₁, -C₂` if paired with `-a₁, -a₂`, and wrong centers if paired with `+a₁, +a₂`).
- **Correction**: `cos τ = (a₁ c₂ - a₂ c₁) / (a₂ - a₁)` and `sin τ = (a₂ b₁ - a₁ b₂) / (a₂ - a₁)` (`commonTangentCos`, `commonTangentSin`, `toOrientedCircle_commonTangentPoint` in [`SpecialCoordinatesAndTwoCircleLocus.lean`](Papers/arxiv_2601_05795/SpecialCoordinatesAndTwoCircleLocus.lean)).
- **Lean witness**: [`errata_useful_formula1_tangent_angle_sign`](Papers/arxiv_2601_05795/ErrataExamples.lean) (`C₁ = unitCircle`, `C₂ = (2, -1, 0, 0)` tangent at `(1, 0)`), where the printed angle `τ = -π/2` reverses the common tangent line and gives `(CurvatureElement.mk (1, 0) (-π/2) 1).toOrientedCircle = (1, -2, 0, 3) ≠ C₁`, whereas `τ = π/2` reconstructs both `C₁` and `C₂`.

### Minor Boundary Qualification

- In `ApolRE.tex:2976–2977`, the degenerate center locus at `a₂ = a₁` is written `(2 a₁ X - a₁ x₂ + 1)² = 0`. Eliminating `a₀` from the tangency equations yields `(a₁ x₂ - 1)² (2 a₁ X - a₁ x₂ + 1)² = 0` (`twoCircle_center_eq_curvatures_mul` in [`SpecialCoordinatesAndTwoCircleLocus.lean`](Papers/arxiv_2601_05795/SpecialCoordinatesAndTwoCircleLocus.lean)), which reduces to `(2 a₁ X - a₁ x₂ + 1)² = 0` whenever the two equal-curvature circles are distinct (`specCircle1 a₁ ≠ specCircle2 a₁ x₂`, equivalently `a₁ x₂ - 1 ≠ 0`, `twoCircle_center_of_eq_curvatures`).

## Source & Attribution

- **Title**: *Apollonius problem in terms of oriented circles*
- **Author(s)**: Alexey Kurnosenko
- **Copyright**: Copyright © 2026 Alexey Kurnosenko (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2601.05795 (`arXiv:2601.05795v1`); arXiv math.DG (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Structure

All paper declarations reside inside `namespace Papers.arxiv_2601_05795`:

1. [`Papers/arxiv_2601_05795.lean`](Papers/arxiv_2601_05795/): Root module re-exporting all eight paper modules.
2. [`Defs.lean`](Papers/arxiv_2601_05795/Defs.lean): Oriented tangency (`IsTangent`, `IsCounterTangent`) and point-tangent characterizations; 3×3 determinants (`delta1`, `delta2`, `delta3`, `delta4`, `deltaBC`, `deltaAB`, `deltaBD`, `deltaAC`, `deltaCD`); triple invariants (`tripleU`, `tripleV`, `tripleVb`, `tripleVc`, `tripleVd`, `tripleW`, `tripleG`, `triplePPerp`, `isoWPrime`, `isoDisc`); radical center, similarity centers, and similarity axis; fundamental algebraic and Minkowski identities (`4 U = Δ₂² + Δ₃² - Δ₁ Δ₄`, `V² - U W = Δ₄² Q₁ Q₂ Q₃`, Cramer relations, `4 P_⊥ = Δ₄²`); reversal/inversion/rigid-motion invariances; and linear-dependence lemmas.
3. [`ThreeLinesAndRadicalCenter.lean`](Papers/arxiv_2601_05795/ThreeLinesAndRadicalCenter.lean): Radical-axis membership and equal sphere powers for the radical center (`Δ₄ ≠ 0`), uniqueness from pairwise radical axes (including the straight-line nuance), closed-form solution and full existence/uniqueness classification for three oriented lines (`Δ₁ ≠ 0 ∧ Δ_{bc} ≠ 0`), concurrency characterization `Δ₁ = 0`, triangle area formula, and the four classical unoriented tangent circles (incircle and three excircles).
4. [`ApolloniusGeneral.lean`](Papers/arxiv_2601_05795/ApolloniusGeneral.lean): Linear tangency system `sys3`, Cramer relations, unconditional curvature quadratic `U a₀² - 2 V a₀ + W = 0` via the 5×5 Minkowski Gram determinant, general `U ≠ 0` solver (`apolloniusGeneralSolution`, valid across the removable `Δ₄ = 0` singularity) with `(0, 1, 2)` solution-count classification, 8-configuration reversal duality, and classical signed-radius `PM` elimination.
5. [`ApolloniusDegenerateAndDescartes.lean`](Papers/arxiv_2601_05795/ApolloniusDegenerateAndDescartes.lean): Complete degenerate `U = 0` classification (`OnePT`, coinciding/reversed circles, concentric circles and hyperbolic pencils, parallel/counter-parallel lines and parabolic pencils, concurrent lines and elliptic pencils), point-circle specialization, and Descartes' three-circles theorem.
6. [`IsogonalApollonius.lean`](Papers/arxiv_2601_05795/IsogonalApollonius.lean): Isogonal tangency `IsIsogonal` (real and imaginary angles), similarity centers and axis, general `U ≠ 0` solver (`isoGeneralSolution`), Yaglom's Theorem XVI and elliptic/parabolic/hyperbolic pencil classification via `U - 4 Q₁ Q₂ Q₃` and `G`, `U = 0` isogonal cases (`OnePT` hyperbolic angle relation `(c₁/c₂ + c₂/c₁)/2`, orthogonal pencil, `V = 0` family), three-lines concentric family, and full `G = 0` classification.
7. [`AppendixClassification.lean`](Papers/arxiv_2601_05795/AppendixClassification.lean): Full characterization `U = 0 ↔ AreInvertibleToLines ∨ AreInvertibleToConcentric ∨ HasCoincidentPair` with Poncelet limiting-point inversion and explicit canonical-form `U` formulas, sharp bound `U ≥ -1/4` with pairwise-orthogonal equality characterization and non-realizability for `U < -1/4`, common-perpendicular characterization `P_⊥ = 0` (`delta4_eq_zero_iff`) with Heron and mixed-circle/line `P_⊥` formulas.
8. [`SpecialCoordinatesAndTwoCircleLocus.lean`](Papers/arxiv_2601_05795/SpecialCoordinatesAndTwoCircleLocus.lean): Common curvature element of two tangent circles, coordinate formulas for circle inversion, special Euclidean coordinate rigid motion along the common perpendicular, conic center locus and degenerate line-pair specializations, polar parametrization `twoCircleLocus`, tangent-pair families, and inverse coordinate transformation.
9. [`ErrataExamples.lean`](Papers/arxiv_2601_05795/ErrataExamples.lean): Concrete compiling counterexamples on canonical `OrientedCircle` and `CurvatureElement` inhabitants verifying the six compiled-source discrepancies listed in [Formalization Notes](#formalization-notes).

## Source Correspondence

| Compiled Source Section (`ApolRE.tex`, `arXiv:2601.05795v1`) | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Oriented circles, `Q`, tangency, reversal, inversion | `Defs.lean`, `SpecialCoordinatesAndTwoCircleLocus.lean` | `IsTangent`, `IsCounterTangent`, `invertIn_coeffs` |
| Radical axis & radical center (Eq. (11), L1099–1128) | `Defs.lean`, `ThreeLinesAndRadicalCenter.lean` | `radicalCenter`, `radicalCenter_power_eq`, `eq_radicalCenter_of_mem_three_radicalAxes` |
| Matrices, determinants `Δ_*`, `U, V, W`, identities | `Defs.lean` | `four_mul_tripleU_eq_deltas`, `tripleV_sq_sub_tripleU_mul_tripleW`, `tripleBV_*` |
| Three straight lines (Eqs. (13)–(14), area) | `ThreeLinesAndRadicalCenter.lean` | `threeLinesSolution`, `existsUnique_threeLines_iff`, `threeLines_triangle_area_ofLinePointAngle`, `threeLines_nonoriented_four_solutions` |
| General `U ≠ 0`, 8 configs, `PM` elimination | `ApolloniusGeneral.lean` | `eqUVW_of_sys3`, `apollonius_general_iff`, `apollonius_eight_configurations`, `pm_system_elimination` |
| Degenerate `U = 0`, `OnePT`, point circle & Descartes | `ApolloniusDegenerateAndDescartes.lean` | `onePt_apollonius_iff`, `apollonius_invertIn_equally_directed_lines`, `pointCircle_apollonius_iff`, `descartes_three_circles`, `descartes_reversed_double_solution` |
| Isogonal problem, Yaglom XVI, pencils, `G = 0` | `IsogonalApollonius.lean` | `isoMain_of_sys3Iso`, `isoGeneral_iff`, `isogonal_radicalAxis_eq_similarityAxis`, `isogonal_elliptic_common_points`, `isoOnePt_inversiveInvariant`, `tripleG_eq_zero_distinct_a` |
| Appendix Statement 1 (`U = 0`), Note (`U ≥ -1/4`) | `AppendixClassification.lean` | `tripleU_eq_zero_iff`, `exists_inversion_concentric_of_disjoint`, `neg_one_fourth_le_tripleU`, `tripleU_eq_neg_one_fourth_iff` |
| Appendix Statement 2 (`P_⊥ = 0`), Corollary (`Δ₄ = 0`) | `AppendixClassification.lean` | `triplePPerp_eq_heron`, `triplePPerp_eq_zero_iff_commonPerp`, `delta4_eq_zero_iff` |
| Useful Formulas 1–3 & Two-circle locus (Appendix locus equation) | `SpecialCoordinatesAndTwoCircleLocus.lean` | `toOrientedCircle_commonTangentPoint`, `specRigidMotion_initCircle1`, `twoCircle_center_conic_eq`, `isTangent_twoCircleLocus`, `isTangent_returnSpecCoor_iff` |
| Formalization notes witnesses | `ErrataExamples.lean`, `## Formalization Notes` | `errata_radicalCenter_two_axes_line`, `errata_threeLines_triangle_area_factor`, `errata_isogonal_elliptic_chord_distance`, `errata_appendix_intersecting_angle_swap`, `errata_appendix_parallel_lines_tripleU_div_four`, `errata_useful_formula1_tangent_angle_sign` |
