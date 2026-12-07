# Three-Dimensional Affine Spatial Logics (`arXiv:2603.16308`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Adam Trybus, *"Three-Dimensional Affine Spatial Logics"*
(`arXiv:2603.16308`), proving every compiled definition, proposition, corollary, and theorem of
the paper unconditionally under standard Lean axioms.

## Source & Attribution

- **Title**: *Three-Dimensional Affine Spatial Logics*
- **Author(s)**: Adam Trybus
- **Copyright**: Copyright © 2026 Adam Trybus (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2603.16308 (`arXiv:2603.16308v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Structure

All public declarations live inside `namespace Papers.arxiv_2603_16308` and are re-exported by
`Papers/arxiv_2603_16308.lean`:

- `Papers/arxiv_2603_16308/RegularOpen.lean` — Regular open sets (`IsRegularOpen`, `RegularOpen X`),
  their Boolean algebra structure `RO(X)`, order isomorphism to Mathlib's `Heyting.Regular (Opens X)`,
  and homeomorphism transport.
- `Papers/arxiv_2603_16308/RationalPolytope.lean` — Rational open half-spaces, the Boolean
  subalgebra `ROQ n` (`ROQ(ℝⁿ)`), finite Boolean-term representation (`BoolTerm`), and finite
  hyperplane covering of frontiers.
- `Papers/arxiv_2603_16308/Language.lean` — First-order spatial language `L_{conv, ≤}`
  (`spatialLang`) over `Mathlib.ModelTheory`, definability of Boolean operations
  (`boolean_ops_definable`), and the compositional `SpatialDef` framework.
- `Papers/arxiv_2603_16308/AffineAction.lean` — Invertible affine transformations
  (`affineEquiv_iff_matrix_add`), affine equivalence of regions and tuples (`AffineEquivalent`,
  `AffineEquivalentTuple`), and rational affine automorphisms (`RatAffineEquiv n`).
- `Papers/arxiv_2603_16308/HellyTheory.lean` — Helly's theorem in `ℝⁿ` (`helly_theorem_euclid`),
  the Helly theory `Φ_d` (`hellyTheory`), and non-elementary-equivalence `Th(Mⁿ) ≠ Th(M^{n+1})`
  (`completeTheory_ne_succ`, `completeTheory_ne_of_ne`).
- `Papers/arxiv_2603_16308/HalfSpace.lean` — Geometric Hahn–Banach characterization of rational open
  half-spaces (`isRationalHalfSpace_iff_convex_compl`), parallel/intersecting half-spaces,
  `n`-corners (`isNCorner_iff_det_ne_zero`), and quantifier-free point incidence
  (`PointInHalfSpace`, `PointOnBoundary`).
- `Papers/arxiv_2603_16308/SimplexFrame.lean` — Oriented rational `n`-simplex frames
  (`IsOrientedSimplex`, `stdSimplexFrame`) and uniqueness of the rational affine equivalence from
  `stdSimplexFrame n` (`existsUnique_ratAffine_of_isOrientedSimplex`).
- `Papers/arxiv_2603_16308/PlaneSegments.lean` — Affine geometric definitions of segment addition
  (`PlaneSegmentAdd`) and multiplication (`PlaneSegmentMul`) in a plane and their coordinate
  equivalences (`planeSegmentAdd_std_iff`, `planeSegmentMul_std_iff`).
- `Papers/arxiv_2603_16308/TwoDim.lean` — Two-dimensional coordinate frames (`IsCoordFrame2D`) and
  Pratt's 1999 affine-completeness theorem in `M²` (`pratt_affine_complete_tuple_two`).
- `Papers/arxiv_2603_16308/ThreeDimGeometry.lean` — Three-dimensional half-space, line, corner,
  prism, fan, and oriented frame relations, together with the 6/7/8-domain classification
  (`three_planes_classification`) and clarifying counterexample (`paper_frame_formula_counterexample`).
- `Papers/arxiv_2603_16308/PlanarRelations3D.lean` — First-order definable planar line relations
  (`Coincident2In3D`, `Parallel2In3D`, `Point2In3D`) inside any bounding plane in `ℝ³`, their
  geometric characterizations, and the fan/prism counterexamples (`planar_relations_3d_counterexamples`).
- `Papers/arxiv_2603_16308/ThreeDimArithmetic.lean` — First-order definable addition (`AddRel3D`)
  and multiplication (`MulRel3D`) in every bounding plane of a 3D frame
  (`add_mul_definable_in_every_frame_plane`) and rational axis fixing
  (`exists_rational_axis_formula_3D`).
- `Papers/arxiv_2603_16308/ThreeDimComplete.lean` — Three-dimensional half-space fixing relative
  to a coordinate frame (`exists_fixing_formula_wrt_frame`), parameter-free impossibility
  (`no_parameter_free_fixing_formula`), 3D affine completeness for regions
  (`exists_affine_complete_formula_three`) and tuples
  (`exists_affine_complete_formula_tuple_three`), and concrete intended-domain witnesses
  (`nonvacuity_three_dim_witness`).

## Formalized Results

| Paper item (`main.tex`) | Lean declaration (`Papers.arxiv_2603_16308.*`) |
| --- | --- |
| Def. regular open set (`main.tex:162`) | `IsRegularOpen`, `RegularOpen` |
| Prop. Boolean algebra `RO(X)` (`main.tex:166`) | `RegularOpen.instBooleanAlgebra`, `RegularOpen.equivHeytingRegular` |
| Def. convexity (`main.tex:170`) | `Convex` (Mathlib), `convex_iff_two_coeff` |
| Def. rational polygonal model `Mⁿ` (`main.tex:174-189`) | `ROQ`, `spatialLang`, `instSpatialStructureROQ` |
| Def. affine transformation (`main.tex:197-201`) | `AffineEquiv` (Mathlib), `affineEquiv_iff_matrix_add`, `AffineEquivalent` |
| Def. `def:crf` 2D coordinate frame (`main.tex:207-211`) | `IsCoordFrame2D` |
| Thm. `thm:ian` 2D affine completeness (`main.tex:231-233`, Pratt 1999) | `pratt_affine_complete_tuple_two` |
| Thm. Helly's theorem (`main.tex:241-246`) | `helly_theorem_euclid` |
| Thm. `thm:boolean` Boolean ops definable (`main.tex:258-264`) | `boolean_ops_definable` |
| Thm. Helly theory `Φ_n` (`main.tex:273-277`) | `hellyTheory`, `models_hellyTheory` |
| Thm. `Th(Mⁿ) ≠ Th(M^{n+1})` (`main.tex:284-288`) | `completeTheory_ne_succ`, `not_elementarilyEquivalent_succ`, `completeTheory_ne_of_ne` |
| Sec. 4 half-space / line / corner / prism / fan / frame / planar relations (`main.tex:294-372`) | `isRationalHalfSpace_iff_convex_compl`, `IsLine3D`, `IsCorner3D`, `IsPrism3D`, `IsFan3D`, `three_planes_classification`, `IsFrame3D`, `Coincident2In3D`, `Parallel2In3D`, `Point2In3D` |
| Def. planar segment addition (`main.tex:374-392`) | `PlaneSegmentAdd`, `planeSegmentAdd_std_iff`, `AddRel3D`, `spatialDef_addRel3D` |
| Def. planar segment multiplication (`main.tex:406-422`) | `PlaneSegmentMul`, `planeSegmentMul_std_iff`, `MulRel3D`, `spatialDef_mulRel3D` |
| Cor. addition & multiplication in every frame plane (`main.tex:433-437`) | `add_mul_definable_in_every_frame_plane` |
| Thm. `thm:8` rational axis fixing (`main.tex:443-449`) | `exists_rational_axis_formula_3D` |
| Thm. `thm:9` half-space fixing (`main.tex:453-459`) | `exists_fixing_formula_wrt_frame` |
| Thm. 3D affine completeness & tuple remark (`main.tex:463-472`) | `exists_affine_complete_formula_three`, `exists_affine_complete_formula_tuple_three` |

## Formalization Notes

Six minor misstatements or omitted side conditions in `arXiv:2603.16308` were identified and
repaired faithfully during formalization; each is paired with a compiling counterexample witness
proved under standard Lean axioms:

1. **Non-concurrency in 2D coordinate frames (`def:crf`, `main.tex:207-211`)**:
   Three pairwise non-parallel, non-coincident lines in `ℝ²` can be concurrent at a single point
   (`concurrent_lines_same_intersection` exhibits `{x = 0}`, `{y = 0}`, `{x + y = 0}` all meeting at
   `(0, 0)`). `IsCoordFrame2D` therefore includes distinctness of `O`, `I`, `J`, matching the
   intended triangle configuration of `fig:1`.
2. **Properness in the half-space formula (`main.tex:296`)**:
   The formula `conv(x) ∧ conv(-x)` is also satisfied by `⊥` (`∅`) and `⊤` (`ℝⁿ`), as verified in
   `bot_top_satisfy_conv_and_compl_conv`. The repaired characterization
   `isRationalHalfSpace_iff_convex_compl` adds `x ≠ ⊥ ∧ x ≠ ⊤`.
3. **Quantifier and connective typos in `corner`, `prism`, and `fan` (`main.tex:332-356`)**:
   The displayed formulas write `¬∃x ¬∃y ¬∃z` where `¬∃x ∃y ∃z` is intended (making the literal
   `corner` formula hold on a 3D fan via `y = ⊥`), write `∨` for `∧` in `fan` (`main.tex:354`,
   making it unsatisfiable even on a genuine 3D fan), and write "non-empty" for "empty" in the prose
   descriptions of prisms and fans (`main.tex:339`, `main.tex:342`). Both literal-formula
   counterexamples are proved in `literal_corner_fan_typo_counterexamples`. `IsCorner3D`,
   `IsPrism3D`, and `IsFan3D` formalize the intended 0/1/2 empty-octant conditions (8/7/6 nonempty
   domains), and `three_planes_classification` proves that these three cases exhaust all triples of
   pairwise intersecting rational planes in `ℝ³`.
4. **Non-degeneracy and orientation of 3D coordinate frames (`frame`, `main.tex:358-360`)**:
   The literal formula `corner(y₁, y₂, y₃) ∧ line(y₁, y') ∧ line(y₂, y') ∧ line(y₃, y')` admits
   four planes passing through the origin (`paper_frame_formula_counterexample` exhibits `{x > 0}`,
   `{y > 0}`, `{z > 0}`, `{x + y + z > 0}`); moreover, the remark at `main.tex:360` states that
   `(y₁, y₂, y')` forms a prism, whereas the unit plane `{x + y + z = 1}` forms a corner with
   `{x = 0}` and `{y = 0}` at `(0, 0, 1)`. `IsFrame3D` formalizes an oriented rational tetrahedron
   (`IsOrientedSimplex`: all four triples are corners, the intersection of all four half-spaces is
   nonempty, and the intersection of their complements is empty), which determines a unique rational
   affine equivalence from `stdFrame3` (`existsUnique_ratAffine_of_isOrientedSimplex`).
5. **Induced planar relations in 3D (`coincident_2`, `parallel_2`, `main.tex:365-368`)**:
   Distinct bounding planes in `ℝ³` can still induce coincident lines in `∂y` (when `(y₁, y₂, y)`
   forms a 3D fan), and non-parallel bounding planes in `ℝ³` can induce parallel lines in `∂y`
   (when `(y₁, y₂, y)` forms a 3D prism), as verified in `planar_relations_3d_counterexamples`.
   `Coincident2In3D` and `Parallel2In3D` include these 3D fan and prism cases and are proved exact
   in `coincident2In3D_iff` and `parallel2In3D_iff`.
6. **Coordinate-frame parameters in half-space fixing (`thm:9`, `main.tex:453-459`)**:
   Taken literally without free frame parameters, no 1-variable `L_{conv, ≤}`-formula can uniquely
   characterize a rational open half-space `h`: reflection across `∂h` is a rational affine
   automorphism mapping `h` to `hᶜ ≠ h` (`exists_ratAffineEquiv_map_compl`,
   `no_parameter_free_fixing_formula`). As used in the proof of `thm:9` (`main.tex:459`) and the
   final theorem (`main.tex:470`), `exists_fixing_formula_wrt_frame` formalizes the intended result
   that every rational half-space `h : ROQ 3` is uniquely fixed by a parameter-free
   `L_{conv, ≤}`-formula relative to any 3D coordinate frame `f` (`IsFrame3D f`).
