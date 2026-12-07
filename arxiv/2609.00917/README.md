# The Discrete Harmonic Center of a Quadrilateral (`arXiv:2609.00917`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Marc Alexa's *"The Discrete Harmonic Center of a Quadrilateral"*
(`arXiv:2609.00917`), formalized under `namespace Papers.arxiv_2609_00917` in
`Papers/arxiv_2609_00917/*.lean`.

## Formalization Notes

The notes below record statement discrepancies identified during the Lean 4 formalization of Marc
Alexa, *"The Discrete Harmonic Center of a Quadrilateral"*, `arXiv:2609.00917`
(`rippa_insertion.tex`), under standard Lean axioms. Each item
corresponds to a compiled statement in `rippa_insertion.tex` (prior to `\end{document}` at line
`921`) and is accompanied by a compiling counterexample on canonical Euclidean and polygonal
carriers satisfying all standing geometric assumptions, together with the repaired characterization.

### 1. Cyclic Exception in the Canonical Parallelogram Tangency Lemma (Section 7, lines `607–612`)

- **Source location**: `rippa_insertion.tex`, Section 7
  (*"Alternative characterizations"*), unlabelled Lemma at lines `607–612`.
- **Source statement**: For a parallelogram normalized by similarity to `(1, q, -1, -q)`, the
  circumcircles of the fan triangles `(v, 1, q)` and `(v, -1, -q)`, as well as `(v, q, -1)` and
  `(v, -q, 1)`, meet with tangency at `v` if and only if `v ∈ {0, ∞}`.
- **Analysis**: When `|q| = 1` (with `Im(q) ≠ 0`, i.e., when the normalized parallelogram is a
  rectangle inscribed in the unit circle), all four corners `1, q, -1, -q` lie on the unit circle.
  Consequently, for every point `v` on the unit circle distinct from the four corners, all four fan
  triangles `(v, z_k, z_{k+1})` are non-degenerate and all four circumcircles coincide with the
  unit circle itself, sharing the tangent line to the unit circle at `v` even though `v ∉ {0, ∞}`.
  Under the inversion `z ↦ 1 / (z - v)` used in the proof, the four corners map to four distinct
  collinear points on a single line (satisfying `w_0 + w_2 = w_1 + w_3` degenerately along that
  line). Note that Corollary 3 (`rippa_insertion.tex`, lines `614–616`) only uses the forward
  direction from fixed points of the Möbius involution to circumcircle tangency and remains
  unaffected (`isSimple_fixedPoint_fanCircumsphere_tangent`).
- **Counterexample in Lean**: `Papers.arxiv_2609_00917.canonicalParallelogram_tangency_counterexample`
  (`Papers/arxiv_2609_00917/FanCircumcircles.lean`) instantiates `q = i` (the strictly positively
  convex, simple unit square `(1, i, -1, -i)`) and `v = 3/5 + (4/5) i`, verifying `Q.IsSimple ℝ`,
  non-zero signed areas for all four fan triangles, coincidence of all four `fanCircumsphere Q v k`
  with the unit circle (hence common tangency `Sphere.IsTangentAt` along a `1`-dimensional line at
  `v`), and `v ≠ 0`.
- **Amended statements in Lean**:
  - `Papers.arxiv_2609_00917.canonicalParallelogram_tangency_iff_dichotomy`: for `q.im ≠ 0` and
    non-degenerate fan triangles, opposite fan circumcircles meet with tangency at `v` if and only
    if `v = 0 ∨ (‖q‖ = 1 ∧ ‖v‖ = 1)`.
  - `Papers.arxiv_2609_00917.canonicalParallelogram_tangency_iff_eq_zero`: adding the non-cyclic
    hypothesis `‖q‖ ≠ 1` yields the sharp equivalence with `v = 0`.

### 2. Pointwise Coincidence with Vertex and Area Centroids on Non-Parallelogram Kites (Section 1, line `86`; Section 9, line `885`)

- **Source location**: `rippa_insertion.tex`, Section 1
  (line `86`) and Section 9 (*"Discussion"*, line `885`).
- **Source statement**: Both passages state that the discrete harmonic center coincides with the
  vertex centroid, the area centroid, or the intersection of the diagonals *"only for
  parallelograms"*.
- **Analysis**: As an equivariance statement across all affine images of a quadrilateral, none of
  these affine-covariant centers can agree universally with the Möbius-covariant discrete harmonic
  center outside parallelograms, and for the diagonal intersection even **pointwise** coincidence on
  a single quadrilateral forces it to be a parallelogram
  (`Papers.arxiv_2609_00917.fixedPoint_diagInter_imp_isParallelogram`). For the vertex centroid
  and the planar area centroid, however, **pointwise** coincidence on an individual simple,
  strictly convex quadrilateral does not force `Q` to be a parallelogram: along symmetric
  1-parameter families of kites `(a, b i, -1, -b i)`, the condition that `R(c) = 0` at the vertex
  centroid `c = (a - 1) / 4` or at the area centroid `c = (a - 1) / 3` admits strictly convex
  non-parallelogram solutions (`a ≠ 1`).
- **Counterexamples and sharp characterization in Lean** (`Papers/arxiv_2609_00917/CenterComparisons.lean`):
  - **Diagonal intersection (true pointwise)**:
    `Papers.arxiv_2609_00917.fixedPoint_diagInter_imp_isParallelogram` and
    `Papers.arxiv_2609_00917.fixedPoint_diagInter_imp_isParallelogram'` prove that if the
    intersection `P` of non-parallel diagonals is a fixed point of the Möbius involution (or root of
    `coulombRational Q`), then `Q` is a parallelogram.
  - **Vertex centroid (strictly convex kite counterexample)**:
    `Papers.arxiv_2609_00917.vertexCentroidQuad` (`![17, 7i, -1, -7i]`) and
    `Papers.arxiv_2609_00917.vertexCentroidQuad_optEnergy_min` verify a strictly positively
    convex, simple non-parallelogram whose vertex centroid `4` lies in `kernel vertexCentroidQuad`
    and is the unique minimizer of `optEnergy` for all non-affine corner data.
  - **Area centroid (strictly convex kite counterexample)**:
    `Papers.arxiv_2609_00917.areaCentroidQuad` (`![2, √(13/3) i, -1, -√(13/3) i]`) and
    `Papers.arxiv_2609_00917.areaCentroidQuad_optEnergy_min` verify a strictly positively convex,
    simple non-parallelogram whose planar area centroid `1 / 3` lies in `kernel areaCentroidQuad`
    and is the unique minimizer of `optEnergy` for all non-affine corner data.

## Source & Attribution

- **Title**: *The Discrete Harmonic Center of a Quadrilateral*
- **Author(s)**: Marc Alexa
- **Copyright**: Copyright © 2026 Marc Alexa (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.00917 (`arXiv:2609.00917v1`); arXiv math.DG (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, lemmas, propositions, theorems, corollaries, remarks, and Appendix A constructions
compiled in `rippa_insertion.tex` (up to `\end{document}` at line
`921`) are formalized in `namespace Papers.arxiv_2609_00917` under **standard Lean axioms**
(`propext`, `Classical.choice`, `Quot.sound`), with no external megatheorems and no unproved
conjecture or preprint hypotheses. Illustrative TikZ figures (`tikzinvolution.tex`,
`tikzelectro.tex`, and inline figures) depict geometric configurations whose mathematical claims
are proved in the corresponding Lean modules. Two statement discrepancies in the compiled preprint
are documented with counterexamples and adjusted formulations in `## Formalization Notes`.

## Module Map

All declarations reside in `Papers/arxiv_2609_00917/`:

| Module | Paper Section(s) | Mathematical Contents |
|:--- |:--- |:--- |
| `Setup.lean` | Sections 2–3 | Planar quadrilaterals `Polygon ℂ 4`, fan triangles, visibility kernel `kernel Q` (convexity and non-emptiness for arbitrary simple quadrilaterals via ear clipping), piecewise-linear gradients, spoke currents `spokeCurrent`, cotangent weights, Dirichlet energy `dirichletEnergy`, unique harmonic center value `optValue`, Schur-complement quadratic form `optEnergy`, similarity invariance, and spoke-current balance. |
| `DataIndependence.lean` | Section 4 | Openness of `kernel Q`, 3-dimensional space `affineSubspace Q` of affine corner data, exact affine reproduction, 1-dimensional signed-area dependence vector `affineDep Q`, rank-1 Schur decomposition `schurMatrix_sub_eq_smul_vecMulVec`, and data-independent base scalar field `optScalarField` (`optEnergy_decomposition_exists`). |
| `HopfDifferential.lean` | Section 5 | Discrete Hopf differential `hopfDiff`, Wirtinger derivative identity `4 ∂_{z̄} E_D^*(z; f) = H(z)`, stationarity equivalence, proportionality across boundary data, convexity and strict convexity of `optEnergy` and `optScalarField` on `kernel Q` (`strictConvexOn_optEnergy`, `unique_min_optEnergy_of_nonAffine`). |
| `ParallelogramCenter.lean` | Section 6 (part 1) | Scaling and affine-shift invariance of `optEnergy`, parallelogram characterization `IsParallelogram`, global optimality of `diagonalMidpoint` on parallelograms, cross ratio `paperCrossRatio` on `OnePoint ℂ`, and the opposite-corner-swapping Möbius involution `involutionGL` / `involutionPGL` / `involutionPSL` with two distinct fixed points. |
| `MobiusInvolution.lean` | Section 6 (part 2) | Inverted-corner parallelogram equivalence (`involutionPGL_fixedPoint_iff_isParallelogram_invertedPolygon`), degenerate cyclic/collinear characterization (`prop_degenerate`), non-degeneracy for simple quadrilaterals, alternating spoke currents at fixed points, stationarity `fderiv ℝ (optEnergy · f) v = 0` at all non-degenerate fixed points (inside or outside `kernel Q`), global optimality in `kernel Q`, Möbius covariance (`involutionPGL_smul`, `involutionPSL_smul`), and obtuse cyclic example with both fixed points outside `kernel Q`. |
| `FanCircumcircles.lean` | Section 7 (part 1) | Isometric bridge `complexPlaneEquiv : ℂ ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin 2)`, fan circumspheres `fanCircumsphere` matching `Affine.Triangle.circumsphere`, canonical parallelogram tangency dichotomy and counterexample (`canonicalParallelogram_tangency_iff_dichotomy`, `canonicalParallelogram_tangency_counterexample`), and tangency of opposite fan circumcircles at fixed points (`isSimple_fixedPoint_fanCircumsphere_tangent`). |
| `AlternativeCharacterizations.lean` | Section 7 (part 2) | Dual quadrilateral `dualQuad` of fan circumcenters, equivalence between circumcircle tangency and `dualDiagInter Q z = z`, logarithmic Coulomb potential `coulombPotential`, rational field `coulombRational`, Wirtinger derivative, holomorphic potential `complexPotential` / `localComplexPotential`, charge neutrality, and double-zero / double-pole structure of the quadratic Hopf differential `quadHopfDiff`. |
| `TangentialQuadrilateral.lean` | Section 8 (part 1) | Unit edge directions `unitEdgeDir`, tangential quadrilaterals (`IsTangential`), corner inversion identity (`tangential_corner_eq_of_signedDist`), incenter optimality (`IsTangential.optEnergy_min`), and rational non-parallelogram witness (`tangentialTrapezoid`). |
| `SpecialCases.lean` | Section 8 (part 2) | Cyclic quadrilaterals with orthogonal hyperbolic-diagonal spheres (`IsOrthogonalSpheres`), existence of `γ₀₂, γ₁₃` (`cyclic_exists_orthogonal_hyperbolic_diagonals`), radical-axis collinearity of `O, P, z^*, z̃^*` (`collinear_of_orthogonal_hyperbolic_diagonals`), explicit distance formulas (`dist_center_fixedPoints_eq`), unconditional cyclic Lemma 7 / Proposition 9 covering both general and diameter-diagonal cases (`cyclic_collinear_and_dist_center_fixedPoints_eq`), and failure of collinearity for Tabachnikov's `circumcenterOfMass` on non-cyclic quadrilaterals (`not_collinear_circumcenterOfMass_tangentialTrapezoid`). |
| `BicentricMapping.lean` | Appendix A & Section 8 | Real cross-ratio positivity `λ > 1` on strictly convex cyclic quadrilaterals (`exists_crossRatio_gt_one_of_cyclic`), normalization `normalizeLambda` to `[2, ∞)`, bicentric isosceles trapezoid construction `appBicentricCorner`, and unique `PSL(2, ℂ)` transport (`exists_psl_map_to_appBicentricCorner`, `exists_psl_map_to_appBicentricCorner_of_cyclic`). |
| `CenterComparisons.lean` | Sections 1, 2, 7, 8, 9 | Convex kernel identity `kernel_eq_interior_hull_of_isStrictlyPosConvex`, parallelogram similarity normalization, Josefsson–Dalcín tangential circumcenter collinearity, center comparisons (`fixedPoint_diagInter_imp_isParallelogram`, `vertexCentroidQuad_optEnergy_min`, `areaCentroidQuad_optEnergy_min`), Miquel point midpoint and concyclicity (`involutionMidpoint_eq_avg_fixedPoints`, `miquel_concyclic_of_intersections`), edge-collapse limit (`involutionQuad_edgeCollapse_tendsto`), and straight-angle quadrilateral (`straightAngleQuad_optEnergy_min`). |
| `PolygonGeneralizations.lean` | Section 9 (`n`-gons) | General `n`-gon star-triangulation energy `dirichletEnergyN` / `optEnergyN`, `n = 4` agreement, triangle constancy (`optEnergyN_three_const_on_kernel`), co-rank `n - 3` (`finrank_ortho_affineEval2D`), and strictly convex pentagon data-dependence (`pentagonP5`, `pentagon_no_common_minimizer`). |
| `HigherDimPolytopes.lean` | Section 9 (`(d + 2)`-polytopes) | Co-rank `1` of affine vertex data in `ℝ^d` (`finrank_ortho_affineEvalHD`), closed boundary `(d - 1)`-cycles `BoundaryCycle`, cone simplex gradients `coneSimplexGrad`, convexity (`convexOn_optStarPolytopeEnergy`), affine shift invariance, and data-independence of minimizers (`optStarPolytopeEnergy_min_iff_of_nonAffine`). |
| `UniversalNonAffineHD.lean` | Section 9 (`d ≥ 2` universal data) | Absence of any universal non-affine `(d + 2)`-data vector for arbitrary `d ≥ 2`: every `f : Fin (d + 2) → ℝ` is affinely realized on an affinely spanning `(d + 2)`-tuple in `ℝ^d` (`no_universal_nonaffine_vertices`, `not_exists_universal_nonaffine`). |
| `HigherDimPolytopeCofactors.lean` | Section 9 (`d ≥ 2` cofactors) | Minimum boundary-cycle dimension (`two_le_of_boundaryCycle`), Jensen-equality gradient transfer (`jensen_eq_transfers_to_all`), interior positive convex combinations (`exists_pos_convex_comb_of_interior`), ridge-partner vertex exclusion (`partner_missed_mem`), ridge determinant expansion (`inner_baseCofactor_eq_sum_ridgeDet`), and rank-1 ratio propagation (`beta_eq_ratio_mul_alpha`). |
| `HigherDimPolytopeUniqueness.lean` | Section 9 (`d ≥ 2` uniqueness) | Ridge-connectedness `IsConnectedCycle`, strict convexity of `optStarPolytopeEnergy` on `polytopeKernel C` for arbitrary `d ≥ 2` (`strictConvexOn_optStarPolytopeEnergy`), and uniqueness of the optimal insertion point for all non-affine data (`unique_min_optStarPolytopeEnergy_of_nonAffine`). |
| `BipyramidPolytope.lean` | Section 9 (3D bipyramid) | Concrete 3D triangular bipyramid (`bipyramid3D`, `bipyramidCycle`) with unique harmonic center at `0` (`isMinOn_bipyramid_iff_eq_zero`), general-`d` strict-convexity witness (`strictConvexOn_bipyramid`), and the `d = 3` non-universal-data instantiation (`no_universal_nonaffine_five_vertices`, `not_exists_universal_nonaffine_five`). |

## Implementation Notes

- **Sign conventions in Section 7 (`rippa_insertion.tex`, line `694`) and Section 8 (`rippa_insertion.tex`, line `742`)**: In `AlternativeCharacterizations.lean`,
  `coulombRational Q z` is defined as `∑_k (-1)^k / (Q k - z)`, matching `W'(z) = -R(z)` (line `724`)
  and `R(0) = ∑_k (-1)^k / z_k` (line `790`) so that `2 ∂_z Ψ = W'(z) = -R(z)` holds identically.
  In `TangentialQuadrilateral.lean`, for a counterclockwise tangential quadrilateral centered at `0`
  with positive fan areas `A_k > 0`, the positive inradius satisfies `r = Im(conj(z_k) u_k) > 0`
  (`IsTangential`).
