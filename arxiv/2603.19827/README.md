# An Almost Trivial Observation About the Icosahedron

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Jürgen Richter-Gebert, *"An almost trivial observation about the icosahedron"* (`arXiv:2603.19827v1`).

## Formalization Notes

Notes on mathematical discrepancies in the compiled preprint Jürgen Richter-Gebert, *"An almost trivial observation about the icosahedron"*, `arXiv:2603.19827v1` (`Kepler.tex`), together with compiling counterexamples and amended statements in `namespace Papers.arxiv_2603_19827`.

1. **Section 2 (`Kepler.tex:214`), ninth tuple in the displayed list $D$**:
   - **Compiled text**: The ninth 5-tuple of $D$ (representing the neighborhood $N(\overline{1})$ in the regular icosahedron $\mathcal{I}$, cf. `Kepler.tex:205-209`) is printed as $(\underline{0}, \overline{2}, \overline{4}, \overline{3}, \underline{5})$ with $\overline{2}$ in place of $\underline{2}$ (and `Kepler.tex:218` similarly prints $N(\overline{0}) = (\overline{1}, \overline{2}, \overline{2}, \overline{3}, \overline{4})$ in prose for Tuple 1 $(\overline{1}, \overline{2}, \overline{3}, \overline{4}, \overline{5})$).
   - **Analysis & counterexample**: With literal Tuple 9 $(\underline{0}, \overline{2}, \overline{4}, \overline{3}, \underline{5})$, the three non-collinear vertices $\overline{2}, \overline{3}, \overline{4}$ lie in both Tuple 1 (supporting plane $A$) and literal Tuple 9, forcing $\underline{0} \in A$ and violating the standing non-degeneracy assumption $ND$ ($\underline{0} \notin A$). `not_isNondegenerate_of_literalTuple9` (`Configuration.lean`) proves that no configuration in $\mathbb{R}^3$ can simultaneously satisfy Tuple 1, literal Tuple 9, and $ND$, and `not_coplanar_stdIco_literalTuple9` (`CanonicalIcosahedron.lean`) verifies that `stdIco` itself is not coplanar on literal Tuple 9.
   - **Formalization**: `pentagonTuple` (`Configuration.lean`) uses the intended icosahedral neighborhood $(\underline{0}, \underline{2}, \overline{4}, \overline{3}, \underline{5})$ at index `8`, verified on both `stdIco` and `stellatedIco` (`isCoplanarRealization_stdIco`, `isCoplanarRealization_stellatedIco`).

2. **Section 2 & Section 3 (`Kepler.tex:215, 275`), cyclic orientation of Tuple 12 in $D$**:
   - **Compiled text**: Tuple 12 is printed as $(\underline{1}, \underline{2}, \underline{3}, \underline{4}, \underline{5})$, while Section 3 (`Kepler.tex:275`) states that across the 12 pentagons of $D$ each directed edge $(a, b)$ occurs in a unique pentagon and its opposite directed edge $(b, a)$ occurs in one other pentagon.
   - **Analysis & counterexample**: Because Tuple 5 is $(\overline{0}, \overline{3}, \underline{1}, \underline{2}, \overline{5})$, keeping Tuple 12 as $(\underline{1}, \underline{2}, \underline{3}, \underline{4}, \underline{5})$ repeats the directed edge $(\underline{1}, \underline{2})$ in both Tuple 5 and Tuple 12 (proved in `literalTuple12_duplicate_directedEdge`, `Configuration.lean`).
   - **Formalization**: `pentagonTuple 11` orders Tuple 12 counterclockwise as seen from $\underline{0}$, namely $(\underline{5}, \underline{4}, \underline{3}, \underline{2}, \underline{1})$. This leaves the 5-element vertex set and all coplanarity conditions unchanged (`range_pentagonTuple_11_eq_literal`) while satisfying unique directed-edge pairing across all 60 directed edges (`pentagonTuple_directedEdge_unique`, `pentagonTuple_opposite_edge_ne`).

3. **Section 4, Theorem 3 (`Kepler.tex:325-328`), parallel-planes normalization hypothesis**:
   - **Compiled text**: The proof of Theorem 3 (`Kepler.tex:297-324`) first applies a projective transformation sending $A \cap B$ to infinity so that the planes $A$ and $B$ supporting $(\overline{1},\dots,\overline{5})$ and $(\underline{1},\dots,\underline{5})$ become parallel, and deduces $P^2(X) \sim X$ (homothety by scaling and translation). The displayed statement of Theorem 3 (`Kepler.tex:325-328`) states unconditionally that if $X = (\overline{1},\dots,\overline{5})$ arises from a realization of $D$, then $P^2(X) \sim X$.
   - **Analysis & counterexample**: Homothety is preserved by affine transformations rather than arbitrary projective transformations, so an un-normalized projective image of $\mathcal{I}$ whose planes $A$ and $B$ are not parallel need not satisfy $P^2(X) \sim X$. In `Rigidity.lean`, `unnormalizedIco` is projectively equivalent to `stdIco` (`projectivelyEquiv_stdIco_unnormalizedIco`) and satisfies `IsCoplanarRealization`, `IsNondegenerate`, and `IsMatroidRealization`, yet `not_iterated_pentagram_homothetic_unnormalizedIco` proves that for every affine parameterization $\iota : \mathbb{R}^2 \to \mathbb{R}^3$ of $X$, $P^2(X)$ is not homothetic to $X$ (and `not_parallel_planes_unnormalizedIco` confirms $A \not\parallel B$).
   - **Formalization**: `iterated_pentagram_homothetic_of_parallel` and `iterated_pentagram_homothetic_of_horizontalNormalized` (`Projection.lean`) prove $P^2(X) \sim X$ under the Section 4 parallel-planes / horizontal normalization, paired with `exists_parallel_planes_of_realization` and `exists_horizontalNormalized_of_realization` showing every non-degenerate realization of $D$ is projectively equivalent to one satisfying that normalization.

4. **Section 5 (`Kepler.tex:385-388`), transposed intermediate coordinates for $q_3$ and $q_4$**:
   - **Compiled text**: With $p_2 = (1, 0, 1)$, $p_5 = (0, 1, 1)$, $r_1 = (x, y, 1)$, $\infty_x = (1, 0, 0)$, and $\infty_y = (0, 1, 0)$, lines 385–386 write $q_3 = (p_2 \vee p_5) \wedge (r_1 \vee \infty_x) = (x, 1 - x, 1)$ and $q_4 = (p_2 \vee p_5) \wedge (r_1 \vee \infty_y) = (1 - y, y, 1)$ (and lines 387–388 correspondingly swap $\infty_x$ and $\infty_y$ in $q_2$ and $q_5$).
   - **Analysis & counterexample**: Because $r_1 \vee \infty_x$ is the horizontal line of constant second coordinate $y$, its intersection with $p_2 \vee p_5$ ($X + Y = Z$) is $(1 - y, y, 1)$ rather than $(x, 1 - x, 1)$. `sec5_literal_q3_discrepancy` (`PentagramRigidity.lean`) verifies at the golden-ratio fixed point $x = y = \varphi - 1$ that $(p_2 \times p_5) \times (r_1 \times \infty_x)$ is not proportional to $(x, 1 - x, 1)$ while it is proportional to $(1 - y, y, 1)$.
   - **Formalization**: `homPointQ3`, `homPointQ4`, `sec5_cross_q3`, `sec5_cross_q4`, `sec5_cross_q2_q5`, and `sec5_cross_p4_p3` (`PentagramRigidity.lean`) record the consistent homogeneous cross products yielding the paper's expressions for $p_4$, $p_3$, and all subsequent determinants (`Kepler.tex:389-426`) as well as Figure 5.

## Source & Attribution

- **Title**: *An almost trivial observation about the icosahedron*
- **Author(s)**: Jürgen Richter-Gebert
- **Copyright**: Copyright © 2026 Jürgen Richter-Gebert (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2603.19827 (`arXiv:2603.19827v1`); arXiv math.CO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Foundations

All declarations live inside `namespace Papers.arxiv_2603_19827` and are verified under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with no external megatheorems or unproved conjecture hypotheses.

Realizations are formalized on canonical Euclidean, affine, projective, polygon, and graph carriers (`EuclideanSpace ℝ (Fin 3)`, `EuclideanSpace ℝ (Fin 2)`, `Coplanar ℝ`, `Collinear ℝ`, `ℙ ℝ (Fin 4 → ℝ)`, `ℙ ℝ (Fin 3 → ℝ)`, `PGL(4, ℝ)`, `Polygon`, `Polygon.regular`, and `SimpleGraph.icosahedronGraph`). Four typographical / normalization discrepancies in the compiled preprint (`Kepler.tex`) are documented with compiling counterexamples and amended statements in `## Formalization Notes`.

## Module Map & Main Results

- **`Papers/arxiv-2603.19827/Configuration.lean`** (Sections 2–3):
  - `IcoVertex`, `pentagonTuple`, `toIcoGraphVertex`, `pentagonTuple_edge_adj`: the 12-vertex index set $I = \{\overline{0},\dots,\overline{5},\underline{0},\dots,\underline{5}\}$ and 12 pentagonal tuples $D$ arising from vertex neighborhoods of `SimpleGraph.icosahedronGraph`.
  - `pentagonTuple_directedEdge_unique`, `pentagonTuple_opposite_edge_ne`, `card_pentagonTuple_mem_eq_five`, `greatDodecahedron_eulerCharacteristic`: closed-surface combinatorics of the great dodecahedron ($F - E + V = 12 - 30 + 12 = -6$).
  - `IcoVertex.trans`, `trans_preserves_pentagonSets`: combinatorial self-duality permutation relating the great dodecahedron $\mathcal{G}$ and small stellated dodecahedron $\mathcal{G}^*$.
  - `IsCoplanarRealization`, `IsNondegenerate`, `ProjectivelyEquiv`: coplanarity constraints of $D$, explicit non-degeneracy conditions $ND$, and projective equivalence in $\mathbb{P}(\mathbb{R}^4)$ under $\mathrm{PGL}(4,\mathbb{R})$.

- **`Papers/arxiv-2603.19827/CanonicalIcosahedron.lean`** (Sections 2–3):
  - `stdIco`, `stellatedIco`, `range_stellatedIco`, `norm_stdIco`, `dist_sq_stdIco_of_adj`: canonical unit-sphere realizations of $\mathcal{G}$ and $\mathcal{G}^*$ sharing the same 12-point vertex set in $\mathbb{R}^3$.
  - `goldenIco`, `goldenToStdEquiv`, `goldenToStdEquiv_goldenIco`: golden-rectangle coordinate model in $\mathbb{Z}[\varphi]^3$ linearly equivalent to `stdIco`.
  - `IsMatroidRealization`, `IsMatroidRealization.isNondegenerate`, `isCoplanarRealization_stdIco`, `isCoplanarRealization_stellatedIco`, `isNondegenerate_stdIco`, `isNondegenerate_stellatedIco`, `isMatroidRealization_stdIco`, `isMatroidRealization_stellatedIco`: verification of all coplanarity, $ND$, and matroid non-degeneracy conditions on $\mathcal{G}$ and $\mathcal{G}^*$.

- **`Papers/arxiv-2603.19827/PentagramMap.lean`** (Section 4):
  - `NoThreeCollinearPoly`, `IsPentagramImage`, `IsHomothetic`, `IsAffineImagePoly`: projective-line formulation of the pentagram map $P(X)$ via `Projectivization.joinLine`, positive/negative planar homothety $\sim$, and affine equivalence of planar pentagons.
  - `regularPentagon`, `regularPentagram`, `normPentagonPos`, `normPentagonNeg`, `isAffineImagePoly_normPentagonPos_regularPentagon`, `isAffineImagePoly_normPentagonNeg_regularPentagram`: canonical unit regular pentagon (via `Polygon.regular`), regular star pentagram, and their affine-basis normalizations $(0,0),(1,0),(0,1)$.

- **`Papers/arxiv-2603.19827/PentagramRigidity.lean`** (Sections 4–5):
  - `sec5_det_p3_p4_p5`, `sec5_det_p2_p3_p4`, `sec5_det_l1_l2_linf`, `sec5_det_g1_g2_linf`: homogeneous cross-product constructions and polynomial determinant factorizations forcing $x = y$ and $x^2 + x - 1 = 0$.
  - `exists_iterated_pentagram_homothetic_regularPentagon`, `exists_iterated_pentagram_homothetic_regularPentagram`: converse verification that both the regular pentagon and regular star pentagram satisfy $P^2(X) \sim X$.
  - **Theorem 4** (`pentagon_affineImage_of_iterated_pentagram_homothetic`): every non-collinear planar pentagon $X$ satisfying $P^2(X) \sim X$ is an affine image of `regularPentagon` or `regularPentagram`.

- **`Papers/arxiv-2603.19827/Projection.lean`** (Section 4):
  - `ProjectivelyEquiv.isCoplanarRealization_iff`, `ProjectivelyEquiv.isNondegenerate_iff`: projective invariance of realizations of $D$.
  - `exists_horizontalNormalized_of_realization`, `exists_parallel_planes_of_realization`: moving the intersection line $A \cap B$ to infinity so $A \parallel B$.
  - `projThroughO0`, `projThroughU0`, and **Theorem 3** (`iterated_pentagram_homothetic_of_parallel`, `iterated_pentagram_homothetic_of_horizontalNormalized`): central projections through $\overline{0}$ and $\underline{0}$ exhibit $P(X) \sim Y$ and $P(Y) \sim X$, yielding $P^2(X) \sim X$ in the parallel-planes normalization.

- **`Papers/arxiv-2603.19827/Rigidity.lean`** (Sections 2–4):
  - `not_projectivelyEquiv_stdIco_stellatedIco`, `projectivelyEquiv_of_horizontalNormalized_eq_upperPentagon`: projective inequivalence of $\mathcal{G}$ and $\mathcal{G}^*$ and 3D uniqueness over a fixed normalized upper pentagon.
  - **Theorem 1** (`realization_projectivelyEquiv_stdIco_or_stellatedIco`, `matroidRealization_projectivelyEquiv_stdIco_or_stellatedIco`, `exists_projectivelyEquiv_canonical_vertexSet`, `isNondegenerate_iff_isMatroidRealization_of_coplanar`): up to $\mathrm{PGL}(4,\mathbb{R})$, `stdIco` and `stellatedIco` are the unique realizations of $D$ under either $ND$ or full matroid non-degeneracy.
  - **Theorem 2** (`RealizationSpace`, `greatDodecahedronPt_ne_smallStellatedDodecahedronPt`, `realizationSpace_eq_great_or_smallStellated`, `card_realizationSpace`): the projective realization space of the great dodecahedron consists of exactly two distinct points, $\mathcal{G}$ and $\mathcal{G}^*$.
  - `dist_sq_greatDodecahedron_face_edge`, `dist_sq_smallStellated_face_edge`, `cos_angle_smallStellated_face_corner`: equal edge lengths and $36^\circ$ ($\pi/5$) corner angles of the 12 star-pentagram faces of $\mathcal{G}^*$.

- **`Papers/arxiv-2603.19827/Incidence.lean`** (Section 6):
  - `antipodalQuadruples`, `card_antipodalQuadruples`, `oppositeEdgeQuadruples_eq_antipodalQuadruples`: the 15 four-element antipodal subsets spanned by opposite icosahedron edges.
  - `coplanar_antipodal_quadruple_of_realization`, `existsUnique_antipodal_concurrency_of_realization`: in every non-degenerate realization of $D$, all 15 opposite-edge quadruples are coplanar and all six antipodal join lines concur at a unique point of $\mathbb{P}(\mathbb{R}^4)$.
  - `linearMorph`, `linearMorph_opposite_edges_parallel`, `antipodal_concurrency_linearMorph`, `not_coplanar_pentagon_linearMorph`: linear interpolation from `stdIco` to a proper Euclidean rotation `rotStellatedIco` of `stellatedIco` preserves opposite-edge parallelism, antipodal coplanarity, and antipodal line concurrency throughout $[0, 1]$, while distorting all 12 pentagons of $D$ for every $t \in (0, 1)$.
