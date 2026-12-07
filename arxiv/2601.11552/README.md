# Formalization of arXiv:2601.11552v3 — *Minimal Perimeter Triangle in Nonconvex Quadrangle: Generalized Fagnano Problem*

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete, `sorry`-free Lean 4 (`v4.36.0`, `module` system) formalization under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`) of the paper *Minimal Perimeter Triangle in
Nonconvex Quadrangle: Generalized Fagnano Problem* by Triloki Nath and Manohar Choudhary.

## Formalization Notes

No errors were found in the theorem statements of
`FNC_Final_Draft.tex` (`arXiv:2601.11552v3`), under the closed-endpoint coverage of Cases 2–4 and
Subcases 5.2–5.4 noted below. The following proof-step and expository notes were identified during
formalization:

1. **Fact 2 proof step (`FNC_Final_Draft.tex`, Section 4, line 232)**:
   - *Note*: The proof of Fact 2 (Equation (3)) drops a perpendicular from
     `A` to side `BC` ("(largest side)"), intersecting segment `BC` at `M`, and uses that `M`
     lies on segment `BC` ($\angle ABM + \angle BAM = 90^\circ$, etc.). Because Fact 2 fixes the
     base edge `BC` in $\mathrm{per}(\triangle EBC) \le \mathrm{per}(\triangle ABC)$, one cannot
     assume without loss of generality that `BC` is the largest side of $\triangle ABC$; when `BC`
     is shorter than another side and the angle at `B` or `C` is obtuse, the altitude foot `M`
     lies outside segment `BC`.
   - *Counterexample (`Witnesses.lean`)*:
     `Papers.arxiv_2601_11552.fact2_proof_largest_side_counterexample` constructs `A = (-1, 1)`,
     `B = (0, 0)`, `C = (1, 0)`, `E = (0, 1 / 4)` in `EuclideanSpace ℝ (Fin 2)` (an affinely
     independent triangle with `E` in its open interior), where `dist B C < dist A B` and
     `¬ Wbtw ℝ B (orthicFoot A B C) C`, while Fact 2 itself still holds.
   - *Resolution (`TriangleInequalities.lean`)*: Fact 2 is proved for all triangles (including
     obtuse base angles) via barycentric coordinates in
     `Papers.arxiv_2601_11552.fact_two_interior_perimeter_le` and
     `Papers.arxiv_2601_11552.fact_two_interior_perimeter_lt` (and their simplex and convex-hull
     variants).

2. **Case 3 statement wording and strict triangle inequalities in Cases 3–4 (`FNC_Final_Draft.tex`, Section 4, lines 395, 404, 418)**:
   - *Note*: Line 395 states Case 3 verbatim as `"Suppose exactly one of the following
     holds: either $X$ lies between $AM$ or $Y$ lies between $AN$, and $Z$ lies on either $BC$ or
     $CD$."` Without constraining the complementary vertex to `MB` or `ND`, literal configurations
     such as `X ∈ (AM)` with `Y = N` satisfy the exclusive-or condition while lying inside
     `AM × AN` (where $\angle N M X < 90^\circ$, handled by Case 2 rather than Case 3's
     $\angle T M X > 90^\circ$ argument and Figure 9 for the mixed regions).
     Moreover, lines 404 and 418 write strict triangle inequalities $|XY| < |XZ| + |YZ|$ even
     though $Z$ can lie strictly between $X$ and $Y$ inside $BC \cup CD$, giving equality
     $|XY| = |XZ| + |YZ|$.
   - *Counterexample (`Witnesses.lean`)*: `Papers.arxiv_2601_11552.caseA_errata_counterexample`
     constructs the nonconvex acute quadrangle `A = (0, 0)`, `B = (4, 2)`, `C = (2, 0)`,
     `D = (4, -2)` in `EuclideanSpace ℝ (Fin 2)` (with `M = (2, 1)` on `AB` and `N = (2, -1)` on
     `AD`) and exhibits three admissible triangles: `(X₀, Y₀, Z₀) = ((1, 1 / 2), (2, -1), (3, 1))`
     with `Sbtw ℝ A X₀ M`, `Y₀ = N`, and `∠ N M X₀ < π / 2`;
     `(X₃, Y₃, Z₃) = ((7 / 2, 7 / 4), (3 / 2, -3 / 4), (5 / 2, 1 / 2))` satisfying strict Case 3
     order `Sbtw ℝ M X₃ B`, `Sbtw ℝ A Y₃ N`, `Sbtw ℝ B Z₃ C` yet
     `¬ (dist Y₃ X₃ < dist X₃ Z₃ + dist Y₃ Z₃)`; and `(X₄, Y₄, Z₄) = ((3, 3 / 2), (3, -3 / 2),
     (3, 1))` satisfying strict Case 4 order `Sbtw ℝ M X₄ B`, `Sbtw ℝ N Y₄ D`, `Sbtw ℝ B Z₄ C` yet
     `¬ (dist X₄ Y₄ < dist X₄ Z₄ + dist Z₄ Y₄)`.
   - *Resolution (`CaseA.lean`)*: `Papers.arxiv_2601_11552.caseA_case3_mixed_left` and
     `Papers.arxiv_2601_11552.caseA_case3_mixed_right` formalize both symmetric mixed
     configurations, and the Case 3–4 proofs use the non-strict triangle inequality
     `|XY| ≤ |XZ| + |YZ|` because strict inequality is already obtained in the preceding
     comparison step.

3. **Open-interior "between" convention vs. boundary endpoints in Cases 2–4 and Subcases 5.2–5.4 (`FNC_Final_Draft.tex`, lines 135, 367, 395, 417, 475, 498, 515)**:
   - *Note*: The Notation section (line 135) defines "$X$ lies *between* $AB$" strictly
     (excluding endpoints $A$ and $B$), while Cases 2–4 and Subcases 5.2–5.4 state hypotheses using
     "between" on $AM$, $AN$, $MB$, $ND$, $WD$, and $CD$. Under strict open intervals, boundary
     endpoints such as $X \in \{A, M, B\}$, $Y \in \{A, N, D\}$, or $Z = D$ (when $Z \neq C$)
     would be omitted from the case split.
   - *Resolution (`CaseA.lean`, `CaseB.lean`)*: The formalization uses weak betweenness (`Wbtw`)
     for the closed subsegments (`Wbtw ℝ A X M`, `Wbtw ℝ A Y N`, `Wbtw ℝ W Y D` with `Y ≠ W`,
     `Wbtw ℝ C Z D` with `Z ≠ C`, and `Sbtw ℝ A M X` / `Sbtw ℝ A N Y` which include `B` and `D`),
     giving an exhaustive partition in `caseA_minPerimeter` and `caseB_minPerimeter`.

## Source & Attribution

- **Title**: *Minimal Perimeter Triangle in Nonconvex Quadrangle: Generalized Fagnano Problem*
- **Authors**: Triloki Nath, Manohar Choudhary
- **Copyright**: Copyright © 2026 Triloki Nath and Manohar Choudhary (retained by the authors under
  CC BY 4.0)
- **Source**: [arXiv:2601.11552v3](https://arxiv.org/abs/2601.11552v3) (`arXiv math.OC`, submitted
  `2026-03-28`, updated `2026-03-31`, LaTeX source in `FNC_Final_Draft.tex`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0),
  [https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/)
  (legal code:
  [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Disclaimer of Warranties**: The source work and this adapted formalization are provided without
  warranties of any kind (see Section 5 of CC BY 4.0 at
  [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Modifications / Adaptation Notice**: The Lean 4 modules (`Papers/arxiv_2601_11552.lean` and
  all files under `Papers/arxiv_2601_11552/`) together with `README.md` are an
  AI-generated formalization adapted from the source preprint, translating its definitions,
  statements, and proofs into Lean 4. No endorsement by or affiliation with the original authors or
  copyright holders is implied.

## Scope

- **Umbrella Target**: `Papers.arxiv_2601_11552` ([`Papers/arxiv_2601_11552.lean`](Papers/arxiv_2601_11552/))
- **Built Upon**: `Mathlib`, `TauCeti` (`TauCeti.Geometry.Polygon.Simple`), and `PaperLib`
  (`PaperLib.Geometry.Euclidean.AcutePointSet`, `PaperLib.Geometry.Polygon.Basic`).
- **Scope**: Complete formalization of every mathematical statement, helper fact, lemma, main theorem
  (including both asymmetric branches of Case (B)), upper-bound remark, and degenerate boundary
  remark in the compiled source `FNC_Final_Draft.tex`, with all
  declarations scoped inside `namespace Papers.arxiv_2601_11552`.

## Mathematical Overview

1. **Triangle & Quadrangle Foundations (`Defs.lean`, `QuadrangleDefs.lean`)**:
   - Formalizes `Papers.arxiv_2601_11552.trianglePerimeter` (bridged to
     `Affine.Triangle.toPolygon.perimeter`), `Papers.arxiv_2601_11552.triangleOfPoints`,
     `Papers.arxiv_2601_11552.IsAcuteTriangle` (bridged to `Affine.Simplex.AcuteAngled`,
     `EuclideanSpace.IsAcuteTriangle`, and inner-product positivity),
     `Papers.arxiv_2601_11552.orthicFoot` (bridged to `Affine.Simplex.altitudeFoot`),
     `Papers.arxiv_2601_11552.IsInscribedInTriangle`,
     `Papers.arxiv_2601_11552.IsNonconvexAcuteQuadrangle`,
     `Papers.arxiv_2601_11552.IsAdmissibleGenFagnano`, and
     `Papers.arxiv_2601_11552.IsCollinearAcuteQuadrangle` in arbitrary real inner-product affine
     spaces `[NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace P] [NormedAddTorsor V P]`.
   - Derives full barycentric coordinates, pairwise distinctness, non-collinearity of all four
     vertex triples, angle splitting `∠ B A C + ∠ C A D = ∠ B A D`, reflex-angle identities
     `π < ∠ B C A + ∠ A C D` and `∠ B C A + ∠ A C D + ∠ B C D = 2 * π` at `C`, and the collinear
     admissibility equivalence `isAdmissibleGenFagnano_iff_isInscribedInTriangle_of_wbtw`.
2. **Classical Fagnano Theorem & Upper Bounds (`ClassicalFagnano.lean`)**:
   - Proves Fejér's reflection collinearity and distance identity
     `dist (reflection line[ℝ, A, B] Z) (reflection line[ℝ, A, C] Z) = 2 * Real.sin (∠ B A C) * dist A Z`,
     `Papers.arxiv_2601_11552.classicalFagnanoTheorem`, and
     `Papers.arxiv_2601_11552.classicalFagnanoTheorem_simplex` (including strict uniqueness of the
     orthic triangle over both closed sides and side lines).
   - Proves `Papers.arxiv_2601_11552.orthic_perimeter_lt_two_mul_min`
     (`< 2 * min (dist A B) (min (dist B C) (dist C A))`), the degenerate non-acute case
     (`classicalFagnano_nonacute_at_A`), and the collinear boundary reductions
     (`collinearQuadrangle_fagnano_acute`, `collinearQuadrangle_fagnano_nonacute_A`,
     `collinearQuadrangle_fagnano_nonacute`).
3. **Triangle Inequalities (`TriangleInequalities.lean`)**:
   - Proves Fact 1 (`Papers.arxiv_2601_11552.fact_one_extend_side_dist_le`,
     `Papers.arxiv_2601_11552.fact_one_extend_side_dist_lt`), Fact 2
     (`Papers.arxiv_2601_11552.fact_two_interior_perimeter_le`,
     `Papers.arxiv_2601_11552.fact_two_interior_perimeter_lt`, plus closed/open simplex and
     convex-hull variants), obtuse-angle distance comparisons, and affine segment-crossing lemmas.
4. **Quadrangle Auxiliary Constructions (`QuadrangleGeometry.lean`)**:
   - Formalizes the intersections `perpOnRayAB` and `perpOnRayAD` of the line through `C`
     perpendicular to `AC` with lines `AB` and `AD`, proves the exact angular criteria
     `perpOnRayAB_wbtw_iff` and `perpOnRayAD_wbtw_iff` (`∠ A B C ≤ π / 2 - ∠ B A C` and
     `∠ A D C ≤ π / 2 - ∠ D A C`), proves non-simultaneous failure (`exists_perpOnRay_sbtw`),
     establishes acuteness and admissibility of `△AMN` in Case (A), and constructs `extBCtoAD` (`W`),
     proving acuteness of `△ABW` and strict containment `Sbtw ℝ B (orthicFoot A B W) C` in Case (B).
5. **Cases (A) & (B), Unified Theorem, and Planar Witnesses (`CaseA.lean`, `CaseB.lean`, `MainTheorem.lean`, `Witnesses.lean`)**:
   - Proves all cases of the paper (Cases 1, 2, 3, 4 in `CaseA.lean`; Subcases 5.1–5.4 and the
     symmetric missing-`AD` branch in `CaseB.lean`).
   - Unifies the exhaustive trichotomy in `Papers.arxiv_2601_11552.generalizedFagnano_theorem`
     alongside `generalizedFagnano_existsUnique_minimizer`, `generalizedFagnano_isLeast`, general
     polygon simplicity (`IsNonconvexAcuteQuadrangle.polygon_isSimple`, `simplePolygon`, and
     Jordan-curve property), and explicit non-degenerate planar witnesses in
     `EuclideanSpace ℝ (Fin 2)` and `ℂ` (`acuteTriangleWitness`, `caseAQuadWitness`,
     `caseBQuadWitness`, `caseBSymmQuadWitness`, `collinearQuadWitness`).

## Source-to-Lean Correspondence

| Paper Item (`FNC_Final_Draft.tex`) | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Sec. 2, Theorem 2.1 (lines 96–98) | `ClassicalFagnano.lean` | `classicalFagnanoTheorem`, `classicalFagnanoTheorem_simplex`, `classicalFagnano_of_mem_lines`, `classicalFagnano_fixed_base` |
| Sec. 2, Degenerate $\angle BAC \ge 90^\circ$ remark (line 101) | `ClassicalFagnano.lean` | `classicalFagnano_nonacute_at_A` |
| Sec. 2–3, Notation & setup (Section 3, lines 127–170) | `Defs.lean`, `QuadrangleDefs.lean` | `trianglePerimeter`, `IsAcuteTriangle`, `orthicFoot`, `IsInscribedInTriangle`, `IsNonconvexAcuteQuadrangle`, `IsAdmissibleGenFagnano` |
| Sec. 3, Collinear $\angle BCD = 180^\circ$ remark (lines 151–154) | `QuadrangleDefs.lean`, `ClassicalFagnano.lean` | `IsCollinearAcuteQuadrangle`, `isAdmissibleGenFagnano_iff_isInscribedInTriangle_of_wbtw`, `collinearQuadrangle_fagnano_acute`, `collinearQuadrangle_fagnano_nonacute_A`, `collinearQuadrangle_fagnano_nonacute` |
| Sec. 4, Theorem 4.1 (lines 177–184) | `MainTheorem.lean`, `CaseA.lean`, `CaseB.lean` | `generalizedFagnano_theorem`, `generalizedFagnano_existsUnique_minimizer`, `generalizedFagnano_isLeast`, `caseA_minPerimeter`, `caseB_minPerimeter`, `caseB_symm_minPerimeter` |
| Sec. 4, Equation (1) (lines 194–198) & non-simultaneous failure (line 446) | `QuadrangleGeometry.lean`, `MainTheorem.lean` | `perpOnRayAB_wbtw_iff`, `perpOnRayAD_wbtw_iff`, `generalizedFagnano_caseA_iff_angles`, `exists_perpOnRay_sbtw` |
| Sec. 4, Fact 1 (Equation (2), lines 212–225) | `TriangleInequalities.lean` | `fact_one_extend_side_dist_le`, `fact_one_extend_side_dist_lt` |
| Sec. 4, Fact 2 (Equation (3), lines 226–248) | `TriangleInequalities.lean` | `fact_two_interior_perimeter_le`, `fact_two_interior_perimeter_lt`, `fact_two_closedInterior_perimeter_lt`, `fact_two_convexHull_perimeter_lt` |
| Sec. 4, Lemma 4.2 (Equation (4), lines 250–287) | `ClassicalFagnano.lean` | `orthic_perimeter_lt_two_mul_height`, `orthic_perimeter_lt_two_mul_sides`, `orthic_perimeter_lt_two_mul_min` |
| Sec. 4, Case (A) Cases 1–4 (lines 290–440) | `CaseA.lean` | `caseA_case1_fixed_C`, `caseA_case2_interior_AM_AN`, `caseA_case3_mixed_left`, `caseA_case3_mixed_right`, `caseA_case4_extended_MB_ND` |
| Sec. 4, Case (B) Case 5 & Subcases 5.1–5.4 (lines 445–543) | `QuadrangleGeometry.lean`, `CaseB.lean` | `extBCtoAD`, `caseB_isAcuteTriangle`, `caseB_orthicFoot_sbtw_BC`, `caseB_subcase51`–`caseB_subcase54` |
| Sec. 4, Remark 4.3 (lines 552–555) | `CaseA.lean`, `CaseB.lean`, `MainTheorem.lean` | `caseA_minPerimeter_lt_two_mul_dist`, `caseB_minPerimeter_lt_two_mul_dist`, `caseB_symm_minPerimeter_lt_two_mul_dist` |

## Module Breakdown

| Module | Lines | Scope |
|:--- | ---: |:--- |
| [`Papers/arxiv_2601_11552.lean`](Papers/arxiv_2601_11552/) | 147 | Top-level paper umbrella re-exporting all 9 submodules |
| [`Defs.lean`](Papers/arxiv_2601_11552/Defs.lean) | 625 | Perimeters, `triangleOfPoints`, acute triangles, orthic feet, inscribed triangles, upstream bridges |
| [`QuadrangleDefs.lean`](Papers/arxiv_2601_11552/QuadrangleDefs.lean) | 450 | Nonconvex acute quadrangles, barycentric & angle APIs, admissibility, collinear boundary |
| [`ClassicalFagnano.lean`](Papers/arxiv_2601_11552/ClassicalFagnano.lean) | 785 | Fejér reflection geometry, classical Fagnano theorem, orthic upper bounds, degenerate & collinear cases |
| [`TriangleInequalities.lean`](Papers/arxiv_2601_11552/TriangleInequalities.lean) | 499 | Obtuse-angle comparisons, segment-crossing lemmas, Fact 1, and Fact 2 |
| [`QuadrangleGeometry.lean`](Papers/arxiv_2601_11552/QuadrangleGeometry.lean) | 703 | Ray intersections `perpOnRayAB`/`AD`, Equation (1), `△AMN` & `extBCtoAD` (`△ABW`) geometry |
| [`CaseA.lean`](Papers/arxiv_2601_11552/CaseA.lean) | 615 | Cases 1–4, combined Case (A) optimality, and remark bound |
| [`CaseB.lean`](Papers/arxiv_2601_11552/CaseB.lean) | 564 | Subcases 5.1–5.4, symmetric Case (B), and remark bounds |
| [`MainTheorem.lean`](Papers/arxiv_2601_11552/MainTheorem.lean) | 373 | Unified trichotomy, unique minimizer, `IsLeast`, polygon simplicity & `TauCeti.SimplePolygon` |
| [`Witnesses.lean`](Papers/arxiv_2601_11552/Witnesses.lean) | 586 | Non-degenerate planar witnesses in `EuclideanSpace ℝ (Fin 2)` / `ℂ` and proof-step counterexamples |
| **Total (`Papers/arxiv_2601_11552*`)** | **5,347** | |

## Verification Commands

```bash
lake build
lake exe runLinter --no-build
lake exe module-system Papers.arxiv_2601_11552
lake exe axioms --module Papers.arxiv_2601_11552
```
