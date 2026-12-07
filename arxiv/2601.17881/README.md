# Formalization of `arXiv:2601.17881v2`

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **all** compiled theorems, lemmas, corollaries, definitions, and concrete
numerical computations across Sections 1–12 of *"Some Geometric Properties of the Yff Points of a
Triangle"* by Stanley Rabinowitz and Francisco Javier García Capitán (`arXiv:2601.17881v2`). Every
result is proved **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with
zero `sorry`s, zero custom axioms, and a sharp repair (with formal counterexample) for the single
printed denominator typo in Theorem 11.2 (see [Formalization Notes](#formalization-notes)).

## Source & Attribution

- **Title**: *Some Geometric Properties of the Yff Points of a Triangle*
- **Author(s)**: Stanley Rabinowitz, Francisco Javier García Capitán
- **Copyright**: Copyright © 2026 The Author(s); published notice in source also states ISSN 2367-7775 © IJCDM
- **Source**: https://arxiv.org/abs/2601.17881 (`arXiv:2601.17881v2`); arXiv math.GM (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Notes

- **Axiomatic foundation**: All declarations in `Papers.arxiv_2601_17881` depend exclusively on
  standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
- **Source discrepancy in Theorem 11.2**: Theorem 11.2 (`GeometricYff.tex:1119, 1136, 1139`)
  prints $b_1 a_2 / (ac)$ instead of $b_1 a_2 / (ab)$.
  `cevianTriangle_literal_erratum_counterexample` refutes the literal $ac$ formula on the
  6--9--13 triangle, and `cevianTriangle_area` proves the sharp $ab$ identity used for
  Theorem 11.3. See [Formalization Notes](#formalization-notes).
- **Section 12 numerical coordinate of $Y_c$**: On `scaleneTriangle6913` (`(a, b, c) = (6, 9, 13)`),
  the exact sum-normalized first trilinear coordinate of $Y_c$ is `0.74405842325530666...`,
  verified to within $3 \times 10^{-16}$ by `scaleneTriangle6913_yffConicCenter_firstSumNormTrilinear`.
  The printed decimal `0.7440584232553069` in `GeometricYff.tex:1188` reflects IEEE-754 float64
  rounding ($\approx 2.4 \times 10^{-16}$ offset) and is verified to within $10^{-15}$ by
  `scaleneTriangle6913_yffConicCenter_firstSumNormTrilinear_paper`.
- **Minor intermediate TeX display note**: In Section 5 (`GeometricYff.tex:816, 840, 867`), the
  middle entry of the second matrix row prints $u_2$ in place of $u^2$ before expanding with $u^2$.
- **Section 12 ETC catalog remarks**: Section 12 notes that $Y_m$ and $Y_c$ are triangle centers
  not cataloged in the *Encyclopedia of Triangle Centers* as of January 1, 2026. The mathematical
  content—$S_3$ triangle-center invariance (`yffMidpoint_permute`, `yffConicCenter_permute`),
  uniqueness of the circumconic, and reflection-center uniqueness—is proved unconditionally.

## Upstream Canonical Carriers

The formalization works directly over Mathlib's `Affine.Triangle ℝ P` in any inner-product
Euclidean affine space (`[NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace P]
[NormedAddTorsor V P]`), concrete planar realizations in `EuclideanSpace ℝ (Fin 2)`, and the
reusable barycentric and projective-conic modules:

- `PaperLib.Geometry.Euclidean.Barycentric` (`baryPoint`, `triangle_affineIndependent`)
- `PaperLib.Geometry.Euclidean.BarycentricLine` (`baryLine`, `baryCross`, `baryDet3`,
  `conwaySA`/`SB`/`SC`, `heronPoly16`, `innerFactorA`/`B`/`C`)
- `PaperLib.Geometry.Euclidean.ProjectiveConic` (`IsOnConic`, `affineToProj`)

## Module Map

| Module | Sections | Key Declarations (`Papers.arxiv_2601_17881`) |
| :--- | :--- | :--- |
| `Papers/arxiv_2601_17881.lean` | Root | Re-exports all 12 submodules |
| `Basic.lean` | Prelim, §§1–2, 4 | `sideA`/`B`/`C`, `triangleArea`, ETC centers ($X_1$–$X_{513}$), `baryInfiniteTriple` (Lemma 2.3), `reflectAcrossBC` (Lemma 4.2) |
| `YffParam.lean` | §1 | `yffPoly`, `yffPoly_strictMono`, `yffParam` (Equation (1)), `yffParam_eq_radical` |
| `YffPoints.lean` | §§1–2 | `yffSideD1`–`F2`, `firstYffPoint`, `secondYffPoint` (Theorem 1.1, Equation (2)), `yff_isotomic_weights`, `yffLine_perp_incenter_circumcenter` (Theorem 1.2) |
| `RightAndSixty.lean` | §§2–3 | `rightTriangle_AY2_CY1_X8X20_concurrent` (Theorem 2.1), `thirtySixtyNinety_AY1_BY2_X8X21_concurrent` (Theorem 2.2), `rightTriangle_BX8_perp_yffLine` (Theorem 2.4), `sixtyDegreeC_AY1_BY2_X3X8_concurrent` (Theorem 3.1) |
| `HeptagonalAlgebra.lean` | §4 | `IsHeptagonal`, `IsHeptagonalOrdered`, Lemma 4.1, polynomial relations `HeptaAlg` |
| `HeptagonalTheorems.lean` | §4 | Theorems 4.3–4.9 (parallel reflection, angle sums, nine-angle formulas, and angle equalities with $X_3$, $X_5$, $X_{21}$, $X_{28}$) |
| `HarmonicTriangles.lean` | §5 | `IsHarmonicTriangle`, Theorems 5.1–5.2, Corollary 5.3, Theorems 5.4–5.7 (median ratios, vertex/centroid/side-midpoint characterizations) |
| `SpecialTriangles.lean` | §§6–8, 10 | `apTriangle_incenterLine_parallel` (Theorem 6.1), `doubleAngle_side_sq` (Lemma 7.1), `doubleAngle_cevians_concurrent` (Theorem 7.2), Theorem 8.1, Theorems 10.1–10.2 |
| `IsoscelesRight.lean` | §9 | `isoscelesRight_angle_D_secondYff_C` (Theorem 9.1), `isoscelesRight_angle_mittenpunkt` (Theorem 9.2) |
| `CevianTriangles.lean` | §11 | `commonAngle_area_C`/`A`/`B` (Lemma 11.1), `cevianTriangle_area` (Theorem 11.2, repaired), `yffCevianTriangle1_area`, `yffCevianTriangle2_area` (Theorem 11.3) |
| `SpecialPoints.lean` | §12 | `permuteTriangle`, `yffMidpoint`, `firstSumNormTrilinear_yffMidpoint`, `yffCircumconicMatrixAffine_unique`, `yffConicCenter`, `yffConicCenter_unique_of_pointReflection` |
| `Witnesses.lean` | §§1–12 | Planar witnesses in `EuclideanSpace ℝ (Fin 2)`, `cevianTriangle_literal_erratum_counterexample`, 6--9--13 bounds for $u$, $Y_m$, $Y_c$ |

## Formalization Notes

This section records source-statement discrepancies and implicit non-degeneracy conditions
encountered while formalizing Stanley Rabinowitz and Francisco Javier García Capitán, *"Some
Geometric Properties of the Yff Points of a Triangle"* (`arXiv:2601.17881v2`, `GeometricYff.tex`).

### 1. Theorem 11.2: Denominator Typo in Cevian Triangle Area Formula

- **Location**: `GeometricYff.tex:1119, 1136, 1139` (`arXiv:2601.17881v2`), Section 11
  (*Cevian Triangles*), Theorem 11.2 (*Area of Cevian Triangle*) and its proof.
- **Printed statement**: With `[ABC] = K`, $BC = a$, $CA = b$, $AB = c$, $BD = a_1$, $DC = a_2$,
  $CE = b_1$, $EA = b_2$, $AF = c_1$, $FB = c_2$, lines 1119, 1136, and 1139 print
  $$[CED] = \frac{b_1 a_2}{a c} K, \qquad
    [DEF] = \left(1 - \frac{c_1 b_2}{b c} - \frac{a_1 c_2}{c a} - \frac{b_1 a_2}{a c}\right) K.$$
- **Discrepancy**: Because $E$ lies on $CA$ ($CE = b_1$) and $D$ lies on $BC$ ($DC = a_2$),
  applying Lemma 11.1 (The Common Angle Theorem) at vertex $C$ yields
  $[CED] = \frac{CE \cdot CD}{CA \cdot CB} K = \frac{b_1 a_2}{a b} K$ rather than
  $\frac{b_1 a_2}{a c} K$. Notice that the paper's own calculation two paragraphs later in the
  proof of Theorem 11.3 (`GeometricYff.tex:1166`) already uses the correct denominator $a b$ in the
  term $\frac{u(a - u)}{a b}$.
- **Formal counterexample (under standard Lean axioms)**:
  `Papers.arxiv_2601_17881.cevianTriangle_literal_erratum_counterexample` in
  `Papers/arxiv_2601_17881/Witnesses.lean` exhibits the concrete scalene 6--9--13 triangle
  `scaleneTriangle6913` in `EuclideanSpace ℝ (Fin 2)` with interior cevian weights $(1, 2, 3)$,
  where the true area of $\triangle DEF$ is $\frac{1}{5} K$ while the literally printed $a c$
  expression evaluates to $\frac{3}{13} K \ne \frac{1}{5} K$.
- **Sharp repair and downstream results**:
  `Papers.arxiv_2601_17881.cevianTriangle_area` and
  `Papers.arxiv_2601_17881.cevianTriangle_area_eq_sub` in
  `Papers/arxiv_2601_17881/CevianTriangles.lean` prove the repaired formula with denominator
  $a b$, from which Theorem 11.3 (`yffCevianTriangle1_area` and `yffCevianTriangle2_area`,
  $[D_1 E_1 F_1] = [D_2 E_2 F_2] = u^3 / (2R)$) follows unconditionally.

### 2. Theorems 5.5, 5.7, and 6.1: Implicit Non-Equilateral Condition ($Y_1 \neq Y_2$)

- **Location**: Section 5 (*Harmonic Triangles*), Theorems 5.5 and 5.7; Section 6 (*AP Triangles*),
  Theorem 6.1.
- **Clarification**: In an equilateral triangle, the two Yff points coincide
  (`firstYffPoint T = secondYffPoint T`), so the affine span `line[ℝ, firstYffPoint T, secondYffPoint T]`
  degenerates to the singleton `{firstYffPoint T}` rather than a line. Although an equilateral
  triangle is both harmonic and an AP triangle ($2a = b + c$), this degenerate span contains no
  vertex or side midpoint and does not determine a line direction parallel to $A X_1$. Accordingly,
  the Lean statements of Theorem 5.5 (`harmonic_sideB_iff_vertexB_mem_yffLine`,
  `harmonic_iff_exists_vertex_mem_yffLine`), Theorem 5.7 (`harmonic_iff_midpoint_mem_yffLine`),
  and Theorem 6.1 (`apTriangle_incenterLine_parallel_yffLine`, `apTriangle_incenterLine_parallel`)
  explicitly include the implicit non-equilateral hypothesis `firstYffPoint T ≠ secondYffPoint T`
  so that the line $Y_1 Y_2$ is well-defined. (Theorem 5.6, `harmonic_iff_centroidCenter_mem_yffLine`,
  holds unconditionally because $Y_1 = Y_2 = X_2$ in an equilateral triangle.)
