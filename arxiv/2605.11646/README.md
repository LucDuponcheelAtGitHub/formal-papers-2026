# Formalization of `arXiv:2605.11646`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Overview

This directory contains a complete Lean 4 formalization of Rafael López, *"Circles-foliated
stationary surfaces of the Dirichlet energy"* (`arXiv:2605.11646`, math.DG, 2026), proved under
**standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and
zero external megatheorems.

All declarations live strictly inside `namespace Papers.arxiv_2605_11646`, built on canonical
`Mathlib`, `TauCeti`, and `PaperLib` carriers (`ParametricSurface`, `TauCeti.graphImmersion`,
`TauCeti.affineHyperplane`, `TauCeti.cross_orthonormal`, `InnerProductSpace.HarmonicAt`,
`Real.coth`).

Three minor source discrepancies were identified in the literal text of `arXiv:2605.11646` (each
formally disproved under standard Lean axioms and sharply repaired with full downstream proofs):
1. Missing non-planar / distinct-planes hypothesis in Theorems 1.3, 1.6 (`Λ = 0`), and
   Corollary 1.4 (counterexample: punctured tilted plane `z = x`).
2. Missing vertical-reflection branch (`ε = -1`, `r' > 0`) in Theorem 1.2(2)(b)–(c)
   when congruence is restricted to translations of `ℝ³`.
3. Typographical vertical-shift and line-plane formulas in Theorem 3.2(5).

See [Formalization Notes](#formalization-notes) for full details and exact source line citations.

## Source & Attribution

- **Title**: *Circles-foliated stationary surfaces of the Dirichlet energy*
- **Author(s)**: Rafael López
- **Copyright**: Copyright © 2026 Rafael López (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2605.11646 (`arXiv:2605.11646v1`); arXiv math.DG (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Map

Root umbrella: [`Papers/arxiv-2605.11646.lean`](Papers/arxiv_2605_11646/)

| Module | Source correspondence | Key declarations |
|---|---|---|
| [`TrigPoly.lean`](Papers/arxiv_2605_11646/TrigPoly.lean) | Trigonometric independence used in Sections 3–5 | `trigPolySum_eq_zero_of_isOpen`, `eq_zero_of_isOpen_eval_exp_eq_zero`, cubic/quartic/quintic harmonic lemmas |
| [`AxisRotation.lean`](Papers/arxiv_2605_11646/AxisRotation.lean) | Rotational symmetry definitions (Sections 1, 3, 5) | `rotateAroundAxis`, `IsSurfaceOfRevolutionAround`, `IsAxisParallelToZ` |
| [`CyclicSurface.lean`](Papers/arxiv_2605_11646/CyclicSurface.lean) | Cyclic surfaces and foliation planes (Sections 1, 4) | `CyclicFoliation`, `HasParallelPlanes`, `HasHorizontalPlanes`, `HasDistinctPlanes` |
| [`RevolutionFoliation.lean`](Papers/arxiv_2605_11646/RevolutionFoliation.lean) | Revolution surfaces & horizontal charts (Sections 1–5) | `RevolutionFoliation`, `horizCircleFoliation`, `horizPlaneFoliation`, `obliquePlaneFoliation` |
| [`AnisotropicCurvature.lean`](Papers/arxiv_2605_11646/AnisotropicCurvature.lean) | Sections 1–2 (Equations (1), (2), (7)–(10)) | `dirichletEnergyDensity`, `dirichletAnisotropicMeanCurvature`, `dirichletAnisotropicMeanCurvatureDir_eq_h2`, Euclidean/scaling/reparametrization invariances |
| [`AnisotropicCharts.lean`](Papers/arxiv_2605_11646/AnisotropicCharts.lean) | Sections 1–4 (graph Laplacian, planes, horizontal chart polynomials) | `IsDirichletCAMCOn`, `CyclicFoliation.IsDirichletCAMC`, `dirichletAnisotropicMeanCurvature_graphImmersion`, `horizCircleParam_camc_h2_poly` |
| [`HorizontalClassification.lean`](Papers/arxiv_2605_11646/HorizontalClassification.lean) | Section 3 (Theorem 1.2, Equations (3)–(5)) | `horizCircleFoliation_theorem_T1`, `cyclicFoliation_horizontal_theorem_T1`, `typeIProfile`, `typeIIProfile`, `typeIIIProfile` |
| [`HorizontalErratum.lean`](Papers/arxiv_2605_11646/HorizontalErratum.lean) | Section 3 Erratum 2 counterexample | `typeIIIReflectedFoliation`, `not_translate_of_paper_types_typeIIIReflectedFoliation` |
| [`RiemannTypeI.lean`](Papers/arxiv_2605_11646/RiemannTypeI.lean) | Section 3 Theorem 3.2 (Equation (19)) & Erratum 3 | `typeIFoliation`, `typeIExtendedSurface`, `typeILocalGraph`, items (1)–(6), `typeI_erratum_*` |
| [`RiemannTypeII.lean`](Papers/arxiv_2605_11646/RiemannTypeII.lean) | Section 3 Theorem 3.3 (Equation (20)) & non-harmonicity remark | `typeIIFoliation`, `typeIIExtendedSurface`, `typeIIHeight`, items (1)–(6), `not_harmonicAt_typeIIYGraph` |
| [`RiemannTypeIII.lean`](Papers/arxiv_2605_11646/RiemannTypeIII.lean) | Section 3 Theorem 3.5 (Equation (21)) & dilation remark | `typeIIIFoliation`, `typeIIIExtendedSurface`, `typeIIIHeight`, items (1)–(5), dilation scaling theorems |
| [`ParallelPlanes.lean`](Papers/arxiv_2605_11646/ParallelPlanes.lean) | Section 4.1 (parallel planes for arbitrary `Λ`) | `CyclicFoliation.hasParallelPlanes_of_isDirichletCAMC` |
| [`HorizontalPlanes.lean`](Papers/arxiv_2605_11646/HorizontalPlanes.lean) | Section 4.2 (horizontal planes for `Λ = 0`) & vertical-plane remark (`Λ ≠ 0`) | `CyclicFoliation.hasHorizontalPlanes_of_hasParallelPlanes_of_camc_zero`, `CyclicFoliation.planeNormal_two_ne_zero_of_hasParallelPlanes_of_camc_ne_zero` |
| [`RotationalDirichlet.lean`](Papers/arxiv_2605_11646/RotationalDirichlet.lean) | Section 2 (Equation (11), Wulff shape) & Section 5 (Theorem 1.6, `Λ ≠ 0`) | `dirichletAnisotropicMeanCurvature_rotGraphParam_eq_iff`, `rotGraphParam_ode_sol_iff`, `isDirichletCAMCOn_wulffParaboloid`, `RevolutionFoliation.isAxisParallelToZ_of_isDirichletCAMC_ne_zero` |
| [`Classification.lean`](Papers/arxiv_2605_11646/Classification.lean) | Section 1 headline theorems, Erratum 1 disproofs & joint non-vacuity | `theorem_T1`, `theorem_T1_planar`, `theorem_T2`, `corollary_cor0`, `theorem_T3`, `theorem_ROT1`, `erratum_*`, `joint_nonvacuity_*` |

## Verification

All 15 leaf modules and the root umbrella compile cleanly under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`):

```bash
lake build
lake exe runLinter --no-build
lake exe module-system 'Papers.arxiv_2605_11646'
lake exe axioms --module 'Papers.arxiv_2605_11646'
```

## Formalization Notes

Source: Rafael López, *"Circles-foliated stationary surfaces of the Dirichlet energy"*,
`arXiv:2605.11646` (`circle-foliated-dirichlet-for-arxiv.tex`).

This file records literal compiled mathematical statements in `arXiv:2605.11646` that fail as
written under all standing assumptions of the paper, together with their formal counterexamples
(proved under standard Lean axioms) and sharp repairs.

---

### 1. Missing non-planar / distinct-planes hypothesis in Theorems 1.3, 1.6 (`Λ = 0`), and Corollary 1.4

- **Source locations**:
  - Theorem 1.3 (`circle-foliated-dirichlet-for-arxiv.tex:153-155`): claims that every cyclic
    anisotropic minimal surface (`Λ = 0`) has all foliation planes parallel to the
    `xy`-plane.
  - Corollary 1.4 (`circle-foliated-dirichlet-for-arxiv.tex:162-164`): classifies all
    cyclic anisotropic minimal surfaces via Theorems 1.2 and 1.3.
  - Theorem 1.6 (`circle-foliated-dirichlet-for-arxiv.tex:181-183`): claims that every
    CAMC surface of revolution has rotation axis parallel to the `z`-axis.
- **Discrepancy**: As noted in Section 2 (`circle-foliated-dirichlet-for-arxiv.tex:211`), *every*
  non-vertical plane in `ℝ³` has identically zero second fundamental form and therefore
  satisfies `Λ = 0` (`ν₃ ≠ 0`). Any punctured oblique plane—for instance,
  `{z = x} \ {0}`—is smoothly foliated by concentric circles around its tilted normal
  `v₃ = (-1/√2, 0, 1/√2)`, making it both a cyclic surface and a surface of
  revolution with `Λ = 0` whose foliation planes are not horizontal and whose rotation axis
  is not parallel to the `z`-axis. In Section 4.2 (`circle-foliated-dirichlet-for-arxiv.tex:595`),
  parametrizing the foliation in the form (12) requires the planes to vary rather than
  all coincide with a single plane.
- **Formal counterexamples (standard Lean axioms)**:
  - `Papers.arxiv_2605_11646.obliquePlaneFoliation` (in `RevolutionFoliation.lean`).
  - `Papers.arxiv_2605_11646.erratum_T2_obliquePlane_counterexample` (in `Classification.lean`):
    proves `obliquePlaneFoliation.toCyclicFoliation.IsDirichletCAMC 0`,
    `¬ obliquePlaneFoliation.toCyclicFoliation.HasHorizontalPlanes`, and
    `¬ obliquePlaneFoliation.toCyclicFoliation.HasDistinctPlanes`.
  - `Papers.arxiv_2605_11646.erratum_ROT1_obliquePlane_counterexample` (in `Classification.lean`):
    proves `obliquePlaneFoliation.toCyclicFoliation.IsDirichletCAMC 0` and
    `¬ IsAxisParallelToZ obliquePlaneFoliation.axisDir`.
- **Sharp repair**: Require that the foliation planes do not all coincide (`HasDistinctPlanes`)
  when `Λ = 0` (when `Λ ≠ 0`, `HasDistinctPlanes` holds automatically by
  `CyclicFoliation.hasDistinctPlanes_of_isDirichletCAMC_ne_zero`). All repaired statements are
  proved in `Papers.arxiv_2605_11646.theorem_T2`, `corollary_cor0`, and `theorem_ROT1`.

---

### 2. Missing vertical-reflection branch (`ε = -1`) in Theorem 1.2(2)(b)–(c)

- **Source locations**:
  - Theorem 1.2(2) (`circle-foliated-dirichlet-for-arxiv.tex:123-143`, Equations (3), (4), (5))
    and Section 3 (`circle-foliated-dirichlet-for-arxiv.tex:349-364`).
- **Discrepancy**: Integrating `r' = ± r √((λ² + μ²) r² + c₁)` yields two sign
  branches `ε ∈ {1, -1}` corresponding to `r' < 0` and `r' > 0`. For Type I
  (Equation (3), `c₁ < 0`), `cos(cs)` is even, so both branches coincide up to translation.
  For Types II (Equation (4), `c₁ = 0`) and III (Equation (5), `c₁ > 0`), the explicit
  formulas stated in Theorem 1.2(2) have `(d/ds)(1/r) > 0` (hence
  `r' < 0`) whenever `r > 0`, whereas the `ε = -1` branch has `(d/ds)(1/r) < 0`
  (hence `r' > 0`). Translations of `ℝ³` preserve the sign of `r'(s)`, so the
  `ε = -1` surfaces are not congruent by translation alone to any surface in
  Equations (3)–(5) (they are obtained after a reflection `(x, y, z) ↦ (x, y, -z)`
  in addition to translations).
- **Formal counterexample (standard Lean axioms)**:
  - `Papers.arxiv_2605_11646.typeIIIReflectedFoliation` (`s ∈ (-∞, 0)`,
    `a(s) = -coth s`, `b(s) = 0`, `r(s) = -1 / sinh s`) in `HorizontalErratum.lean`.
  - `Papers.arxiv_2605_11646.isDirichletCAMC_zero_typeIIIReflectedFoliation`,
    `not_isSurfaceOfRevolutionAround_typeIIIReflectedFoliation`, and
    `not_translate_of_paper_types_typeIIIReflectedFoliation` prove that this smooth horizontal-plane
    foliation is anisotropic minimal (`Λ = 0`), non-rotational, and not a translate of any
    surface in Equations (3)–(5).
- **Sharp repair**: Include the sign parameter `ε ∈ {1, -1}` in `typeIIProfile` and
  `typeIIIProfile` (equivalently, classify up to translations and horizontal-plane reflections
  `(x, y, z) ↦ (x, y, -z)`). Proved in `horizCircleFoliation_theorem_T1`,
  `cyclicFoliation_horizontal_theorem_T1`, and `theorem_T1`.

---

### 3. Typographical formulas in Theorem 3.2(5)

- **Source location**: Theorem 3.2(5) (`circle-foliated-dirichlet-for-arxiv.tex:388`).
- **Discrepancy**: Item (5) prints the vertical extension translations as
  `(x, y, z) ↦ (x, y, (2k+1)π/(2c))` (a constant-height projection rather than a vertical
  translation, which fails to preserve the extended surface) and prints the horizontal planes
  containing straight lines as `z = (2k+1)kπ/(2c)` (which evaluates to `z = 0` at `k = 0`, where
  `Σ̃_{λ,c}` intersects `{z = 0}` in a circle rather than a straight line).
- **Formal counterexamples (standard Lean axioms)**:
  - `Papers.arxiv_2605_11646.typeI_erratum_translation_formula_false` (in `RiemannTypeI.lean`):
    shows `(x, y, z) ↦ (x, y, (2k+1)π/(2c))` does not map `Σ_{λ,c}` into
    `Σ̃_{λ,c}`.
  - `Papers.arxiv_2605_11646.typeI_erratum_line_plane_formula_false` (in `RiemannTypeI.lean`):
    refutes the plane formula `z = (2k+1)kπ/(2c)` at `k = 0`.
- **Sharp repair**: The vertical translation group is `(x, y, z) ↦ (x, y, z + kπ/c)`
  (`k ∈ ℤ`), and the horizontal planes intersecting `Σ̃_{λ,c}` in
  straight lines are `z = (2k+1)π/(2c)`. Proved in `typeIExtendedSurface_symm_shift`,
  `typeIExtendedSurface_slice_line`, and `typeIExtendedSurface_slice_circle`.
