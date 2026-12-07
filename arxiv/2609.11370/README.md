# Average Chord Lengths in a Triangle (`arXiv:2609.11370v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Stanley Rabinowitz, *Average Chord Lengths in a Triangle* (`arXiv:2609.11370v1`).

## Formalization Notes

Stanley Rabinowitz, *"Average Chord Lengths in a Triangle"*, `arXiv:2609.11370v1` (`average-chord-lengths-triangle.tex`).

None.

## Source & Attribution

- **Title**: *Average Chord Lengths in a Triangle*
- **Author(s)**: Stanley Rabinowitz
- **Copyright**: Copyright © 2026 Stanley Rabinowitz (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.11370 (`arXiv:2609.11370v1`); arXiv math.GM (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope & Verification Status

All compiled definitions, lemmas, propositions, corollaries, examples, and main theorems across Sections 1–7 of `arXiv:2609.11370v1` (`average-chord-lengths-triangle.tex`) are formalized inside `namespace Papers.arxiv_2609_11370` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry` placeholders and zero additional axioms.

For any nondegenerate planar triangle $T$ (`Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))`) of perimeter $p$ and any interior point $P \in T$, the average chord length

$$M_T(P) = \frac{1}{\pi}\int_0^\pi \ell_P(\theta)\,d\theta$$

satisfies the explicit formula

$$M_T(P) = \frac{1}{\pi}\sum_{\mathrm{cyc}} d_a \log\frac{PB + PC + a}{PB + PC - a}
  = \frac{2}{\pi}\sum_{\mathrm{cyc}} d_a\,\mathrm{artanh}\frac{a}{PB + PC},$$

and the sharp isoperimetric upper bound

$$M_T(P) \le \frac{p}{\pi\sqrt{3}}\log(2 + \sqrt{3}),$$

with equality if and only if $T$ is equilateral and $P$ is its center.

All geometric carriers and analytic primitives are stated directly on canonical `Mathlib`, `TauCeti`, and `PaperLib` types: `EuclideanSpace ℝ (Fin 2)`, `Affine.Triangle`, `TauCeti.steinerSymmetrization`, `Convex.radialFun`, `Convex.IsStarBody`, and `Convex.dualMixedVolume`.

## Module & Source Correspondence

| Lean Module | Source (`average-chord-lengths-triangle.tex`, `arXiv:2609.11370v1`) | Key Declarations (`Papers.arxiv_2609_11370`) |
|:--- |:--- |:--- |
| [Defs.lean](Papers/arxiv_2609_11370/Defs.lean) | Sections 1–4 and Section 7 definitions | `Plane`, `PlaneTriangle`, `vertA`–`vertC`, `sideA`–`sideC`, `perim`, `semiperim`, `area`, `inrad`, `circumrad`, `angleA`–`angleC`, `altA`–`altC`, `medA`–`medC`, `distSideA`–`distSideC`, `IsEquilateral`, `dirVec`, `rayRadius`, `chordLen`, `avgChordLen`, `potentialIntegral`, `incenterPt`, `centroidPt`, `symmedianPt`, `nagelPt`, `gergonnePt`, `mittenpunktPt`, `dualQuermass` |
| [TriangleGeometry.lean](Papers/arxiv_2609_11370/TriangleGeometry.lean) | Sections 2–5 Euclidean triangle identities and center coordinates (including the Section 4.3 table) | `sideA_pos`–`medC_pos`, `angleA_add_angleB_add_angleC`, `sideA_sq_eq`–`sideC_sq_eq`, `two_mul_area_eq_sideA_mul_altA`, `area_eq_inrad_mul_semiperim`, `area_sq_eq_heron`, `area_eq_prod_sides_div_four_circumrad`, `semiperim_eq_inrad_mul_sum_cot_half`, `four_mul_medA_sq`–`four_mul_medC_sq`, `barycentricPoint_mem_interior`, `distSideA_incenterPt`–`distSideC_mittenpunktPt`, `dist_centroidPt_vertA`–`dist_symmedianPt_vertC`, `isEquilateral_iff_angles`, `incenterPt_eq_centroidPt_of_isEquilateral`, `inrad_eq_of_isEquilateral` |
| [RadialAndGeneral.lean](Papers/arxiv_2609_11370/RadialAndGeneral.lean) | Section 3 (`lem:radial`, `thm:general`, lines 153–252) | `rayRadius_pos_of_mem_interior`, `continuous_rayRadius_of_mem_interior`, `avgChordLen_eq_integral_two_pi`, `integral_rayRadius_sq_eq_two_mul_area`, `pi_mul_avgChordLen_eq_potentialIntegral`, `integral_inv_cos_baseAngles`, `cot_half_mul_cot_half_eq`, `rayRadius_eq_distSideA_div_cos`, `avgChordLen_eq_sum_log`, `avgChordLen_eq_sum_artanh` |
| [Centers.lean](Papers/arxiv_2609_11370/Centers.lean) | Section 2 (Incenter Proposition, equilateral & $3\text{--}4\text{--}5$ formulas) and Section 4 (`prop:centroid`, `prop:symmedian`, Sections 4.3–4.4) | `avgChordLen_incenterPt`, `avgChordLen_incenterPt_of_isEquilateral`, `avgChordLen_centroidPt_of_isEquilateral`, `avgChordLen_centroidPt`, `symmedian_denom_pos`, `avgChordLen_symmedianPt`, `avgChordLen_mittenpunktPt`, `avgChordLen_nagelPt`, `avgChordLen_gergonnePt`, `triangle345`, `avgChordLen_incenterPt_345_arsinh`, `avgChordLen_*_345_approx`, `avgChordLen_345_strict_order` |
| [Symmetrization.lean](Papers/arxiv_2609_11370/Symmetrization.lean) | Section 5 (`lem:symm`, lines 415–481) and Section 7 centroid invariance (line 704) | `unitBC`, `normalBC`, `footBC`, `symmTriangleA`, `symmTriangleB`, `symmTriangleC`, `vadd_interior_symmTriangleA`, `vadd_closedInterior_symmTriangleA_eq_closure`, `symmTriangleA_isIsosceles`, `sideA_symmTriangleA`, `altA_symmTriangleA`, `area_symmTriangleA`, `mem_closedInterior_symmTriangleA`, `perim_symmTriangleA_le`, `perim_symmTriangleA_eq_iff`, `potentialIntegral_symmTriangleA_ge`, `potentialIntegral_symmTriangleA_eq_iff`, `centroidPt_symmTriangleA_of_eq` |
| [MainTheorem.lean](Papers/arxiv_2609_11370/MainTheorem.lean) | Section 5 (`lem:area-bound`, `thm:main`, Corollary, and Jensen Remark, lines 394–635) | `potentialIntegral_le_two_mul_sqrt_pi_mul_area`, `potentialIntegral_homothety`, `avgChordLen_eq_of_isEquilateral`, `potentialIntegral_le_of_mem_closedInterior`, `potentialIntegral_eq_iff_of_mem_closedInterior`, `avgChordLen_le`, `avgChordLen_eq_iff`, `avgChordLen_centers_le`, `avgChordLen_center_eq_iff`, `jensenConst`, `jensenFun`, `deriv2_jensenFun_neg`, `strictConcaveOn_jensenFun`, `avgChordLen_incenterPt_le_via_jensen` |
| [MaxPoint.lean](Papers/arxiv_2609_11370/MaxPoint.lean) | Section 6 (Abraham–Kovač point of maximum average chord, lines 636–666) | `isMaxOn_avgChordLen_iff_isMaxOn_potentialIntegral`, `isMaxOn_avgChordLen_iff`, `exists_isMaxOn_avgChordLen_interior` |
| [DualQuermass.lean](Papers/arxiv_2609_11370/DualQuermass.lean) | Section 7 (Dual quermassintegrals and centroid radial-power extremality, lines 667–716) | `avgChordLen_eq_dualQuermass`, `integral_rayRadius_rpow_eq`, `integral_rayRadius_rpow_le_area`, `integral_rayRadius_centroidPt_rpow_le` |
| [../arxiv-2609.11370.lean](Papers/arxiv_2609_11370/) | Umbrella module re-exporting all paper formalization modules | Re-exports `Defs`, `TriangleGeometry`, `RadialAndGeneral`, `Centers`, `Symmetrization`, `MainTheorem`, `MaxPoint`, `DualQuermass` |
