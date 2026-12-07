# A Wild Steiner-Lehmus Chase (`arXiv:2601.15591v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete Lean 4 formalization under standard Lean axioms of Eric L. Grinberg and Mehmet Z. Orhon, *A Wild Steiner-Lehmus Chase: Being A Side-By-Side Proof of the Steiner-Lehmus Equal Bisectors Theorem* (`arXiv:2601.15591v1`, *Mathematical Gazette*, published online 20 January 2026).

## Formalization Notes

Source examined: `2023_08_21_steiner_lehmus_-grinberg_orhon.tex` (`arXiv:2601.15591v1`, *A Wild Steiner-Lehmus Chase*, by Eric L. Grinberg and Mehmet Z. Orhon).

None. All compiled mathematical definitions, constructions, intermediate identities, and theorem statements in `arXiv:2601.15591v1` hold as stated when formalized in Euclidean affine geometry.

## Source & Attribution

- **Title**: *A Wild Steiner-Lehmus Chase*
- **Author(s)**: Eric L. Grinberg, Mehmet Z. Orhon
- **Copyright**: Copyright © 2026 Eric L. Grinberg, Mehmet Z. Orhon (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2601.15591 (`arXiv:2601.15591v1`); DOI: https://doi.org/10.1080/00255572.2025.2594896; Mathematical Gazette, published online 20 January, 2026
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Canonical Carriers

All formalizable mathematical definitions, geometric constructions, intermediate Law-of-Sines identities, the main strict-inequality theorem (*"The larger angle has the smaller bisector"*), and the equal-bisectors Steiner–Lehmus corollary from `arXiv:2601.15591v1` are formalized unconditionally in Lean 4 over arbitrary real inner product spaces and Euclidean affine torsors (`[NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace P] [NormedAddTorsor V P]`) using Mathlib's `Affine.Triangle`, `EuclideanGeometry.angle`, `EuclideanGeometry.reflection`, `AffineSubspace.perpBisector`, and `PaperLib.Geometry.Euclidean.AngleBisector`'s canonical `EuclideanGeometry.angleBisectorPoint` carrier, with zero `sorry`s and zero additional axioms. Historical commentary in Sections 1, 2, 4, 5, 6, and 7 contains no formal theorem statements.

## Module Structure & Paper Correspondence

All Lean declarations reside inside `namespace Papers.arxiv_2601_15591` and are re-exported by `Papers/arxiv_2601_15591.lean`:

| Module | Paper Reference (`arXiv:2601.15591v1`) | Main Lean Declarations |
|:--- |:--- |:--- |
| `Papers/arxiv_2601_15591/InternalBisector.lean` | Section 3 (lines 144–175, 225–236): internal angle bisectors `ℓ`, `ℓ'` (via canonical `EuclideanGeometry.angleBisectorPoint`) and angle-dividing cevians | `internalBisectorFoot`, `internalBisectorLength`, `angleDividingPoint`, `angle_internalBisectorFoot_left`, `angle_internalBisectorFoot_right`, `existsUnique_internalBisectorFoot`, `angle_angleDividingPoint_left`, `angle_angleDividingPoint_right`, `existsUnique_angleDividingPoint` |
| `Papers/arxiv_2601_15591/SideBySideChase.lean` | Section 3 (lines 149–253), Figures 1–3, Equation `(1)`: `ℓ`-upper/`ℓ`-lower angles, perpendicular-bisector reflection of `△ A E B`, comparison point `D`, and `ℓ < dist A D < ℓ'` | `reflectedBisectorFoot`, `comparisonPoint`, `angle_upper_bisector_add_gammaPrime_eq_pi`, `angle_lower_bisector_eq_gammaPrime`, `law_of_sines_lower_triangle`, `angle_comparisonPoint_upper`, `existsUnique_comparisonPoint`, `angle_comparisonPoint_eq_gammaPrime`, `law_of_sines_comparison_triangle`, `dist_comparisonPoint_eq`, `internalBisectorLength_lt_dist_comparisonPoint`, `dist_comparisonPoint_lt_internalBisectorLength` |
| `Papers/arxiv_2601_15591/SteinerLehmus.lean` | Abstract (line 80), Section 1 (line 92), Section 3 (`Theorem*`, lines 134–141, 247–255) | `steiner_lehmus_bisector_lt`, `steiner_lehmus_bisector_lt_of_sbtw`, `steiner_lehmus_bisector_lt_iff`, `steiner_lehmus_eq_bisectors`, `steiner_lehmus_eq_bisectors_of_sbtw`, `triangle_steiner_lehmus_bisector_lt`, `triangle_steiner_lehmus_eq_bisectors`, `scalene_example_witness`, `isosceles_example_witness` |
