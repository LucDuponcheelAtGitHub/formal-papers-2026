# Short Proofs for the Minimum Number of Determined Circles (`arXiv:2610.18918v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical results in *Short Proofs for the Minimum Number of Determined Circles* (`arXiv:2610.18918v1`) by Stijn Cambie, Denis Paliy, and Rafał Wrona.

## Source & Attribution

- **Title**: *Short Proofs for the Minimum Number of Determined Circles*
- **Author(s)**: Stijn Cambie, Denis Paliy, Rafał Wrona
- **Copyright**: Copyright © 2026 Stijn Cambie, Denis Paliy, Rafał Wrona (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2610.18918 (`arXiv:2610.18918v1`); arXiv math.HO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All formalized theorems are proved in Lean 4 (`v4.36.0`, `module` system) inside `namespace Papers.arxiv_2610_18918` using only the standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

- **Included**: All definitions, constructions, lemmas, and theorems proved in `arXiv:2610.18918v1` (Sections 1–3), culminating in `Papers.arxiv_2610_18918.erdos_506_main` (`f(8) = 17` and `f(n) = g(n)` for every `n ≥ 15`).
- **Scope boundary**: As noted in Section 1 of `arXiv:2610.18918v1`, the small-case values `n = 7` and `9 ≤ n ≤ 14` of the full Erdős Problem 506 classification rely on external case-analysis and computational literature not proved in the paper and are not formalized here.

## Section-to-Module Correspondence

| Source Section (`arXiv:2610.18918v1`) | Lean Module | Key Declarations (`Papers.arxiv_2610_18918`) |
|:--- |:--- |:--- |
| Section 1: Admissibility, `C(P)`, `f(n)`, `g(n)`, standard construction | `Papers/arxiv_2610_18918/Defs.lean` | `IsPlanarLine`, `IsAdmissible`, `circumcircle`, `determinedCircles`, `determinedCirclesCount`, `upperBoundCircles`, `minDeterminedCircles`, `standardConfig`, `card_standardConfig`, `isAdmissible_standardConfig`, `determinedCirclesCount_standardConfig`, `minDeterminedCircles_le_upperBoundCircles` |
| Sections 2 & 3: Planar inversion, circle–line bijection, carrier lower bounds | `Papers/arxiv_2610_18918/Inversion.lean` | `circlePointCount`, `invertMap`, `invertErase`, `circleToLine`, `lineToCircle`, `not_collinear_invertErase`, `card_circlesThrough_eq_linesAvoiding`, `card_linesThrough_eq`, `sum_inv_linePointCount_add_one_eq_determinedCirclesCount`, `determinedCirclesCount_ge_carrierBound`, `four_mul_determinedCirclesCount_ge_carrierPoly`, `nineteen_le_determinedCirclesCount_of_five_le_carrier`, `upperBoundCircles_le_of_carrier` |
| Section 2: Seven-point lemma and `n = 8` lower bound | `Papers/arxiv_2610_18918/EightPoints.lean` | `linesThroughWithCount`, `seven_points_three_point_lines`, `not_collinear_of_mem_sphere`, `eight_points_determinedCirclesCount_ge` |
| Section 2: Explicit 8-point `ℚ(√7)` witness and `f(8) = 17` | `Papers/arxiv_2610_18918/EightPointWitness.lean` | `eightPointConfig`, `card_eightPointConfig`, `isAdmissible_eightPointConfig`, `determinedCirclesCount_eightPointConfig`, `minDeterminedCircles_eight` |
| Sections 1 & 3: Pointed Melchior inequality, `n ≥ 15` bound, main theorem | `Papers/arxiv_2610_18918/LargeN.lean` | `pointed_melchior_inequality`, `large_n_determinedCirclesCount_ge`, `minDeterminedCircles_eq_upperBoundCircles`, `erdos_506_main` |
| Umbrella export | `Papers/arxiv_2610_18918.lean` | Re-exports all five modules above |
