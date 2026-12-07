# The Chromatic Number of Euclidean Space with Dense Color Classes

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Maxim Didin and Vsevolod Voronov, *"The chromatic number of Euclidean
space with dense color classes"* (`arXiv:2607.19946`, submitted 2026-07-22; compiled source
`main.tex` lines `1–578`, excluding `%`-commented draft lines
`366–417`).

## Formalization Notes

See `## Formalization Notes` (`None.`).

## Source & Attribution

- **Title**: *The chromatic number of Euclidean space with dense color classes*
- **Author(s)**: Maxim Didin, Vsevolod Voronov
- **Copyright**: Copyright © 2026 Maxim Didin, Vsevolod Voronov (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2607.19946 (`arXiv:2607.19946v1`); arXiv math.CO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Axioms**: Every theorem and lemma is proved under standard Lean axioms (`propext`,
  `Classical.choice`, `Quot.sound`), with zero `sorry`, zero extra axioms, and zero external
  axiomatic pillars. Open questions (`Question1`, `Question2`, `Question3*`) and the typical-norm
  conjecture (`SimpleGraph.TypicalNormDenseChromaticConjecture`) are formulated as `Prop`
  predicates and passed explicitly as hypotheses where conditional implications are proved.
- **Carriers**: Shared ambient unit-distance graph, everywhere-dense coloring, and Minkowski-norm
  definitions (`SimpleGraph.unitDistGraph`, `SimpleGraph.denseUnitChromaticNumber`,
  `SimpleGraph.realDenseTwoColoring`, `SimpleGraph.MinkowskiNorm`, `SimpleGraph.MinkowskiSpace`,
  `SimpleGraph.TypicalNormDenseChromaticConjecture`) are imported from
  `PaperLib.Combinatorics.SmallUnitDistance.Basic` and
  `PaperLib.Combinatorics.SmallUnitDistance.DenseColoring`.
- **Two-fold planar cover (`Claim 2`)**: The paper cites J. Parts (`arXiv:2206.12630`) and depicts
  an 11-color 2-fold covering in Figure 1 (`parts.png`, not bundled in the LaTeX source archive).
  `PlaneTwelve.lean` formalizes the general 2-fold cover reduction
  (`denseUnitChromaticNumber_euclidean_le_add_one_of_twoFold_cover`) and constructs an explicit
  periodic unit-distance-free 2-fold 11-cover (`planeTwoFoldCover`) certified over a finite integer
  quadtree to obtain `χ_ed(ℝ^2) ≤ 12`.
- **Compiled source boundary**: Only compiled statements from `main.tex` (`1–578`, excluding
  `%`-commented lines `366–417`) are formalized; the commented-out draft conjecture on circle
  equivalence classes is excluded, while the compiled Question 2 (`main.tex:543–557`) and its
  conditional `χ_ed(ℝ^2) ≤ 10` corollary are formalized in `OpenQuestions.lean`.

## Module Overview

| Section / Result | Source (`main.tex`) | Module | Key Declarations |
|:--- |:--- |:--- |:--- |
| Defs 1–3, `χ ≤ χ_ed`, dense indep. nets | `51–90`, `157–170` | `Basic.lean` | `CoordAlgIndep`, `IndexedCoordsAlgIndep`, `exists_countable_dense_indexedCoordsAlgIndep`, `chromaticNumber_subset_le_denseUnitChromaticNumber` |
| Claim 1: `χ_ed(S^2_{√2/2}) ≤ 9` | `98–139` | `SphereNine.lean` | `criticalSphere`, `octahedralFourColoring`, `padicDominantSphereSet`, `sphereOrthInter`, `denseUnitChromaticNumber_criticalSphere_le_nine` |
| Theorem 1: `χ_ed(ℝ^n) ≤ n χ(ℝ^n) + 1` | `147–245` | `MainTheorem.lean` | `shiftedLayer`, `sphereFamilyInter`, `dense_sphereFamilyInter`, `unitDistFree_sphereTupleInter`, `denseUnitChromaticNumber_le_nat_mul_chromaticNumber_add_one` |
| Claim 2: `χ_ed(ℝ^2) ≤ 12` | `247–296` | `PlaneTwelve.lean` | `denseUnitChromaticNumber_euclidean_le_add_one_of_twoFold_cover`, `planeTwoFoldCover`, `denseUnitChromaticNumber_euclidean_two_le_twelve` |
| Claims 3–4: strip & box chromatic gaps | `299–365` | `StripGap.lean` | `stripBox`, `chromaticNumber_unitDistGraph_stripBox`, `chromaticNumber_unitDistGraph_strip`, `claim3_four_le_denseUnitChromaticNumber_strip`, `claim4_le_denseUnitChromaticNumber_stripBox` |
| Claim 6 (algebraic setup): `ℓ_p` spheres | `480–493` | `LpBasics.lean` | `sphereFamilyInterLp`, `sphereTupleInterLp`, `unitDistFreeLp_of_indexedCoordsAlgIndep` |
| Claim 6 (elimination): resultant irreducibility | `480–493` | `LpRatPoly.lean` | `shiftPoly`, `shiftedPairPoly`, `shiftedPairPoly_eval_eq_zero`, `shiftedPairPoly_irreducible_ratFunc` |
| Claim 6 (density): `1 ≤ p < ∞` | `480–493` | `LpDensity.lean` | `dense_sphereFamilyInterLp` |
| Claim 6 (`p = 1` freeness) | `480–493` | `LpOneFreeness.lean` | `unitDistFreeLp_sphereTupleInter_one` |
| Claim 6 (rational `p > 1` freeness) | `480–493` | `LpRatFreeness.lean` | `unitDistFreeLp_sphereTupleInter_gt_one` |
| Claims 5–6 & Typical-Norm Conjecture | `419–511` | `OtherNorms.lean` | `denseUnitChromaticNumber_piLp_top_eq`, `chromaticNumber_unitDistGraph_piLp_top_eq`, `denseUnitChromaticNumber_supMinkowskiSpace_eq`, `denseUnitChromaticNumber_piLp_rat_le_nat_mul_chromaticNumber_add_one`, `typicalNormDenseChromaticConjectureAt_dim_zero`, `typicalNormDenseChromaticConjectureAt_dim_one`, `typicalNormDenseChromaticConjecture_dim_spec` |
| Questions 1–3 | `513–568` | `OpenQuestions.lean` | `pairBallSet`, `three_le_denseUnitChromaticNumber_pairBallSet`, `denseUnitChromaticNumber_pairBallSet_le_four`, `Question1`, `pairBallSet_limit_exists`, `circleUnion`, `Question2`, `denseUnitChromaticNumber_real_two_le_ten_of_question2`, `Question3Euclidean`, `Question3Normed`, `Question3Subset`, `not_denseUnitChromaticNumber_lt_chromaticNumber` |
