# Volume and Projection Inequalities II: Determinants and $L_p$-Sums (`arXiv:2608.24081`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Matthieu Fradelizi, Auttawich Manui, Cheikh Saliou Ndiaye, and Artem
Zvavitch, *Volume and Projection Inequalities II: Determinants and $L_p$-Sums*
(`arXiv:2608.24081`), verified without `sorry` under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Formalization Notes

None. (See `## Formalization Notes`.)

## Source & Attribution

- **Title**: *Volume and Projection Inequalities II: Determinants and $L_p$-Sums*
- **Author(s)**: Matthieu Fradelizi, Auttawich Manui, Cheikh Saliou Ndiaye, Artem Zvavitch
- **Copyright**: Copyright © 2026 Matthieu Fradelizi, Auttawich Manui, Cheikh Saliou Ndiaye, Artem Zvavitch (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2608.24081 (`arXiv:2608.24081v1`); arXiv math.MG (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Complete coverage**: All 16 core items from the compiled manuscript
  `Volume_Projection_II_Determinants_Lp_Sums.tex` (4 Problems, 4
  Theorems, 1 Proposition, and 7 Lemmas across Sections 1–3 and Appendix A) are formalized inside
  `namespace Papers.arxiv_2608_24081` on canonical `ConvexBody`, `lpMinkowskiSum`, `projArea`,
  `mixedSurfaceAreaMeasure`, `mixedVolume`, `fenchelConjugate`, and `EuclideanSpace ℝ (Fin n)`
  carriers.
- **Totalized division semantics**: For `WeakLpProjectionQuestion`, `StrongLpProjectionQuestion`,
  `StrongDeterminantQuestion`, and `WeakDeterminantQuestion`, ratios follow the paper's zero-ratio
  convention (`a / 0 = 0` in `ℝ`). In `ℝ²`, degenerate zero-projection bodies satisfy
  `K.projArea u = 0 → volume.real (K : Set _) = 0` (`volume_real_eq_zero_of_projArea_eq_zero`).

## Module Map

| Module | Source Coverage | Main Declarations |
|:--- |:--- |:--- |
| `Papers/arxiv_2608_24081.lean` | Umbrella re-export | Re-exports all 19 submodules |
| `ZonoidDefs.lean` | §1.1 (`lpZonotope`, `IsLpZonotope`, `IsLpZonoid`) | `lpZonotope`, `IsLpZonotope`, `IsLpZonoid`, `dist_lpMinkowskiSum_le`, `continuous_projArea_left` |
| `LpTaylorRemainder.lean` | §2.1 (`lem:p-taylor-remainder`) | `pTaylorRemainder_bound`, `second_deriv_bound_abs_rpow` |
| `PlanarCounterBodies.lean` | §2.1 counterexample family $A, B_t, K_t$ | `planarCounterA`, `planarCounterB`, `planarCounterK` |
| `PlanarSurfaceMeasureZero.lean` | §2.1 vertical tangent vanishing | `mixedSurfaceAreaMeasure_planarCounterK_zero_pair_eq_zero` |
| `LpTaylorAnd2D.lean` | §2.1 (`eq:claim-lp-2`, 2D strong failure) | `tendsto_volume_planarCounter_sub_div_rpow`, `exists_planar_strong_lp_counterexample` |
| `LpProductFubini.lean` | §2.1 product Fubini formula | `lpBallSliceConstant`, `volume_real_lpMinkowskiSum_lpUnitBall` |
| `LpProjectionStrong.lean` | §1.1 & §2.1 (`ques:ratio-Lp-zonoid`, `thm:ratio-Lp-zonoid`) | `StrongLpProjectionQuestion`, `exists_strong_lp_projection_counterexample`, `not_strongLpProjectionQuestion` |
| `DualityMapScalar.lean` | Appendix A scalar Mazur estimate | `signedPower`, `scalar_mazur_ineq` |
| `DualityMap.lean` | §2.2 & Appendix A (`lem:mazur-map-section`) | `lpNorm`, `dualityMap`, `dualityMap_holder_bound` |
| `PlanarLegendre.lean` | §2.2 Legendre transform & $L_p$-zonotope chords | `chordSlice`, `chordLen`, `chordLen_eq_neg_fenchelConjugate`, `antitoneOn_chordLen_div_lpZonotope` |
| `PlanarChord.lean` | §2.2 (`lem:chord-speed-planar-section`, `prop:horizontal-segment-planar-section`) | `antitoneOn_chordLen_div`, `coe_lpMinkowskiSum_symmSegment`, `horizontal_segment_planar_section` |
| `LpProjectionWeak.lean` | §1.1 & §2.2 (`ques:ratio-Lp-zonoid_weak`, `thm:ratio-Lp-zonoidwekk`) | `WeakLpProjectionQuestion`, `lpProjection_weak_finTwo`, `weakLpProjectionQuestion_finTwo` |
| `DeterminantDefs.lean` | §1.2 (`eq:determinant-ratio-intro`) | `fullAbsDet`, `projAbsDet`, `determinantRatio`, `determinantRatio_map_orth`, `determinantRatio_map_linearEquiv` |
| `DeterminantLift.lean` | §1.2, §3.1 & §3.3 (`ques:p-determinant`, `ques:p-determinant-weak`, lifting) | `StrongDeterminantQuestion`, `WeakDeterminantQuestion`, `insert_one_basisLast_num_den`, `insert_two_basisLast_num_den` |
| `DeterminantStrongPlanar.lean` | §3.2 (`lem:laplace`, $n = 2$ `thm:determinant-ineq-2`) | `rpow_eq_const_mul_integral_one_sub_cos`, `determinantRatio_strong_finTwo`, `strongDeterminantQuestion_finTwo` |
| `DeterminantStrong.lean` | §3.1 ($n \ge 3$ `thm:determinant-ineq-2`) | `exists_determinantRatio_strong_counterexample`, `not_strongDeterminantQuestion_of_three_le`, `strongDeterminantQuestion_iff_dim_eq_two` |
| `DeterminantWeakCounter.lean` | §3.3 weak counterexamples | `exists_determinantRatio_weak_counterexample_gt_one`, `exists_determinantRatio_weak_counterexample_lt_one`, `not_weakDeterminantQuestion_gt_one`, `not_weakDeterminantQuestion_four_le` |
| `DeterminantWeakAlgebra.lean` | §3.3 (`lem:representation-p-01`, `lem:desired-ineq-12-01`, `lem:desired-ineq-12`) | `stripIndicator`, `stripMeasure`, `rpow_abs_sub_eq_integral_stripMeasure`, `abs_det_finThree_ones_eq_sum_triExcess`, `abs_det_finThree_ones_rpow_le_integral_stripMeasure`, `binary_weighted_det_ineq_one` |
| `DeterminantWeak.lean` | §3.3 ($n = 3$ affirmative step & `thm:determinant-ineq-weak`) | `determinantRatio_weak_finThree`, `weakDeterminantQuestion_finThree`, `thm_determinant_ineq_weak` |

## Source Correspondence

- **Section 1.1 (`ques:ratio-Lp-zonoid`, `thm:ratio-Lp-zonoid`)**: `LpProjectionStrong.lean`,
  `ZonoidDefs.lean`.
- **Section 1.1 (`ques:ratio-Lp-zonoid_weak`, `thm:ratio-Lp-zonoidwekk`)**: `LpProjectionWeak.lean`.
- **Section 1.2 (`eq:determinant-ratio-intro`, `ques:p-determinant`, `ques:p-determinant-weak`)**:
  `DeterminantDefs.lean`, `DeterminantLift.lean`.
- **Section 2.1 (`lem:p-taylor-remainder`, `eq:claim-lp-2`, higher-dimensional lift)**:
  `LpTaylorRemainder.lean`, `PlanarCounterBodies.lean`, `PlanarSurfaceMeasureZero.lean`,
  `LpTaylorAnd2D.lean`, `LpProductFubini.lean`, `LpProjectionStrong.lean`.
- **Section 2.2 & Appendix A (`lem:mazur-map-section`, `lem:chord-speed-planar-section`,
  `prop:horizontal-segment-planar-section`, proof of `thm:ratio-Lp-zonoidwekk`)**:
  `DualityMapScalar.lean`, `DualityMap.lean`, `PlanarLegendre.lean`, `PlanarChord.lean`,
  `LpProjectionWeak.lean`.
- **Section 3.1–3.2 (`thm:determinant-ineq-2`, `lem:laplace`)**: `DeterminantStrongPlanar.lean`,
  `DeterminantStrong.lean`.
- **Section 3.3 (`thm:determinant-ineq-weak`, `lem:representation-p-01`, `lem:desired-ineq-12-01`,
  `lem:desired-ineq-12`)**: `DeterminantWeakCounter.lean`, `DeterminantWeakAlgebra.lean`,
  `DeterminantWeak.lean`.
