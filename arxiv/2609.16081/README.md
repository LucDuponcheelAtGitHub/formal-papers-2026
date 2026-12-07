# Largest Circle Enclosing Exactly $n$ Interior Lattice Points. II

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

1. **Section 1, list item (d), `arxiv2.tex:92` (`R_3` value)**
   - **Note**: `arXiv:2609.16081v1` line 92 prints `(d) R_3 = 5\sqrt{2}/3`. Any circle in $\mathbb{R}^2$ of radius $5\sqrt{2}/3$ encloses at least $4$ interior lattice points (every unit square containing the center has corner distance at most $\sqrt{2} < 5\sqrt{2}/3$), so no $3$-enclosing circle of radius $5\sqrt{2}/3$ exists. The circumcircle of $(-1, 0), (0, -1), (1, 1)$ centered at $(1/6, 1/6)$—depicted in the fourth panel of `CircleR0-4.jpg`—encloses $\{(0, 0), (1, 0), (0, 1)\}$ and has radius $R_3 = 5\sqrt{2}/6$.
   - **Formalization**:
     - Disproof of $r = 5\sqrt{2}/3$: `Papers.arxiv_2609_16081.no_three_enclosing_circle_radius_five_sqrt_two_div_three` in [`Examples.lean`](Papers/arxiv_2609_16081/Examples.lean).
     - Sharp witness for $r = 5\sqrt{2}/6$: `Papers.arxiv_2609_16081.circle_three_witness` in [`Examples.lean`](Papers/arxiv_2609_16081/Examples.lean).

2. **Section 6, Theorem 19 (`arxiv2.tex:540`)**
   - **Note**: `arXiv:2609.16081v1` line 540 states that a planar MAC circle must have three decorations forming an *acute* triangle, whereas the proof (and line 555 of `arxiv2.tex`) uses *non-obtuse* triangles (allowing right triangles). For the MAC number $n = 0$, the unique MAC circle $M_0$ centered at $(1/2, 1/2)$ of radius $\sqrt{2}/2$ has four decorations $(0, 0), (1, 0), (0, 1), (1, 1)$ forming a unit square, so every triple of decorations forms a right triangle rather than a strictly acute triangle.
   - **Formalization**: Formalized over largest lattice $n$-circles (`maxLatticeRadius 2 n`) with `IsNonObtuseTriangle2` in `Papers.arxiv_2609_16081.not_isMAC_of_no_nonobtuse_decoration_triangle` in [`SemicircleCriterion.lean`](Papers/arxiv_2609_16081/SemicircleCriterion.lean), together with the explicit $n = 0$ counterexample to the literal *acute* wording in `Papers.arxiv_2609_16081.isMAC_zero_and_no_acute_decoration_triangle` and `Papers.arxiv_2609_16081.circle_zero_witness` in [`Examples.lean`](Papers/arxiv_2609_16081/Examples.lean).

3. **Section 7, Lemma 21(c) (`arxiv2.tex:568, 584`)**
   - **Note**: Under the preprint's literal definition of a lattice sphere in $\mathbb{R}^d$ (`arxiv2.tex:568`, requiring at least $d + 1$ lattice points on the boundary without requiring affine independence), in dimensions $d \ge 3$ coplanar decorations allow continuous families of lattice spheres yielding open intervals in `latticeEnclosingRadii d n` (for instance, `latticeEnclosingRadii 3 0` contains $(\sqrt{2}/2, \sqrt{3}/2)$). Thus, for $d \ge 3$, "the radius of the largest lattice $n$-enclosing sphere" requires either assuming that a maximum radius `IsGreatest (latticeEnclosingRadii d n) r` is attained or strengthening lattice spheres to carry $d + 1$ affinely independent decorations (`IsAffIndepLatticeSphere`, which coincides with `IsLatticeSphere` when $d = 2$ and holds for every $d$-MAC sphere).
   - **Formalization**:
     - Conditional literal version assuming `IsGreatest (latticeEnclosingRadii d n) r`: `Papers.arxiv_2609_16081.radius_lt_lubor_iff_not_isDMAC_of_isGreatest` in [`MainTheorems.lean`](Papers/arxiv_2609_16081/MainTheorems.lean).
     - Unconditional planar version ($d = 2$): `Papers.arxiv_2609_16081.maxLatticeRadius_two_lt_iff_not_isMAC` in [`MainTheorems.lean`](Papers/arxiv_2609_16081/MainTheorems.lean).
     - Unconditional higher-dimensional version ($d \ge 2$) for non-degenerate (affinely independent) lattice spheres: `Papers.arxiv_2609_16081.maxAffIndepLatticeRadius_lt_iff_not_isDMAC` in [`MainTheorems.lean`](Papers/arxiv_2609_16081/MainTheorems.lean), together with the $d = 3$ infinite-radii witness `Papers.arxiv_2609_16081.section7_three_dim_zero_latticeEnclosingRadii_infinite` in [`Examples.lean`](Papers/arxiv_2609_16081/Examples.lean).

## Source & Attribution

- **Title**: *Largest Circle Enclosing Exactly $n$ Interior Lattice Points. II*
- **Author(s)**: Jianqiang Zhao
- **Copyright**: Copyright © 2026 Jianqiang Zhao (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.16081 (`arXiv:2609.16081v1`); arXiv math.GM (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Foundations

This formalization covers all proved mathematical definitions, lemmas, propositions, theorems,
corollaries, and explicit counterexamples/witnesses of `arXiv:2609.16081v1` in Lean 4 under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

- **Canonical carriers**: Ambient Euclidean spaces `EuclideanSpace ℝ (Fin d)` and
  `EuclideanSpace ℝ (Fin 2)`, metric balls and spheres (`Metric.ball`, `Metric.sphere`,
  `Metric.closedBall`), ball volume formula (`InnerProductSpace.volume_ball`), Blichfeldt
  lattice-shift counting (`EuclideanGeometry.exists_zspan_shift_ncard_ge`), and `PythagoreanTriple`.
- **Computational tables**: Large finite numerical tables and exhaustive floating-point searches
  over $n \le 2700$ reported in Sections 4–7 are not re-executed; instead, the structural criteria
  underlying those searches (`isMAC_iff_forall_Ico_maxLatticeRadius_le`,
  `not_isMAC_of_no_nonobtuse_decoration_triangle`) and the highlighted witnesses ($n = 0, 1, 2, 3,
  4, 5, 6, 7, 56, 60, 230, 322, 336, 941$ and $d = 3, n = 16$) are proved formally.

## Conditional Hypotheses

All open conjectures stated in the source preprint (`arXiv:2609.16081v1`) are formalized as named
`: Prop` predicates in [`Defs.lean`](Papers/arxiv_2609_16081/Defs.lean) rather than Lean `axiom`s,
and are passed explicitly as hypotheses wherever a result depends on them:

- `ExistsVolNEnclosingSphereConjecture d` (Conjecture 25(a), `arxiv2.tex:644-646`): asserts that
  for every $n \ge 1$ there exists an $n$-enclosing $(d-1)$-sphere in $\mathbb{R}^d$ of $d$-ball
  volume $n$. Passed explicitly as `(hconj : ExistsVolNEnclosingSphereConjecture d)` in
  `Papers.arxiv_2609_16081.lubor_dim_bounds_of_conjecture` and
  `Papers.arxiv_2609_16081.lubor_dim_bounds_of_transcendental_pi`
  ([`HigherDimBounds.lean`](Papers/arxiv_2609_16081/HigherDimBounds.lean)) to upgrade the
  unconditional non-strict lower bound in `lubor_dim_bounds` to the strict lower bound
  $(n \Gamma(d/2+1))^{1/d}/\sqrt{\pi} < R_n^{(d)}$ for all $d \ge 2$ and $n \ge 0$ (while
  `Transcendental ℚ Real.pi` is discharged unconditionally via `TauCeti.transcendental_pi`). For
  $d = 2$, the strict lower bound holds unconditionally (`lubor_two_bounds`).
- **Remaining open-conjecture `: Prop` predicates** (`Defs.lean`):
  `NonMACInfinitelyManyConjecture` (Conjecture 3), `PythagorasStrongMACOddPrimeConjecture`
  (Conjecture 4), `StrongMACDecorLowerBoundConjecture` (Conjecture 12),
  `StrongMACDecorEvenConjecture` (Conjecture 14), `SurjectiveImpactingIndexConjecture`
  (Conjecture 15), `StrongMACInfinitelyManyConjecture` (Conjecture 16),
  `PythagorasStrongMACDensityConjecture` (Conjecture 17), `InfinitelyManyNonDMACConjecture d`
  (Conjecture 25(b)), and `InfiniteDImpactingIndicesConjecture d` (Conjecture 25(c)). The
  equivalences `nonMACInfinitelyMany_iff_strongMACInfinitelyMany` (Conjecture 3 ↔ Conjecture 16)
  and `infinitelyManyNonDMAC_iff_strongDMAC` (Conjecture 25(b)) are proved unconditionally.

## Module Inventory

| Module | Paper Sections | Key Formalized Results |
|:--- |:--- |:--- |
| [`Defs.lean`](Papers/arxiv_2609_16081/Defs.lean) | §§1–7 | `interiorLatticePoints`, `decorations`, `IsNEnclosing`, `IsLatticeSphere`, `lubor`, `maxLatticeRadius`, `IsDMAC`, `IsMAC`, `IsStrongDMAC`, `IsStrongMAC`, `impactingIndexNat`, `fundamentalTriangle`, `LatticeEquivSphere`, open-conjecture `Prop` predicates |
| [`VolumeBounds.lean`](Papers/arxiv_2609_16081/VolumeBounds.lean) | §§1, 3, 7 | `exists_unitBox_center_eq_counts`, `dense_isGenericCenter`, `enclosingRadii_nonempty`, `enclosingRadii_bddAbove`, `lubor_pos`, `lubor_lt_vol_add_sqrt`, `vol_le_lubor` |
| [`Perturbation.lean`](Papers/arxiv_2609_16081/Perturbation.lean) | §§1, 3, 7 | `isLatticeSphere_of_isDMAC` (Lemma 20), `isLatticeCircle_of_isMAC` (Lemma 1), `exists_perturbed_sphere_with_exact_count`, `lubor_monotone` (Lemma 21(a)), `finite_latticeEnclosingRadii_two`, `maxLatticeRadius_two_lt_lubor_of_not_isMAC` |
| [`MainTheorems.lean`](Papers/arxiv_2609_16081/MainTheorems.lean) | §§1, 3, 5, 7 | `isDMAC_zero`, `lubor_eq_of_consecutive_dmac` (Lemma 21(b)), `radius_lt_lubor_iff_not_isDMAC_of_isGreatest` (Lemma 21(c)), `maxLatticeRadius_two_lt_iff_not_isMAC` (Lemma 6(c)), `IsAffIndepLatticeSphere`, `maxAffIndepLatticeRadius_lt_iff_not_isDMAC`, `setOf_isDMAC_infinite` (Theorem 22), `setOf_isMAC_infinite` (Theorems 2 and 7), `two_mul_impactingIndexNat_add_dim_add_one_le_card_decorations` (Theorem 23), `two_mul_impactingIndexNat_add_three_le_card_decorations_two` (Theorem 13), `infinitelyManyNonDMAC_iff_strongDMAC`, `nonMACInfinitelyMany_iff_strongMACInfinitelyMany`, `rational_sq_radius_of_three_lattice_points`, `lubor_two_bounds` (Lemma 8), `lubor_dim_bounds` (Theorem 26) |
| [`PlanarCriteria.lean`](Papers/arxiv_2609_16081/PlanarCriteria.lean) | §§1, 3 | `isometryEquiv_two_affine`, `existsUnique_latticeEquivCircle_mem_fundamentalTriangle` (Lemma 5), `isMAC_one` |
| [`PlanarSymmetries.lean`](Papers/arxiv_2609_16081/PlanarSymmetries.lean) | §§3, 5 | `isMAC_iff_forall_Ico_maxLatticeRadius_le` (Theorem 9), `mem_decorations_horizontal_mirror`, `mem_decorations_vertical_mirror`, `mem_decorations_diagonal_mirror` (Table 3), `four_dvd_card_decorations_origin_nat`, `twelve_le_card_decorations_of_pythagoreanTriple` |
| [`SemicircleCriterion.lean`](Papers/arxiv_2609_16081/SemicircleCriterion.lean) | §6 | `IsNonObtuseTriangle2`, `IsAcuteTriangle2`, `exists_perturbed_larger_circle_of_open_semicircle`, `inner_circle_chord_eq_sin_sin_cos`, `exists_open_semicircle_of_no_nonobtuse_triangle`, `not_isMAC_of_no_nonobtuse_decoration_triangle` (Theorem 19) |
| [`HigherDimBounds.lean`](Papers/arxiv_2609_16081/HigherDimBounds.lean) | §7 | `irrational_pi_sq`, `rational_sq_radius_of_mem_span_decorations`, `lubor_dim_bounds_of_conjecture` (Theorem 26, all $d \ge 2$), `lubor_dim_bounds_of_transcendental_pi` |
| [`Examples.lean`](Papers/arxiv_2609_16081/Examples.lean) | §§1, 2, 4, 6, 7 | `circle_zero_witness`, `isMAC_zero_and_no_acute_decoration_triangle`, `circle_two_witness`, `circle_three_witness`, `no_three_enclosing_circle_radius_five_sqrt_two_div_three`, `circle_four_witness`, `circle_seven_witness`, `section2_five_circle_perturbation`, `lubor_two_five_and_six_ge`, `section4_322_non_equivalent_circles`, `section4_941_non_equivalent_circles`, `section4_230_equal_radius_decorations`, `section4_56_60_equal_radius_circles`, `section6_336_semicircle_witness`, `section7_three_dim_16_tight_sphere`, `section7_three_dim_zero_latticeEnclosingRadii_infinite` |
