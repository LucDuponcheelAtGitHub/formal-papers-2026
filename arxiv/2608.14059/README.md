# Sharp Refined-Direction Kakeya Estimates in Finite Heisenberg Groups (`arXiv:2608.14059`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical results and proofs of *Sharp refined-direction Kakeya estimates in finite Heisenberg groups* by Thang Pham, Andrea Pinamonti, Dung The Tran, and Boqing Xue (`arXiv:2608.14059`).

## Formalization Notes

**Paper**: *Sharp refined-direction Kakeya estimates in finite Heisenberg groups*
**Authors**: Thang Pham, Andrea Pinamonti, Dung The Tran, Boqing Xue
**Source**: `arXiv:2608.14059` (`Final-Hn-Kakeya__5_.tex`)

None.

## Source & Attribution

- **Title**: *Sharp refined-direction Kakeya estimates in finite Heisenberg groups*
- **Author(s)**: Thang Pham, Andrea Pinamonti, Dung The Tran, Boqing Xue
- **Copyright**: Copyright © 2026 Thang Pham, Andrea Pinamonti, Dung The Tran, Boqing Xue (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2608.14059v1 (`arXiv:2608.14059v1`); arXiv math.CA (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Namespace**: Every declaration in this formalization resides inside `namespace Papers.arxiv_2608_14059` and is exported through `Papers/arxiv_2608_14059.lean`.
- **Mathematical coverage**: Covers Sections 1–9 of `Final-Hn-Kakeya__5_.tex` in full, including the finite Heisenberg group $\mathbb{H}_n(\mathbb{F}_q)$ ($n \ge 2$), refined projective directions $\mathcal{D}_n$, horizontal Hasse–Taylor multiplicity and polynomial method, affine symplectic direction covering, sharp rich-direction and arbitrary-function level-set bounds, Furstenberg and partial-direction Kakeya applications, four-family sharpness lower bounds, discrete Riesz–Thorin and Marcinkiewicz interpolation, logarithmic diagonal estimate at $(2n, 2n)$, and the piecewise-linear critical exponent diagram $A_n^{\mathrm{rd}}(u, v)$ with pure-power attainment at every pair $(u, v) \neq (2n, 2n)$.
- **Formalization notes**: None (see `## Formalization Notes`).

## Module Map & Source Correspondence

| Module | Paper Section(s) & Labels | Key Declarations (`Papers.arxiv_2608_14059`) |
|:--- |:--- |:--- |
| [`Defs.lean`](Papers/arxiv_2608_14059/Defs.lean) | §1.1, §1.4 (`def:critical-exponent`), §2 (`lem:line-geometry`, `eq:selector`), §4.1 (`lem:normalized-horizontal-lines`) | `HorizontalSpace`, `symplecticForm`, `HeisenbergN`, `RefinedDirection`, `HorizontalLine`, `refinedDir`, `card_linesThroughPoint`, `refinedDir_injOn_linesThroughPoint`, `subsingleton_linesThroughPair`, `normalizedLineEquiv`, `refinedMaximalOp`, `richDirections`, `Selector`, `selectorOp`, `exists_maximizing_selector`, `admissibleExponents`, `criticalExponent`, `tildeCriticalExponent`, `phi1`–`phi4`, `criticalPhase` |
| [`SymplecticCovering.lean`](Papers/arxiv_2608_14059/SymplecticCovering.lean) | §5 (`lem:symmetry-action`, `lem:covering-direction-set`) | `symplecticSubgroup`, `SymplecticAut`, `AffineSymplectic`, `refinedDir_smul`, `instIsPretransitiveAffineSymplecticRefinedDirection`, `refinedMaximalOp_comp_inv_smul`, `richDirections_smulFinset`, `exists_affineSymplectic_covering` |
| [`PolynomialMethod.lean`](Papers/arxiv_2608_14059/PolynomialMethod.lean) | §4.2–§4.3 (`def:horizontal-multiplicity`, `lem:multiplicity-condition-count`, `lem:horizontal-interpolation`, `lem:line-multiplicity`, `lem:leading-term-on-line`, `prop:polynomial-rich-line`, `lem:polynomial-zero-bounds`, `cor:positive-proportion-directions`), §7 (`prop:weighted-affine-rich`) | `HasHorizontalMultiplicity`, `card_horizontalMultiplicityIndex`, `exists_horizontal_interpolating_poly`, `dvd_lineRestriction_of_hasHorizontalMultiplicity`, `leadingDirPoly_ne_zero`, `sum_rootMultiplicity_le_natDegree`, `card_polyZeroFinset_le`, `polynomial_rich_line_bound`, `positive_proportion_directions_bound`, `weighted_affine_rich_bound` |
| [`LevelSetEstimates.lean`](Papers/arxiv_2608_14059/LevelSetEstimates.lean) | §1.2–§1.3 (`thm:rich-direction-estimate`, `thm:function-level-set`, `thm:furstenberg-application`, `eq:union-distinct-directions`), §6, §7 (`prop:integer-weighted-level`, `eq:selector-critical-level-set`) | `rich_direction_estimate`, `rich_direction_exponent_sharp`, `furstenberg_application`, `robust_density_estimate`, `partial_direction_kakeya`, `card_biUnion_distinct_refinedDir`, `integer_weighted_level_bound`, `function_level_set_estimate`, `function_level_set_exponent_sharp`, `selectorOp_level_set_estimate` |
| [`LowerBounds.lean`](Papers/arxiv_2608_14059/LowerBounds.lean) | §3 (`prop:lower-bounds`) | `criticalExponent_eq_tildeCriticalExponent`, `pointMass_quotient_ge`, `horizontalLine_quotient_ge`, `axesSliceSet_quotient_ge`, `constOne_quotient_ge`, `criticalPhase_le_of_mem_admissibleExponents`, `criticalExponent_ge_criticalPhase`, `tildeCriticalExponent_ge_criticalPhase` |
| [`PhaseGeometry.lean`](Papers/arxiv_2608_14059/PhaseGeometry.lean) | §8–§9 (`eq:value-infty-infty`–`eq:value-one-one`, `eq:dominance-identities`, `eq:four-cells`, `lem:four-cells`) | `nonincreasingEnum`, `sum_inv_Icc_le_one_add_log`, `exists_sum_rpow_neg_le_const`, `exists_sum_rpow_neg_le_rpow`, `selectorOp_infty_infty_le`–`selectorOp_one_one_le`, `vertO`–`vertR`, `cell1`–`cell4`, `unitSquare_eq_union_cells`, `cell4_eq_union_triangles`, `criticalPhase_eq_phi1_on_cell1`–`criticalPhase_eq_phi4_on_cell4`, `exists_segment_interp_of_mem_convexHull_three_ne` |
| [`Interpolation.lean`](Papers/arxiv_2608_14059/Interpolation.lean) | §2 (`eq:finite-norm-comparison`, `lem:convexity`) | `piLp_norm_le_of_le`, `piLp_norm_le_card_rpow_mul_norm`, `piLp_riesz_thorin`, `piLp_riesz_thorin_reciprocal`, `piLp_riesz_thorin_segment_affine`, `piLp_riesz_thorin_three_reciprocal`, `refinedMaximalOp_le_of_forall_selectorOp`, `convexOn_tildeCriticalExponent`, `tildeCriticalExponent_finset_sum_le`, `tildeCriticalExponent_le_affine_on_convexHull` |
| [`LorentzSums.lean`](Papers/arxiv_2608_14059/LorentzSums.lean) | §2 (`eq:marcinkiewicz-interpolation` Lorentz & Hardy sums) | `sum_rpow_le_lorentz_sum`, `exists_sum_rpow_pos_le`, `exists_sum_rpow_neg_ge`, `head_norm_rpow_le`, `tail_norm_rpow_le` |
| [`Marcinkiewicz.lean`](Papers/arxiv_2608_14059/Marcinkiewicz.lean) | §2 (`eq:marcinkiewicz-interpolation`) | `piLp_real_marcinkiewicz_le` |
| [`DiagonalEstimate.lean`](Papers/arxiv_2608_14059/DiagonalEstimate.lean) | §8 (`thm:diagonal-estimate`, `prop:critical-input-line`), §9 (`lem:six-values`) | `rearrangement_refinedMaximalOp_pow_le`, `rearrangement_refinedMaximalOp_le`, `diagonal_estimate`, `criticalExponent_diag`, `tildeCriticalExponent_vertP`, `critical_input_line_lt`, `critical_input_line_gt`, `critical_input_line_phase`, `selectorOp_critical_input_of_ne`, `admissibleExponents_five_vertices`, `tildeCriticalExponent_six_values` |
| [`CriticalExponents.lean`](Papers/arxiv_2608_14059/CriticalExponents.lean) | §1.4 & §9 (`thm:main`, `rem:exact-endpoint`) | `tildeCriticalExponent_eq_criticalPhase`, `criticalExponent_eq_criticalPhase`, `criticalExponent_eq_max`, `criticalExponent_ofReal_eq_max`, `selectorOp_strong_of_ne_vertP`, `refinedMaximalOp_strong_of_ne_vertP`, `refinedMaximalOp_strong_of_ne_diag`, `notMem_admissibleExponents_of_lt_criticalExponent`, `criticalExponent_mem_admissibleExponents_of_ne`, `isLeast_admissibleExponents_of_ne`, `diagonal_admissibleExponents_gt` |
