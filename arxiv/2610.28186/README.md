# Formalization of `arXiv:2610.28186`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

- **Title**: *Sharp Euler-factor positivity for the BG-rank-refined five-core crank*
- **Author**: Huan Xiong
- **Preprint**: `arXiv:2610.28186` (math.CO, 2026-10-20; source file `bg_five_core_20261020.tex`)
- **Lean umbrella**: `Papers.arxiv_2610_28186` (`Papers/arxiv-2610.28186.lean`)
- **Namespace**: `Papers.arxiv_2610_28186`
- **Axioms**: Standard Lean axioms only (`propext`, `Classical.choice`, `Quot.sound`).

## Scope

This formalization covers every compiled definition, lemma, proposition, theorem, corollary,
remark, and example in `bg_five_core_20261020.tex` (Sections 1–11
and Appendices A–B), verified under standard Lean axioms with no `sorry`. All results are stated
on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers (`Nat.Partition`, `YoungDiagram`,
`YoungDiagram.IsCore`, `YoungDiagram.pCoreQuotientEquiv`, `YoungDiagram.equivFrobeniusSets`,
`YoungDiagram.IsStrictPartition`, `PowerSeries`, `LaurentPolynomial`, `PowerSeries.pentagonalSeries`,
`Nat.Partition.partitionSeries`, `PowerSeries.ramanujanPhi`, `PowerSeries.ramanujanPsi`, and
`PowerSeries.jacobi_triple_product`).

## Main Results

| Paper Item | Lean Declaration (`Papers.arxiv_2610_28186.*`) | Module |
| --- | --- | --- |
| Theorem 1.1 (`thm:main`, `eq:main`) | `fiveCyclotomic_mul_crankQuotient`, `isNonnegLaurent_crankQuotient` | `LatticeFactorization.lean` |
| Theorem 1.2 (`thm:nine-factors`, `eq:sharp-nine-intro`, `eq:G9-def`) | `isNonnegUZQ_eulerDUZQ_pow_mul_quotientSeries_iff`, `isNonnegUZQ_nineFactorSeries` | `Consequences.lean`, `NineFactorsPositivity.lean` |
| Theorem 1.3 (`thm:strong`, `eq:strong`) | `fiveCyclotomic_mul_eightFactorSeries`, `isNonnegUZQ_eightFactorSeries` | `LatticeFactorization.lean` |
| Proposition 2.1 (`prop:ten-core`) | `isCore_ten_iff_fiveQuotient_isCore_two`, `tenCoreSeries_eq_tenCore_sum` | `CoreCoordinates.lean` |
| Proposition 3.1 (`prop:kernel`) | `isNonnegUQ_thetaKernel`, `coeff_coeffU_thetaKernel_one_two` | `ThetaKernel.lean` |
| Corollary 3.2 (`cor:kernel-support`) | `bipartition_bg_ineq` | `ThetaKernel.lean` |
| Remark 3.3 (`rem:strict-partition-kernel`) | `strict_bipartition_ineq` | `ThetaKernel.lean` |
| Theorem 4.1 (`thm:expansion`) | `eightFactorSeries_eq_paired`, `isNonnegUQ_pairedKernel` | `LatticeFactorization.lean` |
| Proposition 5.1 (`prop:kernel-exact-threshold`) | `isNonnegUQ_thetaKernel_iff`, `thetaKernel_one_zero_neg_locus` | `OneFactorBoundary.lean` |
| Proposition 5.2 (`prop:mixed-theta-kernel`) | `isNonnegUQ_mixed_thetaKernel` | `OneFactorBoundary.lean` |
| Corollary 5.3 (`cor:mixed-five-theta`) | `isNonnegUQ_kernelB`, `isNonnegUQ_kernelC` | `OneFactorBoundary.lean` |
| Corollary 5.4 (`cor:exceptional-pairs`) | `isNonnegUQ_pairedOneFactor_of_not_mem`, `exceptional_example_neg` | `LatticeFactorization.lean` |
| Lemma 6.1 (`lem:coefficient-allocation`) | `coefficient_allocation` | `SeriesTools.lean` |
| Lemma 6.2 (`lem:compensation-differences`) | `isNonnegUQ_one_sub_mul_kernelE`, `isNonnegUQ_one_sub_mul_kernelB`, `isNonnegUQ_one_sub_mul_kernelC` | `NineFactorsPositivity.lean` |
| Proposition 6.3 (`prop:global-obstruction`) | `coeff_bareQuotientSeries_seven_zero_zero`, `le_nine_of_isNonnegUZQ_eulerDUZQ_pow_mul_quotientSeries` | `NineFactorsObstruction.lean` |
| Remark 6.4 (`rem:nine-unimodality`) | `sliceP7_eq`, `not_unimodal_shifted_sliceP7` | `NineFactorsObstruction.lean` |
| Lemma 7.1 (`lem:common-theta-index-transformations`) | `isNonnegUQ_quintic_comb_of_three`, `coeffU_thetaU_shift` | `CommonTheta.lean` |
| Lemma 7.2 (`lem:quartic-slices`) | `coeffU_thetaS_pow_four_even`, `coeffU_thetaS_pow_four_odd`, `coeffU_zero_thetaU_4_0` | `QuarticSlices.lean` |
| Lemma 7.3 (`lem:common-scalar-bounds`) | `isNonnegZ_scalarV`, `one_le_coeff_scalarV`, `isNonnegZ_scalarG_sub` | `CommonScalarBounds.lean` |
| Proposition 8.1 (`prop:two-slot-compensation`) | `isNonnegUQ_compensatedKernel_iff`, `coeff_zero_compensatedKernel_six` | `CompensatedKernel.lean` |
| Lemma 9.2 (`lem:euler-tail-allocation`) | `euler_tail_allocation`, `euler_tail_allocation_exact` | `SeriesTools.lean` |
| Lemma 9.4 (`lem:l1-even-spectrum`) | `coeff_l1EvenSlice_three`, `isNonnegZ_l1EvenSlice_add_X_cube` | `LocalCompensation1Slices.lean` |
| Lemma 9.5 (`lem:l1-odd-capacity`) | `one_le_coeff_l1OddPlus`, `one_le_coeff_l1OddMinus`, `three_le_coeff_l1OddMinus_four` | `LocalCompensation1.lean` |
| Proposition 9.1 (`prop:local-L1`) | `isNonnegUQ_localL1`, `isNonnegUQ_kernelB_add_X_cube_kernelA` | `LocalCompensation1.lean` |
| Lemma 10.2 (`lem:l2-quartic-spectrum`) | `coeffU_localR2_even`, `isNonnegZ_l2EvenSlice`, `two_le_coeff_l2EvenSlice`, `coeff_l2OddPlus_one`, `coeff_l2OddMinus_four` | `LocalCompensation2Slices.lean`, `LocalCompensation2.lean` |
| Proposition 10.1 (`prop:local-L2`) | `isNonnegUQ_localL2`, `isNonnegUQ_kernelC_add_X_cube_kernelA'` | `LocalCompensation2.lean` |
| Corollary 11.1 (`cor:reciprocity`) | `crankPoly_reciprocity`, `crankQuotient_reciprocity`, `crankQuotient_eval_one` | `FayersAction.lean`, `Symmetries.lean` |
| Corollary 11.2 (`cor:admissible`) | `crankQuotient_ne_zero_iff`, `crankQuotient_eval_one_eq_pairs` | `Symmetries.lean` |
| Lemma 11.3 (`lem:fayers-specialization`) | `fayersW0YD`, `fayersW1YD`, `fayersTauYD`, `bgRank_fayersW0YD`, `bgRank_fayersW1YD`, `fiveCoreCrank_fayersW0YD`, `fiveCoreCrank_fayersW1YD` | `FayersAction.lean` |
| Corollary 11.4 (`cor:bg-translation`) | `crankPolyZ_translation`, `crankQuotientZ_translation` | `FayersAction.lean`, `Symmetries.lean` |
| Corollary 11.5 (`cor:bg-reflections`) | `crankPolyZ_reflection_w0`, `crankPolyZ_reflection_w1`, `crankQuotientZ_reflection_w0`, `crankQuotientZ_reflection_w1`, `exists_three_representatives` | `FayersAction.lean`, `Symmetries.lean` |
| Corollary 11.6 (`cor:cumulative`) | `coeff_crankQuotient_eq_finsum`, `cumulative_crank_nonneg` | `Symmetries.lean` |
| Corollary 11.7 (`cor:convolution`) | `crankQuotient_eq_nineColor_convolution` | `Consequences.lean` |
| Corollary 11.8 (`cor:finite-differences`) | `isNonnegLaurent_finite_differences`, `isNonnegUZQ_mixedDiffProd_mul_quotientSeries` | `Consequences.lean` |
| Examples 11.9–11.11 (`rem:boundary`, `ex:cores-only`, `ex:fourteen`) | `crankQuotient_zero_zero`, `coreCrankPoly_two_factor`, `crankQuotient_one_one`, `crankQuotient_two_zero` | `Examples.lean` |
| Lemma A.1 (`lem:residue-tail`) | `residue_tail_formula`, `residue_tail_cutoff` | `SeriesTools.lean` |
| Appendix A.2–A.3 certificates | Even-slice and five odd-slice cleared polynomial identities and lower bounds | `LocalCertificates.lean` |
| Lemma B.1 (`lem:frobenius-weights`, `eq:frobenius-product`) | `frobenius_size`, `frobenius_bg`, `frobenius_crank`, `frobenius_product_identity` | `Frobenius.lean` |

## Module Overview

- `Papers/arxiv-2610.28186.lean`: Umbrella module importing all 23 leaf modules.
- `Papers/arxiv-2610.28186/Defs.lean`: Core definitions, series rings, nonnegativity predicates,
  theta series, crank polynomials, joint generating series, and lattice `𝒜`.
- `Papers/arxiv-2610.28186/SeriesTools.lean`: Euler-factor algebra, infinite Euler products,
  coefficient allocation, Euler-tail allocation, and residue-class formulas.
- `Papers/arxiv-2610.28186/AbacusCoordinates.lean`: Abacus charges, quotient signs, two-core
  BG-rank counts, and integer five-core crank charge formula.
- `Papers/arxiv-2610.28186/CoreCoordinates.lean`: Five-core lattice bijection, coordinate bounds,
  rotation invariance, and the ten-core numerator identity.
- `Papers/arxiv-2610.28186/ThetaKernel.lean`: Two-factor positive theta kernel, bipartition
  inequality, and strict-partition interpretation.
- `Papers/arxiv-2610.28186/OneFactorBoundary.lean`: Exact one-factor positivity threshold and
  mixed theta kernels.
- `Papers/arxiv-2610.28186/LatticeFactorization.lean`: Paired lattice factorization, eight-factor
  expansion, BG-rank-refined five-core crank positivity, and exceptional pairs.
- `Papers/arxiv-2610.28186/CommonTheta.lean`, `QuarticSlices.lean`, `CommonScalarBounds.lean`:
  Shared theta transformations, quartic slice reductions, and scalar bounds for Sections 8–10.
- `Papers/arxiv-2610.28186/LocalCertificates.lean`: Cleared polynomial identities and coefficient
  certificates from Appendix A.
- `Papers/arxiv-2610.28186/CompensatedKernel.lean`: Sharp two-slot compensated kernel.
- `Papers/arxiv-2610.28186/LocalCompensation1Slices.lean`, `LocalCompensation1.lean`: First local
  compensation inequality `𝖡 + q^3 𝖠 ≥ 0`.
- `Papers/arxiv-2610.28186/LocalCompensation2Slices.lean`, `LocalCompensation2.lean`: Second local
  compensation inequality `𝖢 + q^3 𝖠' ≥ 0`.
- `Papers/arxiv-2610.28186/NineFactorsPositivity.lean`: Difference estimates, shifted local
  compensations, and nine-factor positivity `𝒢_9 ≥ 0`.
- `Papers/arxiv-2610.28186/NineFactorsObstruction.lean`: Degree-7 obstruction `[q^7 u^0 z^0](Ω/[5]_z) = -4`
  and non-unimodality of `P_7(z)`.
- `Papers/arxiv-2610.28186/FayersAction.lean`: Reciprocity for `K_{n,j}` and Fayers' affine
  dihedral action.
- `Papers/arxiv-2610.28186/Symmetries.lean`: Reciprocity, support, translation/reflection
  identities for `H_{n,j}`, and cumulative crank inequalities.
- `Papers/arxiv-2610.28186/Consequences.lean`: Sharp iff threshold theorem (`M ≤ 9`), nine-color
  convolution, and finite/mixed Euler-factor differences.
- `Papers/arxiv-2610.28186/Examples.lean`: Small cases at sizes 4, 9, and 14.
- `Papers/arxiv-2610.28186/Frobenius.lean`: Frobenius-coordinate generating-function identity.

## Source & Attribution

- **Title**: *Sharp Euler-factor positivity for the BG-rank-refined five-core crank*
- **Author(s)**: Huan Xiong
- **Copyright**: Copyright © 2026 Huan Xiong (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2610.28186v1 (`arXiv:2610.28186v1`); arXiv math.CO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Notes

Source: Huan Xiong, *Sharp Euler-factor positivity for the BG-rank-refined five-core crank*,
`arXiv:2610.28186` (`bg_five_core_20261020.tex`).
