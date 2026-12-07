# Rational Dyck Excursion Counts as Sums of Generalized Fuss–Catalan Products (`arXiv:2610.26596v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Brecht Verbeken, Arne Vanhoyweghen, and Vincent Ginis,
*Rational Dyck Excursion Counts as Sums of Generalized Fuss–Catalan Products* (`arXiv:2610.26596v1`).

## Formalization Notes

- **Paper**: Brecht Verbeken, Arne Vanhoyweghen, and Vincent Ginis, *Rational Dyck Excursion Counts
  as Sums of Generalized Fuss–Catalan Products* (`arXiv:2610.26596v1`, `V3.tex`).

None.

## Source & Attribution

- **Title**: *Rational Dyck Excursion Counts as Sums of Generalized Fuss-Catalan Products*
- **Author(s)**: Brecht Verbeken, Arne Vanhoyweghen, Vincent Ginis
- **Copyright**: Copyright © 2026 Brecht Verbeken, Arne Vanhoyweghen, Vincent Ginis (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2610.26596 (`arXiv:2610.26596v1`, version `arXiv:2610.26596v1`); arXiv math.CO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All mathematical definitions, intermediate lemmas, propositions, theorems, corollaries, concrete
examples, probability applications, and all 22 expanded Appendix A formulas in
`V3.tex` (`arXiv:2610.26596v1`) are formalized inside
`namespace Papers.arxiv_2610_26596` on canonical shared carriers (`PowerSeries`,
`LaurentPolynomial`, `Nat.Partition`, `Combinatorics.LatticeStepPath`, `Nat.raneyCatalan`,
`PowerSeries.lagrangeSeries`, `PowerSeries.logOf`, and `Measure.infinitePi`), and proved under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero external megatheorems
or unproved conjecture hypotheses. Table 1 provides external OEIS database
identifiers alongside exact GCD jump normalizations; the mathematical normalizations and explicit
formulas are formalized while external OEIS catalog lookups sit outside the formal scope.

## Module Map

| Module | Source Coverage | Key Results |
|:--- |:--- |:--- |
| `Papers/arxiv_2610_26596.lean` | Umbrella re-export | Public entry point importing all submodules |
| `Papers/arxiv_2610_26596/FussCatalan.lean` | Section 1, Subsections 3.2–3.3, Section 4 | `fussCatalanSeries`, `fussCatalanCoeff`, `coeff_fussCatalanSeriesPow`, `coeff_exp_sum_eq_sum_partitions`, `centralizerZ`, `sortedPartitions`, `kResidue`, `aOffset`, `bMinus`, `deltaShift`, `exists_pos_nat_of_abs_step_diff` |
| `Papers/arxiv_2610_26596/Walks.lean` | Sections 1–2, Section 6, Figures 1–2 | `JumpWalk`, `IsWeakExcursion`, `IsStrictExcursion`, `normalizeWalkEquiv`, `weakExcursionCount_comm`, `strictExcursionCount_comm`, `returningWalkEquivStaircase`, `fig1aWalk_spec`, `fig1bWalk_spec`, `fig1cWalk_spec`, `fig2Walk_spec` |
| `Papers/arxiv_2610_26596/WalkSplits.lean` | Sections 1, 3, 4, 7, Figure 3 | `splitWalkMinEquiv`, `unrestrictedWalkCount_eq_sum_minSplit`, `weakMeanderCount_eq_sum`, `weakExcursionCount_succ_eq_sum`, `strictExcursionCount_eq_posMeanderCount`, `firstEntryCount_eq_posMeanderCount`, `MarkedPosMeander`, `mul_card_markedPosMeander_eq`, `fig3Walk_spec` |
| `Papers/arxiv_2610_26596/Factorization.lean` | Section 1, Subsections 3.1–3.2, Section 7 | `stepLaurent`, `walkGenSeries_eq_exp_mul`, `eq_exp_of_mul_eq_walkGenSeries`, `weakExcursionSeries_eq_exp_grossmanBizley`, `strictExcursionCount_eq_coeff_exp_logEndpointUp`, `weakExcursionCount_eq_neg_coeff_exp_logEndpointDown`, `coeff_prod_logEndpointDown`, `coeff_prod_logEndpointUp` |
| `Papers/arxiv_2610_26596/MainTheorem.lean` | Section 2 (Theorem 1), Subsection 3.3 (Corollary 3) | `weakExcursionCount_eq_sum_fussCatalan`, `strictExcursionCount_eq_sum_fussCatalan`, `strict_partition_summand_pos`, `weakExcursionCount_eq_sum_min_partitions`, `strictExcursionCount_eq_sum_min_partitions`, `weakExcursionCount_eq_shifted_fussCatalan`, `strictExcursionCount_eq_shifted_fussCatalan`, `weakExcursionCount_eq_shifted_binomial`, `strictExcursionCount_eq_shifted_binomial` |
| `Papers/arxiv_2610_26596/IntegerSeries.lean` | Section 4 (Proposition 4), Section 5 | `weak_product_numerator_pos_nat`, `strict_product_numerator_pos_nat`, `mul_coeff_logEndpointUp_eq_card_markedPosMeander`, `intSeqA`, `intSeqD`, `intSeriesA`, `intSeriesD`, `weakExcursionSeries_eq_sum_intSeriesA`, `strictExcursionSeries_eq_sum_intSeriesD`, `weakExcursionCount_unit_eq`, `strictExcursionCount_unit_eq` |
| `Papers/arxiv_2610_26596/Probability.lean` | Section 7 | `prob_weakExcursion`, `prob_strictExcursion`, `condProb_weakExcursion`, `condProb_strictExcursion`, `prob_firstEntry_zero`, `prob_firstEntry_neg`, `prob_firstEntryTime_eq_sum`, `jumpWalkMeasure_excursion_spec` |
| `Papers/arxiv_2610_26596/ExpandedFormulas.lean` | Appendix A (`eqexpanded9`–`eqexpanded30`) | `weakExcursionCount_6_1`–`strictExcursionCount_6_5`, `weakExcursionCount_7_1`–`strictExcursionCount_7_6` |
| `## Formalization Notes` | Verification note | `None.` (all compiled statements and formulas hold without modification) |

## Verification

- Built and linted via:
  - `lake build`
  - `lake exe runLinter --no-build`
  - `lake exe module-system 'Papers.arxiv_2610_26596'`
  - `lake exe axioms --module 'Papers.arxiv_2610_26596'`
- All declarations reside inside `namespace Papers.arxiv_2610_26596` and depend strictly on
  standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
