# Formalization of *The Partition Pairing Theorems I* (`arXiv:2608.22291`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete Lean 4 formalization of George E. Andrews and Manosij Ghosh Dastidar, *"The Partition Pairing Theorems I"* (`main.tex`), verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero custom axioms.

## Formalization Notes

Source: George E. Andrews and Manosij Ghosh Dastidar, *"The Partition Pairing Theorems I"* (`arXiv:2608.22291`, `main.tex`).

None.

Every compiled theorem, lemma, proposition, corollary, definition, and mathematical remark in `main.tex` (up to `\end{document}`) matches the Lean 4 statements in `Papers.arxiv_2608_22291` without statement discrepancies. Where the paper defines natural-number partition counts with zero extension for negative arguments (such as `p(N) = 0` for `N < 0` in Theorem `thm:refined-diagonal-pairing` and `A_d(n) = 0` for `n < 0` in Section 7), both the unconditional `Int.extendZero` formulation over `ℤ` (`refined_diagonal_pairing_coeff_int`, `rankMinusCountInt`) and the domain-guarded natural-number subtraction formulation (`refined_diagonal_pairing_coeff`, `blockMomentCount_eq_card_notMem_parts`) are provided.

## Source & Attribution

- **Title**: *The Partition Pairing Theorems I*
- **Author(s)**: George E. Andrews, Manosij Ghosh Dastidar (listed as George Andrews, Manosij Ghosh Dastidar in source metadata)
- **Copyright**: Copyright © 2026 George E. Andrews, Manosij Ghosh Dastidar (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2608.22291 (`arXiv:2608.22291v1`); arXiv math.CO (submitted 2026-08-23)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Namespace**: All declarations live inside `namespace Papers.arxiv_2608_22291`.
- **Formalization notes**: None (`## Formalization Notes`). All 29 core compiled definitions, lemmas, theorems, and corollaries plus the 3 remarks in `main.tex` are faithfully formalized on canonical `Nat.Partition`, `YoungDiagram`, `Nat.Partition.IsOverpartition`, `PowerSeries`, `Matrix.toeplitz`, `TauCeti.schurPoly`, `PowerSeries.macMahonSeries`, and `PlanePartition` carriers.

## Module Architecture & Source Correspondence

| Module | Sections / Labels (`main.tex`) | Principal Declarations |
|:--- |:--- |:--- |
| `Papers.arxiv_2608_22291.Defs` | §§1–3, pairing decomposition, statistics, `P_N(y,z,q)` | `unpairedFinset`, `pairedParts`, `pairingDecompEquiv`, `pairingR`, `pairingS`, `pairingIndex`, `pairSpan`, `residualSpan`, `pairingWidth`, `pairingCountN`, `pairingRank`, `finitePairingGF`, `finitePairingGFSeries` |
| `Papers.arxiv_2608_22291.FinitePairingGF` | §2 `lem:finite`, `eq:finite-formula` | `finitePairingGF_recurrence`, `finite_gf_first_pair`, `finite_pairing_gf_formula`, `finitePairingGFSeries_formula` |
| `Papers.arxiv_2608_22291.JointPairing` | §2 `thm:pairing`, `thm:joint-pairing`, `rem:joint-classical`; §6 `eq:distinct-alt-sum` | `pairingKernel`, `pairingKernel_mul_qPochhammerInf`, `distinctAltSumSeries_eq`, `card_filter_pairingIndex_eq_card_filter_length`, `card_filter_pairingR_pairingS_eq`, `andrews_deutsch_equidistribution`, `bessenrodt_odd_distinct_refinement`, `euler_distinct_eq_odds`, `schmidt_partition_count` |
| `Papers.arxiv_2608_22291.PairingIndexWidth` | §2 `lem:residual-span`, `thm:index-width`, Gaussian GF | `gapList`, `distinctGapEquiv`, `residual_span_gf`, `width_bounded_pairing_gf`, `card_filter_pairingIndex_pairingWidth`, `pairing_width_gaussian_gf` |
| `Papers.arxiv_2608_22291.KummerMod5` | §2 `cor:kummer`, `thm:unpaired-mod5`, mod-5 remark | `pairingCountTotal_eq_choose`, `multiplicity_pairingCountTotal_eq_card_carries`, `expand_two_pentagonalSeries_cube`, `five_dvd_card_filter_unpairedMod4Diff`, `five_dvd_sum_unpairedMod4Diff`, `five_dvd_card_partition_five_mul_add_four` |
| `Papers.arxiv_2608_22291.RankParity` | §3 `thm:rank-parity` | `rankParityDiffSeries`, `selfConjugateEquivOddDistincts`, `signedSelfConjugateSeries_eq_rankParityDiffSeries`, `evenPairingRankCount_sub_oddPairingRankCount` |
| `Papers.arxiv_2608_22291.DiagonalBlocks` | §4 diagonal blocks, `lem:block-flipping`, `thm:diagonal-pairing`, `eq:boolean-euler`, `cor:zero-block-self-conjugate` | `wingAlpha`, `wingBeta`, `skewAdjGraph`, `diagramKappa`, `kappa`, `InPPlus`, `blockFlipEquiv`, `booleanClassEquiv`, `boolean_euler_gf`, `conjugate_mem_booleanClass`, `kappa_eq_zero_iff_isSelfConjugate` |
| `Papers.arxiv_2608_22291.DiagonalPathExcursions` | §4 `eq:blocks-excursions`, `eq:triple-path`, excursion reversal, reflection | `inPPlusYD_iff_isNonnegPath`, `pathHeight`, `excursionEnds`, `componentEquivExcursionEnds`, `excursionReversalEquiv`, `triple_path_tprod`, `reflectionEquiv`, `sum_inPPlus_choose_kappa_eq_sub_int` |
| `Papers.arxiv_2608_22291.RefinedDiagonalPairing` | §4 `thm:refined-diagonal-pairing`, `cor:blocks-missing-part`, `cor:block-distribution` | `blockMomentCount`, `blockMomentGF`, `refined_diagonal_pairing_coeff_int`, `refined_diagonal_pairing_gf`, `blockMomentCount_eq_card_notMem_parts`, `card_inPPlus_eq_card_two_notMem_parts`, `inPPlusBlockBivariateGF_eq_tsum`, `allPartitionsBlockBivariateGF_eq_tsum` |
| `Papers.arxiv_2608_22291.OverpartitionQuotient` | §5 `eq:J-kernel`, `thm:pairing-quotient`, `cor:overpartition-pairing-quotient` | `overpartitionEvenPartCount`, `overpartitionOddPartCount`, `bivariateOverpartitionGF`, `bivariateOverpartitionGF_mul_pairingKernel`, `overpartitionSeries_mul_signedSelfConjugateSeries` |
| `Papers.arxiv_2608_22291.EvenPrincipalHooks` | §5 `thm:even-principal-hooks`, `eq:Hd-gf`, `cor:even-hooks-overpartitions`, `cor:even-hooks-convolution` | `HasEvenPrincipalHooks`, `evenPrincipalHookGF_mul_qPochhammer_all`, `OverpartitionFrobeniusRep`, `overpartitionFrobeniusGF_eq_evenPrincipalHookGF`, `card_evenPrincipalHookPartitions`, `card_partition_eq_sum_selfConjugate_mul_evenPrincipalHooks` |
| `Papers.arxiv_2608_22291.SimplyPaired` | §6 `IsSimplyPaired`, `b(λ)`, `thm:odd-divisor`, `thm:odd-overpartition`, `eq:M-series` | `IsSimplyPaired`, `pairedDistinctCount`, `simplyPairedEquiv`, `odd_divisor_theorem`, `qBinomial_powerSeries_identity`, `one_add_two_mul_negRankSimplyPairedGF_eq_oddOverpartitionSeries`, `odd_overpartition_theorem` |
| `Papers.arxiv_2608_22291.RankMinusTwoParity` | §7 `eq:Ad-series`, `lem:Ad-recurrence`, `lem:A2-M`, `thm:square-switch`, `cor:A2-progressions` | `rankMinusCount`, `rankMinusCountInt`, `rankMinusGF`, `rankMinusGF_recurrence`, `rankMinusGF_two_relation`, `squareSwitchChi`, `negRankSimplyPairedCount_mod_two`, `square_switch_theorem`, `square_switch_even_iff`, `rankMinusCount_two_progressions` |
| `Papers.arxiv_2608_22291.FiniteRankDeterminant` | §8 `eq:rank-bivariate-gf`, `eq:rank-H-factorization`, `eq:rank-convolution`, `thm:finite-rank-determinant` | `pairingRankSeries`, `rankBivariateGF`, `hEvenSeries`, `hOddSeries`, `schurEvenInf`, `schurOddInf`, `schurEvenInf_eq_det_hEvenSeries`, `finite_rank_determinant_coeff`, `finite_rank_determinant_tsum` |
| `Papers.arxiv_2608_22291.LimitingRankDeterminant` | §8 `thm:limiting-rank-determinant`, formal & analytic (`‖q‖ < 1`), MacMahon remark | `oddMacMahonAlpha`, `oddMacMahonSeries`, `tendsto_toeplitz_pairingRankSeries_tprod`, `evalPairingRank`, `tendsto_det_toeplitz_evalPairingRank`, `complex_limiting_rank_determinant`, `real_limiting_rank_determinant`, `macMahon_comparison_remark` |

## Verification

Build and check the entire formalization from the repository root via:

```bash
lake build
lake exe runLinter --no-build
lake exe axioms --module 'Papers.arxiv_2608_22291'
```
