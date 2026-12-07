# Formalization of *A Snail Race Problem* (`arXiv:2607.02085`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Yu Chen and Wenxiang Zhu, *A Snail Race Problem* (`arXiv:2607.02085`, `SnailRaceProblem_with_author_details.tex`).

Every compiled definition, recurrence, exponential generating function identity, closed-form expression, remark, and numerical example in Sections 1–6 is formalized under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with three localized source typographical discrepancies documented alongside explicit counterexamples and repaired identities in `## Formalization Notes` below. All paper declarations reside inside `namespace Papers.arxiv_2607_02085`.

## Source & Attribution

- **Title**: *A Snail Race Problem*
- **Author(s)**: Yu Chen, Wenxiang Zhu
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2607.02085 (`arXiv:2607.02085v1`); arXiv math.CO (2026)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` file are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Structure

| Module | Sections / Labels | Key Declarations (`Papers.arxiv_2607_02085.*`) |
| :--- | :--- | :--- |
| `Papers/arxiv_2607_02085.lean` | Umbrella export | Publicly imports all ten submodules below |
| [`Defs.lean`](Papers/arxiv_2607_02085/Defs.lean) | Sec. 1 Problem 1 (`prob:snail-race`), Sec. 2 | `orderedPartitions`, `snailRaceOutcomes`, `snailRaceCount`, `snailRaceCountInt`, `snailRaceCount_one_eq_card_filter_length`, `sum_snailRaceCount_eq_orderedBell`, `hasSum_snailRaceCount_eq_orderedBell`, `snailRaceCount_fin3_witness` |
| [`Recurrence.lean`](Papers/arxiv_2607_02085/Recurrence.lean) | Sec. 2 Example 2, Theorem 3 (`thm_rcr1`, `recur1`) | `snailRaceCount_recurrence_zero`, `snailRaceCount_recurrence_succ`, `snailRaceCountInt_recurrence`, `snailRaceCount_two_zero`, `snailRaceCount_eq_zero_of_div_lt`, `snailRaceCount_mul_eq_div` |
| [`Example3.lean`](Papers/arxiv_2607_02085/Example3.lean) | Sec. 2 Example 4 (`mwt`) | `orderedPartitionsOfShape`, `card_orderedPartitionsOfShape_mul`, `posCompositions_five`, `example4_binomial_formulas`, `example3_part1_cases`, `snailRaceCount_three_five_zero`, `example3_part2_cases`, `snailRaceCount_three_five_one` |
| [`Table1.lean`](Papers/arxiv_2607_02085/Table1.lean) | Sec. 2 Example 5, Table 1 (`table1`), Remark 6 | `table1_row0`–`table1_row9`, `example5_recurrence_k012`, `example5_r2_5_1_expansion`, `example4_five_values`, `example4_line164_counterexample`, `example4_line164_repaired`, `orderedBell_five_to_nine`, `table1_orderedBell_all`, `remark_orderedBell_eq_sum_snailRaceCount` |
| [`FormalEGF.lean`](Papers/arxiv_2607_02085/FormalEGF.lean) | Sec. 3 Theorem 7 (`egf`, `generating-function` in `R⟦X⟧`) | `snailRaceEGF`, `expTaylorSeries`, `snailRaceEGF_mul_two_sub_zero`, `snailRaceEGF_mul_two_sub_succ`, `snailRaceEGF_eq_invOfUnit`, `snailRaceEGF_eq_div` |
| [`GeneratingFunctions.lean`](Papers/arxiv_2607_02085/GeneratingFunctions.lean) | Sec. 3 Theorem 7 analytic EGF on $\mathbb{R}$ (`generating-function`) | `expTaylorPoly`, `snailRaceEGFFun`, `summable_norm_snailRaceEGFFun`, `hasSum_snailRaceEGFFun`, `snailRaceEGFFun_eq`, `hasFPowerSeriesOnBall_snailRaceEGFFun`, `hasFPowerSeriesOnBall_snailRaceEGFFun_fun`, `iteratedDeriv_snailRaceEGFFun_zero`, `iteratedDeriv_snailRaceEGFFun_fun_zero`, `le_radius_snailRaceEGF`, `onOpenDisc_snailRaceEGF` |
| [`GeneratingFunctionsExamples.lean`](Papers/arxiv_2607_02085/GeneratingFunctionsExamples.lean) | Sec. 3 Remark 8 (1)–(2), Example 9 $m = 3$ (`gf1`, `gf2`) | `remark_sum_snailRaceEGFFun`, `hasSum_orderedBell_egf`, `remark_tsum_snailRaceEGFFun_eq_tsum_orderedBell`, `remark_tendsto_expTaylorPoly`, `remark_tendsto_snailRaceEGFFun_zero`, `example_m3_taylorPoly`, `example_m3_formula`, `example_m3_k0`, `example_m3_k0_egf`, `example_m3_k1`, `example_m3_k1_egf` |
| [`ClosedForm.lean`](Papers/arxiv_2607_02085/ClosedForm.lean) | Sec. 4 Theorem 10 (`formula1`, `a_n`, `form01`) | `boundedCompositions`, `aSeq`, `aBarSeq`, `geCompositions`, `bSeq`, `invOfUnit_two_sub_expTaylorSeries_eq_aSeq`, `snailRaceCount_zero_eq_aSeq`, `snailRaceEGF_eq_bSeq_mul_aSeq`, `snailRaceCount_eq_sum_bSeq`, `snailRaceCount_eq_closedForm`, `snailRaceCount_eq_closedForm_rat` |
| [`SpecialCases.lean`](Papers/arxiv_2607_02085/SpecialCases.lean) | Sec. 1 (`lines 75–77`), Sec. 5 Cases 1–2 (`special-case1`, `Delta_nk`, `c_n`, `special-case2`), Examples 11–12 (`example6`, `rn1`, `rn2`) | `aSeq_one`, `snailRaceCount_one_zero`, `snailRaceCount_one_eq_sum_multinomial`, `snailRaceCount_one_eq_factorial_mul_stirlingSecond`, `snailRaceCount_one_eq_natCard_surjective`, `orderedBell_eq_sum_Icc_snailRaceCount_one`, `specialCase1_counterexample`, `specialCase1_repaired_upper_k`, `specialCase1_repaired_range`, `specialCase1_repaired_ge`, `aSeq_two`, `deltaSet`, `cSeq`, `snailRaceCount_two_eq_closedForm`, `example6_rn1`, `example10_delta2_counterexample`, `example10_delta2_repaired`, `example10_values` |
| [`BellPolynomialFormula.lean`](Papers/arxiv_2607_02085/BellPolynomialFormula.lean) | Sec. 6 Definition 13 (`def-BellP`), Theorem 14 (`thm-faa`), Theorem 15 (`thm-formula2`, `bellp05`), Remark 16, Example 17 | `incompleteBellPoly_eq_paper_sum`, `bellUnitFromTwo`, `faaDiBruno_formula`, `faaDiBruno_piAntidiag_formula`, `incompleteBellPoly_bellUnitFromTwo_eq_stirlingSecondAssoc2`, `snailRaceCount_two_eq_sum_incompleteBellPoly`, `snailRaceCount_two_eq_sum_incompleteBellPoly_of_algebra`, `snailRaceCount_two_eq_sum_stirlingSecondAssoc2`, `remark_incompleteBellPoly_eq_zero_of_no_solution`, `remark_bellUnitFromTwo_no_solution_of_lt_two_mul`, `example_bellPoly_k1`, `example_bellPoly_k2_n6` |

## Upstream Canonical Foundations

- **Ordered set partitions & ordered Bell numbers**: `Combinatorics.OrderedSetPartition`, `Combinatorics.allOrderedPartitionLists`, `Combinatorics.OrderedSetPartition.card_filter_blockSizes_eq_div` (`PaperLib.Combinatorics.Enumerative.OrderedSetPartition`), `BooleanChain.IsOrderedPartition` (`PaperLib.Combinatorics.Enumerative.BooleanChainSum`), and `Nat.orderedBell` (`PaperLib.Combinatorics.Enumerative.BooleanChainBound`).
- **Positive compositions**: `Combinatorics.posCompositions` and `Combinatorics.posCompositionsOfLength` (`PaperLib.Combinatorics.Enumerative.WeakComposition`).
- **Formal exponential generating functions & exponential Taylor polynomials**: `PowerSeries.egf` (`PaperLib.Combinatorics.Analytic.GeneratingSeries`) and `Polynomial.expTaylor` (`PaperLib.NumberTheory.NewtonPolygon.ExponentialTaylor`).
- **Stirling numbers, surjections & 2-associated Stirling numbers**: `Nat.factorial_mul_stirlingSecond_eq_alternating_sum`, `Nat.card_surjective` (`PaperLib.Combinatorics.Enumerative.Twelvefold`), and `Nat.stirlingSecondAssoc2` (`PaperLib.Combinatorics.Enumerative.AssociatedStirling`).
- **Partial Bell polynomials & Faà di Bruno**: `Combinatorics.incompleteBellPoly`, `PowerSeries.expGenSeries` (`PaperLib.Combinatorics.Enumerative.ExponentialBell`), and `Combinatorics.iteratedDeriv_comp_eq_sum_incompleteBellPoly` (`PaperLib.Combinatorics.Enumerative.FaaDiBruno`).

## Formalization Notes

Three localized typographical discrepancies appear in `SnailRaceProblem_with_author_details.tex` (`arXiv:2607.02085`). In each case the underlying definitions are sound, no downstream theorems are affected, and both an explicit counterexample to the literal formula and the sharp repaired identity are formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Example 5 (`SnailRaceProblem_with_author_details.tex:164`, `arXiv:2607.02085`) — index typo in the $r_2(5, 2)$ recurrence expansion**:
   - The displayed specialization for $r_2(5, 2)$ writes
     $$\binom{5}{1} r_2(4, 2) + \sum_{i=2}^5 \binom{5}{i} r_2(5 - i, 2) = 5 \cdot 6 + 10 \cdot 7 + 10 \cdot 1 + 5 \cdot 0 + 1 \cdot 0 = 110.$$
   - Because $r_2(5 - i, 2) = 0$ for every $2 \le i \le 5$ (since $5 - i \le 3 < 4$), the literal left-hand side evaluates to $30 \ne 110$, whereas the numerical expansion $10 \cdot 7 + 10 \cdot 1 + 5 \cdot 0 + 1 \cdot 0$ corresponds to $r_2(5 - i, 1)$.
   - Formalized counterexample: `Papers.arxiv_2607_02085.example4_line164_counterexample` in [`Table1.lean`](Papers/arxiv_2607_02085/Table1.lean).
   - Repaired identity: `Papers.arxiv_2607_02085.example4_line164_repaired` in [`Table1.lean`](Papers/arxiv_2607_02085/Table1.lean) proves $\binom{5}{1} r_2(4, 2) + \sum_{i=2}^5 \binom{5}{i} r_2(5 - i, 1) = r_2(5, 2) = 110$.

2. **Section 5, Case 1 (Eq. (9), `SnailRaceProblem_with_author_details.tex:431–436`, `arXiv:2607.02085`) — upper summation limit in the alternating binomial sum for $r_1(n, k)$**:
   - For $n \in \mathbb{Z}_{\geqslant 0}$ and $k \in \mathbb{N}$, Eq. (9) states $r_1(n, k) = k!\, S(n, k) = \sum_{i=1}^n (-1)^{k-i} \binom{k}{i} i^n$.
   - The upper limit is written as $n$ rather than $k$: when $1 \le n < k$, terms with $n < i \le k$ are omitted, and at $n = 1, k = 2$ we have $r_1(1, 2) = 0$ whereas $\sum_{i=1}^1 (-1)^{2-i} \binom{2}{i} i^1 = -2$.
   - Formalized counterexample: `Papers.arxiv_2607_02085.specialCase1_counterexample` in [`SpecialCases.lean`](Papers/arxiv_2607_02085/SpecialCases.lean).
   - Repaired identities in [`SpecialCases.lean`](Papers/arxiv_2607_02085/SpecialCases.lean): `Papers.arxiv_2607_02085.specialCase1_repaired_upper_k` (upper limit $k$, valid for all $n \ge 1, k \ge 0$), `Papers.arxiv_2607_02085.specialCase1_repaired_range` (range $0 \le i \le k$, valid for all $n \ge 0, k \ge 0$), and `Papers.arxiv_2607_02085.specialCase1_repaired_ge` (confirming the upper limit $n$ holds whenever $1 \le k \le n$).

3. **Section 5, Case 2, Example 12 (`SnailRaceProblem_with_author_details.tex:492`, `arXiv:2607.02085`) — omitted odd-coordinate pairs in $\Delta_n^2$**:
   - Example 12 writes $\Delta_n^2 = \{(2, n - 2), (4, n - 4), \ldots, (n - 2, 2)\}$, whereas Eq. (10) defines $\Delta_n^2 = \{(l_1, l_2) \mid l_1 + l_2 = n,\ l_1, l_2 \ge 2\}$, which includes both even and odd coordinates $i$ with $2 \le i \le n - 2$ (including $(3, 2) \in \Delta_5^2$ and $(3, 3) \in \Delta_6^2$; note Eq. (14) at line 499 sums over all $2 \le i \le l - 2$, giving $r_2(6, 2) = 1490$).
   - Formalized counterexample: `Papers.arxiv_2607_02085.example10_delta2_counterexample` in [`SpecialCases.lean`](Papers/arxiv_2607_02085/SpecialCases.lean).
   - Repaired identity: `Papers.arxiv_2607_02085.example10_delta2_repaired` in [`SpecialCases.lean`](Papers/arxiv_2607_02085/SpecialCases.lean) proves $\Delta_n^2 = \{(i, n - i) \mid 2 \le i \le n - 2\}$ for all $n \ge 0$.
