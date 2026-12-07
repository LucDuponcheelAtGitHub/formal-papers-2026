# Connections Between Colored Restricted $b$-ary and Ordinary Partitions (`arXiv:2609.03248`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Karl Dilcher and Larry Ericksen, *"Connections between
colored restricted $b$-ary and ordinary partitions"* (`arXiv:2609.03248`).

## Formalization Notes

Recorded relative to the compiled source `connections8.tex`
(preprint `arXiv:2609.03248`, dated `2026-09-03`; no separate arXiv version metadata file is
staged).

### Section 6.1: Positive-part vs. weak compositions in `lem:6.1` and `prop:6.2`(b)

- **Source location**: `connections8.tex`, Section 6.1, Lemma 6.1
  (`lem:6.1`, lines 781–787) and Proposition 6.2(b) (`prop:6.2`, lines 792–803), compared with
  the definition of compositions in Section 4.1 (`lem:3.9` and proof, lines 491–513).
- **Description of discrepancy**:
  In Section 4.1, the paper defines an integer *composition* as an ordered partition with strictly
  positive parts ($\ge 1$): when expanding $\prod_{i=1}^\rho (1 + q + \dots + q^{\lambda_1})$
  there, Lemma 3.9 explicitly distinguishes ordered sums allowing $0$ ("ordered partitions of $n$
  consisting of exactly $\rho$ summands between $0$ and $\lambda_1$") from compositions obtained by
  adding $1$ to each summand ("compositions of $n + \rho$ into exactly $\rho$ parts between $1$ and
  $\lambda_1 + 1$").

  In Section 6.1, Equation `\eqref{6.1}` (lines 773–776) defines
  $$Y_n := [q^n]\left(1 + q + q^2 + \dots\right)^\rho = [q^n]\frac{1}{(1-q)^\rho} = \binom{n+\rho-1}{\rho-1},$$
  which counts ordered $\rho$-tuples of *nonnegative* integers summing to $n$ (weak compositions of
  $n$ into $\rho$ parts), or equivalently positive-part compositions of $n + \rho$ into $\rho$
  parts. Lemma 6.1 (`lem:6.1`, lines 781–787) and Proposition 6.2(b) (`prop:6.2`, lines 792–803)
  nevertheless refer to $Y_n$ as the number of "compositions of $n$ into (exactly) $\rho$ parts."
  Under the positive-part convention (`Composition n`, where every block is $\ge 1$), the number
  of compositions of $n$ of length $\rho \ge 1$ is $\binom{n - 1}{\rho - 1}$ for $n \ge \rho$ and
  $0$ for $n < \rho$, so neither `\eqref{6.2}` nor the resulting recurrence `\eqref{6.3}` holds
  literally with positive-part compositions of $n$.
- **Lean counterexamples** (`Papers/arxiv_2609_03248/Unrestricted.lean`, on canonical
  `Composition` and `Fin ρ → ℕ` carriers):
  - `counterexample_lem_6_1_one`: at $\rho = 2, n = 1$, there are `0` positive-part compositions of
    $1$ of length $2$, whereas `unrestrictedAllOneY 2 1 = 2`.
  - `counterexample_lem_6_1_two`: at $\rho = 2, n = 2$, there is `1` positive-part composition of
    $2$ of length $2$ ($1 + 1$), whereas `unrestrictedAllOneY 2 2 = 3`.
  - `counterexample_prop_6_2`: at $b = 2, \rho = 2, n = 1, j = 0$, replacing $Y_{2k}$ by positive-part
    compositions `#{c : Composition (2 * k) | c.length = 2}` gives recurrence sum `1`, whereas
    `unrestrictedCount 2 2 2 = 5`.
- **Amended statements** (`Papers/arxiv_2609_03248/Unrestricted.lean`):
  - `unrestrictedAllOneY_eq_ncard_weakComp`: for $\rho \ge 1$ and $n \ge 0$, `unrestrictedAllOneY ρ n`
    counts weak compositions `{x : Fin ρ → ℕ | ∑ i, x i = n}.ncard`.
  - `unrestrictedAllOneY_eq_card_composition` (with explicit bijection
    `weakCompFinEquivComposition`): for $\rho \ge 1$ and $n \ge 0$,
    `unrestrictedAllOneY ρ n = #{c : Composition (n + ρ) | c.length = ρ}`.
  - `unrestrictedCount_recurrence`, `unrestrictedCount_recurrence_weakComp`, and
    `unrestrictedCount_recurrence_composition`: the recurrence
    $C_b^\rho(bn + j) = \sum_{k=0}^n Y_{bk + j} C_b^\rho(n - k)$ ($0 \le j < b$) holds under
    either formulation of $Y_m$.

## Source & Attribution

- **Title**: *Connections between colored restricted $b$-ary and ordinary partitions*
- **Author(s)**: Karl Dilcher, Larry Ericksen
- **Copyright**: Copyright © 2026 Karl Dilcher, Larry Ericksen (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.03248 (`arXiv:2609.03248v1`); arXiv math.CO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Verification

- **Source file**: `connections8.tex` (1,281 lines; dated
  `2026-09-03`; no separate arXiv version metadata file is staged, so `connections8.tex` is
  recorded as `arXiv:2609.03248`).
- **Mathematical scope**: Covers all formalizable definitions, lemmas, propositions, corollaries,
  numerical examples, and Table 1 across Sections 1–6 of the paper.
- **Axioms and completeness**: Every declaration compiles with zero `sorry`s in Lean with standard
  axioms (`propext`, `Classical.choice`, `Quot.sound`), with no custom or external axioms.
- **Note**: Section 6.1's `lem:6.1` and `prop:6.2`(b) refer to weak compositions
  of $n$ into $\rho$ parts (or positive-part compositions of $n + \rho$ into $\rho$ parts) as
  "compositions of $n$ into $\rho$ parts"; see `## Formalization Notes` for Lean counterexamples
  against positive-part `Composition` and the repaired recurrences.

## Module Structure

All paper-specific definitions, theorems, and examples live inside namespace
`Papers.arxiv_2609_03248`, re-exported by `Papers/arxiv_2609_03248.lean`:

| Module | Coverage |
|:--- |:--- |
| [Core.lean](Papers/arxiv_2609_03248/Core.lean) | Colored $b$-ary partition counts (`Combinatorics.ColoredPartition`), ordinary partitions with at most one part per color (`Combinatorics.boundedWeakCompositions`), formal series `bAryFactorSeries`, `bAryProductSeries`, dissection recurrences, and combinatorial coefficient identities. |
| [Analytic.lean](Papers/arxiv_2609_03248/Analytic.lean) | Complex open-disc convergence ($\lvert q \rvert < 1/r$), evaluation, functional equations, and unconditional infinite products over $\mathbb{C}$. |
| [Restricted.lean](Papers/arxiv_2609_03248/Restricted.lean) | Section 1 (`prop:1.1`, `\eqref{1.1}`) non-squashing partitions and Euler's binary product; Section 2 (`def:2.1`, `\eqref{2.1}`, `prop:2.4`/`(a')`, `ex:2.5`, `lem:2.6`, `prop:2.7`, `ex:2.8`). |
| [RestrictedPoly.lean](Papers/arxiv_2609_03248/RestrictedPoly.lean) | Example 2.2 (`ex:2.2`), Section 3 (`def:3.1`, `prop:3.2`, `ex:3.3`, `prop:3.4`, `cor:3.5`) multivariate polynomials `MvPolynomial` and recurrences, Section 4 (`lem:3.6`–`prop:3.13`), and non-vacuity check `restricted_nonvacuity_witness`. |
| [Unrestricted.lean](Papers/arxiv_2609_03248/Unrestricted.lean) | Section 5 (`def:5.1`–`cor:5.5`) unrestricted parametric series and functional equation; Section 6.1 (`\eqref{6.1}`–`prop:6.5`) all-ones specializations, counterexamples/repairs for `lem:6.1`/`prop:6.2`, and alternating difference equations; Section 6.2 (`def:6.6`–`ex:6.17`, Table 1) divisibility multiplicities and $q$-Pochhammer congruences. |

## Source-to-Declaration Correspondence

- **Section 1** (`connections8.tex`, lines 51–112):
  - `prop:1.1` (Hirschhorn–Sellers non-squashing theorem): `IsNonSquashing`, `nonSquashingCount`,
    `nonSquashingCount_rec`, `nonSquashingCount_eq_coloredBAryCount`,
    `card_restricted_isPowTwo_eq_nonSquashing` (`Restricted.lean`).
  - `\eqref{1.1}` (Euler binary product): `hasProd_one_add_q_pow_two_pow_complex`,
    `tprod_one_add_q_pow_two_pow_complex` (`Restricted.lean`).
- **Section 2** (`connections8.tex`, lines 113–295):
  - `def:2.1`, `\eqref{2.1}`: `IsRestrictedColorBounds`, `restrictedBAryCount`,
    `powerSeriesMk_restrictedBAryCount_eq`, `hasSum_restrictedBAryCount_complex`,
    `hasProd_restrictedBAryCount_complex`, `tsum_restrictedBAryCount_eq_tprod_complex`
    (`Restricted.lean`).
  - `ex:2.2`, `\eqref{2.2}`: `example_restrictedBAryCount_two_three_rec`,
    `example_restrictedBAryCount_two_three` (`RestrictedPoly.lean`).
  - `prop:2.4` / `(a')`: `card_restricted_le_eq_card_parts_le`,
    `isColoredBAryMult_exactMult_iff`, `card_restricted_le_eq_binary_exactMult`,
    `card_parts_le_eq_binary_exactMult` (`Restricted.lean`).
  - `ex:2.5`: `example_restricted_le_three_six` (`Restricted.lean`).
  - `lem:2.6`, `\eqref{2.3}`–`\eqref{2.4}`: `mul_prod_range_geom_base_pow`,
    `prod_range_geom_base_pow_complex`, `hasProd_geom_base_pow_complex`,
    `tprod_geom_base_pow_complex`, `bAryProductSeries_geom_eq_mk_one` (`Restricted.lean`).
  - `prop:2.7`, `\eqref{2.5}`–`\eqref{2.6}`: `powerSeriesMk_restricted_le_eq_prod_expand`,
    `hasSum_restricted_le_complex`, `tsum_restricted_le_eq_prod_complex`,
    `powerSeriesMk_restricted_le_eq_bAryProductSeries`, `hasProd_restricted_le_bAry_complex`,
    `tsum_restricted_le_eq_tprod_bAry_complex`, `card_restricted_le_eq_bAry_mult_in_Icc`
    (`Restricted.lean`).
  - `ex:2.8`: `example_ternary_three_six` (`Restricted.lean`).
- **Section 3** (`connections8.tex`, lines 296–436, in `RestrictedPoly.lean`):
  - `def:3.1`, `\eqref{3.1}`: `restrictedFactorZ`, `restrictedPolySeries`, `restrictedPolyCoeff`,
    `eval_restrictedPolyCoeff_one`, `hasProd_restrictedPolySeries`.
  - `prop:3.2`, `\eqref{3.2}`–`\eqref{3.3}`: `restrictedPolyCoeff_zero`,
    `restrictedPoly_recurrence`, `restrictedPolyY`, `restrictedPolyY_eq_sum_boundedWeakCompositions`,
    `restrictedPolyY_zero`, `restrictedPolyY_one`, `restrictedPolyY_sum`,
    `restrictedPolyY_eq_zero_of_sum_lt`.
  - `ex:3.3`, `\eqref{3.4}`–`\eqref{3.7}`: `example_restrictedPolyCoeff_two_three`,
    `example_restrictedPolyY_two_three`, `example_restrictedBAryCount_two_three_rec`,
    `example_restrictedBAryCount_two_three`.
  - `prop:3.4`, `\eqref{3.8}`–`\eqref{3.9}`: `poly_restrictedPolyY_eq_prod`,
    `restrictedPolySeries_def`, `hasProd_restrictedPolySeries`.
  - `cor:3.5`, `\eqref{3.10}`–`\eqref{3.12}`: `restrictedSpecY`, `poly_restrictedSpecY_eq_prod`,
    `sum_restrictedSpecY`, `restrictedSpecY_self_sub`.
- **Section 4** (`connections8.tex`, lines 437–621, in `RestrictedPoly.lean`):
  - `lem:3.6`: `restrictedSpecY_eq_coloredOrdAtMostOneCount`.
  - `ex:3.7`: `example_restrictedSpecY_two_three`.
  - `prop:3.8`, `\eqref{3.13}`: `restrictedBAryCount_recurrence`, `restrictedBAryCount_recurrence_nat`.
  - `lem:3.9`: `boundedWeakCompositions_const_equiv_composition`,
    `restrictedSpecY_const_eq_card_composition`, `restrictedSpecY_const_one`.
  - `ex:3:10`, `\eqref{3.14}`: `example_trinomial_four`.
  - `\eqref{3.15}`, `ex:3.11`, `\eqref{3.17}`, `ex:3.12`, `prop:3.13` (`\eqref{3.19}`):
    `multStepΛ`, `multStepEval`, `multStepBAryCount`, `powerSeriesMk_multStepBAryCount_eq`,
    `hasProd_multStepBAryCount_complex`, `tsum_multStepBAryCount_eq_tprod_complex`,
    `ordPartBoundedCount`, `ordPartBoundedEquivBoundedWeakComp`, `poly_ordPartBoundedCount_eq_prod`,
    `multStepBAryCount_recurrence`, `multStepBAryCount_recurrence_nat`,
    `example_ordPartBounded_four_two`, `example_multStepBAryCount_two_four_two`.
- **Section 5** (`connections8.tex`, lines 622–763, in `Unrestricted.lean`):
  - `def:5.1`, `\eqref{5.1}`–`\eqref{5.2}`, `lem:5.2`, `ex:5.3`: `unrestrictedParamSeries`,
    `unrestrictedParamCoeff`, `unrestrictedCount`, `unrestrictedParamGF`,
    `hasSum_unrestrictedParamCoeff_complex`, `hasProd_unrestrictedParam_complex`,
    `tsum_unrestrictedParamCoeff_eq_tprod`, `unrestrictedCount_eq_card_coloredPartition`,
    `hasProd_unrestrictedCount_complex`, `hasSum_unrestrictedCount_complex`,
    `unrestrictedCount_two_two_values`.
  - `prop:5.4`, `cor:5.5` (`\eqref{5.4}`–`\eqref{5.9}`): `unrestrictedParamY`,
    `unrestrictedParamCoeff_recurrence`, `hasSum_unrestrictedParamY_complex`,
    `unrestrictedParamGF_eq_tsum_paramY_mul_tsum_expand`, `unrestrictedParamGF_functional_eq`,
    `unrestrictedParamSeries_eq_mul_expand`.
- **Section 6** (`connections8.tex`, lines 764–1228, in `Unrestricted.lean`):
  - `\eqref{6.1}`, `lem:6.1`, `prop:6.2`: `mk_one_pow_eq_mk_choose_add_sub`,
    `hasSum_choose_add_sub_complex`, `unrestrictedAllOneY`, `weakCompFinEquivComposition`,
    `unrestrictedAllOneY_eq_card_composition`, `unrestrictedAllOneY_eq_ncard_weakComp`,
    `unrestrictedCount_recurrence`, `unrestrictedCount_recurrence_composition`,
    `unrestrictedCount_recurrence_weakComp`, `counterexample_lem_6_1_one`,
    `counterexample_lem_6_1_two`, `counterexample_prop_6_2`.
  - `cor:6.3`–`prop:6.5`: `unrestrictedCount_one_recurrence`, `unrestrictedCount_one_mul_add_eq`,
    `unrestrictedCount_one_mul_sub`, `extendZero_unrestrictedCount_one_sub`,
    `unrestrictedCount_two_mul_add_one_sub`, `unrestrictedCount_two_mul_sub`,
    `unrestrictedSeries_mul_one_sub_pow`, `sum_neg_one_pow_choose_mul_extendZero_unrestrictedCount`,
    `unrestrictedCount_alternating_mul`, `unrestrictedCount_alternating_mul_add`.
  - `def:6.6`–`cor:6.12a`, `ex:6.8`, `ex:6.12`: `unrestrictedMultDivCount`,
    `unrestrictedMultDivSeries`, `hasProd_unrestrictedMultDivCount_complex`,
    `hasSum_unrestrictedMultDivCount_complex`, `overlineY`, `overlineY_eq_card_filter_card_parts_le`,
    `mk_overlineY_eq_prod_expand`, `hasSum_overlineY_complex`, `unrestrictedMultDivCount_recurrence`,
    `card_filter_card_parts_le_two`, `overlineY_two_left`,
    `unrestrictedMultDivCount_two_recurrence`, `unrestrictedMultDivCount_two_two_even_eq_odd`,
    `unrestrictedMultDivCount_two_two_recurrence`, `unrestrictedMultDivCount_two_two_odd_sub_even`,
    `unrestrictedMultDivCount_two_two_even_sub_odd`, `unrestrictedMultDivCount_two_two_second_diff`,
    `unrestrictedMultDivCount_two_four_values`, `unrestrictedMultDivCount_two_two_values`.
  - `def:6.14`, Table 1, `prop:6.15`, `cor:6.16`, `ex:6.17`: `qPochCoeff`,
    `polyQPochhammer_eq_sum_qPochCoeff`, `qPochCoeff_table_one`,
    `unrestrictedMultDivSeries_mul_polyQPochhammer`, `unrestrictedMultDivCount_qPoch_mul`,
    `unrestrictedMultDivCount_qPoch_mul_add`, `unrestrictedMultDivCount_two_qPoch_mul`,
    `unrestrictedMultDivCount_two_qPoch_mul_sub_one`, `unrestrictedMultDivCount_two_three_term_mul`,
    `unrestrictedMultDivCount_two_three_term_mul_sub_one`, `unrestrictedMultDivCount_three_two_values`.

## Building and Checking

```bash
lake build
lake exe axioms --module 'Papers.arxiv_2609_03248'
```
