# Formalization of `arXiv:2602.14314v1` (Campbell, 2026)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of John M. Campbell's paper *"The construction of $q$-analogues via
$_3\phi_2$-series and $q$-difference equations"* (`arXiv:2602.14314v1`, compiled source
`qaccelerateV238.tex`, lines 1–1936). All declarations live in
`namespace Papers.arxiv_2602_14314` and are proved under **standard Lean axioms** (`propext`,
`Classical.choice`, `Quot.sound`) with zero external megatheorems and zero `sorry`s.

## Formalization Notes

All references below cite the compiled source `qaccelerateV238.tex`
of John M. Campbell's *"The construction of $q$-analogues via $_3\phi_2$-series and $q$-difference
equations"* (`arXiv:2602.14314v1`).

### 1. Section 4.1, Example 4: Extraneous `q^n` Factor in Printed LHS (`qaccelerateV238.tex:864-875`)

- **Compiled statement**: Applying Theorem 1 at
  `(a, b, c, d) = (1/2, 1, 3/2, 3/2)`, the displayed `q`-analogue of Chu--Zhang Example 84 prints
  an extra factor `q^n` inside the left-hand sum:
  `(1 - q^3) \sum_{n=0}^{\infty} q^n [q^2; q^3 | q^2]_n q^{2n} / (1 - q^{2n+1})`.
- **Note**: Theorem 1 (`theoremquarter_alg` at `(α, β, γ, δ; q) = (q, q^2, q^3, q^3; q^2)`)
  yields `(1 - q^3) \sum_{n=0}^{\infty} [q^2; q^3 | q^2]_n q^{2n} / (1 - q^{2n+1})` (with `q^(2n)`
  rather than `q^(3n)`). With the extraneous `q^n` factor, the left-hand series diverges for
  `1 < |q|` while the right-hand series converges.
- **Counterexample (`Papers/arxiv_2602_14314/Errata.lean`, standard Lean axioms)**:
  At `q = (2 : ℝ)` (satisfying `1 < |q|` and `|q^(1 + 2 + 2) / q^(3 + 3)| < 1`):
  - `Papers.arxiv_2602_14314.not_summable_ex4PrintedLHSTerm_two` and
    `Papers.arxiv_2602_14314.not_summable_ex4PrintedLHS_two`: the printed left-hand summand
    satisfies `-16 / 49 > ex4PrintedLHSTerm 2 n` for all `n ≥ 1`, so the printed left-hand series
    is not summable.
  - `Papers.arxiv_2602_14314.summable_ex4RHS_two`: the right-hand series is summable.
  - `Papers.arxiv_2602_14314.ex4_printed_ne_rhs_at_two`: no `S : ℝ` makes both series converge to
    `S`.
- **Formalization**: Omitting the extraneous `q^n` factor on the left-hand side recovers the true
  identity for any complete normed field `𝕜` with `1 < ‖q‖` in
  `Papers.arxiv_2602_14314.qAnalogue_chu_zhang_84_repaired`
  (`Papers/arxiv_2602_14314/QuarterRateExamples.lean`), matching the classical `6 G` evaluation
  `Papers.arxiv_2602_14314.chu_zhang_ex84_sum` (`Papers/arxiv_2602_14314/QuarterRateClassical.lean`).

### 2. Section 4.3, Example 25: Swapped `(b, d)` in Prose Parameter Tuple (`qaccelerateV238.tex:1321-1328`)

- **Compiled statement**: The prose reads `Setting (a, b, c, d) = (-1/2, 1/3, 1, 1/6)` before
  displaying `8 √3 / 3 = \sum_{n=0}^{\infty} (1/4)^n [-1/2, 1/6, 5/6; 2/3, 1, 5/3]_n (18n + 5)`.
- **Note**: The tuple `(-1/2, 1/3, 1, 1/6)` duplicates Example 34 (`qaccelerateV238.tex:1409-1418`),
  where the Section 4.3 classical formula produces `-√3 Γ(1/3)^6 / (2^(14/3) π^3) < 0` (whose
  `n = 0` term is already `-1`), whereas swapping `b` and `d` to `(-1/2, 1/6, 1, 1/3)` yields
  Example 25's displayed positive series summing to `8 √3 / 3`.
- **Counterexample (`Papers/arxiv_2602_14314/Errata.lean`, standard Lean axioms)**:
  - `Papers.arxiv_2602_14314.ex25_prose_params_sum_neg_and_ne_displayed`: proves simultaneously
    that the prose tuple `(-1/2, 1/3, 1, 1/6)` sums to `-√3 Γ(1/3)^6 / (2^(14/3) π^3) < 0`
    (with `n = 0` term equal to `-1`), that the displayed Example 25 series sums to
    `8 √3 / 3 > 0`, and that the two sums are unequal.
- **Formalization**: Evaluated at `(a, b, c, d) = (-1/2, 1/6, 1, 1/3)`, both the classical formula
  `Papers.arxiv_2602_14314.ramanujan_type_ex25_sum`
  (`Papers/arxiv_2602_14314/SecondQuarterRateClassical.lean`) and its `q`-analogue for `1 < q : ℝ`
  `Papers.arxiv_2602_14314.qAnalogue_ex25_repaired`
  (`Papers/arxiv_2602_14314/SecondQuarterRate.lean`) hold unconditionally.

## Source & Attribution

- **Title**: *The construction of $q$-analogues via $_3\phi_2$-series and $q$-difference equations*
- **Author(s)**: John M. Campbell
- **Copyright**: Copyright © 2026 John M. Campbell (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2602.14314 (`arXiv:2602.14314v1`); arXiv math.CO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0)
  (https://creativecommons.org/licenses/by/4.0/, legal code:
  https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of
  CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No
  endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Formalization Notes

This formalization covers all compiled mathematical definitions, WZ/q-WZ transformations (Theorems 1
and 2, plus the unnumbered `q`-WZ and classical WZ identities in Sections 4.3, 4.4, and 4.5), all
40 explicit `q`-analogues and classical hypergeometric evaluations (Examples 1–40 and Sections
3.1–3.5), the Section 2 `q → 1` limit bridges, and the Section 5 infinite-`q`-Pochhammer `q`-series
identity and classical `2π / √3` series. Section 5 concludes (`qaccelerateV238.tex:1619-1623`) with
informal exploratory questions concerning integer partitions, which carry no theorem statement.

Two compiled statement discrepancies in `arXiv:2602.14314v1` are witnessed by explicit counterexamples
in [`Errata.lean`](Papers/arxiv_2602_14314/Errata.lean) (see [Formalization Notes](#formalization-notes)) and formalized in amended form:

1. **Section 4.1, Example 4** (`qaccelerateV238.tex:864-875`): the printed left-hand `q`-series
   contains an extraneous `q^n` inside the sum (divergent at `q = 2`,
   `Papers.arxiv_2602_14314.ex4_printed_ne_rhs_at_two`); repaired without the extra `q^n` in
   `Papers.arxiv_2602_14314.qAnalogue_chu_zhang_84_repaired`.
2. **Section 4.3, Example 25** (`qaccelerateV238.tex:1321-1328`): the prose tuple
   `(-1/2, 1/3, 1, 1/6)` duplicates Example 34 and yields a negative sum
   (`Papers.arxiv_2602_14314.ex25_prose_params_sum_neg_and_ne_displayed`); repaired at the
   swapped tuple `(-1/2, 1/6, 1, 1/3)` in `Papers.arxiv_2602_14314.qAnalogue_ex25_repaired` and
   `Papers.arxiv_2602_14314.ramanujan_type_ex25_sum`.

## Module Map

- [`Papers/arxiv_2602_14314.lean`](Papers/arxiv_2602_14314/): root module re-exporting all 20
  leaves.
- [`Foundations.lean`](Papers/arxiv_2602_14314/Foundations.lean): WZ pairs (`IsWZPair`), `EKHAD`-normalization
  (`ekhadNormalize`), bilateral WZ summation and uniform ratio domination, exterior-disk
  (`1 < ‖q‖`) `q`-Pochhammer and `₃ϕ₂` series (`QCalculus.phi32`), classical Pochhammer asymptotics,
  rational `Gamma` values, and Gauss `₂F₁(1)` summation bridges.
- [`HypergeometricSums.lean`](Papers/arxiv_2602_14314/HypergeometricSums.lean): non-Gauss `₃F₂(1)` evaluations for
  `2 Real.catalanConstant`, `π^2 / 6`, `π^2 / 8`, `16 / π - 4`, `2 log 2`, `π^2 / 4`, and
  `Γ(1/4)^4 / (16 π)`.
- [`QuarterRate.lean`](Papers/arxiv_2602_14314/QuarterRate.lean): Section 4.1 `+1/4` `q`-WZ Theorem 1 (`theoremquarter_alg`,
  `theoremquarter`, `theoremquarter_complex`).
- [`QuarterRateClassical.lean`](Papers/arxiv_2602_14314/QuarterRateClassical.lean): Section 4.1 classical `q → 1` WZ
  identity (`theoremquarter_classical`) and Examples 1–8 (`4/π`, `π^2/4`, `π^2/9`, `6G`, and four
  Ramanujan-type sums).
- [`QuarterRateExamples.lean`](Papers/arxiv_2602_14314/QuarterRateExamples.lean): Sections 3.1–3.3 and Section 4.1
  `q`-analogues for Examples 1–8 (including `qAnalogue_chu_zhang_84_repaired`).
- [`NegQuarterRate.lean`](Papers/arxiv_2602_14314/NegQuarterRate.lean): Section 4.2 `-1/4` `q`-WZ Theorem 2
  (`theoremnegquart_alg`, `theoremnegquart`, `theoremnegquart_complex`).
- [`NegQuarterRateClassical.lean`](Papers/arxiv_2602_14314/NegQuarterRateClassical.lean): Section 4.2 classical `q → 1` WZ
  identity (`theoremnegquart_classical`), Section 3.5 Adamchik–Wagon BBP formula for `π`, and
  Examples 9–10.
- [`NegQuarterRateExamples.lean`](Papers/arxiv_2602_14314/NegQuarterRateExamples.lean): Section 3.5 BBP `q`-analogue and
  Section 4.2 `q`-analogues for Examples 9–22 (including both forms of Example 11).
- [`NegQuarterRateExamplesClassical.lean`](Papers/arxiv_2602_14314/NegQuarterRateExamplesClassical.lean): Section 4.2
  classical Ramanujan-type evaluations for Examples 11–22.
- [`SecondQuarterRate.lean`](Papers/arxiv_2602_14314/SecondQuarterRate.lean): Section 4.3 `+1/4` `q`-WZ theorem, Section
  3.2(b) second Fabry–Guillera `q`-analogue (Example 23), and Examples 24–34 `q`-analogues
  (including `qAnalogue_ex25_repaired`).
- [`SecondQuarterRateClassical.lean`](Papers/arxiv_2602_14314/SecondQuarterRateClassical.lean): Section 4.3 classical
  `q → 1` WZ theorem and Examples 24–34 Ramanujan-type evaluations.
- [`SixtyFourthRate.lean`](Papers/arxiv_2602_14314/SixtyFourthRate.lean): Section 4.4 `+1/64` `q`-WZ theorem, Section 3.4
  Zeilberger `q`-analogue (Example 35), and Examples 36–37 `q`-analogues.
- [`SixtyFourthRateClassical.lean`](Papers/arxiv_2602_14314/SixtyFourthRateClassical.lean): Section 4.4 classical `q → 1` WZ
  theorem, Section 3.4 Zeilberger `4π^2 / 3` formula, and Examples 36–37.
- [`NegTwentySeventhRate.lean`](Papers/arxiv_2602_14314/NegTwentySeventhRate.lean): Section 4.5 `-1/27` `q`-WZ theorem.
- [`NegTwentySeventhRateClassical.lean`](Papers/arxiv_2602_14314/NegTwentySeventhRateClassical.lean): Section 4.5 classical
  `q → 1` WZ theorem and Examples 38–40 (`15π / 8`, `π^2 / 2`, `30 G`).
- [`NegTwentySeventhRateExamples.lean`](Papers/arxiv_2602_14314/NegTwentySeventhRateExamples.lean): Section 4.5
  `q`-analogues for Examples 38–40.
- [`ConclusionLimits.lean`](Papers/arxiv_2602_14314/ConclusionLimits.lean): Section 2 `q → 1` limit bridges
  (`tendsto_qBracket_one`, `tendsto_qPochhammer_cpow_div_one_sub_pow`, `tendsto_qGamma_limit`,
  `tendsto_qGamma_real`) and Section 5 classical `2π / √3` series (`hasSum_two_pi_div_sqrt_three`).
- [`ConclusionAlgebra.lean`](Papers/arxiv_2602_14314/ConclusionAlgebra.lean): Section 5 Cauchy-weight sum and finite
  rational `q`-series identity (`finite_q_series_identity`).
- [`Conclusion.lean`](Papers/arxiv_2602_14314/Conclusion.lean): Section 5 infinite-`q`-Pochhammer `q`-series identity via
  Tannery dominated convergence (`conclusion_q_series_normed`, `conclusion_q_series`,
  `conclusion_q_series_real`, `conclusion_q_series_of_norm_lt_third`).
- [`Errata.lean`](Papers/arxiv_2602_14314/Errata.lean): standard-Lean-axiom counterexamples for Example 4 (`q = 2`) and
  Example 25 (prose tuple).
