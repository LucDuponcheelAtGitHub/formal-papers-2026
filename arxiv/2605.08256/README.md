# Formalization of `arXiv:2605.08256`

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Alexander R. Povolotsky's preprint *"Frequency Ordered Ratio Families Arising from the Factorization of $p_{m-1}+1$"* (compiled PDF/TeX title: *"The Frequency-Ordered Ratio Sequence Derived from Prime Successors and OEIS A223881"*; `arXiv:2605.08256v2`, submitted 2026-05-26, updated 2026-05-28), constructed under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

Two statements in `arXiv:2605.08256v2` (*Frequency Ordered Ratio Families Arising from the Factorization of $p_{m-1}+1$*, compiled TeX title *The Frequency-Ordered Ratio Sequence Derived from Prime Successors and OEIS A223881*, submitted 2026-05-26, updated 2026-05-28) differ from their literal phrasing unless either the A223881 filter $L_m > m$ is restored or a reported finite count is corrected. Both items below are accompanied by compiling proofs and counterexamples in [AnalyticBounds.lean](Papers/arxiv_2605_08256/AnalyticBounds.lean).

### 1. Section 6, Theorem 2 (lines 130–135): Missing A223881 filter $L_m > m$

- **Source statement**: Theorem 2 (lines 130–135) states: *"For all indices $m \ge 6$, the remaining ratio $R_m$ satisfies the strict inequality $R_m < \ln m + \ln(\ln m) + 1$."*
- **Note**: Without the filtering condition $L_m > m$ (`IsA223881 m`) introduced in Section 2, the inequality fails at $m = 6$, where $p_5 = 11$, $n_6 = 12 = 4 \cdot 3$, $L_6 = 3 \le 6$, and
  $$R_6 = 4 > \ln 6 + \ln(\ln 6) + 1 \approx 3.375.$$
- **Lean counterexample**: `Papers.arxiv_2605_08256.theorem2_counterexample_m6` and `Papers.arxiv_2605_08256.not_theorem2_unfiltered` in [AnalyticBounds.lean](Papers/arxiv_2605_08256/AnalyticBounds.lean).
- **Formalized statement**: Under the standing filter `IsA223881 m` ($L_m > m$), the bound holds for all $m \ge 6$ (and in fact $R_m < \ln m + \ln(\ln m)$): `Papers.arxiv_2605_08256.ratioSeq_lt_log_add_log_log` and `Papers.arxiv_2605_08256.theorem2_ratioSeq_lt`.

### 2. Section 9, Table 1 (line 169): Count for $R_m = 14$ at $N = 2000000$

- **Source statement**: Section 9, Table 1 (line 169) lists `Count (N=2000000)` for $R_m = 14$ as $1$ (and lines 178–179 describe a single occurrence of $14$).
- **Note**: The actual count $\#\{3 \le m \le 2000000 : L_m > m,\; R_m = 14\}$ is strictly greater than $1$. In fact, two explicit indices with $3 \le m \le 2000000$, $L_m > m$, and $R_m = 14$ are given by the prime pairs
  - $p_{m_1 - 1} = 28807813$, $n_{m_1} = 14 \cdot 2057701$, with $L_{m_1} = 2057701 > 2000000 \ge m_1$, and
  - $p_{m_2 - 1} = 29149777$, $n_{m_2} = 14 \cdot 2082127$, with $L_{m_2} = 2082127 > 2000000 \ge m_2$,

  where $m_i = \pi(p_{m_i - 1}) + 1 \le 2000000$ is proved unconditionally via explicit Chebyshev bounds and Abel summation, and primality is certified via `Nat.prime_of_lucasStepCheck`.
- **Lean counterexample**: `Papers.arxiv_2605_08256.table1_count_14_counterexample` (`2 ≤ ratioCount 2000000 14`) and `Papers.arxiv_2605_08256.ratioCount_2000000_14_ne_one` in [AnalyticBounds.lean](Papers/arxiv_2605_08256/AnalyticBounds.lean).

## Source & Attribution

- **Title**: *Frequency Ordered Ratio Families Arising from the Factorization of $p_{m-1}+1$* (compiled PDF/TeX title: *The Frequency-Ordered Ratio Sequence Derived from Prime Successors and OEIS A223881*)
- **Author(s)**: Alexander R. Povolotsky
- **Copyright**: Copyright © 2026 Alexander R. Povolotsky (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2605.08256 (`arXiv:2605.08256v2`, submitted 2026-05-26, updated 2026-05-28); arXiv math.NT (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

The formalization covers all definitions, proved theorems, Conjecture 1, linear-family claims, and Section 11 Problem 2 predicates in `arXiv:2605.08256v2` (compiled TeX sections 2, 4, 5, 6, 7, 8, 9, 10, and 11), proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) inside `namespace Papers.arxiv_2605_08256`. The following computational and open-ended items are scoped or not formalized verbatim:
- The large finite enumerations reported in Sections 2, 3, and 9 (`N = 50000` and `N = 2000000`, including the remaining Table 1 counts and the `N = 2000000` ordering `2, 6, 4, 8, 10, 12, 14, 16`) are not executed verbatim up to `2000000` in Lean; instead, we prove exact small-scale evaluations (`ratioMultiset 13 = {2}`, `frequencyOrderedRatios 13 = [2]`, and explicit witnesses at `m = 6, 13, 39`) together with an explicit Lean refutation of Table 1's reported count for $R_m = 14$ at $N = 2000000$ (`table1_count_14_counterexample`).
- Section 11 Open Problem 1 asks an open-ended question—to characterize the distribution of the gaps between successive even values in the sequence as $N \to \infty$—without stating a conjectural distribution law, so its gap-distribution characterization is not formalized; we define only the preliminary eventual-occurrence predicate `AllEvenRatiosOccur`.

Section-by-section summary:

- **Section 2 (Definitions)**: one-indexed prime $p_n = \mathrm{Nat.nth}\;\mathrm{Prime}\;(n - 1)$ (`oneIndexedPrime`), prime successor $n_m = p_{m-1} + 1$ (`primeSucc`), greatest prime factor $L_m$ (`largestPrimeFactor`), ratio $R_m = n_m / L_m$ (`ratioSeq`), OEIS A223881 membership $L_m > m$ (`IsA223881`), multiset $\mathcal{M}(N)$ (`ratioMultiset`), filtered and unfiltered counts (`ratioCount`, `unfilteredRatioCount`), distinct values (`distinctRatios`), and decreasing-frequency order (`freqOrder`, `frequencyOrderedRatios`).
- **Section 4 (Theorem 1 — Parity Constraint)**: both the filtered Theorem 1 (`theorem1_even_ratioSeq`) and the unconditional parity result for all $m \ge 3$ (`even_ratioSeq`), together with `even_of_mem_ratioMultiset`, `two_le_of_mem_ratioMultiset`, `ratioCount_eq_zero_of_odd`, and `unfilteredRatioCount_eq_zero_of_odd`.
- **Section 5 (Conjecture 1)**: formalized as explicit `Prop` predicates `RatioAsymptoticConjecture` (filtered $\mathcal{M}(N)$ form) and `UnfilteredRatioAsymptoticConjecture`, proved equivalent via `ratioAsymptoticConjecture_iff_unfiltered` using `unfilteredRatioCount_sub_ratioCount_le`.
- **Section 6 (Theorem 2 — Analytic Upper Bound)**: amended statement under `IsA223881 m` (`theorem2_ratioSeq_lt`, and stronger `ratioSeq_lt_log_add_log_log`: $R_m < \ln m + \ln \ln m$) via the explicit Rosser–Schoenfeld upper bound on $p_{m-1}$, paired with the counterexample at $m = 6$ refuting the literal unfiltered statement (`theorem2_counterexample_m6`, `not_theorem2_unfiltered`).
- **Section 7 (Theorem 3 — Upper Bound)**: proved in both unfiltered (`theorem3_unfiltered_isBigO`, explicit `unfilteredRatioCount_le_explicit`) and filtered (`theorem3_isBigO`) forms via the Selberg/Brun linear-form upper sieve bound (`Nat.twoStepPrimeCount_le`).
- **Section 8 (Prime Values of $R_m$)**: `prime_ratioSeq_eq_two`, `prime_mem_ratioMultiset_iff`, `two_mem_ratioMultiset`, and `distinctRatios_filter_prime`.
- **Section 9 (Table 1 Refutation)**: refutes the reported count `1` for $R_m = 14$ at $N = 2000000$ via certified Lucas primality proofs and an explicit Abel-summation upper bound $\pi(29149777) \le 1999999$ (`table1_count_14_counterexample`, `ratioCount_2000000_14_ne_one`).
- **Section 10 (Linear Families Phenomenon)**: `primeSucc_eq_ratioSeq_mul_largestPrimeFactor_real`, `linear_family_collinear`, `index_lt_primeSucc_div_ratioSeq`, and `index_lt_primeSucc_div_ratioSeq_iff`.
- **Section 11 (Open Problems)**: records the preliminary eventual-occurrence predicate `AllEvenRatiosOccur` (without formalizing Problem 1's open-ended gap distribution), and formalizes Problem 2 via `RatioAsymptoticWithConstOne`, the literal $\varphi(r) = \varphi(2)$ predicate `RatioToTwoAsymptoticEqTotient` (proved unconditionally via `ratioToTwoAsymptoticEqTotient_holds`, since even $r \ge 2$ with $\varphi(r) = 1$ forces $r = 2$), and the general $1/\varphi(r)$ predicate `RatioToTwoAsymptotic` (together with `ratioAsymptoticConjecture_of_constOne` and `ratioToTwoAsymptotic_of_constOne`).

See `## Formalization Notes` for the two compiled-source discrepancies verified in Lean.

## Module Mapping

| Source Section | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Umbrella export | [Papers/arxiv_2605_08256.lean](Papers/arxiv_2605_08256/) | Re-exports `Basic` and `AnalyticBounds` |
| Sections 2, 4, 8, 10 | [Basic.lean](Papers/arxiv_2605_08256/Basic.lean) | `oneIndexedPrime`, `primeSucc`, `largestPrimeFactor`, `ratioSeq`, `IsA223881`, `ratioMultiset`, `ratioCount`, `frequencyOrderedRatios`, `theorem1_even_ratioSeq`, `prime_ratioSeq_eq_two`, `linear_family_collinear`, `index_lt_primeSucc_div_ratioSeq_iff`, `ratioMultiset_thirteen` |
| Sections 5, 6, 7, 9, 11 | [AnalyticBounds.lean](Papers/arxiv_2605_08256/AnalyticBounds.lean) | `RatioAsymptoticConjecture`, `ratioAsymptoticConjecture_iff_unfiltered`, `theorem2_counterexample_m6`, `theorem2_ratioSeq_lt`, `theorem3_isBigO`, `table1_count_14_counterexample`, `AllEvenRatiosOccur`, `RatioAsymptoticWithConstOne`, `RatioToTwoAsymptoticEqTotient`, `RatioToTwoAsymptotic` |
