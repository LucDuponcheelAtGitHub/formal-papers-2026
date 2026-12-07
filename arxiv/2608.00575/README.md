# The Finitude of the Fibers of the Complementary Bell Numbers (`arXiv:2608.00575`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of John M. Campbell, *"The finitude of the fibers of the complementary Bell numbers"* (`arXiv:2608.00575`), proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *The finitude of the fibers of the complementary Bell numbers*
- **Author(s)**: John M. Campbell
- **Copyright**: Copyright © 2026 John M. Campbell (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2608.00575 (`arXiv:2608.00575v1`); arXiv math.CO, math.NT (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

For $n \ge 0$, let $B_n(x) = \sum_{k=0}^n \genfrac{\{}{\}}{0pt}{}{n}{k} x^k$ denote the $n$-th single-variable Bell polynomial and $f(n) = B_n(-1)$ the $n$-th complementary Bell number. Subbarao and Verma (2001, Problem 5.7) asked whether $f(n)$ takes every integer value at most finitely many times. Campbell resolves this question in the affirmative by combining weighted partial Motzkin paths, $2$-adic finite-difference divisibility bounds, Mahler–Newton interpolation in the one-variable Tate algebra $\mathbb{Q}_2\langle z \rangle$, and Strassmann's theorem.

Every definition, example, figure, cited prerequisite (including the Motzkin-array identity $f(n) = W_{n, 0}$, An's $2$-adic congruence $\Delta_{6(2t - 1)}^r W_{n, k} \equiv 0 \pmod{2^r}$, and Strassmann's theorem), lemma, and theorem of `ComplementaryV197.tex` is proved under standard Lean axioms without custom external axioms.

## Section-to-Module Mapping

All paper-specific declarations reside in `namespace Papers.arxiv_2608_00575` and are exported via `Papers/arxiv_2608_00575.lean`:

| Source section | Lean module | Key formalized results |
|:--- |:--- |:--- |
| Section 1 (Introduction and background) | `Papers/arxiv_2608_00575/MotzkinBell.lean` | `bellPoly`, `complementaryBell` ($f(n) = B_n(-1)$), `distinctFactorizations`, `estar` ($e^\ast(n)$), `estar_prod_primes` ($e^\ast(p_1 \cdots p_k) = f(k)$), and `tprod_one_sub_cpow_eq_one_add_tsum_estar` ($\prod_{n=2}^\infty (1 - n^{-s}) = 1 + \sum_{n=2}^\infty e^\ast(n) n^{-s}$ for $\mathrm{Re}(s) > 1$). |
| Section 2 & Section 2.1 (Shift/difference operators & Partial Motzkin paths; Definitions 1–3, Examples 1–3, Figure 1, Lemma 1) | `Papers/arxiv_2608_00575/MotzkinBell.lean` | `shiftOp`, `PartialMotzkinPath`, `betaWeight`, `gammaWeight`, `deltaWeight`, `campbellPathWeight`, `examplePathFig1` ($\mathrm{wt}(P) = -2$), `motzkinArray` ($W_{n, k}$), $7 \times 7$ array `motzkinArray_fin_seven`, recurrences `motzkinArray_succ_zero` and `motzkinArray_succ_of_pos`, `two_pow_half_mul_motzkinArray`, `complementaryBell_eq_motzkinArray_zero` ($f(n) = W_{n, 0}$), and An's congruence `fwdDiff_six_odd_motzkinArray_modEq_zero` / `two_pow_dvd_fwdDiff_six_odd_motzkinArray`. |
| Section 2.2 & Section 2.3 ($2$-adic analysis, Tate algebra $\mathbb{Q}_2\langle z \rangle$, and Strassmann's theorem) | `Papers/arxiv_2608_00575/TateStrassmann.lean` | `addValuation_padicTwo_eq` ($\nu_2(0) = +\infty$), `norm_padicTwo_eq`, `existsUnique_zpow_mul_unit_padicTwo`, `TateAlgebraTwo`, `exists_norm_eq_coeff_norm`, `exists_norm_eq_two_zpow_neg_min_valuation`, `evalTateTwo`, `tendsto_partialSum_evalTateTwo`, `norm_evalTateTwo_le`, `strassmannDeg`, Strassmann's theorem `encard_zeros_le_strassmannDeg` / `finite_zeros_of_ne_zero`, `binomTate`, and Legendre's formula `padicValNat_two_factorial_eq_sum`. |
| Section 3 (Main result; Lemmas 2–4, Theorem 1, and concluding remarks) | `Papers/arxiv_2608_00575/MainResult.lean` | Lemma 2 (`le_addValuation_fwdDiff_twelve_complementaryBell` / `two_pow_two_mul_dvd_fwdDiff_twelve_complementaryBell`), Lemma 3 (`interpolatingSeries`, `evalTateTwo_interpolatingSeries_natCast`, `exists_tateSeries_interpolating_complementaryBell`), Lemma 4 (`interpolatingSeries_ne_algebraMap`, `evalTateTwo_interpolatingSeries_zero_ne_one`), Theorem 1 (`finite_complementaryBell_fiber`, `encard_complementaryBell_fiber_lt_top`), uniform fiber bound (`exists_uniform_bound_complementaryBell_fiber`), divergence (`tendsto_abs_complementaryBell_atTop`), and multi-element fiber witnesses (`complementaryBell_multi_fiber_witnesses`). |
