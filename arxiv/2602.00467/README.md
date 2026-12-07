# Formalization of `arXiv:2602.00467`: Logarithms and Stirling Numbers Associated with Delta Series

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 (`v4.36.0`, `module` system) of Dae San Kim and Taekyun Kim's paper
*Logarithms and Stirling numbers associated with delta series* (`arXiv:2602.00467`).

## Source & Attribution

- **Title**: *Logarithms and Stirling numbers associated with delta series*
- **Author(s)**: Dae San Kim, Taekyun Kim
- **Copyright**: Copyright © 2026 Dae San Kim, Taekyun Kim (retained under CC BY 4.0).
- **Source**: [`arXiv:2602.00467v1`](https://arxiv.org/abs/2602.00467v1)
  (`https://arxiv.org/abs/2602.00467`; staged verbatim in
  `LogStirlingNUmDelta.tex`;
  arXiv `math.NT`, 2026-01-31)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0)
  (`https://creativecommons.org/licenses/by/4.0/`, legal code:
  `https://creativecommons.org/licenses/by/4.0/legalcode`)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of
  CC BY 4.0; see `https://creativecommons.org/licenses/by/4.0/legalcode`).
- **Modifications / Adaptation Notice**: These Lean 4 modules
  ([`Papers/arxiv_2602_00467.lean`](Papers/arxiv_2602_00467/) and `Papers/arxiv_2602_00467/*.lean`)
  and this `README.md` are an AI-generated mathematical formalization
  adapted from the source preprint. No endorsement by or affiliation with the original authors or
  copyright holders is implied.

## Scope

- **Scope**: Formalizes all formalizable compiled definitions, propositions, lemmas, theorems,
  corollaries, generating-function identities, and all fifteen concrete examples `(a)`–`(o)` in
  `arXiv:2602.00467` (`LogStirlingNUmDelta.tex`), including:
  - Delta series $f(t)$, compositional inverses $\bar{f}(t)$, associated polynomial sequences
    $p_n(x) \sim (1, f(t))$, higher-order associated Bernoulli polynomials and numbers
    $B_{n,f(t)}^{(\alpha)}(x)$, associated Stirling numbers $S_2(n, k; f(t))$ and
    $S_1(n, k; f(t))$, associated Bell polynomials $\mathrm{Bel}_{n,f(t)}(x)$, associated
    logarithms $\log_{f(t)}(1 + t)$, and basis-change expansions `(24)`–`(25)` (Sections 1–2);
  - Orthogonality and inverse relations (Proposition 2.1 `(a)`–`(c)`), Lagrange inversion formulas
    `(A)`–`(C)`, generating-function identities `(26)`–`(32)`, and incomplete Bell polynomial
    formulas for $S_1(n, k; f(t))$ (Theorem 2.2);
  - Higher-order Bernoulli expansions via partial Bell polynomials and $S_2(n + j, j; f(t))$
    (Lemmas 2.3 and 2.4, Theorem 2.5, Corollary 2.6), binomial identities `(33)`, the
    Schlömilch-type formula connecting $S_1(n, k; f(t))$ and $S_2(n - k + j, j; f(t))$
    (Theorem 2.7), and the $S_2$-series expansion for $\log_{f(t)}(1 + t)$ (Theorem 2.8);
  - All fifteen examples `(a)`–`(o)` in Section 3: probabilistic degenerate Stirling numbers,
    logarithms, and Bernoulli polynomials (including the multinomial expansion for $Y \sim U[0, 1]$),
    monomials, degenerate falling factorials, rising factorials (Lah numbers), degenerate rising
    factorials (degenerate Lah numbers), central factorials, central Bell polynomials, degenerate
    central Bell polynomials, Lah-Bell polynomials, degenerate Lah-Bell polynomials, Bell
    polynomials, partially degenerate Bell polynomials, fully degenerate Bell polynomials,
    Mittag-Leffler polynomials, and Laguerre polynomials of order $-1$.
- **Source discrepancies**: Three minor boundary/typographical adjustments are documented in [`## Formalization Notes`](#formalization-notes) below.

## Module Architecture

| Module | Mathematical Role |
|:--- |:--- |
| [`DeltaSeries.lean`](Papers/arxiv_2602_00467/DeltaSeries.lean) | `IsDeltaSeries`, `deltaInv`, `associatedPoly`, `associatedNum`, `deltaBernoulliPoly`, `deltaBernoulliNum`, `deltaBernoulliNumZ`, `deltaStirlingSecond`, `deltaBellPoly`, `deltaLog`, `deltaStirlingFirst`, and basis expansions `(24)`–`(25)` |
| [`InversionAndBell.lean`](Papers/arxiv_2602_00467/InversionAndBell.lean) | Proposition 2.1 `(a)`–`(c)` (orthogonality and inverse relations), Lagrange inversion `(A)`–`(C)`, identities `(26)`–`(32)`, and Theorem 2.2 |
| [`SchlomilchFormula.lean`](Papers/arxiv_2602_00467/SchlomilchFormula.lean) | Lemma 2.3, Lemma 2.4, Theorem 2.5, Corollary 2.6, binomial identities `(33)`, Theorem 2.7 (Schlömilch-type formula), and Theorem 2.8 |
| [`ClassicalAndCentralExamples.lean`](Papers/arxiv_2602_00467/ClassicalAndCentralExamples.lean) | Degenerate exponentials and logarithms, `degStirlingSecond`, `degStirlingFirst`, `degBernoulliPoly`, `degBernoulliNum`, `degBernoulliNumZ`, and Eqs. `(13)`–`(18)` |
| [`ClassicalAndLahExamples.lean`](Papers/arxiv_2602_00467/ClassicalAndLahExamples.lean) | Delta-series composition laws (`IsDeltaSeries.subst`, `deltaInv_subst`, `deltaLog_subst`, `deltaStirlingSecond_subst_eq_sum`, `deltaStirlingFirst_subst_eq_sum`) and Section 3 Examples `(b)`–`(e)` |
| [`CentralExamples.lean`](Papers/arxiv_2602_00467/CentralExamples.lean) | Section 3 Examples `(f)`–`(h)`: central factorials $x^{[n]}$, $T_1(n, k)$, $T_2(n, k)$, central Bell polynomials $\mathrm{Bel}_n^{(c)}(x)$, $T_{1,\lambda}(n, k)$, $T_{2,\lambda}(n, k)$, and $\mathrm{Bel}_{n,\lambda}^{(c)}(x)$ |
| [`BellAndSpecialExamples.lean`](Papers/arxiv_2602_00467/BellAndSpecialExamples.lean) | Section 3 Examples `(i)`–`(o)`: Lah-Bell, degenerate Lah-Bell, Bell, partially degenerate Bell, fully degenerate Bell, Mittag-Leffler, and order-$(-1)$ Laguerre polynomials |
| [`ProbabilisticExamples.lean`](Papers/arxiv_2602_00467/ProbabilisticExamples.lean) | Section 3 Example `(a)`: probabilistic degenerate Stirling numbers $S_{2,\lambda}^Y(n, k)$, $S_{1,\lambda}^Y(n, k)$, $\log_\lambda^Y(1 + t)$, $\beta_{n,\lambda}^{(Y,\alpha)}(x)$, and the $Y \sim U[0, 1]$ multinomial formula |
| [`../arxiv_2602_00467.lean`](Papers/arxiv_2602_00467/) | Entry-point module re-exporting all eight submodules of `Papers.arxiv_2602_00467` |

## Formalization Notes

1. **Boundary condition $1 \le k$ in Theorem 2.2(i) and Eqs. `(16)`–`(17)`**:
   In the source manuscript, Eqs. `(16)`–`(17)` and Theorem 2.2(i) state $S_1(n, k; f(t)) = \binom{n-1}{k-1} B_{n-k, \bar{f}(t)}^{(n)}$ (and its degenerate specialization $S_{1,\lambda}(n, k) = \binom{n-1}{k-1} \beta_{n-k,\lambda}^{(n)}$) for $n \ge k \ge 0$. At $k = 0$, $\binom{n-1}{-1} = 0$ under standard binomial conventions, whereas $S_1(0, 0; f(t)) = 1$ (and under `ℕ` subtraction `0 - 1 = 0`, `(n - 1).choose 0 = 1`). Accordingly, the Lean formalization adds the hypothesis `hk : 1 ≤ k` to `deltaStirlingFirst_eq_choose_mul_deltaBernoulliNumZ`, `degStirlingFirst_eq_choose_mul_degBernoulliNumZ`, `signedStirlingFirst_eq_choose_mul_degBernoulliNumZ`, and `coeff_paperDegLog_pow_eq_degBernoulliNumZ`, while proving the $k = 0$ boundary cases separately (`deltaStirlingFirst_zero_zero`, `deltaStirlingFirst_succ_zero`) and proving Theorem 2.2(ii)–(iii) and Theorem 2.7 for all $0 \le k \le n$.
2. **Typo in Eq. `(25)` (`p_k(x)` for `p_n(x)`)**:
   In Section 2, Eq. `(25)` prints $(x)_n = \sum_{k=0}^n S_1(n, k; f(t)) p_n(x)$, whereas Eq. `(19-1)` in Section 1 has $p_k(x)$. The formalization (`descPochhammer_eq_sum_deltaStirlingFirst` and `eval_descPochhammer_eq_sum_deltaStirlingFirst`) uses the intended $p_k(x)$ (`associatedPoly f hf k`).
3. **Bell polynomial summation index in Section 2 (`k` for `n`)**:
   In Section 2, the explicit formula for $\mathrm{Bel}_{n, f(t)}(x)$ prints $\sum_{n=0}^{n} S_2(n, k; f(t)) x^k$ with summation index $n$ instead of $k$. The formalization (`deltaBellPoly`) sums over $k \in \{0, \dots, n\}$.

## Source Correspondence

| Source Reference (`LogStirlingNUmDelta.tex`) | Lean Module & Key Declarations |
|:--- |:--- |
| Section 1, Eqs. `(1)`–`(19)` | `DeltaSeries`, `InversionAndBell`, `ClassicalAndCentralExamples` (`degStirlingFirst_eq_choose_mul_degBernoulliNumZ`, `signedStirlingFirst_eq_choose_mul_degBernoulliNumZ`) |
| Section 2, Eqs. `(20)`–`(25)` | `DeltaSeries` (`associatedPoly`, `deltaBernoulliPoly`, `deltaStirlingSecond`, `deltaBellPoly`, `deltaLog`, `deltaStirlingFirst`, `associatedPoly_eq_sum_deltaStirlingSecond`, `descPochhammer_eq_sum_deltaStirlingFirst`) |
| Section 2, Proposition 2.1 `(a)`–`(c)` | `InversionAndBell` (`sum_deltaStirlingSecond_mul_deltaStirlingFirst`, `sum_deltaStirlingFirst_mul_deltaStirlingSecond`, `deltaStirling_inversion_iff`, `deltaStirling_upper_inversion_iff`) |
| Section 2, Lagrange inversion `(A)`–`(C)` & Eqs. `(26)`–`(32)` | `InversionAndBell` (`lagrange_inversion_coeff`, `lagrange_inversion_pow_coeff`, `lagrange_inversion_inv_coeff`, `deltaLog_eq_expGenSeries_deltaBernoulliNumZ`, `inv_factorial_smul_deltaLog_pow_eq_deltaBernoulliNumZ`, `inv_factorial_smul_deltaLog_pow_eq_incompleteBellPoly`) |
| Section 2, Theorem 2.2 | `InversionAndBell` (`deltaStirlingFirst_eq_choose_mul_deltaBernoulliNumZ`, `deltaStirlingFirst_eq_incompleteBellPoly_deltaStirlingFirst`, `deltaStirlingFirst_eq_incompleteBellPoly_deltaBernoulliNumZ`) |
| Section 2, Lemma 2.3 & Lemma 2.4 | `SchlomilchFormula` (`incompleteBellPoly_associatedNum_div`, `deltaBernoulliNum_deltaInv_eq_sum_incompleteBellPoly`, `deltaBernoulliNumZ_deltaInv_eq_sum_incompleteBellPoly`) |
| Section 2, Theorem 2.5 & Corollary 2.6 | `SchlomilchFormula` (`deltaBernoulliNum_deltaInv_eq_sum_deltaStirlingSecond`, `deltaBernoulliNumZ_deltaInv_eq_sum_deltaStirlingSecond`, `deltaBernoulliNum_deltaInv_one`, `deltaBernoulliNumZ_deltaInv_one`) |
| Section 2, Eq. `(33)` & Theorem 2.7 (Schlömilch-type formula) | `SchlomilchFormula` (`sum_choose_mul_choose_Icc`, `choose_schlomilch_coeff`, `deltaStirlingFirst_eq_sum_deltaStirlingSecond`) |
| Section 2, Theorem 2.8 | `SchlomilchFormula` (`coeff_deltaLog_eq_sum_deltaStirlingSecond`, `deltaLog_eq_expGenSeries_deltaStirlingSecond`) |
| Section 3, Example `(a)` (Eqs. `(35)`–`(36)` & $Y \sim U[0, 1]$) | `ProbabilisticExamples` (`probDegStirlingSecond`, `probDegStirlingFirst`, `probDegLog`, `probDegBernoulliPoly`, `deltaStirlingSecond_probDegDeltaSeries_eq`, `deltaStirlingFirst_probDegDeltaSeries_eq`, `deltaLog_probDegDeltaSeries_eq`, `probDegStirlingFirst_uniformUnitMeasure_one`) |
| Section 3, Examples `(b)`–`(e)` | `ClassicalAndLahExamples` (`deltaStirlingSecond_X`, `deltaStirlingSecond_scaledExpSubOne`, `deltaStirlingSecond_oneSubExpNeg`, `deltaStirlingSecond_scaledExpSubOne_neg`, and corresponding first-kind & logarithm theorems) |
| Section 3, Examples `(f)`–`(h)` | `CentralExamples` (`deltaStirlingSecond_centralSinhSeries`, `deltaStirlingSecond_centralArcsinhSeries`, `deltaStirlingSecond_degCentralArcsinhSeries`, and corresponding first-kind & logarithm theorems) |
| Section 3, Examples `(i)`–`(o)` | `BellAndSpecialExamples` (`deltaStirlingSecond_lahNegDeltaSeries`, `deltaStirlingSecond_degLahDeltaSeries`, `deltaStirlingSecond_log`, `deltaStirlingSecond_degLogOneAdd`, `deltaStirlingSecond_fullDegBellDeltaSeries`, `deltaStirlingSecond_mittagLefflerDeltaSeries`, `deltaStirlingSecond_laguerreNegOneDeltaSeries`, and corresponding first-kind & logarithm theorems) |
