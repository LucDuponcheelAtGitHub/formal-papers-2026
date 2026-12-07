# A Proof of Andrews-El Bachraoui's Conjecture on the Parity of Coefficients of a $q$-Series

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Eric H. Liu and Ernest X. W. Xia, *A proof of Andrews-El Bachraoui's
conjecture on the parity of coefficients of a $q$-series* (`arXiv:2607.07145v2`, `2026-07-16`), in
`namespace Papers.arxiv_2607_07145`.

## Formalization Notes

Source: Eric H. Liu and Ernest X. W. Xia, *A proof of Andrews-El Bachraoui's conjecture on the
parity of coefficients of a $q$-series*, `arXiv:2607.07145v2` (`2026-07-16`, compiled from
`Andrews-Bachraoui-modulo-2.tex`).

All main theorems of the preprint (Theorem 1.1, Conjecture 1.2 / Theorem 1.3, Theorem 1.4, and
Theorem 1.5) hold as stated under standard Lean axioms. One minor index-shift typo in an
intermediate display of Section 3 was noted during formalization:

### 1. Index Shift in Eq. `(3.7)` (`Andrews-Bachraoui-modulo-2.tex`, lines 526–527)

- **Source statement**: In the proof of Theorem 1.4, Eq. `(3.4)` (line 481) establishes
  $$s_1(n) \equiv 4 u(n) + 4 \chi(n - 1) + \mu(n) \pmod 8.$$
  Following Eq. `(3.5)` (defining $u(n)$, lines 484–489) and Eq. `(3.6)` (showing $u(N) = 0$,
  lines 519–522), for prime $p \equiv 5, 7 \pmod 8$, $\alpha \ge 0$, and $n \ge 0$ with
  $p \nmid n$, Eq. `(3.7)` (lines 526–527, paired with Eq. `(3.8)` for $\mu(N) = 0$ at lines
  528–529; the source TeX assigns the same internal label key to Eqs. `(3.6)` and `(3.7)`) writes
  $$\chi\!\left(p^{2\alpha + 1} n + \frac{p^{2\alpha + 2} - 1}{8}\right) = 0.$$
- **Counterexample to the unshifted display**: Taking $p = 7$ ($7 \equiv 7 \pmod 8$), $\alpha = 0$,
  and $n = 2$ ($7 \nmid 2$) gives
  $$N = 7^1 \cdot 2 + \frac{7^2 - 1}{8} = 20.$$
  By Eq. `(2.11)` (lines 374–382), $\chi(k) = 1$ whenever $k + 1 = 2m^2 + m$ for
  some $m \in \mathbb{N}$. Since $20 + 1 = 21 = 2 \cdot 3^2 + 3$ ($m = 3$), one has
  $\chi(20) = 1 \neq 0$. This counterexample is formalized as
  `Papers.arxiv_2607_07145.chi_congr_arg_counterexample` in
  `Papers/arxiv_2607_07145/ParityAndCongruences.lean`.
- **Amended intermediate step**: Substituting $N = p^{2\alpha + 1} n + (p^{2\alpha + 2} - 1)/8$
  into Eq. `(3.4)` evaluates $\chi(N - 1)$ rather than $\chi(N)$. Because
  $8 N + 1 = p^{2\alpha + 1}(8n + p)$ has odd $p$-adic valuation $2\alpha + 1$ whenever
  $p \nmid n$, $8 N + 1$ cannot equal $(4m + 1)^2$, so
  $$\chi\!\left(p^{2\alpha + 1} n + \frac{p^{2\alpha + 2} - 1}{8} - 1\right) = 0$$
  holds for all primes $p \equiv 5, 7 \pmod 8$ and all $\alpha, n \ge 0$ with $p \nmid n$
  (`Papers.arxiv_2607_07145.chi_pred_congr_arg_eq_zero`), leaving Theorem 1.4
  (`Papers.arxiv_2607_07145.s1_congr_mod_eight`) unchanged.

## Source & Attribution

- **Title**: *A proof of Andrews-El Bachraoui's conjecture on the parity of coefficients of a $q$-series*
- **Author(s)**: Eric H. Liu, Ernest X. W. Xia
- **Copyright**: Copyright © 2026 Eric H. Liu, Ernest X. W. Xia (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2607.07145 (`arXiv:2607.07145v2`); arXiv math.NT (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

Every theorem, conjecture resolution, numbered $q$-series identity, and cited classical background
input in `arXiv:2607.07145v2` (including Andrews and El Bachraoui's companion decompositions,
Rogers's false theta identity, the prime-factorization formula for $r_2(n) = \#\{(x, y) \in
\mathbb{Z}^2 \mid x^2 + 2y^2 = n\}$, and Landau's lacunarity theorem for products of bilateral
quadratic theta series) is proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`), with zero external megatheorems and zero unproved hypotheses.

In matching the generating function $S_1(q) = \sum_{k=0}^\infty (-q^{k+1}; q)_\infty^2 q^k$ (Eq.
`(1.1)`) and Andrews's strictly concave composition series $v_d(n)$ for all $n \ge 0$ (where
$s_1(0) = 1$, $s_1(1) = 3$), the unique smallest part / central valley is indexed over
$\mathbb{N}$ ($k \ge 0$). Under the paper's standing analytic convention $\lvert q \rvert < 1$,
Landau's theorem on bilateral quadratic theta products is stated for integer-valued quadratic
polynomials on $\mathbb{Z}$ with positive leading coefficients.

## Module Structure

| Module | Contents |
|:--- |:--- |
| `Papers/arxiv_2607_07145/PartitionsAndCompanions.lean` | Combinatorial models `TwoColorSmallestPart` (`s1`) and `StrictConcaveComposition` (`vd`), bijection `s1_eq_vd`, formal series `seriesS1`, `seriesTe`, `seriesTo`, `seriesP`, `altTriSeries` in `ℤ⟦X⟧`, Eq. `(1.1)` (`coeff_seriesS1_eq_s1`), and sequences `te`, `toCoeff`, `chi`, `mu`, `uCount`. |
| `Papers/arxiv_2607_07145/AnalyticCompanions.lean` | Analytic $q$-series `analyticS1`, `analyticTe`, `analyticTo`, `analyticP`, `analyticAltTri` on $\lVert q \rVert < 1 \subset \mathbb{C}$ and Rogers's false theta identity $(q; q)_\infty T_e(q) = P(q)$ (`analyticTe_eq_div_pentagonal`). |
| `Papers/arxiv_2607_07145/CompanionDecompositions.lean` | Analytic Lebesgue identity (`tsum_lebesgue`) and companion decompositions for $S_1(q)$, $T_e(q)$, $T_o(q)$, and $P(q)$ (`analyticS1_eq_companion`, `two_mul_q_mul_analyticTo_eq`, `analyticS1_eq_altTri_add_four_mul_q_mul_analyticTo`). |
| `Papers/arxiv_2607_07145/FormalIdentities.lean` | Formal-analytic evaluation bridges lifting the companion identities to `ℤ⟦X⟧` and proving Theorem 1.1 (`s1_modEq_four`, `s1_mod_four_cases`). |
| `Papers/arxiv_2607_07145/QuadraticFormR2.lean` | Representation count $r_2(n)$ for $x^2 + 2y^2$ via the Euclidean arithmetic of $\mathbb{Z}[\sqrt{-2}]$ (`r2_eq_formula`, `r2_eq_zero_iff`, `r2_three_mul_eq_zero_of_r2_eq_zero`). |
| `Papers/arxiv_2607_07145/SeriesModuloTwo.lean` | Section 2 formal/analytic series splits (`pentagonalSeries_eq_seriesEvenP_sub_seriesOddP`, `seriesP_eq_two_mul_seriesEvenP_sub_pentagonalSeries`, `analytic_eq_1_5`, `analytic_eq_1_6`, `analytic_eq_1_7`) and modulo-$2$ reductions (`seriesTo_modTwo`, `toCoeff_modTwo_eq_sum`). |
| `Papers/arxiv_2607_07145/ParityAndCongruences.lean` | Proof of Conjecture 1.2 / Theorem 1.3 (`toCoeff_even_of_not_represented`, `toCoeff_even_of_prime_dvd_odd_multiplicity`), modulo-$8$ formula `s1_modEq_eight`, and Theorem 1.4 (`s1_congr_mod_eight`, `s1_mod_eight_mod_twentyFive`). |
| `Papers/arxiv_2607_07145/LacunarityAndDensity.lean` | Lacunary bilateral series (`IsLacunarySeries`), Landau's quadratic theta product theorem (`isLacunarySeries_bilateralQuadProdCoeff`), density-zero bounds for `uCount`, `chi`, and `mu`, and Theorem 1.5 (`tendsto_card_s1_not_modEq_eight_div`, `hasAsymptoticDensity_s1_modEq_eight`, `hasAsymptoticDensity_eight_dvd_s1`). |

## Main Theorem Correspondence

| Source item | Lean declaration(s) |
|:--- |:--- |
| Eq. `(1.1)` & $s_1(n) = v_d(n)$ | `coeff_seriesS1_eq_s1`, `hasSum_s1_eq_seriesS1`, `s1_eq_vd` |
| Theorem 1.1 ($s_1(n) \pmod 4$) | `s1_modEq_four`, `s1_mod_four_cases` |
| Companion identity & Eq. `(1.2)` | `analyticS1_eq_companion`, `seriesS1_eq_companion`, `seriesTo`, `toCoeff` |
| Conjecture 1.2 / Theorem 1.3 (Eq. `(1.3)`) | `toCoeff_even_of_not_represented`, `toCoeff_even_of_prime_dvd_odd_multiplicity` |
| Theorem 1.4 (Eq. `(1.4)`) & $p = 5, k = 0$ example | `s1_congr_mod_eight`, `s1_mod_eight_mod_twentyFive` |
| Theorem 1.5 (Eq. `(1.5)`) | `tendsto_card_s1_not_modEq_eight_div`, `hasAsymptoticDensity_s1_modEq_eight`, `hasAsymptoticDensity_eight_dvd_s1` |
| Section 2 $r_2(n)$ prime-factorization formula | `r2_eq_formula`, `r2_eq_zero_iff` |
| Section 3 Landau lacunarity theorem & Eqs. `(3.9)`–`(3.10)` | `isLacunarySeries_bilateralQuadProdCoeff`, `tendsto_card_uCount_ne_zero_div`, `tendsto_card_chi_ne_zero_div`, `tendsto_card_mu_ne_zero_div` |
