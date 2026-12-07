# Formalization of `arXiv:2607.11113`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

Compiled source: `main.tex` (`arXiv:2607.11113`, dated `2026-07-13`).

1. **Missing $(k, e) \neq (1, 1)$ guard in Eq. (51), Theorem 1.4 (`eq:6`), $K = 2$, Eq. (52), and Eq. (54) (`main.tex` lines 130–135, 531–567)**
   - **Note**: For integers $k \ge 1, e \ge 1, n \ge 1, K \ge 1$ with $\gcd(n, K!) = 1$, the generalized Lehmer-type binomial $G_e(n) = \binom{k n - 1}{\lfloor n / e \rfloor}$ vanishes whenever $k = 1$, $e = 1$, and $n \ge 2$, because $1 \cdot n - 1 = n - 1 < n = \lfloor n / 1 \rfloor$. At $(k, e, n, K) = (1, 1, 2, 1)$ ($\gcd(2, 1!) = 1$), $G_1(2) = \binom{1}{2} = 0$, so $G_e(d) \neq 0$ fails for $d = 2 \mid 2$, leaving the division in Eq. (51) undefined and making the Möbius product $\prod_{d \mid 2} G_1(d)^{\mu(2/d)}$ vanish ($0 \not\equiv 1 \pmod{4}$).
   - **Lean counterexample**: `Papers.arxiv_2607_11113.erratum_eq51_eq6_counterexample` in `Papers/arxiv_2607_11113/Errata.lean`.
   - **Formalized statement**: Adding $(k, e) \neq (1, 1)$ ensures $k d - 1 \ge \lfloor d / e \rfloor$ and $G_e(d) \ge 1$ for every $d \mid n$; proved in `Papers.arxiv_2607_11113.lehmerTruncProd_eq_prod_moebius_genLehmerBinom` and `Papers.arxiv_2607_11113.genLehmerBinom_moebius_prod_modEq_bell` (`Papers/arxiv_2607_11113/BellProducts.lean`).

2. **Missing divisibility guards in Theorem 2.1 (`eq:25` and `eq:26`, `main.tex` lines 261–273)**
   - **Note**: Theorem 2.1 deduces Eqs. (25) and (26) by dropping the $t^{M-1} p^l B_M$ term (for even $M$) and the $\frac{M}{2} B_{M-1} t^{M-2} p^{2l}$ term (for odd $M$) from Lemma 2.1 without excluding the von Staudt–Clausen denominators $p \mid \mathrm{den}(B_M)$ or $p \mid \mathrm{den}(B_{M-1})$:
     - In Eq. (25) (even $M \ge 4$), when $(p - 1) \mid M$, $p \mid \mathrm{den}(B_M)$ by von Staudt–Clausen, so $t^{M-1} p^l B_M$ is nonzero modulo $p^l$. At $p = 5, l = 1, t = 2, M = 4$ ($s = 1$), the left-hand side of Eq. (25) is $3^4 + 1^4 = 82 \equiv 2 \pmod{5}$, whereas the right-hand side $-\frac{2^4}{5} B_5(1/2)$ is $0 \not\equiv 2 \pmod{5}$.
     - In Eq. (26) (odd $M \ge 3$), when $(p - 1) \mid (M - 1)$ and $p \nmid M$, $p \mid \mathrm{den}(B_{M-1})$ by von Staudt–Clausen, so $\frac{M}{2} B_{M-1} t^{M-2} p^{2l}$ is nonzero modulo $p^{2l}$. At $p = 5, l = 1, t = 2, M = 9$ ($s = 1$), the left-hand side of Eq. (26) is $3^9 + 1^9 = 19684 \equiv 9 \pmod{25}$, whereas the right-hand side $\frac{2^9}{10}(B_{10} - B_{10}(1/2))$ is $\frac{31}{4} \equiv 14 \pmod{25}$.
   - **Lean counterexamples**: `Papers.arxiv_2607_11113.erratum_eq25_counterexample` and `Papers.arxiv_2607_11113.erratum_eq26_counterexample` in `Papers/arxiv_2607_11113/Errata.lean`.
   - **Amended statements**: Adding $\neg (p - 1 \mid M)$ in Eq. (25) and $\neg (p - 1 \mid M - 1) \lor p \mid M$ in Eq. (26) restores the exact hypotheses needed for Eqs. (27)–(29) and Theorem 2.2 (`eq:32`); proved in `Papers.arxiv_2607_11113.sum_Icc_prime_pow_sub_mul_pow_even_modEq_pow` and `Papers.arxiv_2607_11113.sum_Icc_prime_pow_sub_mul_pow_odd_modEq_pow_two_mul` (`Papers/arxiv_2607_11113/LocalBernoulli.lean`).

3. **Prose Jacobi symbol identification $J_e(n) = \left(\frac{n}{e}\right)$ for even $e \in \{2, 4, 6\}$ (`main.tex` lines 71, 82–87)**
   - **Note**: Eq. (1) defines $J_e(n) = 1$ if $n \equiv 1 \pmod e$, $-1$ if $n \equiv -1 \pmod e$, and $0$ otherwise, and the surrounding prose states that $J_e(n)$ is the Jacobi symbol $\left(\frac{n}{e}\right)$ for $e \in \{2, 3, 4, 6\}$. In standard number theory, the Jacobi symbol $\left(\frac{n}{e}\right)$ is defined only for positive **odd** integers $e$ (and for $e = 3$ agrees with $J_3(n)$ on $\gcd(n, 3) = 1$, whereas $J_2(n) = 1$ on odd $n$, $J_4(n) = (-1)^{(n-1)/2}$, and $J_6(n) = \left(\frac{n}{3}\right)$ on $\gcd(n, 6) = 1$).
   - **Lean witness**: `Papers.arxiv_2607_11113.jacobiModSign_intended_domain_witness` (`Papers/arxiv_2607_11113/Defs.lean`) formalizes $J_e(n)$ directly via Eq. (1) (`jacobiModSign`) and relates $J_3(n)$ and $J_6(n)$ to Mathlib's `jacobiSym`.

4. **$j = 0, i = 0$ boundary term $(t - s)/t$ in Eqs. (16)–(18) (`main.tex` lines 201–219)**
   - **Note**: In Eq. (15), the $j = 0$ summand is $\binom{M}{0}(p^l)^M(-t)^0 \sum_{r=1}^N r^0 = (p^l)^M N$. Under Mathlib's standard $B_1 = -1/2$ convention (`bernoulli_one`), applying Eq. (16) at $j = 0$ yields $\frac{B_1(N + 1) - B_1}{1} = N + 1$ rather than $\sum_{r=1}^N r^0 = N$ (differing by $1$, or $(t - s)/t$ when comparing $N + 1 = (p^l + t - s)/t$ against $p^l / t$ in Eqs. (17)–(18) at $j = 0, i = 0$), whereas Eqs. (16)–(18) hold identically for all $j \ge 1$ and agree with the full $j \ge 0$ sum modulo $p^{3l - 1}$ whenever $M \ge 3$.
   - **Lean witness**: `Papers.arxiv_2607_11113.erratum_eq16_j0_boundary` in `Papers/arxiv_2607_11113/Errata.lean`.

5. **Implicit $p \nmid (e^{\varphi(p^l) - m + 1} - 1)$ division in Eq. `(45')` and missing $e^{m - 1}$ factor in Eq. (44) (`main.tex` lines 461–477)**
   - **Note**:
     - Between Eqs. (44) and (45), Eq. (44) omits the factor $e^{m - 1}$ on the zero-argument term $\frac{B_{\varphi(n) - m + 1}}{\varphi(n) - m + 1}$ arising from multiplying Sun's congruence $e^k B_k(1/e)/k - B_k/k \equiv \cdots \pmod{p^l}$ (for $k = \varphi(n) - m + 1$) by $e^{m - 1}$ using $e^{\varphi(n)} \equiv 1 \pmod{p^l}$.
     - The proof of Eq. `(45')` deduces $\frac{B_{\varphi(p^l) - m + 1}}{\varphi(p^l) - m + 1} \equiv \frac{B_{\varphi(n) - m + 1}}{\varphi(n) - m + 1} \pmod{p^l}$ by subtracting Eq. (44) from Eq. (45) and dividing by $e^{\varphi(p^l) - m + 1} - 1$, which fails whenever $p \mid (e^{\varphi(p^l) - m + 1} - 1)$ (for example at $p = 31, l = 1, e = 2, m = 21$, where $31 \mid 2^{10} - 1 = 1023$).
   - **Lean witness and repair**: `Papers.arxiv_2607_11113.erratum_eq45_prime_divisor_counterexample` (`Papers/arxiv_2607_11113/Errata.lean`) exhibits $p = 31, l = 1, e = 2, m = 21$; `Papers.arxiv_2607_11113.bernoulli_eval_one_div_div_sun_totient_modEq` establishes the exact $e^{m - 1}$-weighted form of Eq. (44), and `Papers.arxiv_2607_11113.bernoulli_div_prime_pow_modEq_totient` proves `(45')` unconditionally via Kummer's congruence (`bernoulli_div_kummer_modEq`) without dividing by $e^{\varphi(p^l) - m + 1} - 1$.

## Source & Attribution

- **Title**: *Higher-Order Congruence for Reciprocal Power Sums and Generalized Lehmer-Type Products*
- **Author(s)**: Zhenming Tang, Hao Zhong
- **Copyright**: Copyright © 2026 Zhenming Tang, Hao Zhong (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2607.11113 (`arXiv:2607.11113v1`); arXiv math.NT (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This formalization covers all definitions, lemmas, propositions, theorems, and corollaries of Zhenming Tang and Hao Zhong, *Higher-Order Congruence for Reciprocal Power Sums and Generalized Lehmer-Type Products* (`arXiv:2607.11113`, dated `2026-07-13`), proven unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **Section 1 (Introduction & Main Results)**:
  - Periodic sign character $J_e(n)$, generalized totient $\varphi_f^{(k)}(n)$, truncated coprime count $\varphi_e(n)$, reciprocal power sums $S_m(n)$, complete exponential Bell polynomials $\bar{B}_m$, Lehmer-type truncated products $T_n$, and generalized Lehmer-type binomials $G_e(n)$ (`Papers.arxiv_2607_11113.Defs`).
  - **Main Theorem 1.3 (`eq:5`)**: odd-order composite-modulus congruence for $S_m(n) \pmod{n}$ for $\gcd(n, 6) = 1$, $e \in \{2, 3, 4, 6\}$, and odd $m \ge 3$ with $m \le \min_{p^l \parallel n}(\varphi(p^l) - l)$ and $(p - 1) \nmid (m - 1)$ (`Papers.arxiv_2607_11113.recipPowerSum_odd_modEq_bernoulli`).
  - **Main Theorem 1.4 (`eq:6`)**: higher-order congruence modulo $n^{K+1}$ for the Möbius product $\prod_{d \mid n} G_e(d)^{\mu(n/d)}$ in terms of complete exponential Bell polynomials evaluated at $-(-1)^m (m - 1)! S_m(n)$ (`Papers.arxiv_2607_11113.genLehmerBinom_moebius_prod_modEq_bell`).
- **Section 2 (Proof of Theorem 1.3)**:
  - Prime-power polynomial-sum congruences modulo $p^l$ and $p^{2l}$ (`sum_Icc_prime_pow_sub_mul_pow_even_cai_modEq`, Lemma 2.1, and the corrected divisibility-guarded versions of Theorem 2.1 `(25)`–`(26)` and `(27)`–`(29)` in `Papers.arxiv_2607_11113.LocalBernoulli`).
  - Sun's congruence (`bernoulli_div_sub_modEq_sun`, Lemma 2.4) and Kummer's congruence for Bernoulli polynomials (`bernoulli_div_kummer_modEq`, Lemma 2.2) in `Papers.arxiv_2607_11113.KummerSun`.
  - Prime-power odd-order theorem (Theorem 2.2), vanishing of complete coprime reciprocal sums (Lemma 2.3), lifting relation (`recipPowerSum_mul_prime_pow_modEq`), inclusion-exclusion reduction (`recipPowerSum_modEq_prime_pow`), index shifting (`bernoulli_eval_one_div_div_sun_totient_modEq`, `bernoulli_eval_one_div_div_prime_pow_modEq_totient`), and Theorem 1.3 (`Papers.arxiv_2607_11113.ReciprocalSum`).
- **Section 3 (Proof of Theorem 1.4)**:
  - Exponential generating series substitution (`subst_exp_expGenSeries`), Bell polynomial recurrence (`completeExpBellPoly_succ`), logarithmic derivative expansion of $T_n$, truncated generating series congruence modulo $n^{K+1}$ (`exp_neg_sum_recipPowerSum_modEq_bell`, `lehmerTruncProd_modEq_bell`), Möbius inversion (`genLehmerBinom_eq_prod_divisors_lehmerTruncProd`, `lehmerTruncProd_eq_prod_moebius_genLehmerBinom`), Theorem 1.4, and explicit specializations for $K = 2, 3$ and the recurrence (`Papers.arxiv_2607_11113.BellProducts`).
- **Formalization notes & Non-Vacuity Witnesses**:
  - Joint composite witness for Theorem 1.3 at $n = 35, e = 3, m = 3$ and compiling Lean counterexamples for the boundary and divisibility guards recorded in `## Formalization Notes` (`Papers.arxiv_2607_11113.Errata`).

## Module Map

| Source Section / Result | Lean Module | Key Declarations |
|---|---|---|
| Section 1, Eqs. (1)–(4), (7)–(13) | `Papers/arxiv_2607_11113/Defs.lean` | `jacobiModSign`, `genTotient`, `truncCoprimeCount`, `recipPowerSum`, `completeExpBellPoly`, `lehmerTruncProd`, `genLehmerBinom` |
| Section 3, Theorem 1.4 (`eq:6`), Eqs. (47)–(54) | `Papers/arxiv_2607_11113/BellProducts.lean` | `exp_neg_sum_recipPowerSum_modEq_bell`, `lehmerTruncProd_modEq_bell`, `lehmerTruncProd_eq_prod_moebius_genLehmerBinom`, `genLehmerBinom_moebius_prod_modEq_bell`, `genLehmerBinom_moebius_prod_modEq_two`, `genLehmerBinom_moebius_prod_modEq_three`, `genLehmerBinom_moebius_prod_modEq_recurrence` |
| Section 2.1, Lemma 2.1, Eqs. (15)–(29) | `Papers/arxiv_2607_11113/LocalBernoulli.lean` | `leastPosRes`, `sum_Icc_prime_pow_sub_mul_pow_even_cai_modEq`, `sum_Icc_prime_pow_sub_mul_pow_even_modEq_cube_sub_one`, `sum_Icc_prime_pow_sub_mul_pow_odd_modEq_cube_sub_one`, `sum_Icc_prime_pow_sub_mul_pow_even_modEq_pow`, `sum_Icc_prime_pow_sub_mul_pow_odd_modEq_pow_two_mul`, `recipPowerSum_prime_pow_modEq_bernoulli_diff`, `recipPowerSum_prime_pow_odd_modEq_bernoulli_diff` |
| Section 2.1–2.2, Lemmas 2.2 & 2.4 (`eq:30`, `eq:43`) | `Papers/arxiv_2607_11113/KummerSun.lean` | `bernoulli_div_sub_modEq_sun`, `bernoulli_div_kummer_modEq`, `pow_modEq_of_modEq_totient` |
| Section 2.1–2.2, Theorem 2.2, Lemma 2.3, Main Theorem 1.3 (`eq:5`) | `Papers/arxiv_2607_11113/ReciprocalSum.lean` | `recipPowerSum_prime_pow_odd_modEq_bernoulli_sub`, `recipPowerSum_one_prime_pow_modEq_zero`, `recipPowerSum_mul_prime_pow_modEq`, `recipPowerSum_modEq_prime_pow`, `bernoulli_eval_one_div_div_sun_totient_modEq`, `bernoulli_eval_one_div_div_prime_pow_modEq_totient`, `recipPowerSum_odd_modEq_bernoulli` |
| Intended-domain witness & formalization notes counterexamples | `Papers/arxiv_2607_11113/Errata.lean` | `reciprocalSum_intended_domain_witness`, `erratum_eq51_eq6_counterexample`, `erratum_eq25_counterexample`, `erratum_eq26_counterexample`, `erratum_eq16_j0_boundary`, `erratum_eq45_prime_divisor_counterexample` |
| Root module | `Papers/arxiv_2607_11113.lean` | Re-exports all six submodules above |
