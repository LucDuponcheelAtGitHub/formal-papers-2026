# Formalization of `arXiv:2608.08098` — *Binomial coefficients coprime to 6*

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

- **Paper**: Pascal Jelinek, *Binomial coefficients coprime to 6* ([arXiv:2608.08098](https://arxiv.org/abs/2608.08098))
- **Source**: `main.tex`
- **Root umbrella**: [`Papers/arxiv-2608.08098.lean`](Papers/arxiv_2608_08098/) (`Papers.arxiv_2608_08098`)
- **Axiom & Conjecture Status**: `0` errors, `0` warnings, `0` `sorry`s; proved under standard Lean axioms (`[propext, Classical.choice, Quot.sound]`, zero custom axioms and zero open-conjecture assumptions).

## Formalization Notes

All line references below are to the compiled text of `main.tex`
(`arXiv:2608.08098`, submitted 2026-08-08, updated 2026-08-11).

---

### 1. Stein's and Stolarsky--Harborth's Nowhere-Differentiability Claim (Theorem 1.2)

1. **Source location**: `main.tex`, Section 1, lines 59–69 (including
   Theorem 1.2):
   > Then there exists a continuous, nowhere differentiable, 1-periodic function $c(n)$ such that
   > for all $N > 1$,
   > $$\#\{0 \le m \le n < N : p \nmid \binom{n}{m}\} =
   > c\!\left(\frac{N}{p^{\lceil \log_p(N) \rceil}}\right) \cdot
   > N^{\frac{\log(p(p+1)/2)}{\log(p)}}.$$

2. **Why the source statement as written cannot hold**:
   Because $N \mapsto \#\{0 \le m \le n < N : p \nmid \binom{n}{m}\}$ is nondecreasing in $N$ and the
   base-$p$ rationals $a / p^k$ are dense in $[1/p, 1]$, any continuous function $c$ satisfying the
   scaling identity for all $N > 1$ forces $F(x) = c(x) x^{\theta_p}$ (with
   $\theta_p = \log(p(p+1)/2) / \log p$) to be monotone nondecreasing on $(1/p, 1]$. By Lebesgue's
   differentiation theorem for monotone functions (`MonotoneOn.ae_differentiableWithinAt`), $F$—and
   hence $c(x) = F(x) x^{-\theta_p}$—is differentiable almost everywhere on $(1/p, 1)$, and in
   particular at infinitely many points in $(1/p, 1)$. (In the literature—Stolarsky 1977, Harborth
   1976, Stein 1989—the function $c$ is continuous, $1$-periodic, and *non-differentiable almost
   everywhere* / lacks a *positive* finite derivative everywhere, rather than nowhere differentiable.)

3. **Compiled Lean counterexamples** (`Papers/arxiv-2608.08098/LucasAndStein.lean`):
   - `Real.not_exists_continuous_nowhereDifferentiable_stein`: for every prime $p$, no continuous
     function $c : \mathbb{R} \to \mathbb{R}$ satisfying the scaling identity for all $N > 1$ can
     satisfy $\forall x \in \mathbb{R},\ \neg\,\mathrm{DifferentiableAt}\,\mathbb{R}\,c\,x$.
   - `Real.not_exists_continuous_nowhereDifferentiable_stolarsky_two`: explicit specialization at
     $p = 2$.

4. **Repaired Lean statement** (`Papers/arxiv-2608.08098/LucasAndStein.lean`):
   - `Real.exists_continuous_periodic_stein_coeff`: constructs $c = \mathrm{Real.steinCoeff}\,p$ and
     proves that for every prime $p$, $c$ is continuous, $1$-periodic, satisfies $c(1) = 1$ and
     $1/2 < c(x) \le 1$ (Wilson's bounds), and satisfies the exact scaling formula for all $N > 1$.

---

### 2. Boundary Case $N = 1$ in Theorem 1.3

1. **Source location**: `main.tex`, Section 1, Theorem 1.3,
   lines 92–98:
   > Let $N > 0$ be an integer. Then
   > $$\#\left\{0 \le m \le n < N : \gcd\!\left(\binom{n}{m}, 6\right) = 1\right\}
   > \ll \frac{N^{\log 3 / \log 2}}{\log(N)^{2(1 - \log_3(2)) - \varepsilon}}.$$

2. **Discrepancy at $N = 1$**:
   For $N = 1$, the left-hand side equals $1$ (from $n = m = 0$, $\binom{0}{0} = 1$), whereas
   $\log(1) = 0$. Whenever $0 < \varepsilon < 2(1 - \log_3 2)$, the denominator
   $(\log 1)^{2(1 - \log_3 2) - \varepsilon}$ vanishes, so the uniform inequality over all $N > 0$
   cannot hold at $N = 1$ (under either undefined division or totalized division by $0$).

3. **Compiled Lean counterexample** (`Papers/arxiv-2608.08098/MainTheorem.lean`):
   - `Nat.not_exists_const_binomCoprimeCount_six_at_one`: for every
     $\varepsilon < 2(1 - \log 2 / \log 3)$, there is no $C \in \mathbb{R}$ satisfying the bound
     for all $N > 0$.

4. **Repaired Lean statements** (`Papers/arxiv-2608.08098/MainTheorem.lean`):
   - `Nat.exists_const_binomCoprimeCount_six_le`: proves the uniform explicit bound for every
     $\varepsilon > 0$ and all integers $N \ge 2$.
   - `Nat.isBigO_binomCoprimeCount_six`: proves the asymptotic `=O[Filter.atTop]` bound on $\mathbb{N}$.

---

### 3. Intermediate Erdős--Turán Harmonic Sum Step (Section 2, Lines 199–204)

1. **Source location**: `main.tex`, Section 2, lines 199–204:
   > $$E \le \frac{L}{n} + \sum_{x=1}^{n} \frac{1}{x} \left|\sum_{i=0}^{L-1} \zeta^{a x 2^i}\right|$$
   > Taking $n = 3^k$, yields
   > $$E \le \frac{L}{3^k} + \sum_{x=1}^{3^k} \frac{1}{x} \sqrt{3^k}\,k \le O\!\left(\sqrt{3^k}\,k^2\right).$$

2. **Why the unrestricted intermediate substitution fails**:
   Lemma 2.1 requires $\gcd(a, 3^k) \le 3^{k-2}$. When $a$ is replaced by $a x$ across
   $1 \le x \le 3^k$, harmonics divisible by high powers of $3$ can increase the $\gcd$ past
   $3^{k-2}$. Specifically, for $k \ge 3$, $a = 3^{k-2}$ satisfies $\gcd(a, 3^k) \le 3^{k-2}$, yet
   at $x = 3$ one gets $\gcd(a x, 3^k) = 3^{k-1}$ and the exponential sum equals $-3^{k-1} = -L/2$,
   whose norm $(L - 1)/2$ is of order $L$ rather than $O(\sqrt{3^k}\,k)$.

3. **Compiled Lean counterexample** (`Papers/arxiv-2608.08098/KorobovBound.lean`):
   - `CircleMethod.exists_korobov_erdosTuran_intermediate_counterexample`: for every $k \ge 3$,
     $a = 3^{k-2}$, $x = 3 \in [1, 3^k]$, and $L = 2 \cdot 3^{k-1}$, verifies
     $\gcd(a, 3^k) \le 3^{k-2}$ and
     $(L - 1)/2 \le \left\lVert \sum_{i < L} e(a x \cdot 2^i / 3^k) \right\rVert$.

4. **Repaired derivation** (`Papers/arxiv-2608.08098/KorobovBound.lean`):
   - Separates the harmonics $x \in [1, 3^m]$ divisible by $3^{m-1}$ (only $3$ values
     $x \in \{3^{m-1}, 2 \cdot 3^{m-1}, 3^m\}$, contributing at most $3 \cdot (L' / 3^{m-1}) \le 6$
     for $L' < 2 \cdot 3^{m-1}$) from the remaining harmonics, to which `norm_sum_stdExp_pow_two_three_pow_le`
     applies validly.

---

### 4. Half-Open Middle-Third Asymptotic When $3^{k-1} \mid a$ (Section 2, Lines 205–210)

1. **Source location**: `main.tex`, Section 2, lines 205–210:
   > $$\#\{0 \le i \le L - 1 : a 2^i \in \{3^{k-1} + 1, \dots, 2 \cdot 3^{k-1}\} \bmod 3^k\}
   > = \frac{L}{3} + O\!\left(\sqrt{3^k}\,k^2\right) > \frac{L}{4}.$$

2. **Why the $L/3$ asymptotic and half-open interval fail for $3^{k-1} \mid a$**:
   - The condition on line 210 applies the bound either to $a$ or to $a + b$ when $(a, b) \neq (0, 0)$,
     so one of $a, a + b$ is not divisible by $3^k$, which allows $\gcd(c, 3^k) = 3^{k-1}$.
   - For $k \ge 2$, $a = 3^{k-1}$, and $L = 6 q$, the residues $a \cdot 2^i \bmod 3^k$ alternate
     between $3^{k-1}$ (for even $i$) and $2 \cdot 3^{k-1}$ (for odd $i$). Thus the half-open interval
     $(3^{k-1}, 2 \cdot 3^{k-1}]$ contains exactly $3 q = L/2$ indices rather than $L/3 + O(\sqrt{3^k}\,k^2)$,
     while the complement $a = 2 \cdot 3^{k-1}$ hits $(3^{k-1}, 2 \cdot 3^{k-1}]$ with even $i$ (again
     $L/2$ hits), and on the open interval $(3^{k-1}, 2 \cdot 3^{k-1})$ both give $0$ hits.
   - Using the **closed** interval $[3^{k-1}, 2 \cdot 3^{k-1}]$ (as written on line 210) captures
     all $L > L/4$ indices whenever $3^{k-1} \mid c$ ($3^k \nmid c$).

3. **Compiled Lean counterexample** (`Papers/arxiv-2608.08098/KorobovBound.lean`):
   - `CircleMethod.card_filter_pow_two_mod_three_pow_of_exact_pred`: for all $k \ge 2$ and $q \in \mathbb{N}$,
     proves the count on $(3^{k-1}, 2 \cdot 3^{k-1}]$ for $a = 3^{k-1}$ and $L = 6q$ equals $3q$.

4. **Repaired Lean statement** (`Papers/arxiv-2608.08098/KorobovBound.lean`):
   - `CircleMethod.card_filter_pow_two_mem_middleThird_ge`: proves the closed-interval lower bound
     $> L/4$ for all $k \ge 2$, all $c \in \mathbb{Z}$ with $3^k \nmid c$, and all
     $L > 300 \sqrt{3^k}\,k^2$, combining the $3^{k-1} \mid c$ case ($L$ hits) with the $3^{k-1} \nmid c$
     Erdős--Turán + Korobov case ($L/3 + O(\sqrt{3^k}\,k^2)$ hits).

## Source & Attribution

- **Title**: *Binomial coefficients coprime to 6*
- **Author(s)**: Pascal Jelinek
- **Source**: [https://arxiv.org/abs/2608.08098](https://arxiv.org/abs/2608.08098) (`arXiv:2608.08098v1`, submitted 2026-08-08, updated 2026-08-11)
- **Copyright**: Copyright © 2026 Pascal Jelinek (retained by the original author(s) / copyright holder(s) under CC BY 4.0).
- **Source Paper License**: [Creative Commons Attribution 4.0 International (CC BY 4.0)](https://creativecommons.org/licenses/by/4.0/) ([legal code](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Disclaimer of Warranties**: The original preprint is provided under CC BY 4.0 subject to its disclaimer of warranties and limitation of liability (Section 5 of [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Modifications / Adaptation Notice**: The Lean 4 modules (`Papers/arxiv-2608.08098.lean` and `Papers/arxiv-2608.08098/**/*.lean`) and accompanying `README.md` is an AI-generated formalization adapted from the source preprint: informal definitions, lemmas, and theorems were translated into Lean 4 declarations with machine-checked proofs (and formalization discrepancies documented in `## Formalization Notes`). Original paper source files are not redistributed here. Nothing in this formalization implies endorsement by, or affiliation with, the original authors or copyright holders.

## Overview

Complete, `sorry`-free formalization in Lean 4 (`v4.36.0`, `module` system) of Pascal Jelinek's preprint *Binomial coefficients coprime to 6* (`arXiv:2608.08098`), proving the first non-trivial log-saving upper bound on $\#\{0 \le m \le n < N : \gcd(\binom{n}{m}, 6) = 1\}$, together with all supporting results in Section 1 and Section 2:

1. **Lucas's theorem, Wilson's bounds, Stein's scaling theorem, and Singmaster's theorem ([`LucasAndStein.lean`](Papers/arxiv_2608_08098/LucasAndStein.lean))**:
   - Binomial counting functions (`Nat.binomNonDivCount`, `Nat.binomCoprimeCount`, `Nat.binomDvdCount`, `Nat.binomGcdEqCount`), modulo-$6$ CRT decompositions, Lucas's congruence and digit criterion (`Nat.Prime.choose_modEq_prod_digits`, `Nat.Prime.not_dvd_choose_iff_digits_le`), base-$p$ recurrences, and Wilson's tight $1/2 < c(x) \le 1$ bounds (`Nat.Prime.binomNonDivCount_le_rpow`, `Nat.Prime.half_rpow_lt_binomNonDivCount`).
   - Uniform piecewise-linear scaling construction (`Real.steinInterp`, `Real.steinScaleLimit`, `Real.steinCoeff`) proving the repaired Stein scaling theorem (`Real.exists_continuous_periodic_stein_coeff`) alongside formal refutations of the nowhere-differentiable claim for every prime $p$ (`Real.not_exists_continuous_nowhereDifferentiable_stein`, `Real.not_exists_continuous_nowhereDifferentiable_stolarsky_two`).
   - Full proof of Singmaster's theorem for every $d \ge 1$ via Kummer's valuation theorem (`Nat.tendsto_singmaster_dvd`, `Nat.tendsto_six_dvd_binom`), trivial odd-binomial bound (`Nat.binomCoprimeCount_six_trivial_le`), and CRT bounds for $\gcd(\binom{n}{m}, 6) = 2$ (`Nat.binomGcdEqCount_six_two_bounds`).
2. **Korobov exponential-sum bound and middle-third equidistribution ([`KorobovBound.lean`](Papers/arxiv_2608_08098/KorobovBound.lean))**:
   - Proof that $2$ is a primitive root modulo $3^m$ for all $m \ge 1$ (`ZMod.orderOf_two_zmod_three_pow`).
   - Full proof of Korobov's exponential-sum bound (`CircleMethod.norm_sum_stdExp_pow_two_three_pow_le`, `CircleMethod.norm_sum_exp_pow_two_zmod_three_pow_le`) via $3^j = \gcd(a, 3^k)$ reduction, periodicity, Ramanujan sum vanishing on full periods, and Dirichlet-character Gauss-sum / Pólya--Vinogradov estimation on incomplete periods.
   - Counterexamples to the unrestricted intermediate Erdős--Turán harmonic step at $x = 3$ (`CircleMethod.exists_korobov_erdosTuran_intermediate_counterexample`) and the half-open middle-third asymptotic at $a = 3^{k-1}$ (`CircleMethod.card_filter_pow_two_mod_three_pow_of_exact_pred`), paired with the repaired closed-interval $> L/4$ lower bound (`CircleMethod.card_filter_pow_two_mem_middleThird_ge`).
3. **Character orthogonality and main log-saving theorem ([`MainTheorem.lean`](Papers/arxiv_2608_08098/MainTheorem.lean))**:
   - Base-$2$ digit-sum formula (`Nat.card_filter_odd_choose_eq_two_pow_sum_digits`, `Nat.binomNonDivCount_two_pow_eq_three_pow`, `Nat.sum_prod_choose_digits_eq_binomNonDivCount_two_pow`).
   - Residue-class count `Nat.oddBinomResidueCount`, character orthogonality and binomial folding (`Nat.oddBinomResidueCount_eq_char_sum`, `Nat.oddBinomResidueCount_sub_main_eq_char_sum`), middle-third pointwise factor bound $\le \sqrt{7}$ (`CircleMethod.norm_one_add_stdExp_le_sqrt_seven`), and exponential decay (`Nat.abs_oddBinomResidueCount_sub_le`, `Nat.isLittleO_sqrt_seven_three_pow`).
   - Exact $6^k$ admissible base-$3$ residue-pair count (`Nat.card_filter_not_dvd_three_choose_eq_six_pow`), refutation of the $N = 1$ boundary (`Nat.not_exists_const_binomCoprimeCount_six_at_one`), uniform explicit ($N \ge 2$) and asymptotic (`=O[Filter.atTop]`) forms of the main theorem (`Nat.exists_const_binomCoprimeCount_six_le`, `Nat.isBigO_binomCoprimeCount_six`), and the CRT corollary for $\gcd(\binom{n}{m}, 6) = 3$ (`Nat.binomGcdEqCount_six_three_of_le_three`, `Nat.binomGcdEqCount_six_three_bounds`).

## Build

```bash
lake build
```

## Source-to-Lean Correspondence

| Paper Item (`main.tex`) | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Sec. 1, Singmaster 1974 (lines 45–48) | [`LucasAndStein.lean`](Papers/arxiv_2608_08098/LucasAndStein.lean) | `Nat.tendsto_singmaster_dvd` |
| Sec. 1, Theorem 1.1 (lines 52–58) | [`LucasAndStein.lean`](Papers/arxiv_2608_08098/LucasAndStein.lean) | `Nat.Prime.choose_modEq_prod_digits`, `Nat.Prime.not_dvd_choose_iff_digits_le` |
| Sec. 1, Stolarsky--Harborth, Theorem 1.2, Wilson bounds (lines 59–70) | [`LucasAndStein.lean`](Papers/arxiv_2608_08098/LucasAndStein.lean) | `Real.exists_continuous_periodic_stein_coeff`, `Nat.Prime.binomNonDivCount_le_rpow`, `Nat.Prime.half_rpow_lt_binomNonDivCount`, `Real.not_exists_continuous_nowhereDifferentiable_stein`, `Real.not_exists_continuous_nowhereDifferentiable_stolarsky_two` |
| Sec. 1, CRT class $0$, $2$, $3$, trivial bound (lines 78–80, 88) | [`LucasAndStein.lean`](Papers/arxiv_2608_08098/LucasAndStein.lean), [`MainTheorem.lean`](Papers/arxiv_2608_08098/MainTheorem.lean) | `Nat.tendsto_six_dvd_binom`, `Nat.binomGcdEqCount_six_two_bounds`, `Nat.binomCoprimeCount_six_trivial_le`, `Nat.binomGcdEqCount_six_three_of_le_three`, `Nat.binomGcdEqCount_six_three_bounds` |
| Sec. 1 & 2, Theorem 1.3 (lines 92–98, 227–240) | [`MainTheorem.lean`](Papers/arxiv_2608_08098/MainTheorem.lean) | `Nat.not_exists_const_binomCoprimeCount_six_at_one`, `Nat.exists_const_binomCoprimeCount_six_le`, `Nat.isBigO_binomCoprimeCount_six`, `Nat.card_filter_not_dvd_three_choose_eq_six_pow`, `Nat.binomCoprimeCount_six_le_of_scale` |
| Sec. 2, odd binary-digit identities & (4) (lines 124–140) | [`MainTheorem.lean`](Papers/arxiv_2608_08098/MainTheorem.lean) | `Nat.card_filter_odd_choose_eq_two_pow_sum_digits`, `Nat.binomNonDivCount_two_pow_eq_three_pow`, `Nat.sum_prod_choose_digits_eq_binomNonDivCount_two_pow` |
| Sec. 2, character orthogonality & binomial folding (lines 143–174) | [`MainTheorem.lean`](Papers/arxiv_2608_08098/MainTheorem.lean) | `Nat.oddBinomResidueCount`, `Nat.oddBinomResidueCount_eq_char_sum`, `Nat.oddBinomResidueCount_sub_main_eq_char_sum` |
| Sec. 2, Lemma 2.1 (lines 180–185) | [`KorobovBound.lean`](Papers/arxiv_2608_08098/KorobovBound.lean) | `ZMod.orderOf_two_zmod_three_pow`, `CircleMethod.norm_sum_stdExp_pow_two_three_pow_le`, `CircleMethod.norm_sum_exp_pow_two_zmod_three_pow_le` |
| Sec. 2, Erdős--Turán middle-third count (lines 193–211) | [`KorobovBound.lean`](Papers/arxiv_2608_08098/KorobovBound.lean) | `CircleMethod.exists_korobov_erdosTuran_intermediate_counterexample`, `CircleMethod.card_filter_pow_two_mod_three_pow_of_exact_pred`, `CircleMethod.card_filter_pow_two_mem_middleThird_ge` |
| Sec. 2, $\sqrt{7}$ bound and error-term decay (lines 210–226) | [`MainTheorem.lean`](Papers/arxiv_2608_08098/MainTheorem.lean) | `CircleMethod.norm_one_add_stdExp_le_sqrt_seven`, `Nat.sum_erase_zero_prod_norm_le`, `Nat.abs_oddBinomResidueCount_sub_le`, `Nat.sqrt_seven_quarter_mul_three_three_quarters_lt`, `Nat.isLittleO_sqrt_seven_three_pow` |

## Module Breakdown

| Module | Lines |
|:--- | ---: |
| `Papers/arxiv-2608.08098/LucasAndStein.lean` | 1,491 |
| `Papers/arxiv-2608.08098/KorobovBound.lean` | 1,450 |
| `Papers/arxiv-2608.08098/MainTheorem.lean` | 1,179 |
| `Papers/arxiv-2608.08098.lean` | 81 |
| **Total (`Papers/arxiv-2608.08098*`)** | **4,201** |
