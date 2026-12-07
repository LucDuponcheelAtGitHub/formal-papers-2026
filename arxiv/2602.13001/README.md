# Formalization of `arXiv:2602.13001v1`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Chen Wang and He-Xia Ni, *"A supercongruence related to Whipple's ${}_5F_4$ formula and Dwork's dash operation"* (`arXiv:2602.13001v1`).

## Overview & Scope

This formalization establishes the complete mathematical development of `arXiv:2602.13001v1` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero custom axioms:

- **Dwork's dash operation and modular periodicity (Sections 1–2)**: closed-form formulas for $x^*$ and $x^{*_r}$ on rational numbers $\alpha = c/d$, minimal period $\mathrm{ord}_d(s)$, relation $\alpha^{*_r} = (\alpha + \langle -\alpha \rangle_{p^r}) / p^r$, verification of all 13 parameter rows of Table 1, and an adjusted formulation of Lemma 2.3.
- **$p$-adic Pochhammer reductions and harmonic-number congruences (Sections 2–3)**: Morita $\Gamma_p$-factorization of $(x)_{p^r}$ (amended Lemma 2.4), modulo-$p$ evaluation of $(\frac{1}{2} + \alpha)_l / (\frac{1}{2} + \alpha + p^r)_l$ (Lemma 2.5), Wolstenholme-type congruences $H_{p-1}^{(2)} \equiv H_{(p-1)/2}^{(2)} \equiv 0 \pmod p$ and prime-power lifts (Equation 3.1 and Lemma 3.1), and shifted harmonic-sum reductions (Lemma 3.2).
- **Parametric Wilf–Zeilberger pair and supercongruences (Sections 1 & 3)**: the parametric WZ pair $(F(x, k), G(x, k))$ (Equation 3.5), evaluation of $\sum_{k=0}^{p^r-1} F(\alpha^{*_r} p^r, k) \pmod{p^{r+3}}$ (Lemma 3.3) and $\sum_{l=0}^{a-1} G(\alpha + l, p^r) \pmod{p^{r+3}}$ (Lemma 3.4), the main parametric supercongruence (Theorem 1.1), the $\alpha = 1/2$ specialization (Equation 1.10), and the complete proof of Guo and Zhao's Conjecture 7.2 for all primes $p \equiv 3 \pmod 4$ (both $p \ge 5$ and $p = 3$) and all odd integers $r \ge 1$ (Corollary 1.1).

## Module & Source Mapping

| Source Reference | Lean Declaration | Module |
| --- | --- | --- |
| Sec. 1, $\langle x \rangle_n$, $x^*$, $x^{*_r}$ | `leastNonnegRes`, `dworkDash`, `dworkDashIter`, `dworkDashRat`, `dworkDashRatIter` | `Papers/arxiv_2602_13001/DworkDash.lean` |
| Lemma 2.1 | `dworkDashRat_div_eq` | `Papers/arxiv_2602_13001/DworkDash.lean` |
| Corollary 2.1 | `dworkDashRatIter_div_eq` | `Papers/arxiv_2602_13001/DworkDash.lean` |
| Corollary 2.2 | `minimalPeriod_dworkDashRat` | `Papers/arxiv_2602_13001/DworkDash.lean` |
| Lemma 2.2 | `dworkDashRatIter_eq_add_appr_div_pow` | `Papers/arxiv_2602_13001/DworkDash.lean` |
| Lemma 2.3 (repaired & counterexample) | `sub_dworkDashRatIter_div_prime`, `isGreatest_filter_dvd_sub_dworkDashRatIter`, `not_max_filter_dvd_sub_dworkDashRatIter` | `Papers/arxiv_2602_13001/DworkDash.lean` |
| Table 1 | `table_one_examples` | `Papers/arxiv_2602_13001/DworkDash.lean` |
| Lemma 2.4 (repaired & counterexample) | `pochhammer_prime_pow_eq_moritaGamma_prod`, `not_unrepaired_pochreduce` | `Papers/arxiv_2602_13001/PochhammerAndHarmonic.lean` |
| Lemma 2.5 | `half_add_pochhammer_div_modEq` | `Papers/arxiv_2602_13001/PochhammerAndHarmonic.lean` |
| Eq. 3.1 | `quadraticHarmonic_prime_modEq_zero` | `Papers/arxiv_2602_13001/PochhammerAndHarmonic.lean` |
| Lemma 3.1 | `prime_pow_sq_mul_quadraticHarmonic_modEq_zero` | `Papers/arxiv_2602_13001/PochhammerAndHarmonic.lean` |
| Lemma 3.2, Eqs. 3.3–3.4 | `harmonic_dash_reduce_one`, `harmonic_dash_reduce_two` | `Papers/arxiv_2602_13001/PochhammerAndHarmonic.lean` |
| Sec. 3, WZ pair & Eq. 3.5 | `wzF`, `wzG`, `wzF_sub_eq_wzG_sub` | `Papers/arxiv_2602_13001/WZPair.lean` |
| Lemma 3.3 | `sum_wzF_dworkDash_mul_prime_pow_modEq` | `Papers/arxiv_2602_13001/WZPair.lean` |
| Lemma 3.4 | `sum_wzG_prime_pow_modEq` | `Papers/arxiv_2602_13001/Supercongruences.lean` |
| Theorem 1.1 | `sum_wzF_modEq` | `Papers/arxiv_2602_13001/Supercongruences.lean` |
| Eq. 1.10 | `sum_half_fourth_pow_modEq` | `Papers/arxiv_2602_13001/GuoZhaoConjecture.lean` |
| Eq. 3.8 | `sum_quarter_three_quarter_modEq_unreduced` | `Papers/arxiv_2602_13001/GuoZhaoConjecture.lean` |
| Corollary 1.1 | `guo_zhao_conjecture_7_2` | `Papers/arxiv_2602_13001/GuoZhaoConjecture.lean` |
| Non-vacuity witness for Theorem 1.1 | `exists_theorem_one_witness` | `Papers/arxiv_2602_13001/GuoZhaoConjecture.lean` |
| Top-level re-export | `Papers/arxiv_2602_13001.lean` | `Papers/arxiv_2602_13001.lean` |

All declarations live inside `namespace Papers.arxiv_2602_13001`. See `## Formalization Notes` for details on the two Section 2 formalization notes resolved during formalization.

## Formalization Notes

This section records two minor misstatements in Section 2 of Chen Wang and He-Xia Ni, *A supercongruence related to Whipple's ${}_5F_4$ formula and Dwork's dash operation* (`arXiv:2602.13001v1`, `WangNi-dashcon.tex`), together with the concrete Lean counterexamples and sharp amended formulations formalized in this repository. Both issues are purely local to the intermediate statements in Section 2 and do not affect Theorem 1.1 or Corollary 1.1.

### 1. Empty-Set Edge Case in Lemma 2.3

- **Source location**: `arXiv:2602.13001v1`, Section 2, Lemma 2.3 (Equation 2.1, `WangNi-dashcon.tex`, lines 309–314).
- **Statement in source**: Under the conditions of Lemma 2.1 ($c, d, s \in \mathbb{Z}^+$ with $d \ge 2$, $1 \le c, s \le d$, $\gcd(cs, d) = 1$, $p \equiv s \pmod d$) and Theorem 1.1 ($p \ge 5$ and $(1/2 + \alpha)^{*_r}(1/2 + \alpha^{*_r}) \not\equiv 0 \pmod p$), for any $r > 1$ and $0 \le j \le r - 2$, Lemma 2.3 states that
  $$\alpha^{*_r} p^{r-j} - \alpha^{*_{j+1}} p$$
  is the maximum element of the set
  $$\{l \in \{1, 2, \dots, \alpha^{*_r} p^{r-j} - \alpha^{*_j}\} : p \mid l\}.$$
- **Note**: When $\alpha^{*_r} p^{r-j} - \alpha^{*_j} < p$ (equivalently, $\alpha^{*_r} p^{r-j-1} - \alpha^{*_{j+1}} = 0$), the interval $\{1, 2, \dots, \alpha^{*_r} p^{r-j} - \alpha^{*_j}\}$ contains no positive multiples of $p$, so the set $\{l \in \{1, 2, \dots, \alpha^{*_r} p^{r-j} - \alpha^{*_j}\} : p \mid l\}$ is empty and has no maximum element (while $\alpha^{*_r} p^{r-j} - \alpha^{*_{j+1}} p = 0 \notin \{1, 2, \dots, \alpha^{*_r} p^{r-j} - \alpha^{*_j}\}$).
- **Lean counterexample**: `Papers.arxiv_2602_13001.not_max_filter_dvd_sub_dworkDashRatIter` in `Papers/arxiv_2602_13001/DworkDash.lean` verifies that $(c, d, s, p, r, j) = (4, 21, 5, 5, 2, 0)$ satisfies every standing and local hypothesis of Lemma 2.1, Theorem 1.1, and Lemma 2.3 ($d = 21 \ge 2$, $1 \le 4, 5 \le 21$, $\gcd(20, 21) = 1$, $p = 5 \ge 5$, $5 \equiv 5 \pmod{21}$, $r = 2 > 1$, $j = 0 \le r - 2$, and $(1/2 + 4/21)^{*_2}(1/2 + (4/21)^{*_2}) = (23/42)(23/42) \not\equiv 0 \pmod 5$), while $\alpha^{*_2} \cdot 5^2 - \alpha = (1/21) \cdot 25 - 4/21 = 1 < 5$, so $\{l \in \{1, \dots, 1\} : 5 \mid l\} = \emptyset$.
- **Formalized statement**:
  - Unconditionally for all parameters and $j + 1 \le r$, the Euclidean quotient identity $\lfloor (\alpha^{*_r} p^{r-j} - \alpha^{*_j}) / p \rfloor = \alpha^{*_r} p^{r-j-1} - \alpha^{*_{j+1}}$ holds (`Papers.arxiv_2602_13001.sub_dworkDashRatIter_div_prime`).
  - Whenever $p \le \alpha^{*_r} p^{r-j} - \alpha^{*_j}$, the set $\{l \in \{1, \dots, \alpha^{*_r} p^{r-j} - \alpha^{*_j}\} : p \mid l\}$ is nonempty and $\alpha^{*_r} p^{r-j} - \alpha^{*_{j+1}} p = p(\alpha^{*_r} p^{r-j-1} - \alpha^{*_{j+1}})$ is its greatest element (`Papers.arxiv_2602_13001.isGreatest_filter_dvd_sub_dworkDashRatIter`).
  - In the harmonic-number reduction sums of Lemma 3.2 (`harmonic_dash_reduce_one` and `harmonic_dash_reduce_two`), reindexing the multiples of $p$ in $\{1, \dots, N\}$ via $l = p k$ with $1 \le k \le \lfloor N / p \rfloor$ applies uniformly whether $\lfloor N / p \rfloor = 0$ or $\lfloor N / p \rfloor \ge 1$.

### 2. Unshifted Dash Iterates in the $\Gamma_p$-Product of Lemma 2.4

- **Source location**: `arXiv:2602.13001v1`, Section 2, Lemma 2.4 (`WangNi-dashcon.tex`, statement at lines 339–344, proof at lines 346–360 with the unshifted-argument step at lines 355–357; also echoed in the intermediate display at line 557).
- **Statement in source**: For an odd prime $p$, $x \in \mathbb{Z}_p$, and $r \in \mathbb{Z}^+$, Lemma 2.4 writes
  $$(x)_{p^r} = (-1)^r x^{*_r} \prod_{j=1}^r p^{p^{j-1}} \frac{\Gamma_p(x + p^j)}{\Gamma_p(x)}.$$
- **Note**: Applying the single-step identity $(y)_{p^{k+1}} = -(y^*)_{p^k}\, p^{p^k} \frac{\Gamma_p(y + p^{k+1})}{\Gamma_p(y)}$ inductively from $k = r - 1$ down to $k = 0$ shifts the $\Gamma_p$-argument at step $j$ to the $j$-th dash iterate $x^{*_j}$ rather than leaving it fixed at $x$:
  $$(x)_{p^r} = (-1)^r x^{*_r} \prod_{j=0}^{r-1} \left(p^{p^{r-1-j}} \frac{\Gamma_p(x^{*_j} + p^{r-j})}{\Gamma_p(x^{*_j})}\right).$$
  For $r = 1$ (where $j = 0$ and $x^{*_0} = x$) or whenever $x^* = x$ (such as $x = 1$ or $x = 1/2$), the two formulas agree; for general $x \in \mathbb{Z}_p$ and $r \ge 2$, the unshifted product differs from $(x)_{p^r}$.
- **Lean counterexample**: `Papers.arxiv_2602_13001.not_unrepaired_pochreduce` in `Papers/arxiv_2602_13001/PochhammerAndHarmonic.lean` verifies that for the odd prime $p = 3$, $x = 2 \in \mathbb{Z}_3$, and $r = 2$, $(2)_9 = 3628800$ whereas $(-1)^2 \cdot 2^{*_2} \prod_{j=1}^2 3^{3^{j-1}} \frac{\Gamma_3(2 + 3^j)}{\Gamma_3(2)} = 14515200 \ne (2)_9$ in $\mathbb{Z}_3$.
- **Formalized statement**: `Papers.arxiv_2602_13001.pochhammer_prime_pow_eq_moritaGamma_prod` proves the exact identity with $x^{*_j}$ for all odd primes $p$, $x \in \mathbb{Z}_p$, and $r \ge 1$. Because every factor $\frac{\Gamma_p(x^{*_j} + p^{r-j})}{\Gamma_p(x^{*_j})} \equiv 1 \pmod p$ for $j \in \{0, \dots, r-1\}$ (`moritaGammaRatio_add_prime_pow_sub_one_dvd`), the modulo-$p$ reduction of the $\Gamma_p$-ratio product in Lemma 3.4 remains $1 \pmod p$.

---

## Source & Attribution

- **Title**: *A supercongruence related to Whipple's ${}_5F_4$ formula and Dwork's dash operation*
- **Authors**: Chen Wang, He-Xia Ni
- **Copyright**: Copyright © 2026 Chen Wang and He-Xia Ni (retained under CC BY 4.0)
- **Source**: `arXiv:2602.13001v1` (<https://arxiv.org/abs/2602.13001>)
- **License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`, <https://creativecommons.org/licenses/by/4.0/>; legal code at <https://creativecommons.org/licenses/by/4.0/legalcode>)
- **Disclaimer of Warranties**: This work is provided without warranties of any kind, as set forth in Section 5 of CC BY 4.0.
- **Modification / Adaptation Notice**: These Lean 4 modules and `README.md` constitute an AI-generated Lean 4 formalization adapted from the source preprint.
- **Non-Endorsement Notice**: No endorsement by the original authors or arXiv is implied.
