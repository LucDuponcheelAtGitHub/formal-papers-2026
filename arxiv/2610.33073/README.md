# Some Expressions involving Bernoulli, Harmonic, and Stirling Numbers

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Hongshen Chua, *Some Expressions involving Bernoulli, Harmonic, and Stirling Numbers* (`arXiv:2610.33073v1`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

All references below are to the compiled LaTeX source `Some_Expressions_involving_Bernoulli,_Harmonic_and_Stirling_Numbers_arXiv.tex` of Hongshen Chua, *Some Expressions involving Bernoulli, Harmonic, and Stirling Numbers* (`arXiv:2610.33073v1`).

### 1. Constant Sign in Corollary 5 (Section 3.2, lines 270–274)

- **Source location**: `Some_Expressions_involving_Bernoulli,_Harmonic_and_Stirling_Numbers_arXiv.tex`, Section 3.2, Corollary 5 (lines 270–274) in `arXiv:2610.33073v1`.
- **Note**: For $n \ge 3$, Corollary 5 is printed as
  $$\sum_{k = 1}^n (-1)^{n - k} \begin{Bmatrix} n \\ k \end{Bmatrix} k!\, H_k^2 = n(n - 1) - 1 + \sum_{k = 0}^{n - 1} B_k.$$
  In the preceding display (line 267),
  $$\sum_{k = 1}^n (-1)^{n - k} \begin{Bmatrix} n \\ k \end{Bmatrix} k!\, H_k^2 - \sum_{k = 1}^n (-1)^{n - k} \begin{Bmatrix} n \\ k \end{Bmatrix} (k - 1)!\, H_k = n(n - 1) + 1 + \sum_{k = 0}^{n - 2} B_k,$$
  the second sum on the left-hand side equals $B_{n - 1}$ (line 269). Adding $B_{n - 1}$ to both sides preserves the $+ 1$ term and extends the upper summation limit from $n - 2$ to $n - 1$, yielding $n(n - 1) + 1 + \sum_{k = 0}^{n - 1} B_k$ rather than $- 1$.
- **Lean counterexample**: `Papers.arxiv_2610_33073.errata_corollary_sign_at_three` in [`Applications.lean`](Papers/arxiv_2610_33073/Applications.lean) verifies at $n = 3$ that both sides of the repaired identity equal $23/3$, whereas the printed formula evaluates to $17/3$:
  $$\sum_{k = 1}^{3} (-1)^{3 - k} \begin{Bmatrix} 3 \\ k \end{Bmatrix} k!\, H_k^2 = \frac{23}{3} \ne \frac{17}{3} = 3(3 - 1) - 1 + \sum_{k = 0}^{3 - 1} B_k.$$
- **Formalized statement**: `Papers.arxiv_2610_33073.sum_stirlingSecond_mul_factorial_mul_harmonic_sq` in [`Applications.lean`](Papers/arxiv_2610_33073/Applications.lean) proves the repaired identity for all $n \ge 3$:
  $$\sum_{k = 1}^n (-1)^{n - k} \begin{Bmatrix} n \\ k \end{Bmatrix} k!\, H_k^2 = n(n - 1) + 1 + \sum_{k = 0}^{n - 1} B_k.$$

### 2. Bernoulli Sign Convention in the Cited GKP Eq. (6.100) (Section 3.1, line 144)

- **Source location**: `Some_Expressions_involving_Bernoulli,_Harmonic_and_Stirling_Numbers_arXiv.tex`, Section 3.1, line 144 in `arXiv:2610.33073v1`.
- **Note**: Section 1 (line 46) fixes the convention $B_1 = -1/2$, while line 144 cites Graham–Knuth–Patashnik Eq. (6.100) for $1 \le j < n$ as
  $$\sum_{k = j}^n (-1)^{k - j} \begin{Bmatrix} n \\ k \end{Bmatrix} \begin{bmatrix} k \\ j \end{bmatrix} \frac{1}{k} = \binom{n - 1}{j} \frac{B_{n - j}}{n - j},$$
  without the $(-1)^{n - j}$ factor that converts between the two $B_1 = \pm 1/2$ conventions (in Graham–Knuth–Patashnik, $B_1 = +1/2$, which agrees with $(-1)^{n - j} B_{n - j}$ when $B_1 = -1/2$). When $n = j + 1$, the two sides have opposite signs. (The subsequent deduction of Eq. (2) at lines 152 and 161 is unaffected because $n > j$ in line 150 corresponds to $n + 1 - j \ge 2$, where $B_{n + 1 - j}$ vanishes for odd indices.)
- **Lean counterexample**: `Papers.arxiv_2610_33073.errata_gkp_eq_6_100_sign_at_two_one` in [`GeneratingIdentities.lean`](Papers/arxiv_2610_33073/GeneratingIdentities.lean) proves at $(n, j) = (2, 1)$ (with $B_1 = -1/2$):
  $$\sum_{k = 1}^{2} (-1)^{k - 1} \begin{Bmatrix} 2 \\ k \end{Bmatrix} \begin{bmatrix} k \\ 1 \end{bmatrix} \frac{1}{k} = \frac{1}{2} \ne -\frac{1}{2} = \binom{2 - 1}{1} \frac{B_{2 - 1}}{2 - 1}.$$
- **Formalized statement**: `Papers.arxiv_2610_33073.sum_stirlingSecond_mul_signedStirlingFirst_div` in [`GeneratingIdentities.lean`](Papers/arxiv_2610_33073/GeneratingIdentities.lean) proves for all $1 \le j < n$:
  $$\sum_{k = j}^n (-1)^{k - j} \begin{Bmatrix} n \\ k \end{Bmatrix} \begin{bmatrix} k \\ j \end{bmatrix} \frac{1}{k} = (-1)^{n - j} \binom{n - 1}{j} \frac{B_{n - j}}{n - j}.$$

## Source & Attribution

- **Title**: Some Expressions involving Bernoulli, Harmonic, and Stirling Numbers
- **Author**: Hongshen Chua
- **Identifier**: [`arXiv:2610.33073v1`](https://arxiv.org/abs/2610.33073) (`Some_Expressions_involving_Bernoulli,_Harmonic_and_Stirling_Numbers_arXiv.tex`)
- **Copyright & License**: Copyright (c) 2026 the author(s), licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/) (legal code: <https://creativecommons.org/licenses/by/4.0/legalcode>), provided without warranties.
- **Modifications**: Mathematical definitions, intermediate lemmas, theorems, corollaries, and proofs translated and formalized in Lean 4; no endorsement by the original author is implied.

## Scope & Overview

Every definition, lemma, theorem, corollary, and intermediate identity in the compiled source `Some_Expressions_involving_Bernoulli,_Harmonic_and_Stirling_Numbers_arXiv.tex` (`arXiv:2610.33073v1`) is formalized under standard Lean axioms on canonical upstream carriers (`bernoulli : ℕ → ℚ`, `harmonic : ℕ → ℚ`, `Nat.stirlingFirst`, `Nat.stirlingSecond`, `Nat.signedStirlingFirst`, `PowerSeries.stirlingFirstPow`, and `PowerSeries.stirlingSecondPow`).

Two sign discrepancies in the compiled source—one in Corollary 5 (lines 270–274, printed `- 1` vs. `+ 1`) and one in the sign convention of the cited Graham–Knuth–Patashnik Eq. (6.100) (line 144, omitting `(-1)^{n-j}` under $B_1 = -1/2$)—are formalized in their corrected forms alongside compiling Lean counterexamples in `## Formalization Notes`.

## Section-to-Module Map

| Source section / result | Lean module | Key declarations |
|:--- |:--- |:--- |
| Section 1 & Section 2 (Eq. (1), Theorem 1) | [`MainRecurrence.lean`](Papers/arxiv_2610_33073/MainRecurrence.lean) | `backwardDiff`, `stirlingFirst_two_right`, `stirlingOp`, `stirlingOp_succ_left_eq_three_sums`, `main_recurrence` |
| Section 3.1 (GKP Eq. (6.100)) & Section 3.2 (Lemma 2, Remark after Theorem 3) | [`GeneratingIdentities.lean`](Papers/arxiv_2610_33073/GeneratingIdentities.lean) | `factorial_mul_coeff_subst_exp_sub_one`, `sum_stirlingSecond_mul_signedStirlingFirst_div`, `errata_gkp_eq_6_100_sign_at_two_one`, `sum_stirlingSecond_mul_signedStirlingFirst_mul_self`, `factorial_mul_harmonic_eq_sum_stirlingFirst` |
| Section 3.1 (Eq. (2)) & Section 3.2 (Eq. (3), Eq. (4), Theorem 3, Theorem 4, Corollary 5) | [`Applications.lean`](Papers/arxiv_2610_33073/Applications.lean) | `stirlingOp_harmonic_recurrence`, `stirlingOp_harmonic`, `sum_stirlingSecond_mul_factorial_mul_harmonic`, `stirlingOp_self_mul_harmonic_sub`, `stirlingOp_self_mul_harmonic_recurrence`, `stirlingOp_self_mul_harmonic_one`, `stirlingOp_self_mul_harmonic_two`, `sum_neg_one_pow_mul_bernoulli`, `sum_stirlingSecond_mul_factorial_mul_harmonic_sq`, `errata_corollary_sign_at_three` |
| Root re-export | [`../arxiv_2610_33073.lean`](Papers/arxiv_2610_33073/) | Public re-export of all three modules |
