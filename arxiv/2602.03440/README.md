# A New Expression for the Bernoulli Numbers and Its Applications (`arXiv:2602.03440v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 (`v4.36.0`, under standard Lean axioms) of Levent Kargın and
Merve Mutluer, *"A New Expression for the Bernoulli Numbers and Its Applications"* (`arXiv:2602.03440v1`,
submitted 2026-02-03, updated 2026-02-04, `KM-arxiv.tex`).

## Formalization Notes

Compiled source checked: `KM-arxiv.tex` (`arXiv:2602.03440v1`, submitted 2026-02-03, updated
2026-02-04, Levent Kargın and Merve Mutluer, *"A New Expression for the Bernoulli Numbers and Its
Applications"*).

### 1. Generalized Worpitzky identity (Section 1, Eq. (2)) and its shifted form (Section 1, L102–104; Section 3, L987)

- **Source location**: `KM-arxiv.tex` (`arXiv:2602.03440v1`), Section 1, Eq. (2) (L102–104) and
  the shifted identity in Section 3 (L987), both stated for $1 \le j \le n$.
- **Note**:
  1. **Bernoulli sign convention in Section 1, Eq. (2)**: Section 1 fixes $B_1 = -1/2$
     (`_root_.bernoulli`, L86), under which Section 1, Eq. (2) fails at $(n, j) = (2, 1)$:
     $\sum_{k=1}^2 \frac{(-1)^{k-1}}{k} \genfrac{\{}{\}}{0pt}{}{2}{k} \genfrac{[}{]}{0pt}{}{k}{1}
     = 1 - \frac{1}{2} = \frac{1}{2} \neq -\frac{1}{2} = \binom{1}{1}\frac{B_1}{1}$.
     Section 1, Eq. (2) holds with the convention $B_1^+ = +1/2$ (`bernoulli'`). By contrast, the
     shifted identity in Section 3 (L987) holds under the paper's convention $B_1 = -1/2$
     (`_root_.bernoulli`).
  2. **Diagonal boundary $j = n$ ($n \ge 1$)**: Both Section 1, Eq. (2) and Section 3, L987
     include $j = n$, where the right-hand side has $n - j = 0$ in the denominator (indeterminate
     $0 / 0$ analytically, evaluating to $0$ under totalized division), whereas the left-hand side
     has a single nonzero term evaluating to $\frac{1}{n} \neq 0$.
- **Counterexamples**:
  - [`not_generalized_worpitzky_bernoulli_at_two_one`](Papers/arxiv_2602_03440/Preliminaries.lean) ($n = 2, j = 1$ with
    `_root_.bernoulli`: $1/2 \neq -1/2$)
  - [`not_generalized_worpitzky_diag`](Papers/arxiv_2602_03440/Preliminaries.lean) ($j = n \ge 1$: $1/n \neq 0$)
  - [`not_shifted_worpitzky_diag`](Papers/arxiv_2602_03440/Preliminaries.lean) ($j = n \ge 1$ in Section 3, L987: $1/n \neq 0$)
- **Amended theorems**:
  - [`generalized_worpitzky_bernoulliPrime`](Papers/arxiv_2602_03440/Preliminaries.lean) (for $1 \le j < n$ with `bernoulli'`)
  - [`shifted_worpitzky`](Papers/arxiv_2602_03440/Preliminaries.lean) (for $1 \le j < n$ with `_root_.bernoulli`), plus
    [`shifted_worpitzky_eq`](Papers/arxiv_2602_03440/Preliminaries.lean) ($j = n \ge 1$ equals $1/n$).

### 2. Main Theorem (Section 1, Theorem 1 / Eq. (7)) at the diagonal $j = n$ (Section 1, L184–197)

- **Source location**: `KM-arxiv.tex` (`arXiv:2602.03440v1`), Section 1, Theorem 1, Eq. (7)
  (L184–197), stated for $0 \le j \le n$.
- **Note**: When $j = n$ ($n \ge 1$), the right-hand side has $n - j = 0$ in the denominator
  (indeterminate $0 / 0$ analytically, evaluating to $0$ under totalized division), whereas the
  left-hand side $\mathcal{B}_{n, n} = \sum_{k=n}^n (-1)^{k-n} \genfrac{\{}{\}}{0pt}{}{n}{k}
  \genfrac{[}{]}{0pt}{}{k}{n} H_k = H_n$ is strictly positive. (Note that the special cases
  Section 1, Eqs. (4)–(5), and L218–225 for $j = 1, 2, 3$ remain valid at $n = 1, 2, 3$ because
  $(n - j)$ cancels algebraically before specializing.)
- **Counterexamples**:
  - [`not_mainTheorem_at_one_one`](Papers/arxiv_2602_03440/MainTheorem.lean) ($n = j = 1$: $1 \neq 0$)
  - [`not_mainTheorem_diag`](Papers/arxiv_2602_03440/MainTheorem.lean) (all $n \ge 1$, $j = n$: $H_n \neq 0$)
- **Amended theorems**:
  - [`mainTheorem`](Papers/arxiv_2602_03440/MainTheorem.lean) (for $0 \le j < n$)
  - [`mainTheorem_diag`](Papers/arxiv_2602_03440/MainTheorem.lean) ($\mathcal{B}_{n, n} = H_n$)
  - [`mainTheorem_piecewise`](Papers/arxiv_2602_03440/MainTheorem.lean) (full range $0 \le j \le n$).

### 3. Euler polynomial endpoint relation (Section 2, Eq. (8)) at $k = 0$ (Section 2, L377)

- **Source location**: `KM-arxiv.tex` (`arXiv:2602.03440v1`), Section 2, Eq. (8) (L377), applied
  for $0 \le k \le n - 1$ immediately following L373 (and also invoked at $k = 0$ in L638–640).
- **Note**: Section 2, Eq. (8) writes $E_k(1) = -E_k(0) = 2(2^{k+1}-1)\frac{B_{k+1}}{k+1}$
  without restricting $k \ge 1$. At $k = 0$, $E_0(X) = 1$, so $E_0(1) = 1 \neq -1 = -E_0(0)$. The
  identity $-E_k(0) = 2(2^{k+1}-1)\frac{B_{k+1}}{k+1}$ holds for all $k \ge 0$, whereas
  $E_k(1) = -E_k(0)$ holds for $k \ge 1$. (The next displayed equation at L382–384 holds for all
  $n \ge 1$ because its right-hand side $2n - H_n$ reflects the $+2n$ contribution from $E_0(1) = +1$.)
- **Counterexample**:
  - [`not_euler_eval_one_eq_neg_eval_zero_zero`](Papers/arxiv_2602_03440/Applications.lean) ($E_0(1) \neq -E_0(0)$)
- **Amended theorems**:
  - [`euler_eval_zero_eq`](Papers/arxiv_2602_03440/Applications.lean) (all $k \ge 0$)
  - [`euler_eval_one_eq_neg_eval_zero`](Papers/arxiv_2602_03440/Applications.lean) ($k \ge 1$)
  - [`euler_eval_one_eq`](Papers/arxiv_2602_03440/Applications.lean) ($k \ge 1$).

### 4. Bernoulli-polynomial decomposition (Section 2, Eq. (12)) (Section 2, L440–442)

- **Source location**: `KM-arxiv.tex` (`arXiv:2602.03440v1`), Section 2, Eq. (12) (L440–442) in
  the proof of Section 2, Corollary 3.
- **Note**: Section 2, Eq. (12) prints
  $\sum_{j=1}^{n-1} \left(\binom{n}{j} - 1\right) B_j x^{n-j-1} = \frac{1}{x} B_n(x) -
  \frac{1}{x} \sum_{j=1}^{n-1} B_j x^{n-j}$, truncating the second sum to $1 \le j \le n - 1$
  instead of $0 \le j \le n$. Since $\binom{n}{0} - 1 = \binom{n}{n} - 1 = 0$, the omitted terms
  $B_0 x^{n-1} + B_n / x$ do not cancel, and the printed identity fails at $n = 2, x = 1$
  ($-\frac{1}{2} \neq \frac{2}{3}$). The immediately following display at L459 restores the full
  range $\sum_{j=0}^n B_j x^{n-j}$ and is unaffected.
- **Counterexample**:
  - [`not_sum_choose_sub_one_bernoulli_truncated_at_two_one`](Papers/arxiv_2602_03440/CumulativeBernoulli.lean)
    ($n = 2, x = 1$: $-1/2 \neq 2/3$)
- **Formalized statement**:
  - [`sum_choose_sub_one_bernoulli_mul_pow_eq`](Papers/arxiv_2602_03440/CumulativeBernoulli.lean) (full range
    $0 \le j \le n$ for every $n \ge 1$ and $x \neq 0$ in any field of characteristic $0$).

### 5. Cumulative Euler-number proof step (Section 2, L644)

- **Source location**: `KM-arxiv.tex` (`arXiv:2602.03440v1`), displayed equation at Section 2,
  L644 in the proof of Section 2, Corollary 4, Eq. (18).
- **Note**: L644 prints
  $\sum_{j=0}^{n-1} E_j = 2 - n E_n - E_{n-1} - \sum_{j=2}^{n-1} \binom{n}{j} E_{j-1}$ with
  $-n E_n$ instead of $-n$ ($-n E_0$), which fails at $n = 2$ ($\frac{1}{2} \neq \frac{5}{2}$).
  Moreover, splitting out both $j = 1$ and $j = n$ in the repaired summation formula requires
  $n \ge 2$ (at $n = 1$, $\sum_{j=0}^0 E_j(0) = 1 \neq 0 = 2 - 1 - E_0(0)$). Note that the odd-prime
  specialization immediately below at L648 correctly prints $-p$ (not $-p E_p$) and holds for all
  odd primes $p \ge 3$.
- **Counterexamples**:
  - [`not_sum_euler_eval_zero_typo_at_two`](Papers/arxiv_2602_03440/Congruences.lean) (L644 as printed at $n = 2$:
    $1/2 \neq 5/2$)
  - [`not_sum_euler_eval_zero_lt_at_one`](Papers/arxiv_2602_03440/Congruences.lean) ($n = 1$ boundary of the split
    amended formula: $1 \neq 0$)
- **Amended theorems**:
  - [`sum_euler_eval_zero_lt`](Papers/arxiv_2602_03440/Congruences.lean) (all $n \ge 2$)
  - [`sum_euler_eval_zero_eq_of_odd_prime`](Papers/arxiv_2602_03440/Congruences.lean) (L648, all odd primes $p \ge 3$).

### Additional Notes

- **Section 3, Eq. (2) leading term (L1009)**: L1009 prints $\mathcal{B}_{n - j, 0}$ where the
  $j$-step reduction from $(n + 1, j)$ arrives at $\mathcal{B}_{n + 1 - j, 0}$; both vanish
  identically (`bernoulliHarmonicSum_zero_right`), formalized in
  [`bernoulliHarmonicSum_reduction`](Papers/arxiv_2602_03440/MainTheorem.lean).
- **Splitting $p B_1$ and $p B_{p-2}$ (Section 2, L621–622, L631–635, L676)**: L621–622 writes both
  $p B_1$ and $p B_{p-2}$ in the decomposition of $\sum_{j=0}^p p B_j$ (which refer to the same
  term when $p = 3$), whereas L623, L628 ([`mul_sum_bernoulli_sub_three_modEq_sq`](Papers/arxiv_2602_03440/Congruences.lean)),
  and L633 ([`sum_bernoulli_Icc_two_sub_three_modEq`](Papers/arxiv_2602_03440/Congruences.lean)) remain valid for all odd
  primes $p \ge 3$, and Section 2, Eq. (17) ([`sum_bernoulli_sub_three_modEq_neg_one`](Papers/arxiv_2602_03440/Congruences.lean))
  holds for $p \ge 5$ (sharpness at $p = 3$ in [`not_sum_bernoulli_sub_three_modEq_neg_one_three`](Papers/arxiv_2602_03440/Congruences.lean)).
  Similarly, L676 is stated for $n \ge 2$ and holds for all $n \ge 1$
  ([`sum_choose_mul_bernoulli_div_eq_zero`](Papers/arxiv_2602_03440/Congruences.lean)).

## Source & Attribution

- **Title**: *A New Expression for the Bernoulli Numbers and Its Applications*
- **Author(s)**: Levent Kargın, Merve Mutluer
- **Copyright**: Copyright © 2026 Levent Kargın, Merve Mutluer (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2602.03440 (`arXiv:2602.03440v1`, submitted 2026-02-03, updated 2026-02-04); arXiv math.NT (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all definitions, theorems, corollaries, remarks, and section proofs in the
compiled body of `KM-arxiv.tex` (`arXiv:2602.03440v1`, Sections 1–3)
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

Where compiled statements in the preprint omit boundary restrictions or carry sign/index typos
(specifically: Section 1, Eq. (2) and Section 3, L987 at $j = n$ and the $B_1$ sign convention in
Section 1, Eq. (2); Section 1, Theorem 1 / Eq. (7) at $j = n$; Section 2, Eq. (8) at $k = 0$;
Section 2, Eq. (12) truncating the second sum to $1 \le j \le n - 1$; and the printed `- n E_n`
term at Section 2, L644), the formalization proves the sharp amended statements, documents the
boundary behavior, and provides compiling counterexamples; see `## Formalization Notes`.

## Module Layout

| File | Mathematical content |
|:--- |:--- |
| [`../arxiv_2602_03440.lean`](Papers/arxiv_2602_03440/) | Root umbrella re-exporting all six submodules |
| [`Preliminaries.lean`](Papers/arxiv_2602_03440/Preliminaries.lean) | Generalized harmonic numbers `generalizedHarmonic`, falling-factorial Stirling–harmonic polynomials `Hw`, Stirling–Pochhammer bridges, first-kind column closed forms, Worpitzky's identity (Section 1, Eq. (1)), generalized Worpitzky (Section 1, Eq. (2)) for `bernoulli'`, and shifted Stirling–Bernoulli identity (Section 3, L987) |
| [`CauchyAndGlaisher.lean`](Papers/arxiv_2602_03440/CauchyAndGlaisher.lean) | Cauchy numbers of the first kind `cauchyNumber` (via `Polynomial.uniformUmbralEval` and unit-interval integration), prime divisibility $p \mid \genfrac{[}{]}{0pt}{}{p}{k}$ and $p \mid \genfrac{\{}{\}}{0pt}{}{p}{k}$, Babbage's congruence, Glaisher's congruence, and prime congruences $c_p \equiv 1 \pmod p$, $p c_{p-1} \equiv 1 \pmod p$ |
| [`MainTheorem.lean`](Papers/arxiv_2602_03440/MainTheorem.lean) | Harmonic–Stirling convolution `bernoulliHarmonicSum`, Section 3 recurrence proof via Section 3, Eq. (1), `shifted_worpitzky_succ`, Section 3, Eq. (2), and Section 3, Eq. (3), Main Theorem (`mainTheorem`, `mainTheorem_diag`, `mainTheorem_piecewise`), and Section 1 specializations at $j = 1, 2, 3$ |
| [`Applications.lean`](Papers/arxiv_2602_03440/Applications.lean) | General polynomial identity (Section 2, Eq. (1)) over commutative $\mathbb{Q}$-algebras and $\mathbb{C}$, Agoh's identity (Section 2, Eq. (6)) and linear Bernoulli recurrence Section 2, Corollary 1 (Eq. (3)), alternating and dyadic variants, evaluation `Hw_neg_one_eq`, Euler-polynomial bridge, and alternating recurrence Section 2, Corollary 2 (Eq. (7)) |
| [`CumulativeBernoulli.lean`](Papers/arxiv_2602_03440/CumulativeBernoulli.lean) | Repaired Bernoulli-polynomial decomposition (Section 2, Eq. (12)), polynomial derivative identity (L459–466), cumulative sum (Section 2, Eq. (14)) via $\sum_{k=1}^n (-1)^{n-k} \genfrac{\{}{\}}{0pt}{}{n}{k} k! H_k^2$, power-series di-Bernoulli evaluation (L500), and cumulative Bernoulli sum formula Section 2, Corollary 3 (L411–418) for $n \ge 2$ |
| [`Congruences.lean`](Papers/arxiv_2602_03440/Congruences.lean) | Prime and modulo-$p^2$ congruences Section 2, Corollary 4 (Eqs. (16)–(19)), Section 2, Eq. (20), L628, L633, L644/L648, `two_pow_mul_euler_eval_zero_int`, `euler_eval_zero_prime_modEq_neg_half`, integral–Cauchy expansion (Section 2, Eqs. (22), (24), (25)), Section 2, Remark 5 (L855), and the alternate von Staudt–Clausen proof |

## Source-to-Declaration Correspondence

| Source location (`KM-arxiv.tex`) | Lean declaration(s) |
|:--- |:--- |
| Section 1, Eq. (1) (L96–98) | [`worpitzky_identity`](Papers/arxiv_2602_03440/Preliminaries.lean), [`worpitzky_identity_range`](Papers/arxiv_2602_03440/Preliminaries.lean) |
| Section 1, Eq. (2) (L102–104) | [`generalized_worpitzky_bernoulliPrime`](Papers/arxiv_2602_03440/Preliminaries.lean), [`not_generalized_worpitzky_bernoulli_at_two_one`](Papers/arxiv_2602_03440/Preliminaries.lean), [`not_generalized_worpitzky_diag`](Papers/arxiv_2602_03440/Preliminaries.lean) |
| Section 1, Eq. (3), L117–124 | [`ascPochhammer_eval_eq_sum_stirlingFirst`](Papers/arxiv_2602_03440/Preliminaries.lean), [`X_pow_eq_sum_signed_stirlingSecond_ascPochhammer`](Papers/arxiv_2602_03440/Preliminaries.lean), [`pow_eq_sum_signed_stirlingSecond_ascPochhammer`](Papers/arxiv_2602_03440/Preliminaries.lean) |
| Section 1, Eq. (4) (L141) | [`sum_stirlingSecond_factorial_harmonic`](Papers/arxiv_2602_03440/MainTheorem.lean) |
| Section 1, Eq. (5) (L147) | [`sum_stirlingSecond_factorial_harmonic_sq`](Papers/arxiv_2602_03440/MainTheorem.lean) |
| Section 1, Eq. (6) (L154–166), L204–215 | [`stirlingFirst_one_right_of_pos`](Papers/arxiv_2602_03440/Preliminaries.lean), [`stirlingFirst_two_right`](Papers/arxiv_2602_03440/Preliminaries.lean), [`stirlingFirst_three_right`](Papers/arxiv_2602_03440/Preliminaries.lean), [`generalizedHarmonic`](Papers/arxiv_2602_03440/Preliminaries.lean) |
| Section 1, Theorem 1 / Eq. (7) (L183–199) | [`mainTheorem`](Papers/arxiv_2602_03440/MainTheorem.lean), [`mainTheorem_diag`](Papers/arxiv_2602_03440/MainTheorem.lean), [`mainTheorem_piecewise`](Papers/arxiv_2602_03440/MainTheorem.lean), [`not_mainTheorem_at_one_one`](Papers/arxiv_2602_03440/MainTheorem.lean), [`not_mainTheorem_diag`](Papers/arxiv_2602_03440/MainTheorem.lean) |
| Section 1, $j = 3$ specialization (L218–225) | [`sum_stirlingSecond_factorial_generalizedHarmonic`](Papers/arxiv_2602_03440/MainTheorem.lean) |
| Section 2, Eqs. (1)–(2) (L241–252) | [`Hw`](Papers/arxiv_2602_03440/Preliminaries.lean), [`sum_choose_sub_one_mul_bernoulli_div_mul_X_pow_eq`](Papers/arxiv_2602_03440/Applications.lean), [`sum_choose_sub_one_mul_bernoulli_div_eq_Hw`](Papers/arxiv_2602_03440/Applications.lean), [`sum_choose_sub_one_mul_bernoulli_div_eq_Hw_complex`](Papers/arxiv_2602_03440/Applications.lean) |
| Section 2, Corollary 1, Eqs. (3)–(6), L303–304 | [`sum_choose_mul_harmonic_mul_sub_one_pow`](Papers/arxiv_2602_03440/Applications.lean), [`Hw_natCast_eq`](Papers/arxiv_2602_03440/Applications.lean), [`corollary1`](Papers/arxiv_2602_03440/Applications.lean) |
| Section 2, L311–325 | [`sum_neg_one_pow_choose_sub_one_bernoulli_mul_pow`](Papers/arxiv_2602_03440/Applications.lean), [`sum_neg_one_pow_choose_sub_one_bernoulli_div`](Papers/arxiv_2602_03440/Applications.lean), [`Hw_neg_one_eq`](Papers/arxiv_2602_03440/Applications.lean), [`sum_choose_sub_one_bernoulli_div_one_sub_two_neg_pow`](Papers/arxiv_2602_03440/Applications.lean) |
| Section 2, Corollary 2 (Eq. (7)), Eq. (8), L342–390 | [`euler_eval_zero_eq`](Papers/arxiv_2602_03440/Applications.lean), [`euler_eval_one_eq_neg_eval_zero`](Papers/arxiv_2602_03440/Applications.lean), [`euler_eval_one_eq`](Papers/arxiv_2602_03440/Applications.lean), [`not_euler_eval_one_eq_neg_eval_zero_zero`](Papers/arxiv_2602_03440/Applications.lean), [`Hw_neg_half_eq_sum_euler`](Papers/arxiv_2602_03440/Applications.lean), [`sum_neg_one_pow_choose_sub_one_bernoulli_div_mul_two_pow`](Papers/arxiv_2602_03440/Applications.lean), [`sum_choose_bernoulli_mul_two_pow_sub_one_eq`](Papers/arxiv_2602_03440/Applications.lean), [`corollary2`](Papers/arxiv_2602_03440/Applications.lean) |
| Section 2, Corollary 3 (L411–418) | [`sum_bernoulli_eq_polyBernoulli`](Papers/arxiv_2602_03440/CumulativeBernoulli.lean), [`not_sum_bernoulli_eq_polyBernoulli_at_one`](Papers/arxiv_2602_03440/CumulativeBernoulli.lean) |
| Section 2, Eqs. (10)–(13), L459–466 | [`sum_choose_sub_one_bernoulli_mul_pow_eq`](Papers/arxiv_2602_03440/CumulativeBernoulli.lean), [`not_sum_choose_sub_one_bernoulli_truncated_at_two_one`](Papers/arxiv_2602_03440/CumulativeBernoulli.lean), [`sum_bernoulli_mul_X_pow_eq`](Papers/arxiv_2602_03440/CumulativeBernoulli.lean), [`derivative_Hw_X_aeval`](Papers/arxiv_2602_03440/CumulativeBernoulli.lean), [`sum_bernoulli_mul_pow_eq`](Papers/arxiv_2602_03440/CumulativeBernoulli.lean) |
| Section 2, Eq. (14) (L471), Eq. (15), L500 | [`sum_bernoulli_eq_sum_stirlingSecond_factorial_harmonic_sq`](Papers/arxiv_2602_03440/CumulativeBernoulli.lean), [`sum_signed_stirlingSecond_mul_factorial_mul_harmonic_sq`](Papers/arxiv_2602_03440/CumulativeBernoulli.lean) |
| Section 2, Corollary 4, Eq. (16) (L519) & Remark 5 (L825–850) | [`mul_sum_bernoulli_modEq_neg_one`](Papers/arxiv_2602_03440/Congruences.lean), [`vonStaudt_prime_mul_bernoulli_even_modEq`](Papers/arxiv_2602_03440/Congruences.lean), [`mul_sum_bernoulli_modEq_neg_one_vonStaudt`](Papers/arxiv_2602_03440/Congruences.lean) |
| Section 2, Corollary 4, Eq. (17) (L521), L628, L633 | [`mul_sum_bernoulli_sub_three_modEq_sq`](Papers/arxiv_2602_03440/Congruences.lean), [`sum_bernoulli_Icc_two_sub_three_modEq`](Papers/arxiv_2602_03440/Congruences.lean), [`sum_bernoulli_sub_three_modEq_neg_one`](Papers/arxiv_2602_03440/Congruences.lean), [`not_sum_bernoulli_sub_three_modEq_neg_one_three`](Papers/arxiv_2602_03440/Congruences.lean) |
| Section 2, Corollary 4, Eq. (18) (L523), Eq. (21), L640–670 | [`sum_choose_add_one_mul_euler_eval_zero`](Papers/arxiv_2602_03440/Congruences.lean), [`sum_euler_eval_zero_lt`](Papers/arxiv_2602_03440/Congruences.lean), [`not_sum_euler_eval_zero_typo_at_two`](Papers/arxiv_2602_03440/Congruences.lean), [`not_sum_euler_eval_zero_lt_at_one`](Papers/arxiv_2602_03440/Congruences.lean), [`sum_euler_eval_zero_eq_of_odd_prime`](Papers/arxiv_2602_03440/Congruences.lean), [`euler_eval_zero_two_mul_add_two`](Papers/arxiv_2602_03440/Congruences.lean), [`two_pow_mul_euler_eval_zero_int`](Papers/arxiv_2602_03440/Congruences.lean), [`isModIntegral_euler_eval_zero`](Papers/arxiv_2602_03440/Congruences.lean), [`euler_eval_zero_prime_modEq_neg_half`](Papers/arxiv_2602_03440/Congruences.lean), [`sum_euler_eval_zero_modEq`](Papers/arxiv_2602_03440/Congruences.lean) |
| Section 2, Corollary 4, Eq. (19) (L525), Eqs. (22)–(25), Remark 5 (L855) | [`cauchyNumber`](Papers/arxiv_2602_03440/CauchyAndGlaisher.lean), [`cauchyNumber_cast_real_eq_integral`](Papers/arxiv_2602_03440/CauchyAndGlaisher.lean), [`cauchyNumber_eq_sum_stirlingFirst`](Papers/arxiv_2602_03440/CauchyAndGlaisher.lean), [`cauchyNumber_prime_modEq_one`](Papers/arxiv_2602_03440/CauchyAndGlaisher.lean), [`mul_cauchyNumber_pred_prime_modEq_one`](Papers/arxiv_2602_03440/CauchyAndGlaisher.lean), [`intervalIntegral_bernoulli_eq_zero`](Papers/arxiv_2602_03440/Congruences.lean), [`sum_choose_mul_bernoulli_div_eq_zero`](Papers/arxiv_2602_03440/Congruences.lean), [`intervalIntegral_Hw_eq_sum_cauchyNumber`](Papers/arxiv_2602_03440/Congruences.lean), [`sum_bernoulli_div_eq_one_sub_integral_Hw`](Papers/arxiv_2602_03440/Congruences.lean), [`sum_bernoulli_div_eq_one_sub_sum_cauchyNumber`](Papers/arxiv_2602_03440/Congruences.lean), [`mul_sum_stirlingSecond_cauchyNumber_harmonic`](Papers/arxiv_2602_03440/Congruences.lean), [`cauchyStirlingMidSum`](Papers/arxiv_2602_03440/Congruences.lean), [`cauchyStirlingMidSum_modEq_zero`](Papers/arxiv_2602_03440/Congruences.lean), [`mul_sum_bernoulli_div_eq`](Papers/arxiv_2602_03440/Congruences.lean), [`mul_sum_bernoulli_div_modEq_sq`](Papers/arxiv_2602_03440/Congruences.lean), [`mul_sum_bernoulli_div_modEq_neg_one`](Papers/arxiv_2602_03440/Congruences.lean) |
| Section 2, Eq. (20) (L585–594), L595–617 | [`prime_dvd_stirlingFirst`](Papers/arxiv_2602_03440/CauchyAndGlaisher.lean), [`prime_dvd_stirlingSecond`](Papers/arxiv_2602_03440/CauchyAndGlaisher.lean), [`babbage_harmonic_pred_prime`](Papers/arxiv_2602_03440/CauchyAndGlaisher.lean), [`glaisher_factorial_modEq_bernoulli`](Papers/arxiv_2602_03440/CauchyAndGlaisher.lean), [`mul_sum_bernoulli_eq_prime`](Papers/arxiv_2602_03440/Congruences.lean), [`mul_sum_bernoulli_modEq_factorial_pred`](Papers/arxiv_2602_03440/Congruences.lean) |
| Section 3, Eqs. (1)–(3) (L867–1025) | [`bernoulliHarmonicSum`](Papers/arxiv_2602_03440/MainTheorem.lean), [`bernoulliHarmonicSum_succ_split`](Papers/arxiv_2602_03440/MainTheorem.lean), [`shifted_worpitzky_succ`](Papers/arxiv_2602_03440/Preliminaries.lean), [`bernoulliHarmonicSum_succ_eq_add`](Papers/arxiv_2602_03440/MainTheorem.lean), [`bernoulliHarmonicSum_reduction`](Papers/arxiv_2602_03440/MainTheorem.lean), [`hockey_stick_choose`](Papers/arxiv_2602_03440/MainTheorem.lean), [`sum_choose_sub_eq_choose_sub_one`](Papers/arxiv_2602_03440/MainTheorem.lean), [`bernoulliHarmonicSum_eq`](Papers/arxiv_2602_03440/MainTheorem.lean) |
