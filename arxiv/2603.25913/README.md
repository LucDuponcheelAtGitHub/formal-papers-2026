# Summation Formulae for Binomial Moments (`arXiv:2603.25913`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The notes below record the statement discrepancies, missing boundary hypotheses, intermediate-step
typographical issues, and formalization conventions identified while formalizing Marta Na Chen and
Wenchang Chu, *Summation Formulae for Binomial Moments* (`arXiv:2603.25913v1`, compiled source
`Binomial_2n,n-k_=TG.tex`). All counterexamples below are proved in
Lean on the paper's canonical integer, rational, binomial, and connection-coefficient objects.

---

### 1. Section 1, Line 494: Empty Rising and Falling Factorials $(x)_0 = \langle x \rangle_0$

#### Compiled source statement (`arXiv:2603.25913`, line 494)

Line 494 defines empty rising and falling factorials by $(x)_0 = \langle x \rangle_0 = 0$.

#### Note

Empty products evaluate to $1$ rather than $0$: $(x)_0 = \langle x \rangle_0 = 1$. If $\langle x
\rangle_0 = 0$ were used, then the $\ell = 0$ summand in Lemma 1 (line 505) would
vanish identically, giving $x^0 = 0$ at $m = 0$ (and similarly collapsing the $\ell = 0$ terms and
$(\tfrac{1}{2})_0$ denominators throughout Sections 2–5). The paper itself uses $(x)_0 = \langle x
\rangle_0 = 1$ in Lemma 1 and all subsequent sections.

#### Counterexample and formalization

- **Counterexample (`Errata.lean`)**: `Papers.arxiv_2603_25913.descPochhammer_zero_convention_counterexample` proves for all $y \in \mathbb{Q}$ that replacing $\langle y + 1 \rangle_0$ and $\langle y - 1 \rangle_0$ by $0$ yields $1^0 \ne (-1)^0 \cdot 0 \cdot 0 \cdot \sigma_{0,0}(y)$.
- **Formalization**: `ConnectionCoeff.lean` uses Mathlib's `ascPochhammer` and `descPochhammer`, for which `ascPochhammer_zero` and `descPochhammer_zero` evaluate to $1$, and `halfAsc 0 = 1`.

---

### 2. Section 2, Line 536: Missing Parentheses in the Warm-Up Expression for $A_0(n)$

#### Compiled source statement (`arXiv:2603.25913`, line 536)

$$A_0(n) = \frac{1}{2} \sum_{k=-n}^n \binom{2n}{n - k} - \binom{2n}{n} = 2^{2n - 1} - \frac{1}{2} \binom{2n}{n}.$$

#### Note

In the middle expression, the factor $\frac{1}{2}$ precedes the sum without outer braces around
$\sum_{k=-n}^n \binom{2n}{n - k} - \binom{2n}{n}$. Reading literally, $\frac{1}{2} \sum_{k=-n}^n
\binom{2n}{n - k} - \binom{2n}{n} = 2^{2n - 1} - \binom{2n}{n} = A_0(n) - \frac{1}{2}
\binom{2n}{n}$, which disagrees with $A_0(n)$ for every $n \in \mathbb{N}$ (for example, at $n = 1$
it gives $2 - 2 = 0 \ne 1 = A_0(1)$). The intended middle expression is $\frac{1}{2}\left\{
\sum_{k=-n}^n \binom{2n}{n - k} - \binom{2n}{n}\right\}$.

#### Counterexample and amended identity

- **Counterexample (`Errata.lean`)**: `Papers.arxiv_2603_25913.A_zero_mid_expr_eq` proves the exact difference $A_0(n) - \frac{1}{2}\binom{2n}{n}$, and `Papers.arxiv_2603_25913.A_zero_mid_expr_ne` proves the inequality for every $n \in \mathbb{N}$.
- **Amended identity (`Errata.lean`, `PositiveOrdinary.lean`)**: `Papers.arxiv_2603_25913.A_zero_mid_expr_repaired` proves the parenthesized identity for all $n \in \mathbb{N}$, and `Papers.arxiv_2603_25913.A_zero_eq` proves $A_0(n) = 2^{2n-1} - \frac{1}{2}\binom{2n}{n}$ for all $n \in \mathbb{N}$.

---

### 3. Section 2.1, Theorem 2 (Lines 567 and 574–575): $m > 0$ Requirement for $A_{2m}(n)$

#### Compiled source statement (`arXiv:2603.25913`, lines 567 and 574–575)

Theorem 2 (for $m, n \in \mathbb{N}$) states

$$A_{2m}(n) = \sum_{\ell=0}^m (-1)^\ell 2^{2n - 2\ell - 1} \langle 2n \rangle_{2\ell} \sigma_{m,\ell}(n).$$

#### Note

The symmetrization step $A_{2m}(n) = \frac{1}{2} \sum_{k=-n}^n \binom{2n}{n - k} k^{2m}$ on line 567
omits the $k = 0$ central term $\binom{2n}{n} 0^{2m}$ when $m = 0$ (where $0^0 = 1$), so at $m = 0$
the stated theorem formula evaluates to $2^{2n-1}$ instead of $A_0(n) = 2^{2n-1} - \frac{1}{2}
\binom{2n}{n}$. In particular, at $m = 0, n = 1$ the left-hand side is $A_0(1) = 1$ while the theorem
formula evaluates to $2$. Adding $0 < m$ restores validity for all $n \in \mathbb{N}$.

#### Counterexample and amended statement

- **Counterexample (`Errata.lean`)**: `Papers.arxiv_2603_25913.A_two_mul_counterexample_m_zero` proves the strict inequality for every $n \in \mathbb{N}$.
- **Amended statement (`PositiveOrdinary.lean`)**: `Papers.arxiv_2603_25913.A_two_mul_eq` proves the theorem under `0 < m` for all `n : ℕ`.

---

### 4. Section 3, Line 640: $n > 0$ Requirement for $B_0(n)$

#### Compiled source statement (`arXiv:2603.25913`, line 640)

$$B_0(n) = \frac{1}{2} \binom{2n}{n}.$$

#### Note

In Lean's `ℕ = {0, 1, 2, …}` (and as used at $\ell = 0$, in $A_m(n)$, and in $B_2(n) = \chi(n = 1)$),
at $n = 0$ the empty sum is $B_0(0) = 0 \ne \frac{1}{2} = \frac{1}{2}\binom{0}{0}$ (while Section 1,
line 492 writes $(x)_n$ for positive $n$). The formula holds for all $n > 0$.

#### Counterexample and amended statement

- **Counterexample (`Errata.lean`)**: `Papers.arxiv_2603_25913.B_zero_counterexample_n_zero` proves `(B 0 0 : ℚ) ≠ ((2 * 0).choose 0 : ℚ) / 2`.
- **Amended statements (`AlternatingOrdinary.lean`)**: `Papers.arxiv_2603_25913.two_mul_B_zero` and `Papers.arxiv_2603_25913.B_zero_eq` prove the identity under `0 < n`.

---

### 5. Section 3, Line 644: Sign Misprint in Intermediate $B_1(n)$ Calculation

#### Compiled source statement (`arXiv:2603.25913`, lines 643–645)

$$B_1(n) = n \sum_{k=1}^n (-1)^{k-1} \left\{\binom{2n - 1}{n - k} - \binom{2n - 1}{n - k - 1}\right\} = n \sum_{k=1}^n (-1)^{k-1} \left\{\binom{2n - 2}{n - k} + \binom{2n - 2}{n - k - 2}\right\}.$$

#### Note

Expanding $\binom{2n-1}{n-k} - \binom{2n-1}{n-k-1}$ via Pascal's identity gives $\binom{2n-2}{n-k} -
\binom{2n-2}{n-k-2}$, with a minus sign rather than a plus sign before $\binom{2n-2}{n-k-2}$. At
$n = 3$, the printed plus-sign expression evaluates to $12$, whereas $B_1(3) = 6$. Line 645
nevertheless telescopes the corrected minus-sign difference to the true value $\binom{2n-2}{n-1}$.
In Lean, the expression $\binom{2n-2}{n-1}$ uses truncated natural-number subtraction, so at
$n = 0$ it evaluates to $\binom{0}{0} = 1 \ne 0 = B_1(0)$.

#### Counterexample and amended statement

- **Counterexamples (`Errata.lean`)**: `Papers.arxiv_2603_25913.B_one_step_plus_counterexample` proves that at $n = 3$ the printed plus-sign sum differs from `B 1 3`, and `Papers.arxiv_2603_25913.B_one_choose_counterexample_n_zero` witnesses `(2 * 0 - 2).choose (0 - 1) ≠ B 1 0`.
- **Amended statement (`AlternatingOrdinary.lean`)**: `Papers.arxiv_2603_25913.B_one_eq_choose` proves $B_1(n) = \binom{2n-2}{n-1}$ for all $n > 0$ using the minus-sign telescoping step (`B_one_eq` holds for all $n \in \mathbb{N}$).

---

### 6. Section 3.1, Theorem 6 and Corollary 7 (Lines 656, 666–669, and 673–675): $m > 0$ Requirement for $B_{2m}(n)$

#### Compiled source statement (`arXiv:2603.25913`, lines 666–675)

Theorem 6 (for $m, n \in \mathbb{N}$) states

$$B_{2m}(n) = \frac{(-1)^{n-1}}{2} \sum_{\ell=0}^m \langle 2n \rangle_{2\ell} \binom{\ell}{2n - \ell} \sigma_{m,\ell}(n),$$

and Corollary 7 states $B_{2m}(n) = 0$ for $n > m$.

#### Note

In the symmetrization on line 656, the $k = 0$ summand $(-1)^{-1} \binom{2n}{n} 0^{2m}$ equals
$-\binom{2n}{n} \ne 0$ when $m = 0$. Consequently, at $m = 0$ the theorem right-hand side evaluates to
$0$ for every $n \ge 1$ (and to $-\frac{1}{2}$ at $n = 0$), whereas $B_0(n) = \frac{1}{2}\binom{2n}{n}
> 0$ for $n \ge 1$ (and $B_0(0) = 0$). Likewise, Corollary 7 ($B_{2m}(n) = 0$ for $n > m$) fails at
$m = 0$ for every $n \ge 1$ (e.g., $B_0(1) = 1 \ne 0$). Both results require $0 < m$.

#### Counterexamples and amended statements

- **Counterexamples (`Errata.lean`)**: `Papers.arxiv_2603_25913.B_two_mul_counterexample_m_zero` (for every $n \in \mathbb{N}$) and `Papers.arxiv_2603_25913.B_two_mul_cor_counterexample_m_zero` (for every $n > 0$).
- **Amended statements (`AlternatingOrdinary.lean`)**: `Papers.arxiv_2603_25913.B_two_mul_eq` and `Papers.arxiv_2603_25913.B_two_mul_eq_zero_of_lt`, both under `0 < m` and valid for all `n : ℕ` (with `m < n` in Corollary 7).

---

### 7. Section 4, Lines 749–753: Omitted Boundary Term and Sign in Intermediate $C_2(n)$ Reduction

#### Compiled source statement (`arXiv:2603.25913`, lines 749–754)

$$C_2(n) = \left(n - \frac{1}{2}\right)^2 C_0(n) - \left(2n - \frac{1}{2}\right)\left(2n - \frac{3}{2}\right) C_0(n - 1) = (-1)^n \frac{n(n + 1)}{2(2n - 3)}.$$

#### Note

While the final formula on line 754 holds for all $n \in \mathbb{N}$, the intermediate lines 749–753
have two discrepancies:
1. Substituting $k^2 = (n - \frac{1}{2})^2 - ((n - \frac{1}{2})^2 - k^2)$ produces the sum
   $\sum_{k=1}^n (-1)^{k-1} \left[\begin{smallmatrix} 2n-2 \\ n-1-k \end{smallmatrix}\right]$ up
   to $k = n$, which equals $C_0(n - 1) + (-1)^{n-1} \left[\begin{smallmatrix} 2n-2 \\ -1
   \end{smallmatrix}\right]$, omitting the $k = n$ boundary term $(-1)^{n-1}
   \left[\begin{smallmatrix} 2n-2 \\ -1 \end{smallmatrix}\right] = \frac{(-1)^n}{4n - 3}$.
2. On line 753, $C_0(n - 1)$ is expanded with $+\frac{(-1)^n}{4n - 6}$ instead of
   $\frac{(-1)^{n-1}}{4n - 6} = -\frac{(-1)^n}{4n - 6}$.

At $n = 2$, the expression on lines 749–750 evaluates to $\frac{19}{4}$ and the expanded expression
on lines 751–753 evaluates to $-4$, whereas $C_2(2) = 3$.

#### Counterexamples and amended statements

- **Counterexamples (`Errata.lean`)**: `Papers.arxiv_2603_25913.C_two_recurrence_counterexample` and `Papers.arxiv_2603_25913.C_two_expanded_counterexample`.
- **Amended statements (`Errata.lean`, `AlternatingHalfInt.lean`)**: `Papers.arxiv_2603_25913.C_two_recurrence_repaired` proves the exact recurrence with the $k = n$ boundary term for all $n > 0$, and `Papers.arxiv_2603_25913.C_two_eq` proves the closed form on line 754 unconditionally for all $n \in \mathbb{N}$.

---

### 8. Section 4.1, Theorem 10 (Lines 794–826): $m > 0$ Requirement for $\Lambda(m, n)$ and $C_{2m}(n)$

#### Compiled source statement (`arXiv:2603.25913`, lines 794–826)

Lines 794–796 state $\Lambda(m, n) = 0$ for $m, n \in \mathbb{N}$ via $[T^m] \left[\begin{smallmatrix}
2n \\ n \end{smallmatrix}\right] = 0$, and Theorem 10 states both closed-form
expressions for $C_{2m}(n)$ for all $m, n \in \mathbb{N}$.

#### Note

At $m = 0$, $[T^0] \left[\begin{smallmatrix} 2n \\ n \end{smallmatrix}\right] =
\left[\begin{smallmatrix} 2n \\ n \end{smallmatrix}\right] \ne 0$, so $\Lambda(0, n) =
\left[\begin{smallmatrix} 2n \\ n \end{smallmatrix}\right] \ne 0$ and the $\tfrac{1}{2}\Lambda(0, n)$
contribution does not vanish from $C_0(n)$. At $m = 0, n = 1$, $C_0(1) = 1$, whereas both expressions
in Theorem 10 evaluate to $-\frac{1}{2}$. Both $\Lambda(m, n) = 0$ and Theorem
10 require $0 < m$.

#### Counterexamples and amended statements

- **Counterexamples (`AlternatingHalfInt.lean`, `Errata.lean`)**: `Papers.arxiv_2603_25913.lambdaSum_zero_left_ne_zero`, `Papers.arxiv_2603_25913.C_two_mul_counterexample_m_zero`, and `Papers.arxiv_2603_25913.C_two_mul_alt_counterexample_m_zero`.
- **Amended statements (`AlternatingHalfInt.lean`)**: `Papers.arxiv_2603_25913.lambdaSum_eq_zero`, `Papers.arxiv_2603_25913.C_two_mul_eq`, and `Papers.arxiv_2603_25913.C_two_mul_eq_alt`, all under `0 < m` for every `n : ℕ`.

---

### 9. Section 4.2, Theorem 12 (Lines 884 and 888): $\sigma_{m,\ell}(n - \tfrac{1}{2})$ vs. $\sigma_{m,\ell}(n)$

#### Compiled source statement (`arXiv:2603.25913`, lines 880–889)

Theorem 12 (for $n > m + 1$ with $m, n \in \mathbb{N}$) prints $\sigma_{m,\ell}(n)$ in
the rightmost factor of both displayed equations for $C_{1+2m}(n)$.

#### Note

The derivation on lines 857–860 and Corollary 13 (lines 891–912) use $\sigma_{m,\ell}(n -
\tfrac{1}{2})$ rather than $\sigma_{m,\ell}(n)$. At $m = 1, n = 3$ (satisfying $n > m + 1$), the
theorem formula with $\sigma_{1,\ell}(3)$ evaluates to $\frac{21}{2}$, whereas $C_3(3) = -28$.

#### Counterexample and amended statements

- **Counterexample (`AlternatingHalfInt.lean`)**: `Papers.arxiv_2603_25913.C_one_add_two_mul_counterexample_sigma_nat` proves the discrepancy at $m = 1, n = 3$.
- **Amended statements (`AlternatingHalfInt.lean`)**: `Papers.arxiv_2603_25913.C_one_add_two_mul_eq` and `Papers.arxiv_2603_25913.C_one_add_two_mul_eq_alt` prove both forms of Theorem 12 with `sigma m ℓ ((n : ℚ) - 1 / 2)` for `m + 1 < n`.

---

### Additional Formalization Conventions

- **Integer extension of $\left[\begin{smallmatrix} n \\ k \end{smallmatrix}\right]$ (Section 1, line 526)**: While Section 1 defines $\left[\begin{smallmatrix} n \\ k \end{smallmatrix}\right]$ for $n, k \in \mathbb{N}$, Sections 4–5 evaluate it at negative lower indices ($-1$, $-2$, $-\ell - 1$, $-\ell$) via the standard reflection $(\tfrac{1}{2})_{-k} = (-1)^k / (\tfrac{1}{2})_k$. `ConnectionCoeff.lean` defines `halfAsc : ℤ → ℚ` and `halfBinom : ℤ → ℤ → ℚ` uniformly over $\mathbb{Z}$ and proves agreement with the $\mathbb{N}$-definition (`halfBinom_natCast_eq`).
- **Warm-up $C_1(n)$ domain (Section 4, line 745)**: The warm-up display for $C_1(n)$ has denominator $8n - 8$, so $n \ne 1$ is required (explicitly stated as $n > 1$ in Corollary 13 on line 896; at $n = 1$, `Errata.lean` proves `C_one_counterexample_n_one` showing $C_1(1) = 1$ disagrees with the zero-denominator right-hand side). Both `C_one_eq` and `C_one_formula` include `1 < n`.
- **Two-step vs. one-step telescoping in Section 5 (lines 927 and 952)**: The intermediate two-step Pascal reductions for $D_1(n)$ and $D_{1+2m}(n)$ in Section 5 divide by $4n - 4$ and $16(n - \ell - 1)$ respectively (vanishing at $n = 1$ and $n = \ell + 1$). The resulting closed forms (`D_one_eq`, `sum_Icc_mul_halfBinom`, `D_one_add_two_mul_eq`, and `D_one_formula`..`D_nine_formula`) hold unconditionally for all $m, n \in \mathbb{N}$ and are proved in `PositiveHalfInt.lean` via one-step telescoping without dividing by $4n - 4$ or $n - \ell - 1$.

## Source & Attribution

- **Title**: *Summation Formulae for Binomial Moments*
- **Author(s)**: Marta Na Chen, Wenchang Chu
- **Copyright**: Copyright © 2026 Marta Na Chen, Wenchang Chu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2603.25913v1 (`arXiv:2603.25913v1`); arXiv math.CO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope and Summary

This directory contains a complete Lean 4 formalization of the compiled theorems, lemmas,
corollaries, and warm-up evaluations in Sections 1–5 of Marta Na Chen and Wenchang Chu,
*Summation Formulae for Binomial Moments* (`arXiv:2603.25913v1`, source TeX
`Binomial_2n,n-k_=TG.tex`), proved under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`). Section 6 poses an open problem concerning even-power
positive half-integer moments $D_{2m}(n)$ and contains no formal assertions.

1. **Symmetric connection machinery & half-integer binomials** (`ConnectionCoeff.lean`): formalizes
   the complete homogeneous symmetric connection coefficients $\sigma_{m,\ell}(y)$ over arbitrary
   commutative rings via formal geometric power series and `MvPolynomial.hsymm`, proves the even-power
   connection identity $x^{2m} = \sum_{\ell=0}^m (-1)^\ell \langle y+x \rangle_\ell \langle y-x
   \rangle_\ell \sigma_{m,\ell}(y)$ (`pow_two_mul_eq_sum_descPochhammer_sigma`), derives the
   partial-fraction binomial formula over characteristic-zero fields (`sigma_eq_sum_choose`) and its
   specializations at $y = n$ and $y = n - \tfrac{1}{2}$, and constructs the integer-indexed rising
   half-factorial `halfAsc` and half-integer binomial coefficient `halfBinom` together with reflection,
   absorption, Pascal-type recurrence, and falling-factorial identities.
2. **Positive ordinary moments $A_m(n)$** (`PositiveOrdinary.lean`): defines
   $A_m(n) := \sum_{k=1}^n \binom{2n}{n-k} k^m$, establishes the warm-up evaluations for $A_0(n)$,
   $A_1(n)$, and $A_2(n)$, proves the general even-power formula (`A_two_mul_eq`, under $0 < m$) and
   odd-power formula (`A_one_add_two_mul_eq`), and derives all ten explicit polynomial formulas for
   $A_1(n), A_2(n), \dots, A_{10}(n)$.
3. **Alternating ordinary moments $B_m(n)$** (`AlternatingOrdinary.lean`): defines
   $B_m(n) := \sum_{k=1}^n (-1)^{k-1} \binom{2n}{n-k} k^m$, proves the warm-ups $B_0(n)$ (for
   $0 < n$), $B_1(n)$, and $B_2(n) = \chi(n = 1)$, proves the general even-power formula (`B_two_mul_eq`,
   under $0 < m$) and vanishing law $B_{2m}(n) = 0$ for $0 < m < n$ (`B_two_mul_eq_zero_of_lt`),
   proves the odd-power formulas (`B_one_add_two_mul_eq`, `B_one_add_two_mul_eq_central`), and derives
   the five explicit closed forms for $B_1(n), B_3(n), B_5(n), B_7(n), B_9(n)$.
4. **Alternating half-integer moments $C_m(n)$** (`AlternatingHalfInt.lean`): defines
   $C_m(n):= \sum_{k=1}^n (-1)^{k-1} \left[\begin{smallmatrix} 2n \\ n-k \end{smallmatrix}\right]
   k^m$, proves the warm-ups $C_0(n)$, $C_1(n)$ ($1 < n$), and $C_2(n)$, establishes the telescoping
   power-series identity $\Lambda(m, n) = 0$ for $0 < m$ (`lambdaSum_eq_zero`), proves both
   even-power forms (`C_two_mul_eq`, `C_two_mul_eq_alt`, under $0 < m$) and both odd-power forms
   (`C_one_add_two_mul_eq`, `C_one_add_two_mul_eq_alt`, under $m + 1 < n$ with $\sigma_{m,\ell}(n -
   \tfrac{1}{2})$), and derives all ten explicit closed forms for $C_1(n), C_2(n), \dots, C_{10}(n)$.
5. **Positive half-integer moments $D_m(n)$** (`PositiveHalfInt.lean`): defines
   $D_m(n) := \sum_{k=1}^n \left[\begin{smallmatrix} 2n \\ n-k \end{smallmatrix}\right] k^m$, proves
   the warm-up $D_1(n)$, proves the general odd-power formulas (`D_one_add_two_mul_eq_neg_lower`,
   `D_one_add_two_mul_eq`) uniformly for all $m, n \in \mathbb{N}$ via one-step telescoping, and
   derives the five explicit formulas for $D_1(n), D_3(n), D_5(n), D_7(n), D_9(n)$.
6. **Statement discrepancies & counterexamples** (`Errata.lean`, plus Section 4 counterexamples in
   `AlternatingHalfInt.lean`): formalizes compiling counterexamples and amended identities for all
   statement discrepancies found during verification.

See `## Formalization Notes` for full details on boundary hypotheses, intermediate display fixes,
and counterexamples.

## Section-to-Module Mapping

| Paper section (`arXiv:2603.25913`) | Source items | Lean module | Key declarations |
|:--- |:--- |:--- |:--- |
| Section 1 (Introduction & Outline) | Rising/falling factorials, Lemma 1, half-integer binomial $\left[\begin{smallmatrix} n \\ k \end{smallmatrix}\right]$, Equations (1)–(2) (Section 2) and Equations (3)–(4) (Section 4) | `Papers/arxiv_2603_25913/ConnectionCoeff.lean` | `geomSeries`, `sigma`, `sigma_eq_sum_sym`, `sigma_eq_hsymm`, `pow_two_mul_eq_sum_descPochhammer_sigma`, `sigma_eq_sum_choose`, `sigma_nat_eq_sum_choose`, `sigma_half_eq_sum_choose`, `halfAsc`, `halfBinom`, `halfBinom_neg_lower`, `halfBinom_pascal`, `descPochhammer_half_mul_halfBinom` |
| Section 2 (Positive Sums $A_m(n)$) | Definition of $A_m(n)$, warm-ups $A_0, A_1, A_2$, Theorem 2, Corollary 3 ($A_2 \dots A_{10}$), Theorem 4, Corollary 5 ($A_1 \dots A_9$) | `Papers/arxiv_2603_25913/PositiveOrdinary.lean` | `A`, `A_zero_eq`, `A_one_eq`, `A_two_eq`, `A_two_mul_eq`, `A_two_formula` .. `A_ten_formula`, `A_one_add_two_mul_eq`, `A_one_formula` .. `A_nine_formula` |
| Section 3 (Alternating Sums $B_m(n)$) | Definition of $B_m(n)$, warm-ups $B_0, B_1, B_2$, Theorem 6, Corollary 7 ($B_{2m}(n) = 0$ for $n > m$), Theorem 8, Corollary 9 ($B_1 \dots B_9$) | `Papers/arxiv_2603_25913/AlternatingOrdinary.lean` | `B`, `two_mul_B_zero`, `B_zero_eq`, `B_one_eq_choose`, `B_one_eq`, `B_two_eq`, `B_two_mul_eq`, `B_two_mul_eq_zero_of_lt`, `B_one_add_two_mul_eq`, `B_one_add_two_mul_eq_central`, `B_one_formula` .. `B_nine_formula` |
| Section 4 (Alternating Sums $C_m(n)$) | Definition of $C_m(n)$, warm-ups $C_0, C_1, C_2$, $\Lambda(m, n) = 0$, Theorem 10, Corollary 11 ($C_2 \dots C_{10}$), Theorem 12, Corollary 13 ($C_1 \dots C_9$) | `Papers/arxiv_2603_25913/AlternatingHalfInt.lean` | `C`, `C_zero_eq`, `C_one_eq`, `C_two_eq`, `lambdaSum`, `lambdaSum_eq_zero`, `C_two_mul_eq`, `C_two_mul_eq_alt`, `C_two_formula` .. `C_ten_formula`, `C_one_add_two_mul_eq`, `C_one_add_two_mul_eq_alt`, `C_one_formula` .. `C_nine_formula` |
| Section 5 (Positive Sums $D_m(n)$) | Definition of $D_m(n)$, warm-up $D_1(n)$, Theorem 14, Corollary 15 ($D_1 \dots D_9$) | `Papers/arxiv_2603_25913/PositiveHalfInt.lean` | `D`, `D_one_eq`, `sum_Icc_mul_halfBinom`, `D_one_add_two_mul_eq_neg_lower`, `D_one_add_two_mul_eq`, `D_one_formula` .. `D_nine_formula` |
| Section 6 (Concluding Comments and Problems) | Open problem on explicit formulas for $D_{2m}(n)$ | `Papers/arxiv_2603_25913/PositiveHalfInt.lean` | `D` (no formal theorems claimed in Section 6) |
| Formalization notes witnesses (Sections 1–4) | Discrepancy counterexamples and repaired intermediate steps | `Papers/arxiv_2603_25913/Errata.lean`, `Papers/arxiv_2603_25913/AlternatingHalfInt.lean` | `A_zero_mid_expr_ne`, `A_two_mul_counterexample_m_zero`, `B_zero_counterexample_n_zero`, `B_one_step_plus_counterexample`, `B_two_mul_counterexample_m_zero`, `C_two_expanded_counterexample`, `lambdaSum_zero_left_ne_zero`, `C_two_mul_counterexample_m_zero`, `C_one_add_two_mul_counterexample_sigma_nat` |

## Verification

From the repository root, build and verify the modules, linter, module system, and axioms:

```bash
lake build
lake exe runLinter --no-build
lake exe module-system Papers.arxiv_2603_25913.ConnectionCoeff \
  Papers.arxiv_2603_25913.PositiveOrdinary Papers.arxiv_2603_25913.AlternatingOrdinary \
  Papers.arxiv_2603_25913.AlternatingHalfInt Papers.arxiv_2603_25913.PositiveHalfInt \
  Papers.arxiv_2603_25913.Errata
lake exe axioms --module Papers.arxiv_2603_25913.ConnectionCoeff
lake exe axioms --module Papers.arxiv_2603_25913.PositiveOrdinary
lake exe axioms --module Papers.arxiv_2603_25913.AlternatingOrdinary
lake exe axioms --module Papers.arxiv_2603_25913.AlternatingHalfInt
lake exe axioms --module Papers.arxiv_2603_25913.PositiveHalfInt
lake exe axioms --module Papers.arxiv_2603_25913.Errata
```
