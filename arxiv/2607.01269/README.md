# On Mersenne-Bernoulli and Mersenne-Euler Polynomials (`arXiv:2607.01269v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

All line numbers below refer to the compiled LaTeX source `Bernoulli_Mersenne.tex` of Artatrana Suna and Prasanta Kumar Ray, *On Mersenne-Bernoulli and Mersenne-Euler polynomials* (`arXiv:2607.01269v1`).

### 1. Boundary Condition $n = 0$ in Eq. `(10)` (line 186)

- **Compiled `.tex` quote (lines 180–187)**:
  > By taking $x=0,$ we see that
  > \begin{equation}
  > B_{n,M}(1) = B_{n,M}, \text{~for~} n \geq 2
  > \end{equation}
  > whereas
  > \begin{equation}
  > E_{n,M}(1) = -E_{n,M}, \text{~for~} n \geq 0.
  > \end{equation}
- **Note**: Setting $x = 0$ in the Euler shift identity of Theorem 2.3 ($E_{n,M}(x +_M 1) + E_{n,M}(x) = 2x^n$) yields $E_{n,M}(1) + E_{n,M}(0) = 2 \cdot 0^n$. For $n \ge 1$, $0^n = 0$ and $E_{n,M}(1) = -E_{n,M}$; however, at $n = 0$, $0^0 = 1$, giving $E_{0,M}(1) + E_{0,M} = 2$, i.e., $E_{0,M}(1) = 1 \ne -1 = -E_{0,M}$.
- **Formalization**: `mersenneEulerPoly_eval_one` (`Papers/arxiv_2607_01269/Polynomials.lean`) restricts to `{n : ℕ} (hn : 1 ≤ n)`, and `mersenneEulerPoly_zero_eval_one_ne_neg` explicitly proves `(mersenneEulerPoly 0).eval 1 ≠ -mersenneEuler 0`.

### 2. Missing Polynomial Argument `(x)` in Theorem 2.7 (line 296)

- **Compiled `.tex` quote (lines 294–298)**:
  > For $n\geq 1,$ the following identity holds:
  > \[B_{n,M}(x) = \frac{M_n E_{n-1,M}}{2} + \sum_{k=0}^{n} \binom{n}{k}_M B_{k,M} E_{n-k,M}(x).\]
- **Note**: The leading term omits the polynomial argument $(x)$ on $E_{n-1,M}(x)$ (writing the number $E_{n-1,M}$ instead of the polynomial $E_{n-1,M}(x)$). In the generating-function identity $\sum_{n=0}^\infty B_{n,M}(x)\frac{t^n}{M_n!} = \left(\frac{t}{2} + \frac{t}{e_M^t - 1}\right) \frac{2}{e_M^t + 1} e_M^{xt}$, multiplying $\frac{t}{2}$ by $\frac{2}{e_M^t + 1} e_M^{xt} = \sum_{m=0}^\infty E_{m,M}(x)\frac{t^m}{M_m!}$ produces $\frac{M_n E_{n-1,M}(x)}{2}$. At $(n, x) = (2, 1)$, $B_{2,M}(1) = \frac{4}{21}$, whereas replacing $E_{1,M}(1) = \frac{1}{2}$ by $E_{1,M} = -\frac{1}{2}$ yields $-\frac{55}{42} \ne \frac{4}{21}$.
- **Formalization**: `mersenneBernoulliPoly_eq_add_sum` (`Papers/arxiv_2607_01269/Polynomials.lean`) states the corrected identity with `(mersenneEulerPolyOver R (n - 1)).eval x`, and `mersenneBernoulliPoly_two_eval_one_ne_printed` proves the counterexample at $(n, x) = (2, 1)$.

### 3. Evaluation at $t = 0$ for the Pointwise $M$-Derivative (lines 325, 337, 344, 348)

- **Compiled `.tex` quote (lines 323–326, 337, 344, 348)**:
  > \begin{equation}
  > \mathcal{D}^t\left(f(t)\right) = \begin{cases}
  > 0, & \text{if } t = 0 \\
  > \frac{f(2t) - f(t)}{t}, & \text{else.}
  > \end{cases}
  > \end{equation}
  > ... $\mathcal{D}^t (t^n) = M_n t^{n-1} \quad \text{for } n \geq 1.$
  > ... $\mathcal{D}^x(B_{n,M}(x)) = M_n B_{n-1,M}(x) \quad (n \geq 1)$ ... $\mathcal{D}^x(E_{n,M}(x)) = M_n E_{n-1,M}(x) \quad (n \geq 1).$
- **Note**: Setting $\mathcal{D}^t(f)(0) = 0$ in line 325 contradicts the $n = 1$ monomial formula at $t = 0$ (for $f(t) = t^1$, line 325 gives $\mathcal{D}^0(f)(0) = 0$, whereas line 337 gives $M_1 \cdot 0^0 = 1$) and contradicts pointwise Proposition 2.9 at $x = 0$ for every $n \ge 1$ with $B_{n-1,M} \ne 0$ or $E_{n-1,M} \ne 0$ (e.g., $n = 1, 2, 3, 4$: at $n = 1$, $\mathcal{D}^0(B_{1,M})(0) = 0 \ne 1 = M_1 B_{0,M}(0)$ and $\mathcal{D}^0(E_{1,M})(0) = 0 \ne 1 = M_1 E_{0,M}(0)$; at $n = 2$, $\mathcal{D}^0(B_{2,M})(0) = 0 \ne -1 = M_2 B_{1,M}(0)$ and $\mathcal{D}^0(E_{2,M})(0) = 0 \ne -\frac{3}{2} = M_2 E_{1,M}(0)$). The monomial formula $\mathcal{D}^t(t^n) = M_n t^{n-1}$ holds for all $t \ne 0$ and also at $t = 0$ when $n \ge 2$; pointwise Proposition 2.9 holds for all $x \ne 0$ (when $n \ge 1$); and all three formulas hold unconditionally for all $n \ge 1$ under the algebraic polynomial $M$-derivative $\mathcal{D}_M(X^n) = M_n X^{n-1}$ and formal power-series $M$-derivative $\mathcal{D}^t$.
- **Formalization**: `Papers/arxiv_2607_01269/Calculus.lean` formalizes the algebraic polynomial operator `mersenneDeriv` (for which `mersenneDeriv_X_pow`, `mersenneDeriv_mersenneBernoulliPolyOver`, and `mersenneDeriv_mersenneEulerPolyOver` hold unconditionally for all $n \ge 1$), the formal power-series operator `mersenneDerivSeries` (`mersenneDerivSeries_C`, `mersenneDerivSeries_X_pow`, `mersenneDerivSeries_mersenneExp`), and the pointwise piecewise operator `pointwiseMersenneDeriv` (`pointwiseMersenneDeriv_pow_of_ne_zero`, `pointwiseMersenneDeriv_mersenneBernoulliPoly_of_ne_zero`, `pointwiseMersenneDeriv_mersenneEulerPoly_of_ne_zero` for $t \ne 0$, plus `pointwiseMersenneDeriv_id_zero_ne` recording the $t = 0, n = 1$ discrepancy).

### 4. Misplaced Factor $2^{-n}$ in Theorem 2.13 (line 470 vs. line 492)

- **Compiled `.tex` quote (lines 469–472 vs. line 492)**:
  > For $m,n \geq 1$,
  > \[\int_{0}^{1} x^n B_{m,M}(x) \, d_M(x) = \frac{1}{2^n} \sum_{k=1}^{n} \frac{(-1)^{k-1} \binom{n+1}{k}_M}{M_{n+1} \binom{m+k}{k}_M} B_{m+k,M}.\]
  > (Proof line 492: $\frac{1}{M_{n+1}} \sum_{k=1}^{n} \frac{(-1)^{k-1}\binom{n+1}{k}_M}{2^{\frac{n(n+1) - (n-k)(n-k+1)}{2}} \binom{m+k}{k}_M} B_{m+k,M}$.)
- **Note**: Line 470 factors out a uniform $\frac{1}{2^n}$ in front of the sum, whereas line 492 of the paper's own proof derives the exact summand-dependent denominator $2^{\frac{n(n+1) - (n-k)(n-k+1)}{2}}$ (which equals $2^n$ only at $k = 1$, and equals $2^{2n-1}$ at $k = 2$). At $(m, n) = (1, 2)$, $\int_0^1 x^2 B_{1,M}(x)\,d_M(x) = \frac{2}{105}$, whereas the printed line-470 formula gives $\frac{1}{45} \ne \frac{2}{105}$.
- **Formalization**: `mersenneIntegral_X_pow_mul_mersenneBernoulliPoly` (`Papers/arxiv_2607_01269/Moments.lean`) formalizes the exact formula from line 492, and `mersenneIntegral_X_sq_mul_mersenneBernoulliPoly_one_ne_printed` proves the counterexample at $(m, n) = (1, 2)$.

### 5. Missing $-1$ in the Exponent of $2$ in the Trailing Term of Theorem 2.14 (line 499)

- **Compiled `.tex` quote (lines 497–500)**:
  > For $m,n \geq 1$,
  > \[\int_{0}^{1} x^n E_{m,M}(x) \, d_M(x) = \frac{1}{M_{n+1}} \sum_{k=1}^{n} \frac{(-1)^k \binom{n+1}{k}_M}{2^{\frac{n(n+1) - (n-k)(n-k+1)}{2}} \binom{m+k}{k}_M} E_{m+k,M} + \frac{(-1)^{n-1}}{2^{\frac{n(n+1)}{2}}} \frac{E_{m+n+1,M}}{M_{m+n+1} \binom{m+n}{n}_M}.\]
- **Note**: The trailing term comes from iterating $\int_0^1 E_{m+n,M}(x)\,d_M(x) = \frac{-2 E_{m+n+1,M}}{M_{m+n+1}}$ (Proposition 2.12, line 461), whose factor of $2$ cancels one power of $2$ from $\prod_{j=1}^n 2^{-j} = 2^{-\frac{n(n+1)}{2}}$, leaving $2^{\frac{n(n+1)}{2} - 1}$ in the denominator. At $(m, n) = (1, 1)$, $\int_0^1 x E_{1,M}(x)\,d_M(x) = -\frac{1}{42}$, whereas the printed formula gives $-\frac{11}{336} \ne -\frac{1}{42}$.
- **Formalization**: `mersenneIntegral_X_pow_mul_mersenneEulerPoly` (`Papers/arxiv_2607_01269/Moments.lean`) states the amended formula with denominator $2^{\frac{n(n+1)}{2} - 1}$, and `mersenneIntegral_X_mul_mersenneEulerPoly_one_ne_printed` proves the counterexample at $(m, n) = (1, 1)$.

### Minor Typographical Notes (Section 1, lines 84 and 102)

- Line 84 writes `$M_n = M_n M_{n-1}!$` with a missing factorial symbol `!` on the left-hand side; the standard recurrence $M_n! = M_n M_{n-1}!$ is formalized as `mersenneFactorial_succ` in `Papers/arxiv_2607_01269/Basic.lean`.
- Line 102 writes `$c_n = \sum_{k=0}^n \binom{n}{k}_M a_n b_{n-k}$` with `$a_n$` in place of `$a_k$` inside the convolution sum; the exact identity is formalized as `coeff_mul_mersenne_egf` in `Papers/arxiv_2607_01269/Basic.lean`.

### Algebraic Carrier Conventions (Formal Generating Series and Polynomial $M$-Integrals)

- **Formal generating series (`PowerSeries R`)**: Equations `(6)`–`(7)` and all generating-function manipulations in the paper operate purely by formal coefficient extraction in $e_M^{xt}$; the formalization works in `PowerSeries R` over any commutative $\mathbb{Q}$-algebra `R` without invoking unused analytic convergence radii.
- **Polynomial $M$-integrals (`Polynomial R`)**: On arbitrary functions $K \to K$, an anti-$M$-derivative is not unique up to constants (for instance, $\mathbf{1}_{\{0\}}$ has vanishing pointwise $M$-derivative everywhere), whereas on `Polynomial R` over a commutative $\mathbb{Q}$-algebra `R`, `mersenneAntideriv` provides the canonical anti-$M$-derivative for `mersenneIntegral`, covering all integrals in Section 2.

## Source & Attribution

- **Title**: *On Mersenne-Bernoulli and Mersenne-Euler polynomials*
- **Authors**: Artatrana Suna, Prasanta Kumar Ray
- **arXiv Identifier & Version**: `arXiv:2607.01269v1` (https://arxiv.org/abs/2607.01269)
- **Compiled TeX Source**: `Bernoulli_Mersenne.tex` (lines 1–735)
- **Copyright**: Copyright © 2026 Artatrana Suna, Prasanta Kumar Ray (retained under CC BY 4.0).
- **Source Paper License**: Creative Commons Attribution 4.0 International ([CC BY 4.0](https://creativecommons.org/licenses/by/4.0/), legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization translating and proving the definitions, propositions, lemmas, theorems, corollaries, and matrix examples of `arXiv:2607.01269v1` in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). No endorsement by or affiliation with the original authors or copyright holders is implied.

## Architecture & Canonical Carriers

All declarations in `Papers/arxiv_2607_01269/` are isolated inside `namespace Papers.arxiv_2607_01269` and stated over canonical `Mathlib` and `PaperLib` carriers:

- **Mersenne numbers**: `mersenne (n : ℕ) : ℕ` (`Mathlib.NumberTheory.LucasLehmer`), bridged to `QAnalogue.qInt (2 : ℕ) n` (`PaperLib.RingTheory.HabiroRing.QAnalogue`).
- **Mersenne factorials & binomials**: `QAnalogue.qFactorial (2 : ℕ) n` and `QAnalogue.qBinom (2 : ℕ) n k` (`PaperLib.RingTheory.HabiroRing.QAnalogue`).
- **Generating series**: formal power series in `PowerSeries R` (`Mathlib.RingTheory.PowerSeries.Basic`, `Mathlib.RingTheory.PowerSeries.Inverse`) over any commutative $\mathbb{Q}$-algebra `R`.
- **Polynomials & $M$-calculus**: `Polynomial R` (`Mathlib.Algebra.Polynomial.Basic`, `Mathlib.Algebra.Polynomial.AlgebraMap`, `Mathlib.Algebra.Polynomial.Eval.Defs`), with the pointwise $M$-derivative bridged to Jackson's $2$-derivative `QCalculus.qDeriv 2` (`PaperLib.Analysis.QCalculus.Basic`).
- **Matrices**: `Matrix (Fin n) (Fin n) R` (`Mathlib.Data.Matrix.Basic`, `Mathlib.LinearAlgebra.Matrix.NonsingularInverse`).

### Module Map

| Module | Scope |
| --- | --- |
| `Papers/arxiv_2607_01269/Basic.lean` | Section 1: $M_n = 2^n - 1$, $q = 2$ bridge, $M_n!$, $\binom{n}{k}_M$, $(x +_M y)^n$, umbral $M$-evaluation, and $e_M^{xt}$. |
| `Papers/arxiv_2607_01269/Polynomials.lean` | Section 2.1–2.2: generating series, $B_{n,M}, E_{n,M}$, $B_{n,M}(X), E_{n,M}(X)$, Prop. 2.1, Thms. 2.2, 2.3, 2.5, 2.6, 2.7, Cors. 2.4, 2.8, monicity and degree $n$, explicit $n = 0,1,2,3$ values. |
| `Papers/arxiv_2607_01269/Calculus.lean` | Section 2.3 (part 1): algebraic, formal-series, and pointwise $M$-derivatives, `QCalculus.qDeriv 2` bridge, Prop. 2.9, Thms. 2.10–2.11, $M$-antiderivative, $M$-integral, integration by parts, Prop. 2.12. |
| `Papers/arxiv_2607_01269/Moments.lean` | Section 2.3 (part 2): moment integrals $\int_0^1 x^n B_{m,M}(x)\,d_M(x)$ and $\int_0^1 x^n E_{m,M}(x)\,d_M(x)$ (Thms. 2.13–2.14, repaired from proofs with counterexamples) and closed-form recurrences (Thms. 2.15–2.16). |
| `Papers/arxiv_2607_01269/Matrices.lean` | Section 3: Mersenne-Pascal $\mathcal{M}_n(x)$, Mersenne-Bernoulli $\mathcal{B}_n(x)$, and Mersenne-Euler $\mathcal{E}_n(x)$ matrices, inverses (Thms. 3.1–3.2), $M$-binomial product factorizations (Thm. 3.3, Cor. 3.4), and explicit $3 \times 3$ matrices. |

## Paper-to-Lean Fidelity Table

| Source Item | Compiled `.tex` Lines | Paper Statement | Lean Declaration(s) | Lean Module | Status | Notes |
| --- | --- | --- | --- | --- | --- | --- |
| Mersenne numbers & recurrence | 76–82 | $M_n = 2^n - 1$, $M_{n+2} = 3M_{n+1} - 2M_n$ | `mersenne_eq_qInt_two`, `natCast_mersenne_eq_qInt`, `mersenne_two_step` | `Basic` | Faithful | Bridged to `mersenne` and `QAnalogue.qInt 2` |
| Mersenne factorial | 83–86 | $M_n! = \prod_{i=1}^n M_i = M_n M_{n-1}!$ | `mersenneFactorial`, `mersenneFactorial_succ`, `mersenneFactorial_pos` | `Basic` | Faithful | Fixes missing `!` typo on LHS of line 84 |
| $M$-binomials & Eqs. `(3)`–`(4)` | 87–95 | $\binom{n}{k}_M = \frac{M_n!}{M_k! M_{n-k}!}$, Pascal & 3-term identities | `mersenneBinom`, `mersenneBinom_mul_factorial`, `mersenneBinom_succ_succ`, `mersenneBinom_three_term` | `Basic` | Faithful | Over $\mathbb{N}$ and any `Field`/`CharZero` |
| $M$-binomial power & $e_M^{xt}$ (Eq. `(5)`) | 96–103 | $(x +_M y)^n = \sum_{k=0}^n \binom{n}{k}_M x^k y^{n-k}$, $e_M^{xt} = \sum_{n=0}^\infty x^n \frac{t^n}{M_n!}$ | `mBinomPow`, `evalMBinom`, `mersenneExp`, `mersenneExp_mul_mersenneExp` | `Basic` | Faithful | Over any commutative semiring / $\mathbb{Q}$-algebra |
| Generating series & Eqs. `(6)`–`(7)` | 106–113 | $\frac{t}{e_M^t - 1} e_M^{Xt} = \sum B_{n,M}(X)\frac{t^n}{M_n!}$, $\frac{2}{e_M^t + 1} e_M^{Xt} = \sum E_{n,M}(X)\frac{t^n}{M_n!}$ | `mersenneBernoulli`, `mersenneEuler`, `mersenneBernoulliPoly`, `mersenneEulerPoly`, `mersenneBernoulliPolyGen_eq`, `mersenneEulerPolyGen_eq` | `Polynomials` | Faithful | Over any commutative $\mathbb{Q}$-algebra `R` |
| Proposition 2.1 & Eq. `(8)` | 114–131 | $x^n = \sum_{k=0}^n \binom{n}{k}_M \frac{1}{M_{k+1}} B_{n-k,M}(x)$, $\sum_{k=0}^n \binom{n}{k}_M \frac{1}{M_{k+1}} B_{n-k,M} = M_n!\delta_{n,0}$ | `monomial_eq_sum_mersenneBernoulliPoly`, `sum_mersenneBinom_div_mersenne_mul_mersenneBernoulli` | `Polynomials` | Faithful | Over any commutative $\mathbb{Q}$-algebra `R` |
| Theorem 2.2 | 133–151 | $B_{n,M}(x +_M y) = \sum_{k=0}^n \binom{n}{k}_M B_{k,M}(x) y^{n-k}$ and Euler counterpart | `evalMBinom_mersenneBernoulliPoly`, `evalMBinom_mersenneEulerPoly` | `Polynomials` | Faithful | Proved via $e_M^{xt} e_M^{yt}$ convolution |
| Theorem 2.3 & Eqs. `(9)`–`(10)` | 153–187 | $B_{n,M}(x +_M 1) - B_{n,M}(x) = M_n x^{n-1}$, $E_{n,M}(x +_M 1) + E_{n,M}(x) = 2x^n$, $B_{n,M}(1) = B_{n,M}$, $E_{n,M}(1) = -E_{n,M}$ | `mersenneBernoulliPoly_shift_one`, `mersenneEulerPoly_shift_one`, `mersenneBernoulliPoly_eval_one`, `mersenneEulerPoly_eval_one`, `mersenneEulerPoly_zero_eval_one_ne_neg` | `Polynomials` | Repaired | Eq. `(10)` requires $n \ge 1$ ($n=0$ fails: $1 \ne -1$); see `## Formalization Notes` |
| Corollary 2.4 & Eqs. `(11)`–`(15)` | 188–235 | Polynomial & number recurrences for $B_{n,M}(x), E_{n,M}(x), B_{n,M}, E_{n,M}$ | `mersenneBernoulliPoly_eq_sub_sum`, `mersenneEulerPoly_eq_sub_sum`, `mersenneBernoulli_eq_neg_div_sum`, `mersenneEuler_eq_neg_half_sum`, `mersenneBernoulli_eq_sum`, `mersenneEuler_eq_neg_sum`, `sum_mersenneBinom_mersenneEuler` | `Polynomials` | Faithful | Exact match |
| Theorem 2.5, degree $n$, & explicit values | 236–268 | $B_{n,M}(x) = \sum_{k=0}^n \binom{n}{k}_M B_{k,M} x^{n-k}$, $E_{n,M}(x) = \sum_{k=0}^n \binom{n}{k}_M E_{k,M} x^{n-k}$, monic of degree $n$, values $n = 0..3$ | `mersenneBernoulliPoly_eval`, `mersenneEulerPoly_eval`, `mersenneBernoulliPoly_monic`, `mersenneBernoulliPoly_natDegree`, `mersenneEulerPoly_monic`, `mersenneEulerPoly_natDegree`, `mersenneBernoulli_zero`..`three`, `mersenneEuler_zero`..`three` | `Polynomials` | Faithful | Exact rational values, monicity, and degree $n$ verified |
| Theorems 2.6, 2.7 & Corollary 2.8 | 270–320 | Mixed $B/E$ expansion formulas and convolution identity | `mersenneEulerPoly_pred_eq_sum`, `mersenneBernoulliPoly_eq_add_sum`, `mersenneBernoulliPoly_two_eval_one_ne_printed`, `sum_mersenneBinom_mersenneBernoulli_mersenneEuler` | `Polynomials` | Repaired | Thm. 2.7 line 296 drops $(x)$ on $E_{n-1,M}(x)$; see `## Formalization Notes` |
| $M$-derivative Eq. `(16)`, `i.`–`iii.`, & Prop. 2.9 | 321–361 | $\mathcal{D}^t(f)(t) = \frac{f(2t)-f(t)}{t}$, $\mathcal{D}^t(e_M^{xt}) = x e_M^{xt}$, $\mathcal{D}^x B_{n,M}(x) = M_n B_{n-1,M}(x)$, $\mathcal{D}^x E_{n,M}(x) = M_n E_{n-1,M}(x)$ | `mersenneDeriv`, `mersenneDerivSeries`, `mersenneDerivSeries_mersenneExp`, `pointwiseMersenneDeriv`, `pointwiseMersenneDeriv_eq_qDeriv`, `mersenneDeriv_mersenneBernoulliPolyOver`, `mersenneDeriv_mersenneEulerPolyOver`, `pointwiseMersenneDeriv_mersenneBernoulliPoly_of_ne_zero`, `pointwiseMersenneDeriv_mersenneEulerPoly_of_ne_zero` | `Calculus` | Repaired | Line 325 sets $\mathcal{D}^0(f)(0) = 0$, failing at $t=0, n=1$ for $t^n$ and at $x=0$ for Prop. 2.9 whenever $B_{n-1,M} \ne 0$ or $E_{n-1,M} \ne 0$ (e.g., $n=1,2,3,4$); see `## Formalization Notes` |
| Theorems 2.10 & 2.11 | 363–409 | $\sum_{k=0}^n \binom{n}{k}_M 2^k B_{k,M} B_{n-k,M} = -2(M_{n-1}B_{n,M} + 2^{n-2}M_n B_{n-1,M})$ and $\sum_{k=0}^n \binom{n}{k}_M 2^k E_{k,M} E_{n-k,M} = 2(2^n E_{n,M} + E_{n+1,M})$ | `sum_mersenneBinom_two_pow_mersenneBernoulli`, `sum_mersenneBinom_two_pow_mersenneEuler` | `Calculus` | Faithful | Proved via formal power-series $\mathcal{D}^t$ product identities (Eqs. `(17)`–`(18)`) |
| $M$-integral, Eqs. `(19)`–`(20)` & Prop. 2.12 | 410–465 | $\int_a^b \mathcal{D}_M F(x)\,d_M(x) = F(b)-F(a)$, integration by parts, $\int_0^1 B_{n,M}(x)\,d_M(x) = 0$, $\int_0^1 E_{n,M}(x)\,d_M(x) = \frac{-2E_{n+1,M}}{M_{n+1}}$ | `mersenneAntideriv`, `mersenneIntegral`, `mersenneIntegral_mersenneDeriv`, `mersenneIntegral_by_parts`, `mersenneIntegral_X_pow_zero_one`, `mersenneIntegral_mersenneBernoulliPoly_zero_one`, `mersenneIntegral_mersenneEulerPoly_zero_one` | `Calculus` | Faithful | Exact match for all $n \ge 1$ |
| Theorems 2.13 & 2.14 | 467–520 | Moment integrals $\int_0^1 x^n B_{m,M}(x)\,d_M(x)$ and $\int_0^1 x^n E_{m,M}(x)\,d_M(x)$ | `mersenneMomentWeight`, `mersenneIntegral_X_pow_mul_mersenneBernoulliPoly`, `mersenneIntegral_X_sq_mul_mersenneBernoulliPoly_one_ne_printed`, `mersenneIntegral_X_pow_mul_mersenneEulerPoly`, `mersenneIntegral_X_mul_mersenneEulerPoly_one_ne_printed` | `Moments` | Repaired | Repaired two exponent typos from the paper's own proofs; see `## Formalization Notes` |
| Theorems 2.15 & 2.16 | 521–555 | Closed-form recurrences $C_n = D_n = (-1)^n 2^{\frac{n(n-1)}{2}}$ | `mersenneRecSeqC`, `mersenneRecSeqC_eq`, `mersenneRecSeqD`, `mersenneRecSeqD_eq`, `sum_mersenneBinom_neg_one_pow_two_pow` | `Moments` | Faithful | Exact match |
| Mersenne-Pascal matrix & inverse | 558–572 | $\mathcal{M}_n(x)$ and $(\mathcal{M}_n(x))^{-1}$ | `mersennePascalMatrix`, `mersennePascalInvCoeff`, `mersennePascalInvMatrix`, `mersennePascalMatrix_inv` | `Matrices` | Faithful | Proved unconditionally via Theorem 2.16 orthogonality |
| Theorems 3.1 & 3.2 | 588–619 | $\mathcal{B}_n^{-1} = \mathcal{Q}_n$, $\mathcal{E}_n^{-1} = \frac{1}{2}(\mathcal{M}_n + I_n)$ | `mersenneBernoulliInvMatrix`, `mersenneBernoulliMatrixZero_inv`, `mersenneEulerMatrixZero_inv` | `Matrices` | Faithful | Exact match |
| Theorem 3.3 & Corollary 3.4 | 620–655 | $\mathcal{B}_n(x +_M y) = \mathcal{B}_n(x)\mathcal{M}_n(y)$, $\mathcal{E}_n(x +_M y) = \mathcal{E}_n(x)\mathcal{M}_n(y)$, and matrix inverses | `mersenneBernoulliMatrixMBinom_eq_mul`, `mersenneBernoulliMatrixMBinom_eq_mul'`, `mersenneEulerMatrixMBinom_eq_mul`, `mersenneEulerMatrixMBinom_eq_mul'`, `mersenneBernoulliMatrix_inv`, `mersenneEulerMatrix_inv` | `Matrices` | Faithful | Both $\mathcal{B}_n(x)\mathcal{M}_n(y)$ and $\mathcal{M}_n(y)\mathcal{B}_n(x)$ proved |
| Explicit $3 \times 3$ matrices | 656–683 | Explicit entries of $\mathcal{B}_3(x), \mathcal{B}_3(x)^{-1}, \mathcal{E}_3(x), \mathcal{E}_3(x)^{-1}$ | `mersenneBernoulliMatrix_three_entries`, `mersenneBernoulliMatrix_three_inv_entries`, `mersenneEulerMatrix_three_entries`, `mersenneEulerMatrix_three_inv_entries` | `Matrices` | Faithful | All 36 entries verified over any commutative $\mathbb{Q}$-algebra |
