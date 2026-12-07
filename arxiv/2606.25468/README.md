# Formalization of arXiv:2606.25468 — *An inequality for Jacobi polynomials: a complement to Finite Increment Theorem*

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The notes below record the four statement discrepancies encountered while formalizing Geno Nikolov, *An inequality for Jacobi polynomials: a complement to Finite Increment Theorem* (`arXiv:2606.25468`, dated `2026-06-24`, compiled source `Complement-to-FIT-Jacobi.tex`, lines 1–501). None of the items invalidate the main results (Theorems A, B, 1.1, or Corollaries 1.1, 2.1); each is accompanied by a compiling Lean counterexample and its amended statement in [`Errata.lean`](Papers/arxiv_2606_25468/Errata.lean) (all inside `namespace Papers.arxiv_2606_25468`).

---

### 1. Sign omission in $\mathcal{L}'(x)$ (Section 2.1, line 240)

1. **Source location**: `Complement-to-FIT-Jacobi.tex`, Section 2.1, line 240.
2. **Note**: From $\mathcal{L}(x) = y'(1) - y'(x) - (1 - x)y''(x)$ in `\eqref{e2.1}`, line 240 differentiates to write $\mathcal{L}'(x) = (1 - x)y'''(x)$, omitting the minus sign:
   $$\frac{d}{dx}\bigl(y'(1) - y'(x) - (1 - x)y''(x)\bigr) = -y''(x) + y''(x) - (1 - x)y'''(x) = -(1 - x)y'''(x).$$
   For $n = 5$ and $x = 1/4 \in (0, \cos(2\pi/5))$, one has $(1 - 1/4)T_5'''(1/4) = -45 < 0$ whereas $\mathcal{L}'(1/4) = +45 > 0$. Because the zeros of $\mathcal{L}'$ on $(0, \cos(2\pi/n))$ remain the zeros of $y'''$, the critical-point argument for Theorem B is unaffected.
3. **Compiling Lean counterexample** (`Papers/arxiv_2606_25468/Errata.lean`):
   - `Papers.arxiv_2606_25468.erratum_line240_counterexample`
4. **Amended theorem** (`Papers/arxiv_2606_25468/Errata.lean`, `ChebyshevFIT.lean`):
   - `Papers.arxiv_2606_25468.erratum_line240_repaired`: proves `deriv (chebyshevFitResidual n) x = -(1 - x) * (T ℝ n).derivative.derivative.derivative.eval x` for all `n : ℕ` and `x : ℝ`.
   - `Papers.arxiv_2606_25468.erratum_line240_critical_iff`: proves `deriv (chebyshevFitResidual n) x = 0 ↔ (T ℝ n).derivative.derivative.derivative.eval x = 0` for `x ≠ 1`.

---

### 2. Omitted $n^2$ numerator factor in the critical-point lower bound (Section 2.1, line 282)

1. **Source location**: `Complement-to-FIT-Jacobi.tex`, Section 2.1, line 282.
2. **Note**: On line 282, the algebraic simplification
   $$n^2\left[1 - \frac{n^2 - 1 - (n^2 - 4)t}{n^2 - 1 - (n^2 + 2)t^2}\right] = \frac{t\bigl[n^2 - 4 - (n^2 + 2)t)\bigr]}{n^2 - 1 - (n^2 + 2)t^2}$$
   omits the prefactor $n^2$ in the numerator of the right-hand fraction (alongside an unmatched closing parenthesis after $t$). For instance, at $n = 5$ and $t = 1/4 \in (0, \cos(2\pi/5))$ the two sides differ by the factor $25$, and the equality also fails at an actual root $t \in (0, \cos(2\pi/7))$ of $T_7'''(t) = 0$. The restored numerator $n^2 t\bigl(n^2 - 4 - (n^2 + 2)t\bigr)$ remains strictly positive on $(0, \cos(2\pi/n))$.
3. **Compiling Lean counterexamples** (`Papers/arxiv_2606_25468/Errata.lean`):
   - `Papers.arxiv_2606_25468.erratum_line282_counterexample` ($n = 5, t = 1/4$).
   - `Papers.arxiv_2606_25468.erratum_line282_exists_crit_counterexample` (exists a genuine root $t \in (0, \cos(2\pi/7))$ of $T_7'''$ where the factor-$49$ mismatch occurs).
4. **Amended theorem** (`Papers/arxiv_2606_25468/Errata.lean`):
   - `Papers.arxiv_2606_25468.erratum_line282_repaired` and `Papers.arxiv_2606_25468.erratum_line282_repaired_pos`.

---

### 3. Extraneous nonnegativity claim $(1 - x)W_n'(x) \ge 0$ (Section 2.2, line 312)

1. **Source location**: `Complement-to-FIT-Jacobi.tex`, Section 2.2, display on lines 308–314 (specifically line 312).
2. **Note**: In the chain proving $W_n(1) - W_n(x) \ge (1 - x)W_n'(x)$ from $U_n$ and $U_{n - 1}$, line 312 appends `\ge 0` to $(1 - x)W_n'(x)$. However, $(1 - x)W_n'(x)$ changes sign on $[0, 1]$: for $n = 3$, $W_3(x) = 8x^3 + 4x^2 - 4x - 1$, so at $x = 0 \in [0, 1]$ one has $(1 - 0)W_3'(0) = -4 < 0$. Dropping the extraneous `\ge 0` leaves `\eqref{e2.9}` ($W_n(1) - W_n(x) \ge (1 - x)W_n'(x)$) intact for all $n \ge 0$ and $x \in [0, 1]$, with equality for $n \ge 2$ if and only if $x = 1$.
3. **Compiling Lean counterexamples** (`Papers/arxiv_2606_25468/Errata.lean`, `ChebyshevFIT.lean`):
   - `Papers.arxiv_2606_25468.erratum_line312_counterexample` (and `Papers.arxiv_2606_25468.W_three_deriv_zero_neg`).
4. **Amended theorem** (`Papers/arxiv_2606_25468/Errata.lean`, `ChebyshevFIT.lean`):
   - `Papers.arxiv_2606_25468.erratum_line312_repaired` (`W_eval_one_sub_eval_ge`) and `Papers.arxiv_2606_25468.erratum_line312_repaired_eq_iff` (`W_eval_one_sub_eval_eq_iff`).

---

### 4. Equality locus $\theta = \pi / 2$ vs. $\theta = 0$ in the proof of Corollary 1.1 (Section 2.3, line 432)

1. **Source location**: `Complement-to-FIT-Jacobi.tex`, Section 2.3, proof of Corollary `\label{c1.1}` (`\eqref{e2.10}`), line 432.
2. **Note**: Corollary `\label{c1.1}` (lines 173–182) correctly states that equality in
   $$2n + 1 - (n + 2)\,\frac{\sin n\theta}{\sin\theta} + (n - 1)\,\frac{\sin(n + 1)\theta}{\sin\theta} \ge 0, \qquad \theta \in \left[0, \frac{\pi}{2}\right],$$
   is attained only for $\theta = 0$ (corresponding to $x = \cos\theta = 1$, where $W_n(1) - W_n(x) - (1 - x)W_n'(x) = 0$ vanishes). In the proof on line 432, the equality locus is inadvertently written as $\theta = \pi / 2$ (corresponding to $x = 0$). In fact, at $\theta = \pi / 2$ the expression equals $4$ for $n = 2$ and is at least $4 > 0$ for every $n \ge 2$, while on $[0, \pi / 2]$ the continuous polynomial representation via $U_{n - 1}(\cos\theta)$ and $U_n(\cos\theta)$ vanishes if and only if $\theta = 0$.
3. **Compiling Lean counterexample** (`Papers/arxiv_2606_25468/Errata.lean`):
   - `Papers.arxiv_2606_25468.erratum_line432_counterexample`: verifies $\pi / 2 \in [0, \pi / 2]$, evaluates the expression at $n = 2, \theta = \pi / 2$ to $4$, and proves the uniform lower bound $4 \le \cdots$ at $\theta = \pi / 2$ for every $n \ge 2$.
4. **Amended theorems** (`Papers/arxiv_2606_25468/Errata.lean`, `JacobiFIT.lean`):
   - `Papers.arxiv_2606_25468.erratum_line432_repaired` / `trigFitPoly_nonneg` / `trigFitPoly_eq_zero_iff`: proves nonnegativity on $[0, \pi / 2]$ and equality iff $\theta = 0$ for the continuous polynomial form.
   - `Papers.arxiv_2606_25468.erratum_line432_repaired_trig` / `trigFitExpr_pos`: proves strict positivity of the literal trigonometric quotient on $(0, \pi / 2]$ for all $n \ge 2$.
   - `Papers.arxiv_2606_25468.tendsto_trigFitExpr_zero`: proves convergence to $0$ as $\theta \to 0^+$.

## Source & Attribution

- **Title**: *An inequality for Jacobi polynomials: a complement to Finite Increment Theorem*
- **Author(s)**: Geno Nikolov
- **Copyright**: Copyright © 2026 Geno Nikolov (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2606.25468 (`arXiv:2606.25468v1`); arXiv math.CA (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

- **Compiled source**: `Complement-to-FIT-Jacobi.tex` (lines 1–501)
- **Umbrella module**: [`Papers/arxiv_2606_25468.lean`](Papers/arxiv_2606_25468/) (`Papers.arxiv_2606_25468`)
- **Namespace**: All paper-specific declarations live inside `namespace Papers.arxiv_2606_25468`.
- **Scope and axioms**: Complete formalization of all stated theorems, lemmas, corollaries, and proofs in the compiled source, proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) — no additional axioms, no open conjectures, and no `sorry`s.

## Module Overview

| File | Role |
|:--- |:--- |
| [`ChebyshevFIT.lean`](Papers/arxiv_2606_25468/ChebyshevFIT.lean) | Section 2.1 proof of Theorem B (`\eqref{e1.3}`), Chebyshev-II reformulation (`\eqref{e1.5}`), Chebyshev-IV base case (`\eqref{e2.9}`), and Jacobi `(1/2, ±1/2)` base cases |
| [`ChebyshevRefinement.lean`](Papers/arxiv_2606_25468/ChebyshevRefinement.lean) | Section 1 Theorem A (`\eqref{e1.1}`–`\eqref{e1.2}`), optimality of `a(n)`, low-degree identities `n = 1, 2, 3`, and the Robertson (`a = 0`) and Askey–Gasper (`a = 1 / 2`) inequalities |
| [`Errata.lean`](Papers/arxiv_2606_25468/Errata.lean) | Compiling counterexamples and amended theorems for compiled-TeX discrepancies on lines 240, 282, 312, and 432, plus `W_fitResidual_eq_U_comb` |
| [`JacobiFIT.lean`](Papers/arxiv_2606_25468/JacobiFIT.lean) | Theorem 1.1, Corollary 1.1, Corollary 2.1, Remark 1 `(n = 3, α = 2, β = 3)` witness, `(0, 10)` necessity counterexample, and `(5, 1/2, 1/2)` equality witness |
| [`../arxiv-2606.25468.lean`](Papers/arxiv_2606_25468/) | Public umbrella module re-exporting all four paper modules |

The reusable Jacobi connection formulas (Lemma 2.1), iterated derivative shifts, `k`-fold Rodrigues integration by parts, and quadratic transformations are proved in [`PaperLib/Analysis/OrthogonalPolynomials/JacobiConnection.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Analysis/OrthogonalPolynomials/JacobiConnection.lean).

## Source-to-Lean Correspondence

| Compiled Source Item (`Complement-to-FIT-Jacobi.tex`) | Lean Module(s) | Key Declarations (in `Papers.arxiv_2606_25468` unless noted) |
|:--- |:--- |:--- |
| Sec. 1, Theorem A (`\eqref{e1.1}`–`\eqref{e1.2}`), Robertson & Askey–Gasper, `n = 1, 2, 3` | `ChebyshevRefinement.lean` | `chebyshevRefinementConst`, `chebyshevRefinementResidual_ge`, `chebyshevRefinementResidual_eq_zero_iff_even`, `chebyshevRefinementResidual_eq_zero_iff_odd`, `chebyshevRefinementConst_optimal`, `robertson_chebyshev_ineq`, `askey_gasper_chebyshev_ineq`, `chebyshevRefinementResidual_one`, `chebyshevRefinementResidual_two`, `chebyshevRefinementResidual_three` |
| Sec. 1 & Sec. 2.1, Theorem B (`\eqref{e1.3}`), `\eqref{e2.1}`–`\eqref{e2.5}`, `\eqref{e1.5}` | `ChebyshevFIT.lean`, `Errata.lean` | `chebyshevFitResidual`, `T_deriv_one_sub_deriv_ge`, `T_deriv_one_sub_deriv_eq_iff`, `deriv_eval_T_one_sub_ge`, `U_eval_one_sub_eval_ge`, `U_eval_one_sub_eval_eq_iff` |
| Sec. 2.2, `(1/2, -1/2)` & `(1/2, 1/2)` base cases (`\eqref{e2.9}`) | `ChebyshevFIT.lean` | `W_eval_one_sub_eval_ge`, `W_eval_one_sub_eval_eq_iff`, `jacobiPoly_half_half_fit_ge`, `jacobiPoly_half_neg_half_fit_ge` |
| Sec. 2.2, Lemma 2.1, Askey (7.33)–(7.34) | `JacobiConnection.lean` | `Polynomial.jacobiAlphaConnCoeff`, `Polynomial.jacobiAlphaConnCoeff_pos`, `Polynomial.jacobiPoly_eq_sum_jacobiAlphaConnCoeff`, `Polynomial.jacobiSymmConnCoeff`, `Polynomial.jacobiSymmConnCoeff_pos`, `Polynomial.jacobiSymmConnCoeff_nonneg`, `Polynomial.jacobiPoly_eq_sum_jacobiSymmConnCoeff` |
| Sec. 1 & Sec. 2.2, Theorem 1.1 (`\label{t1.1}`, `\eqref{e1.6}`) | `JacobiFIT.lean` | `jacobiFitResidual`, `jacobiPoly_fit_ge_of_neg_half`, `jacobiPoly_fit_ge_of_ge`, `jacobiPoly_fit_ge`, `deriv_eval_jacobiPoly_fit_ge`, `jacobiPoly_fit_lt`, `jacobiPoly_fit_eq_iff` |
| Sec. 1 & Sec. 2.3, Corollary 1.1 (`\label{c1.1}`, `\eqref{e2.10}`) | `JacobiFIT.lean`, `Errata.lean` | `trigFitPoly_nonneg`, `trigFitPoly_eq_zero_iff`, `trigFitExpr_pos`, `tendsto_trigFitExpr_zero`, `trigFitExpr_one_eq_zero`, `W_fitResidual_eq_U_comb` |
| Sec. 2.3, Corollary 2.1 | `JacobiFIT.lean` | `U_one_sub_comb_ge`, `U_one_sub_comb_eq_iff` |
| Sec. 2.3, Remark 1 & parameter sharpness | `JacobiFIT.lean` | `jacobiPoly_three_two_three_fit_ge`, `jacobiPoly_three_two_three_fit_eq_iff`, `jacobiPoly_three_zero_ten_fit_neg`, `jacobiPoly_five_half_half_fit_zero` |
