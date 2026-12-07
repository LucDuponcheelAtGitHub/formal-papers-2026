# Analytic summation of series involving higher-order derivatives of Chebyshev polynomials of the second kind and their applications to convolved linear recurrent sequences (`arXiv:2605.03200`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The notes below record five statement discrepancies identified in the compiled source
`main.tex` (`arXiv:2605.03200`). Each entry gives the exact source
location, a compiling Lean counterexample in `Papers/arxiv_2605_03200/ErrataCounterexamples.lean`
on canonical carriers satisfying all standing assumptions of the paper, and the amended statement
proved in the main formalization modules.

### 1. Small-Index Formulas for Convolved `k`-Sections `Φ_{3,k}^{(s)}` and `Φ_{4,k}^{(s)}`

- **Source location**: `main.tex`, lines 142–143 (`arXiv:2605.03200`).
- **Note**: The displayed formulas read
  $$\Phi_{3,k}^{(s)} = \frac{1}{2}(s + 1)(s + 2) L_k^2 + (s + 1)(-1)^k, \qquad \Phi_{4,k}^{(s)} = \frac{1}{2}(s + 1)(s + 2)(s + 3) L_k^3 - (s + 1)(s + 2)(-1)^k L_k.$$
  The first formula has the opposite sign on the second term (`+` instead of `-`), and the second
  formula has leading factor `1 / 2` instead of `1 / 6`.
- **Counterexample**: At `k = 1, s = 0` (where `L_1 = 1`, `Φ_{3,1}^{(0)} = F_3 / F_1 = 2`, and
  `Φ_{4,1}^{(0)} = F_4 / F_1 = 3`), the printed formulas evaluate to `0` and `5`, respectively.
  Formalized on canonical `Nat.lucas` in `counterexample_convolvedFibSection_three_printed` and
  `counterexample_convolvedFibSection_four_printed`
  (`Papers/arxiv_2605_03200/ErrataCounterexamples.lean`).
- **Amended statements**: Proved for all `k ≥ 1` and `s : ℕ` on `Nat.lucas` in
  `convolvedFibSection_three` and `convolvedFibSection_four`
  (`Papers/arxiv_2605_03200/ConvolvedSequences.lean`):
  $$\Phi_{3,k}^{(s)} = \frac{1}{2}(s + 1)(s + 2) L_k^2 - (s + 1)(-1)^k, \qquad \Phi_{4,k}^{(s)} = \frac{1}{6}(s + 1)(s + 2)(s + 3) L_k^3 - (s + 1)(s + 2)(-1)^k L_k.$$

### 2. Sign of Denominator Inside the Square Root in Equation (11)

- **Source location**: `main.tex`, line 281 (Theorem 3.3, `arXiv:2605.03200`).
- **Note**: Equation (11) prints the argument of `U_{N-1}` as $z \sqrt{\frac{z}{1 - z}}$
  rather than $z \sqrt{\frac{z}{z - 1}}$, although the accompanying proof (`main.tex:299, 302`)
  and the Gegenbauer restatement in the conclusion (`main.tex:542`) both use $z \sqrt{\frac{z}{z - 1}}$.
- **Counterexample**: At `N = 2` and `z = 2` (which satisfies `1 ≤ N` and `|z| = 2 > 1`), the
  series equals `16`, whereas the printed right-hand side evaluates to `±16 i` under either branch
  of `√(-2)`. Formalized branch-independently in `counterexample_outer_series_printed_any_branch`
  and for the principal complex power in `counterexample_outer_series_printed_cpow`
  (`Papers/arxiv_2605_03200/ErrataCounterexamples.lean`).
- **Formalized statement**: Proved for all `N ≥ 1` and `‖z‖ > 1` with radicand `z / (z - 1)` in
  `hasSum_inv_pow_mul_chebyshevUDerivScaled_eq_chebyshevU` and
  `tsum_inv_pow_mul_chebyshevUDerivScaled_eq_chebyshevU` (`Papers/arxiv_2605_03200/MainSeries.lean`).

### 3. Principal-Branch Sign in the Convolved Fibonacci Series at `z = i / 2`

- **Source location**: `main.tex`, line 353 (Corollary 3.4,
  `arXiv:2605.03200`).
- **Note**: Substituting `z = i / 2` into equation (10) produces argument
  `(i / 2) / √(1 - i / 2)`, which lies in the second quadrant (`Re < 0, Im > 0`) under the
  principal complex square root, whereas collapsing `i / 2` inside the principal square root to
  `√(-(2 + i) / 10)` yields its negative in the fourth quadrant (`Re > 0, Im < 0`). Since
  `U_{N-1}(-x) = (-1)^{N-1} U_{N-1}(x)`, interpreting both fractional powers as principal branches
  negates the right-hand side for every even `N`.
- **Counterexample**: At `N = 2`, the series sums to `(4 / 25)(3 + 4 i)` (matching `main.tex:362`),
  while the printed right-hand side under principal `Complex.cpow` equals `-(4 / 25)(3 + 4 i)`.
  Formalized in `counterexample_convolvedFib_half_I_principal_branch`
  (`Papers/arxiv_2605_03200/ErrataCounterexamples.lean`).
- **Amended statements**: Proved for all `N ≥ 1` in `hasSum_convolvedFib_half_I` (with negated
  principal square root), `hasSum_convolvedFib_half_I_pos_branch` (with prefactor `i^{N-1}`), and
  branch-independently in `hasSum_convolvedFib_half_I_of_sq` for any square root `w` of `1 - i / 2`
  (`Papers/arxiv_2605_03200/Applications.lean`).

### 4. Phase Exponent Sign in the Analytic Continuation at `t = π / 2`

- **Source location**: `main.tex`, line 427 (`arXiv:2605.03200`).
- **Note**: Multiplying the phase `exp(i (N + 1) π / 8)` from line 423 by
  `(-i)^{N - 1} = exp(-i (N - 1) π / 2)` yields `exp(i (5 - 3 N) π / 8)`, whereas line 427 prints
  `exp(i (3 N - 5) π / 8)` with the opposite sign in the exponent.
- **Counterexample**: At `N = 1`, the analytic continuation and radial Abel limit of
  `∑ w^σ P_1^{(σ)}` at `w = i` equal `1 / (1 - i) = 1 / 2 + i / 2` (matching `main.tex:433`),
  whereas the printed right-hand side evaluates to `1 / 2 - i / 2`. Formalized directly on
  `convolvedPell σ 1` in `counterexample_convolvedPell_analyticCont_I_printed` and
  `not_tendsto_convolvedPell_abel_I_one_printed`
  (`Papers/arxiv_2605_03200/ErrataCounterexamples.lean`).
- **Amended statements**: Proved for all `N ≥ 1` with phase exponent `(5 - 3 N) π / 8` in
  `convolvedPell_analyticCont_I`, `convolvedPell_analyticCont_I_eq`, and
  `tendsto_convolvedPell_abel_I` (`Papers/arxiv_2605_03200/BoundarySpecializations.lean`).

### 5. Omitted Alternating Factor `(-1)^σ` and Gamma Poles in Equation (15)

- **Source location**: `main.tex`, lines 525–527 (Eq. (15),
  `arXiv:2605.03200`).
- **Note**: When generalizing equation (14) to complex `z` via the Gamma function, the
  alternating factor `(-1)^σ` was omitted from the left-hand side of equation (15), which prints
  `∑_{σ=0}^∞ Γ(z + 2σ + 1) / Γ(2 + 2σ) = Γ(z) 2^{-z/2} sin(zπ / 4)`. Without `(-1)^σ`, the
  series sums to `-Γ(z) 2^{-z - 1}` for `Re(z) < 0` (`z ∉ ℤ_{≤ 0}`), which does not match the
  right-hand side. Furthermore, line 525 states `(including the poles of the corresponding Gamma
  functions)`, whereas `Γ(z)` has poles at `z ∈ ℤ_{≤ 0}` (and `Γ(z + 2σ + 1)` has poles for
  `z ∈ ℤ_{< 0}` at small `σ`); at `z = 0`, the right-hand side has a removable singularity with
  limit `π / 4` matching `∑_{σ=0}^∞ (-1)^σ / (2σ + 1)`.
- **Counterexample**: At `z = -1 / 2` (which satisfies both `|z| < 1` and `Re(z) < 0`, so the
  series is absolutely convergent), the non-alternating sum equals `-Γ(-1 / 2) 2^{-1/2} = √(2π)`,
  whereas the printed right-hand side equals `Γ(-1 / 2) 2^{1/4} sin(-π / 8) ≠ √(2π)`. Formalized
  in `counterexample_gamma_series_non_alternating`
  (`Papers/arxiv_2605_03200/ErrataCounterexamples.lean`).
- **Amended statements**: With the alternating factor `(-1)^σ` restored and `z ∈ ℤ_{≤ 0}` excluded,
  proved as an exact absolutely convergent sum (`HasSum`) for `Re(z) < 0, z ∉ ℤ_{≤ 0}`
  (`hasSum_gamma_alternating`), as a conditionally convergent series of partial sums for
  `Re(z) < 1, z ∉ ℤ_{≤ 0}` (`tendsto_sum_gamma_alternating`), and via its unit-disc generating
  function, radial Abel limit, analytic continuation on `ℂ \ ℤ_{≤ 0}`, and removable singularity
  at `z = 0` (`hasSum_gamma_div_mul_pow`, `tendsto_gamma_alternating_abel`,
  `eqOn_of_analytic_eq_gamma_alternating`, `tendsto_gamma_alternating_rhs_zero` in
  `Papers/arxiv_2605_03200/GammaAndGegenbauer.lean`).

## Source & Attribution

- **Title**: *Analytic summation of series involving higher-order derivatives of Chebyshev polynomials of the second kind and their applications to convolved linear recurrent sequences*
- **Author(s)**: Dmitriy Dmitrishin, Daniel Gray, Vitaly Khamitov, Alexander Stokolos
- **Copyright**: Copyright © 2026 Dmitriy Dmitrishin, Daniel Gray, Vitaly Khamitov, Alexander Stokolos (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2605.03200 (`arXiv:2605.03200v3`); arXiv math.CV (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every theorem, lemma, corollary, explicit identity, table entry, and conclusion formula in the
compiled source `main.tex` (`arXiv:2605.03200`) is formalized and
proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero
`sorry`s and zero external axioms. Five minor statement discrepancies in the source preprint are
repaired in the main theorem modules and accompanied by compiling counterexamples in
`Papers/arxiv_2605_03200/ErrataCounterexamples.lean`; see `## Formalization Notes` for
full details.

All formalizations are stated directly on canonical shared carriers:

- `Polynomial.Chebyshev.U` and `Polynomial.Chebyshev.T` (`Mathlib.RingTheory.Polynomial.Chebyshev`)
- `Polynomial.gegenbauerPoly` (`PaperLib.Analysis.OrthogonalPolynomials.GegenbauerClassical`)
- `Nat.fib` (`Mathlib.Data.Nat.Fib.Basic`) and `Nat.lucas` (`PaperLib.Data.Nat.Zeckendorf`)
- `LinearRecurrence.lucasU` and `LinearRecurrence.lucasV` (`PaperLib.Algebra.LinearRecurrence.Lucas`)
- `PowerSeries` (`Mathlib.RingTheory.PowerSeries.Basic`)
- `Complex.Gamma` (`Mathlib.Analysis.SpecialFunctions.Gamma.Basic`)
- `AnalyticOnNhd` (`Mathlib.Analysis.Analytic.Basic`)

Every declaration in `Papers/arxiv_2605_03200/` lives strictly inside
`namespace Papers.arxiv_2605_03200`.

## Section-to-Module Mapping

| Source section (`main.tex`) | Formalized content | Lean module |
|:--- |:--- |:--- |
| Section 1 (Eq. (1), derivative formula) & Section 3 (Eq. (6)) | Core definitions on `Nat.fib`, `Nat.lucas`, and `LinearRecurrence.lucasU` / `lucasV`, `U_N` binomial expansion, `s`-th derivative, scaled expansion `A_{N,s,j}` | `Papers/arxiv_2605_03200/Defs.lean` |
| Section 2 (Eqs. (2)–(5), Lemma 2.1) & Section 3.2 (Lemma 3.8) | Formal power series generating functions, convolved Fibonacci/Pell/`k`-section representations, small-`N` closed forms, Laurent expansion, shifted Vandermonde, boundary values at `z = ±1` | `Papers/arxiv_2605_03200/ConvolvedSequences.lean` |
| Section 3 (Lemmas 3.1–3.2, Theorem 3.3, Eqs. (7)–(13), Corollary 3.7, Tables 1–2) | Binomial series, inner/outer rational expansions, Chebyshev closed-form sums (`|z| < 1` and `|z| > 1`), analytic continuation uniqueness on `ℂ \ {1}`, unit-circle formulas | `Papers/arxiv_2605_03200/MainSeries.lean` |
| Section 3.2 (Eq. (15)) & Section 4 (`main.tex:535, 574`) | Repaired alternating complex Gamma series (generating function, Abel limit, absolute and conditional convergence, analytic continuation, removable singularity at `z = 0`), Gegenbauer bridge, Chebyshev composition identity | `Papers/arxiv_2605_03200/GammaAndGegenbauer.lean` |
| Section 3.2 (`t = π/3, π/2, π`, Eq. (14), examples) | Unit-circle specializations at `t = π / 3` (`P_N`), `t = π / 2` (convolved Pell generating series, analytic continuation, and radial Abel limit), and `t = π` (Eq. (14) and mod-4 piecewise sine formula), explicit `N = 1..4` polynomial radial Abel limits, and Euler power sums | `Papers/arxiv_2605_03200/BoundarySpecializations.lean` |
| Section 3.2 (Corollaries 3.4–3.6, examples) & Section 4 (`main.tex:538–568`) | Convolved Fibonacci and `k`-section series, `z₀ = (1 + i√15)/8` formula, Gegenbauer upper-index series (`F_N`, `P_N` via analytic continuation and radial Abel limit at `e^{iπ/3}`, `1/2`, natural numbers, Jacobsthal numbers) | `Papers/arxiv_2605_03200/Applications.lean` |
| Statement discrepancies (`main.tex:142–143, 281, 353, 427, 527`) | Compiling counterexamples on canonical carriers | `Papers/arxiv_2605_03200/ErrataCounterexamples.lean` |
