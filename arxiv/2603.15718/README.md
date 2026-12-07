# Fibonacci Numbers Along Residue Classes and Convolutions (`arXiv:2603.15718v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete Lean 4 formalization of Helmut Prodinger, *"Fibonacci numbers along residue classes and convolutions"* (`arXiv:2603.15718v1`, `chebyshev-convolution.tex`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero additional axioms.

## Scope & Upfront Disclosure

- **Formalized version**: `arXiv:2603.15718v1` (2026-03-16), single compiled LaTeX source `chebyshev-convolution.tex` (lines 1–247, 0 figures).
- **Coverage**: Every mathematical definition, recurrence, derivative identity, generating function, proposition, theorem, special case, and remark in Sections 1 and 2 is formalized faithfully on canonical `Mathlib` (`Polynomial.Chebyshev.U`, `PowerSeries`, `Int.fib`, `Nat.fib`, `Real.goldenRatio`, `Real.goldenConj`) and `PaperLib` (`Polynomial.Chebyshev.signedConvolvedU`, `Polynomial.Chebyshev.convolvedU`, `Int.lucas`, `Nat.lucas`) carriers inside `namespace Papers.arxiv_2603_15718`.
- **Minor source formula repairs**: Two minor typographical slips in `arXiv:2603.15718v1` Section 2 (`L_d` written in place of `L_d / 2` as the evaluation point of `\overline{U}_n^{(s)}`, and an un-substituted summation index `j` without the support condition `s + 1 ≤ n` in the `h = 0` specialization) are repaired in the formal statements and documented collegially with compiling counterexamples under `## Formalization Notes` below.

## Formalization Notes

1. **Halved Lucas argument `L_d / 2` in `\overline{U}_n^{(s)}`** (`chebyshev-convolution.tex:189`, `198`, `204`, `212` in `arXiv:2603.15718v1`):
   - In Section 1 (`chebyshev-convolution.tex:126`), the signed convolved Chebyshev generating function is `(1 - 2 t x - \varepsilon t^2)^{-(s+1)} = \sum_{n \ge 0} \overline{U}_n^{(s)}(x) t^n`. Matching `1 - 2 z x - (-1)^{d-1} z^2` against the denominator `1 - z L_d + (-1)^d z^2` at `t = z` and `\varepsilon = (-1)^{d-1}` requires `2 x = L_d`, hence `x = L_d / 2`, whereas `chebyshev-convolution.tex:189`, `198`, `204`, `212` write `\overline{U}_n^{(s)}(L_d)` and `\overline{U}_{n-j}^{(s)}(L_d)`.
   - **Formalization & counterexample**: Formalized with `halfLd : R` (`2 * halfLd = (Int.lucas d : R)`) over arbitrary commutative rings and `(Int.lucas d : K) / 2` over fields of characteristic `≠ 2` in `Papers.arxiv_2603_15718.fib_residue_denom_pow_mul_chebyshev`, `fib_residue_denom_pow_inv_eq_chebyshev`, `fib_residue_convolution_factored`, `fib_residue_convolution_expanded`, `fib_residue_convolution_coeff`, and `fib_residue_convolution_coeff_zero_shift`. The counterexample `Papers.arxiv_2603_15718.unhalved_lucas_argument_counterexample` (`d = 1, s = 0, n = 1` over `ℚ`) verifies that `L_1 = 1` gives `Z^1` coefficient `\overline{U}_1^{(0)}(L_1 / 2) = 1` in `(1 - L_1 Z + (-1)^1 Z^2)^{-1}`, whereas evaluating at unhalved `L_1 = 1` gives `\overline{U}_1^{(0)}(1) = 2 ≠ 1`.

2. **Shift index `s + 1` and support condition `s + 1 ≤ n` in the `h = 0` specialization** (`chebyshev-convolution.tex:212` in `arXiv:2603.15718v1`):
   - Specializing the main theorem (`chebyshev-convolution.tex:202–205`) to `h = 0` gives `F_0 = 0`, so every summand `F_0^{s+1-j}` in the binomial sum vanishes except `j = s + 1` (where `0^0 = 1`), yielding `F_d^{s+1} Z^{s+1} \sum_{m \ge 0} \overline{U}_m^{(s)}(L_d / 2) Z^m = \sum_{n \ge s+1} Z^n F_d^{s+1} \overline{U}_{n-(s+1)}^{(s)}(L_d / 2)`, whereas `chebyshev-convolution.tex:212` leaves `j` un-substituted as `\sum_{n \ge 0} z^n F_d^{s+1} \overline{U}_{n-j}^{(s)}(L_d)` without the range condition `n ≥ s + 1`.
   - **Formalization & counterexample**: Formalized in `Papers.arxiv_2603_15718.fib_residue_convolution_zero_shift_factored`, `fib_residue_convolution_zero_shift`, and `fib_residue_convolution_coeff_zero_shift`. The counterexample `Papers.arxiv_2603_15718.zero_shift_index_counterexample` verifies over `ℚ` at `d = 1, h = 0` that no choice of `j : ℕ` makes `F_1^1 \overline{U}_{n-j}^{(0)}(L_1)` match all coefficients of `(\sum_{m \ge 0} F_m Z^m)^1`, and even with halved argument `L_1 / 2` at `s = 1`, every `j ≠ 2` fails at some `n ≥ j`.

## Module Structure

| Module | Source Coverage | Main Declarations |
| :--- | :--- | :--- |
| [`Papers.arxiv_2603_15718`](Papers/arxiv_2603_15718/) | Root re-export | Re-exports `ConvolvedChebyshev`, `FibonacciResidueSeries`, and `FibonacciResidueConvolution`. |
| [`ConvolvedChebyshev.lean`](Papers/arxiv_2603_15718/ConvolvedChebyshev.lean) | Section 1 (`chebyshev-convolution.tex`, lines 93–135) | `signedConvolvedChebyshevU` ($\overline{U}_n^{(s)}(x)$), `convolvedChebyshevU` ($U_n^{(s)}(x)$), recurrence, derivative, generating-function, and binomial recalls connecting to `Polynomial.Chebyshev.U` and `PaperLib.Analysis.OrthogonalPolynomials.ConvolvedChebyshev`. |
| [`FibonacciResidueSeries.lean`](Papers/arxiv_2603_15718/FibonacciResidueSeries.lean) | Section 2 (`chebyshev-convolution.tex`, lines 136–170, 215–219) | `binet_fib_real`, `binet_lucas_real`, `fib_two_mul_generating_mul`, `fib_residue_generating_mul`, `fib_residue_generating_eq_mul_inv`, `fib_residue_generating_eq_mul_powerSeriesInv`, `fib_residue_summable_norm_real`, `fib_residue_hasSum_real`, `lucas_residue_generating_mul`, `lucas_residue_hasSum_real`. |
| [`FibonacciResidueConvolution.lean`](Papers/arxiv_2603_15718/FibonacciResidueConvolution.lean) | Section 2 (`chebyshev-convolution.tex`, lines 171–219) | `fib_residue_denom_pow_mul_chebyshev`, `fib_residue_denom_pow_inv_eq_chebyshev`, `fib_residue_convolution_factored`, `fib_residue_convolution_expanded`, `fib_residue_convolution_coeff`, `fib_residue_convolution_zero_shift`, `fib_residue_convolution_coeff_zero_shift`, `lucas_residue_convolution_factored`, `lucas_residue_convolution_coeff`, `unhalved_lucas_argument_counterexample`, `zero_shift_index_counterexample`. |

## Source & Attribution

- **Title**: *Fibonacci numbers along residue classes and convolutions*
- **Author**: Helmut Prodinger
- **arXiv identifier**: `arXiv:2603.15718v1` (<https://arxiv.org/abs/2603.15718>)
- **Copyright**: Copyright (c) 2026 Helmut Prodinger
- **License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`, <https://creativecommons.org/licenses/by/4.0/>; full legal code at <https://creativecommons.org/licenses/by/4.0/legalcode>).
- **Adaptation & Warranty Notice**: This Lean 4 formalization is an AI-generated adaptation translating and proving the mathematical definitions and results of the original source paper in Lean 4. Pursuant to CC BY 4.0, the adapted work is provided as-is without warranties of any kind (see the CC BY 4.0 legal code), and no endorsement by the original author is implied.
