# Formalization of *On the analytic continuation of the Riemann zeta function* (`arXiv:2605.28610`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete, `sorry`-free Lean 4 formalization of Paolo Valtancoli, *On the analytic continuation of
the Riemann zeta function* (`arXiv:2605.28610v1`, 2026-05-27), compiled from
`Riemann.tex` and verified entirely under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`) with zero custom axioms and zero external
megatheorems.

## Scope

- **Namespace**: All declarations live strictly inside `namespace Papers.arxiv_2605_28610` and
  are re-exported via [`Papers/arxiv_2605_28610.lean`](Papers/arxiv_2605_28610/).
- **Canonical carriers**: Built directly on Mathlib's `riemannZeta`, `Complex.Gamma`, `bernoulli`,
  `bernoulliFun`, `ascPochhammer`, `Int.fract`, `MeasureTheory.integral`, and
  `intervalIntegral.integral`.
- **Coverage**: Every formalizable mathematical identity and derivation across Sections 2–10 of
  `Riemann.tex` (`p = 1` through `p = 12`, together with the general order-`p` master theorem for
  all `p ≥ 1`, its automatic odd-to-even extension, term-by-term differentiation for `\zeta'(0)`,
  and evaluations at `s = 1`, `s = 2`, `s = 0`, and negative integers `s = -1, \dots, -10`). Two
  minor statement discrepancies in `Riemann.tex` are documented with compiling disproofs and
  amended statements in `## Formalization Notes` and [`Errata.lean`](Papers/arxiv_2605_28610/Errata.lean).

## Module Structure

| Module | Contents |
|:--- |:--- |
| [`Defs.lean`](Papers/arxiv_2605_28610/Defs.lean) | Heaviside step function, step power sum `stepPowerSum`, Faulhaber power sums `faulhaberSum`, Bernoulli subtraction polynomials `bernoulliSubPoly`, `1`-periodic Bernoulli remainders `periodicBernoulliRemainder`, rational continuation polynomials `zetaRationalPoly`, series coefficients `zetaSeriesCoeff`, Gamma-Pochhammer ratios `gammaPochhammerRatio`, iterated Bernoulli antiderivatives `iteratedBernoulliAntideriv`, and explicit values `B_6, B_8, B_{10}`. |
| [`IntegralContinuation.lean`](Papers/arxiv_2605_28610/IntegralContinuation.lean) | Section 2 step-function integral identities (`riemannZeta_eq_tsum_integral_step`, eqs. `(2.2)`–`(2.4)` on `Re s > 1`), explicit evaluation of `\int_1^\infty f_p(x)/x^{s+p}\,dx`, interval-sum decomposition of the periodic remainder, holomorphicity on `Re s > -(p-1)`, and the general analytic continuation `riemannZeta_eq_integral_continuation`. |
| [`SeriesIdentity.lean`](Papers/arxiv_2605_28610/SeriesIdentity.lean) | Repeated integration by parts on `[0, 1]` (`ibp_iteratedBernoulli_step`, `ibp_finite_tsum_eq`), uniform majorant and remainder decay, general order-`p` master series identity (`riemannZeta_master_series_identity`), odd-to-even automatic extension (`riemannZeta_master_series_identity_odd_ext`), term-by-term complex differentiation (`hasSum_deriv_zetaSeries`, `deriv_riemannZeta_zero_series`), and vanishing of the series at non-positive integers (`riemannZeta_neg_nat_of_master_series`). |
| [`LowOrders.lean`](Papers/arxiv_2605_28610/LowOrders.lean) | Sections 3, 4, 5 (`p = 1, 2, 3, 4`) and Section 10: explicit `f_1, f_2, f_3`, `P_1, P_2`, integral representations (eqs. `(3.3)`–`(3.6)`, `(4.4)`–`(4.5)`), series identities (eqs. `(3.7)`, `(4.6)`, `(5.4)`), residue `1` at `s = 1` deduced from eq. `(3.7)`, eq. `(3.8)` / `(10.1)` `\sum_{k=2}^\infty (\zeta(k) - 1) = 1` and `\zeta(k) - 1 \to 0`, `\zeta(0) = -1/2`, `\zeta(-2) = 0`, and `\zeta'(0)` series (eq. `(4.8)` and repaired eq. `(5.5)`). |
| [`HigherOrders.lean`](Papers/arxiv_2605_28610/HigherOrders.lean) | Sections 6, 7, 8, 9 (`p = 5..12`): step-function integral identities (eqs. `(6.1)`, `(7.1)`, `(8.1)`, `(9.1)` on `Re s > 1`), Faulhaber sums `P_4, P_6, P_8, P_{10}`, subtraction polynomials `f_5, f_7, f_9, f_{11}`, factored series identities (eqs. `(6.4)`, `(7.4)`, `(8.4)`, `(9.4)` on `Re s > -5, -7, -9, -11`), eq. `(6.5)` for `\zeta(2)`, trivial zeros `s = -2, -4, -6, -8, -10`, and odd negative-integer values `s = -1, -3, -5, -7, -9` proved directly from the master series. |
| [`Errata.lean`](Papers/arxiv_2605_28610/Errata.lean) | Compiling counterexamples disproving convergence of the unsubtracted step-function integral-sums for `Re s ≤ 1`, divergence of the first integral in eq. `(3.3)` for `Re s ≤ 1`, and the literal eq. `(5.5)` display omitting the factor `1/12`. |

## Source Correspondence

| Source Reference (`Riemann.tex`) | Lean Declaration(s) (`Papers.arxiv_2605_28610`) | Notes |
|:--- |:--- |:--- |
| Sec. 2, eqs. `(2.2)`–`(2.4)` | `riemannZeta_eq_tsum_integral_step`, `riemannZeta_eq_integral_continuation` | Unsubtracted form holds for `Re s > 1` (see `## Formalization Notes`); subtracted continuation holds for `Re s > -(p - 1)`, `s ≠ 1`. |
| Sec. 3, eq. `(3.2)` | `bernoulliSubPoly_one`, `periodicBernoulliRemainder_one`, `stepPowerSum_one_sub_self` | `f_1(x) = x`, remainder `-\{x\}`. |
| Sec. 3, eqs. `(3.3)`–`(3.6)` | `mul_integral_Ioi_self_div_cpow_add_one`, `riemannZeta_eq_sub_fract_integral_of_one_lt_re`, `s_mul_integral_fract_eq_tsum`, `riemannZeta_eq_case_one_integral`, `tsum_integral_case_one_ibp` | Eq. `(3.3)` holds on `Re s > 1` (see `## Formalization Notes`); eqs. `(3.4)`–`(3.6)` hold on `Re s > 0` (`s ≠ 1` in `(3.5)`). |
| Sec. 3, eq. `(3.7)` & residue | `summable_case_one_series`, `riemannZeta_case_one_series`, `tendsto_sub_one_mul_riemannZeta_from_case_one` | Residue `1` at `s = 1` deduced directly from eq. `(3.7)`. |
| Sec. 3, eq. `(3.8)` & Sec. 10, eq. `(10.1)` | `summable_riemannZeta_add_two_sub_one`, `tsum_riemannZeta_add_two_sub_one`, `tendsto_riemannZeta_add_two_sub_one_zero` | Specializes eq. `(3.7)` at `s = 2` and verifies `\zeta(k) - 1 \to 0`. |
| Sec. 4, eqs. `(4.2)`–`(4.8)` | `faulhaberSum_one`, `bernoulliSubPoly_two`, `stepPowerSum_two_sub_periodic`, `riemannZeta_eq_case_two_integral`, `riemannZeta_eq_case_two_ibp`, `riemannZeta_case_two_series`, `riemannZeta_zero_from_case_two`, `deriv_riemannZeta_zero_case_two` | Exact `p = 2` derivation on `Re s > -1`, `s ≠ 1`, including `\zeta(0) = -1/2` and `\zeta'(0)`. |
| Sec. 5, eqs. `(5.2)`–`(5.5)` | `faulhaberSum_two`, `bernoulliSubPoly_three`, `riemannZeta_case_three_four_series`, `riemannZeta_neg_two_from_case_four`, `riemannZeta_zero_from_case_four`, `deriv_riemannZeta_zero_case_four` | Extended via `p = 4` to `Re s > -3`, `s ≠ 1`; `\zeta'(0)` restores missing factor `1/12` (see `## Formalization Notes`). |
| Sec. 6, eqs. `(6.1)`–`(6.5)` | `riemannZeta_step_integral_five`, `faulhaberSum_four`, `bernoulliSubPoly_five`, `riemannZeta_case_five_six_series`, `riemannZeta_two_case_five_series`, `riemannZeta_trivial_zeros_case_six` | Extended via `p = 6` to `Re s > -5`, `s ≠ 1`; eq. `(6.5)` for `\zeta(2)` and trivial zeros `-2, -4`. |
| Sec. 7, eqs. `(7.1)`–`(7.4)` | `riemannZeta_step_integral_seven`, `faulhaberSum_six`, `bernoulliSubPoly_seven`, `riemannZeta_case_seven_eight_series`, `riemannZeta_trivial_zeros_case_eight` | Extended via `p = 8` to `Re s > -7`, `s ≠ 1`; trivial zeros `-2, -4, -6`. |
| Sec. 8, eqs. `(8.1)`–`(8.4)` | `riemannZeta_step_integral_nine`, `faulhaberSum_eight`, `bernoulliSubPoly_nine`, `riemannZeta_case_nine_ten_series`, `riemannZeta_trivial_zeros_case_ten` | Extended via `p = 10` to `Re s > -9`, `s ≠ 1`; trivial zeros `-2, -4, -6, -8`. |
| Sec. 9, eqs. `(9.1)`–`(9.4)` | `riemannZeta_step_integral_eleven`, `faulhaberSum_ten`, `bernoulliSubPoly_eleven`, `riemannZeta_case_eleven_twelve_series`, `riemannZeta_trivial_zeros_case_twelve`, `riemannZeta_neg_odd_values_case_twelve` | Extended via `p = 12` to `Re s > -11`, `s ≠ 1`; trivial zeros `-2, \dots, -10` and negative odd values `-1, -3, -5, -7, -9`. |

## Formalization Notes

These notes record two statement discrepancies encountered while formalizing Paolo Valtancoli,
*On the analytic continuation of the Riemann zeta function* (`arXiv:2605.28610`, 2026-05-27,
compiled source `Riemann.tex`). Both discrepancies are mild and
local: every main series identity for `\zeta(s)` (`p = 1` through `p = 12`, and all `p ≥ 1`)
holds as stated on its claimed half-plane `Re s > -(p - 1)` (`s ≠ 1`). Compiling disproofs of the
literal unadjusted statements live in [`Errata.lean`](Papers/arxiv_2605_28610/Errata.lean).

### 1. Domain of Convergence of the Unsubtracted Step-Function Integral-Sums and Eq. `(3.3)`

- **Source location**: `Riemann.tex`, eqs. `(2.2)` (line 102), `(2.3)` (line 111), `(2.4)`
  (line 120), `(3.1)` (line 132), `(3.3)` (line 144), `(4.1)` (line 192), `(5.1)` (line 254),
  `(6.1)` (line 297), `(7.1)` (line 340), `(8.1)` (line 374), and `(9.1)` (line 409).
- **Note**: The paper writes the unsubtracted step-function integral-sum
  `\frac{s(s+1)\cdots(s+p-1)}{(p-1)!} \sum_{n=1}^\infty \int_1^\infty \frac{(x-n)^{p-1}\Theta(x-n)}{x^{s+p}}\,dx`
  with the side condition `Re s > -(p - 1)`, and splits the `p = 1` case in eq. `(3.3)` as
  `s \int_1^\infty \frac{x}{x^{s+1}}\,dx - s \int_1^\infty \frac{\{x\}}{x^{s+1}}\,dx` with the side
  condition `Re s > 0`. However:
  1. For `0 < Re s ≤ 1`, each individual integral converges to
     `\frac{(p-1)!}{(s)_p} n^{-s}`, so the infinite sum over `n ≥ 1` diverges (it reduces termwise
     to the divergent Dirichlet series `\sum_{n=1}^\infty n^{-s}`).
  2. For `Re s ≤ 0` (including points in `-(p - 1) < Re s ≤ 0` when `p ≥ 2`), even each individual
     improper integral `\int_1^\infty \frac{(x-n)^{p-1}\Theta(x-n)}{x^{s+p}}\,dx` diverges, since
     the integrand decays only like `x^{-1 - Re s}` as `x → ∞`.
  3. Similarly, in eq. `(3.3)`, the first integral `\int_1^\infty \frac{x}{x^{s+1}}\,dx` has
     integrand norm `x^{-Re s}`, which is integrable on `(1, ∞)` only for `Re s > 1`.
- **Compiling disproofs** (`Errata.lean`):
  - `not_summable_integral_step_of_re_le_one` (and concrete witness
    `not_summable_integral_step_at_half` at `s = 1 / 2`): for every `p ≥ 1` and every `s` with
    `0 < Re s ≤ 1`, the termwise sequence of integrals is not summable.
  - `not_integrableOn_step_term_of_re_le_zero` (and concrete witness
    `not_integrableOn_step_term_at_neg_half` at `s = -1 / 2` for `p ≥ 2`): for every `p ≥ 1`,
    every `n`, and every `s` with `Re s ≤ 0`, the individual integrand is not integrable on
    `(1, ∞)`.
  - `not_integrableOn_eq33_first_term` (and concrete witness
    `not_integrableOn_eq33_first_term_at_half` at `s = 1 / 2`): for every `s` with `Re s ≤ 1`,
    `x ↦ x / x^{s+1}` is not integrable on `(1, ∞)`.
- **Formalized statement**:
  - The unsubtracted step-function integral-sums (eqs. `(2.2)`–`(2.4)`, `(3.1)`, `(4.1)`, `(5.1)`,
    `(6.1)`, `(7.1)`, `(8.1)`, `(9.1)`) and the split eq. `(3.3)` are formalized on their exact
    convergence half-plane `Re s > 1` (`riemannZeta_eq_tsum_integral_step`,
    `riemannZeta_eq_sub_fract_integral_of_one_lt_re`, and `riemannZeta_step_integral_{five,seven,nine,eleven}`).
  - Subtracting the Bernoulli polynomial `f_p(x)` on `Re s > 1`, evaluating `\int_1^\infty f_p(x)/x^{s+p}\,dx`
    explicitly as a rational function `1/(s-1) + Q_p(s)`, and applying the identity theorem for
    holomorphic functions yields the exact regularized continuation
    `riemannZeta_eq_integral_continuation` valid on the full claimed half-plane `Re s > -(p - 1)`
    (`s ≠ 1`), from which all subsequent formulas in Sections 3–10 follow verbatim.

### 2. Missing Factor `1 / 12` in Eq. `(5.5)` for `\zeta'(0)`

- **Source location**: `Riemann.tex`, Section 5, eq. `(5.5)` (line 287).
- **Note**: Differentiating eq. `(5.4)` at `s = 0` gives
  `\zeta'(0) = -1 + \frac{1}{12} - \frac{1}{12} \sum_{k=4}^\infty \frac{(k-2)(k-3)}{k(k+1)}(\zeta(k) - 1) = -\frac{11}{12} - \frac{1}{12} \sum_{k=4}^\infty \frac{(k-2)(k-3)}{k(k+1)}(\zeta(k) - 1)`.
  In the displayed third line of eq. `(5.5)`, the prefactor `\frac{1}{12}` multiplying the infinite
  series is inadvertently omitted, yielding the literal display
  `-\frac{11}{12} - \sum_{k=4}^\infty \frac{(k-2)(k-3)}{k(k+1)}(\zeta(k) - 1)`.
- **Compiling disproof** (`Errata.lean`):
  - `deriv_riemannZeta_zero_ne_eq55_literal`: proves that `\zeta'(0)` is strictly not equal to the
    literal display without `1 / 12`, by combining the corrected identity
    `deriv_riemannZeta_zero_eq55_corrected` with positivity of the series (every term has
    nonnegative real part and the `k = 4` term contributes strictly positive real part
    `\ge \frac{1}{160}`).
- **Formalized statement**:
  - `deriv_riemannZeta_zero_case_four` (`LowOrders.lean`) and
    `deriv_riemannZeta_zero_eq55_corrected` (`Errata.lean`) prove the corrected identity with the
    factor `1 / 12` restored.

## Source & Attribution

- **Title**: *On the analytic continuation of the Riemann zeta function*
- **Author**: Paolo Valtancoli
- **Identifier**: `arXiv:2605.28610` (2026-05-27), <https://arxiv.org/abs/2605.28610>
- **Copyright**: Original paper copyright (c) 2026 the author(s).
- **License**: Creative Commons Attribution 4.0 International (CC BY 4.0),
  <https://creativecommons.org/licenses/by/4.0/> (legal code:
  <https://creativecommons.org/licenses/by/4.0/legalcode>). The original work is provided without
  warranties as described in the license legal code.
- **Modifications**: This directory contains an adapted work (an AI-generated Lean 4 formalization)
  translating and proving the mathematical definitions, derivations, and identities of the paper in
  Lean 4, together with formalization notes and compiling disproofs for two minor statement
  discrepancies in `## Formalization Notes`.
- **Non-endorsement**: No endorsement of this adaptation by the original author is implied.
