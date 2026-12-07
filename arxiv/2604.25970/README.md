# Right edge rates of the zeros of $\widetilde{\Xi}_n$ and $\widetilde{\Lambda}_n$ (`arXiv:2604.25970v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

All items below refer to compiled LaTeX in `article5.tex` (`arXiv:2604.25970v1`).

### 1. Constant factor $1/3$ in asymptotic equivalence $[z] B_{2n-1}(z) \sim 9^n$ (Section 3, line 282)

- **Source location**: `article5.tex`, Section 3 (Interpretation), lines 279–284 (`arXiv:2604.25970v1`).
- **Original statement**:
  $$
    [z]A_{2n}(z)\sim4^n \quad\text{and}\quad [z]B_{2n-1}(z)\sim9^n
  $$
- **Clarification**: By Lemma 1.3 (Eq. (1.4)) and line 231,
  $$
    [z]B_{2n-1}(z) = 3^{2n-1} - 2n = \frac{1}{3} \cdot 9^n - 2n,
  $$
  so $\lim_{n\to\infty} \frac{[z]B_{2n-1}(z)}{9^n} = \frac{1}{3} \ne 1$. Thus $[z]B_{2n-1}(z) \sim \frac{1}{3} \cdot 9^n$ rather than $9^n$. This constant factor $1/3$ has no effect on Theorem 2.1, because $\frac{1}{n-1}\log(3^{2n-1}-2n) \to 2\log 3 = \log 9$.
- **Minimal Lean counterexample** (against `Papers.arxiv_2604_25970.RightEdgeRates`):
  ```lean
  import Papers.arxiv_2604_25970.RightEdgeRates
  open Papers.arxiv_2604_25970 Filter Asymptotics

  example : ¬ ((fun n : ℕ ↦ (typeBEulerianPoly ℝ (2 * n - 1)).coeff 1) ~[atTop]
      (fun n : ℕ ↦ (9 : ℝ) ^ n)) := by
    intro h
    have hlim := (isEquivalent_iff_tendsto_one (Eventually.of_forall fun n ↦ by positivity)).mp h
    have htrue : Tendsto (fun n : ℕ ↦ (typeBEulerianPoly ℝ (2 * n - 1)).coeff 1 / (9 : ℝ) ^ n)
        atTop (nhds (1 / 3)) := by
      have h1 := (isEquivalent_iff_tendsto_one
        (Eventually.of_forall fun n ↦ by positivity)).mp coeff_one_typeB_isEquivalent
      have h2 := h1.const_mul (1 / 3 : ℝ)
      rw [mul_one] at h2
      exact h2.congr fun n ↦ by dsimp [Pi.div_apply]; ring
    have heq := tendsto_nhds_unique hlim htrue
    norm_num at heq
  ```
- **Repair formalized in Lean**: `coeff_one_typeB_isEquivalent` in `Papers/arxiv_2604_25970/RightEdgeRates.lean` states the exact asymptotic equivalence
  $$
    [z]B_{2n-1}(z) \sim \frac{1}{3} \cdot 9^n.
  $$

## Source & Attribution

- **Title**: *Right edge rates of the zeros of $\widetildeΞ_n$ and $\widetildeΛ_n$*
- **Author(s)**: Luc Ramsès Talla Waffo
- **Copyright**: Copyright © 2026 Luc Ramsès Talla Waffo (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2604.25970 (`arXiv:2604.25970v1`); arXiv math.GM (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This directory contains a complete, `sorry`-free Lean 4 formalization of Luc Ramsès Talla Waffo, *"Right edge rates of the zeros of $\widetilde{\Xi}_n$ and $\widetilde{\Lambda}_n$"* (`arXiv:2604.25970v1`), proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

All declarations live inside `namespace Papers.arxiv_2604_25970` and state their results directly on canonical `Mathlib` and `PaperLib` carriers (`Polynomial ℝ`, `Polynomial.hirzebruchEulerianPoly`, `Polynomial.parametrizedEulerianPoly`, `PowerSeries`, `Real.log`, `Real.sqrt`, `Asymptotics.IsEquivalent`, `Asymptotics.IsBigO`).

## Module Map

| Module | Contents |
| --- | --- |
| `Papers/arxiv_2604_25970.lean` | Public umbrella re-exporting all submodules |
| `Papers/arxiv_2604_25970/EulerianPolynomials.lean` | Type B Eulerian polynomials $B_m(z)$, palindromicity, $B_m(z) = 2^m P_m(z; 1/2)$, power-series identity $(1 - z)^{m+1} \sum_{k \ge 0} (2k+1)^m z^k = B_m(z)$, and **Lemma 1.3** (Eqs. (1.3)–(1.4)) |
| `Papers/arxiv_2604_25970/RescaledPolynomials.lean` | Möbius map $z = -(1 - \sqrt{x})/(1 + \sqrt{x})$, **Lemma 1.1** (Eq. (1.1)), **Lemma 1.2** (Eq. (1.2)), and polynomials $\Xi_n, \Lambda_n, \widetilde{\Xi}_n, \widetilde{\Lambda}_n$ (Eqs. (0.1)–(0.3)) |
| `Papers/arxiv_2604_25970/RealRootedness.lean` | Real-rootedness and simplicity of $A_m$ and $B_m$ via Rolle's theorem, and canonical ordered zeros $0 < x^{(\Xi)}_{1,n} < \cdots < x^{(\Xi)}_{n-1,n} < 1$ and $0 < x^{(\Lambda)}_{1,n} < \cdots < x^{(\Lambda)}_{n-1,n} < 1$ |
| `Papers/arxiv_2604_25970/RightEdgeRates.lean` | **Theorem 2.1** (Eqs. (2.1)–(2.2)), Section 3 exponential right-edge scale formulas, Section 4 logarithmic gap rates, and concrete $n = 2$ non-vacuity checks |

## Source-to-Lean Correspondence

| Source Location | Description | Lean Declaration(s) |
| --- | --- | --- |
| Introduction, Eqs. (0.1)–(0.3) | Eulerian representations of $\Xi_n, \Lambda_n$ and rescalings $\widetilde{\Xi}_n, \widetilde{\Lambda}_n$ | `xiPoly`, `lambdaPoly`, `xiTildePoly`, `lambdaTildePoly`, `xiPoly_eval`, `lambdaPoly_eval`, `xiTildePoly_eval`, `lambdaTildePoly_eval` |
| Section 1, Lemma 1.1 & Eq. (1.1) | Möbius identity $1 - x = 4a/(1+a)^2 \sim 4a$ as $a \to 0^+$ | `mobiusTransform`, `invMobiusTransform`, `mobiusTransform_spec`, `one_sub_invMobiusTransform`, `one_sub_invMobiusTransform_isEquivalent` |
| Section 1, Lemma 1.2 & Eq. (1.2) | Bounds $1/c_1 \le a_1 \le d/c_1$ and $\log a_1 = -\log c_1 + O(\log d)$ | `first_coeff_root_bounds`, `first_coeff_root_log_bounds`, `first_coeff_root_log_isBigO` |
| Section 1, Lemma 1.3 & Eqs. (1.3)–(1.4) | First coefficients $[z]A_m(z) = 2^m - m - 1$ and $[z]B_m(z) = 3^m - (m + 1)$ | `coeff_one_hirzebruchEulerianPoly`, `eulerianNumber_one_eq`, `coeff_one_typeBEulerianPoly` |
| Introduction & Section 2 | Real-rootedness and simplicity of $\widetilde{\Xi}_n, \widetilde{\Lambda}_n$ in $(0, 1)$ | `exists_strictMono_roots_hirzebruchEulerianPoly`, `exists_strictMono_roots_typeBEulerianPoly`, `xiTildeZero`, `lambdaTildeZero`, `xiTildePoly_splits_and_roots`, `lambdaTildePoly_splits_and_roots` |
| Section 2, Theorem 2.1 & Eqs. (2.1)–(2.2) | Right-edge rates $\lim_{n\to\infty} (n-1)^{-1}\log(1 - x^{(\Lambda)}_{n-1,n}) = -\log 4$ and $\lim_{n\to\infty} (n-1)^{-1}\log(1 - x^{(\Xi)}_{n-1,n}) = -\log 9$ | `tendsto_rightEdgeRateLambda`, `tendsto_rightEdgeRateXi`, `right_edge_rate`, `right_edge_rate_of_zeros` |
| Section 3 (Interpretation) | Exponential right-edge scales and first-coefficient asymptotics | `one_sub_lambdaTildeZero_exp_rate`, `one_sub_xiTildeZero_exp_rate`, `coeff_one_typeA_isEquivalent`, `coeff_one_typeB_isEquivalent` |
| Section 4 (Numerical illustration) | Normalized logarithmic gaps $R^{(\Xi)}_n$ and $R^{(\Lambda)}_n$ | `rightEdgeRateXi`, `rightEdgeRateLambda` |

## Scope

- Every formalizable mathematical definition, lemma, proposition, and theorem in `article5.tex` (`arXiv:2604.25970v1`) is formalized and proved completely (`0` `sorry`s).
- Section 4 (lines 302–312) displays a 5-row floating-point table of $R^{(\Xi)}_n$ and $R^{(\Lambda)}_n$ for $n \in \{10, 15, 20, 25, 30\}$ to 3 decimal places; the symbolic definitions `rightEdgeRateXi` and `rightEdgeRateLambda` are formalized, while floating-point rounding tables are omitted as empirical numerical illustration.
