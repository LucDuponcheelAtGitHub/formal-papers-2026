# Formalization of *On the Log-Concavity of the D'Arcais Polynomials for Normalised Functions*

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

Two minor quantitative discrepancies appear in auxiliary statements in `main.tex` (`arXiv:2607.14961v1`). Neither affects the main results (`Theorem 2.1` or `Theorem 2.2`).

### 1. Leading Coefficient in Lemma 4.4

- **Source location**: `main.tex`, Section 4.3, Lemma 4.4 (`arXiv:2607.14961v1`).
- **Note**: For a polynomial $f(X) = \sum_{k = 0}^d a_k X^k \in \mathbb{R}[X]$ of degree $d \ge 1$, Lemma 4.4 states
  $$f(X)^2 - f(X + 1) f(X - 1) = 2 d a_d^2 X^{2d - 2} + O(X^{2d - 3}).$$
  Expanding $(X + 1)^d (X - 1)^d = (X^2 - 1)^d = X^{2d} - d X^{2d - 2} + O(X^{2d - 4})$, the coefficient of $X^{2d - 2}$ in $f(X)^2 - f(X + 1) f(X - 1)$ is $d a_d^2$ rather than $2 d a_d^2$. Since $d a_d^2 > 0$ still holds for $d \ge 1$ and $a_d \ne 0$, the application to Theorem 2.2(a) is unaffected.
- **Lean counterexample & amended theorem**:
  - Counterexample (`errata_lemma_4_4_counterexample` in [MainTheorems.lean](Papers/arxiv_2607_14961/MainTheorems.lean)): for $f(X) = X \in \mathbb{Q}[X]$ ($d = 1$, $a_1 = 1$), $f(X)^2 - f(X + 1) f(X - 1) = X^2 - (X + 1)(X - 1) = 1$, whose leading coefficient is $d a_1^2 = 1 \ne 2 = 2 d a_1^2$.
  - Amended statement (`poly_sq_sub_shift_mul` in [MainTheorems.lean](Papers/arxiv_2607_14961/MainTheorems.lean)): proves that for $d \ge 1$, $f(X)^2 - f(X + 1) f(X - 1)$ has degree $2d - 2$ and leading coefficient $d a_d^2$.

### 2. Degree Bound vs. Exact Degree in Proposition 4.3(a)

- **Source location**: `main.tex`, Section 4.1, Proposition 4.3(a) (`arXiv:2607.14961v1`).
- **Note**: Proposition 4.3(a) states that when $g$ is normalised and non-negative and $\kappa \ge 2$ is minimal with $g(\kappa) \ne 0$, there exists a polynomial $c_k^g(X)$ of exact degree $k + \lfloor k / (\kappa - 1) \rfloor$ satisfying $a_n^g(n - k) = c_k^g(n)$. When $\kappa \ge 3$ and $(\kappa - 1) \nmid k$, $a_n^g(n - k)$ can vanish identically for all $n \ge k$, so $c_k^g(X) = 0$ has degree $0 < k + \lfloor k / (\kappa - 1) \rfloor$.
- **Lean counterexample & amended theorem**:
  - Counterexample (`errata_prop_4_3_a_counterexample` in [Examples.lean](Papers/arxiv_2607_14961/Examples.lean)): for $g = 1 + \delta_3 : \mathbb{N} \to \mathbb{Q}$ ($\kappa = 3$, $g(1) = 1$, $g(2) = 0$, $g(3) = 1$) and $k = 1$, $a_n^g(n - 1) = 0$ for all $n \ge 1$, so any polynomial $c_1^g \in \mathbb{Q}[X]$ matching $a_n^g(n - 1)$ on $n \ge 1$ has degree $0 \ne 1 = 1 + \lfloor 1 / (3 - 1) \rfloor$.
  - Amended statement (`exists_poly_dArcaisRenormCoeff_of_nonneg` in [PolyRepresentation.lean](Papers/arxiv_2607_14961/PolyRepresentation.lean)): proves $\deg c_k^g(X) \le k + \lfloor k / (\kappa - 1) \rfloor$ with non-negative leading coefficient for all $k \in \mathbb{N}$, and exact degree equality $\deg c_k^g(X) = k + \lfloor k / (\kappa - 1) \rfloor$ with strictly positive leading coefficient whenever $(\kappa - 1) \mid k$ (in particular, for all $k \in \mathbb{N}$ when $\kappa = 2$).

## Source & Attribution

- **Title**: *On the Log-Concavity of the D'Arcais Polynomials for Normalised Functions*
- **Author(s)**: Johann Stumpenhusen
- **Copyright**: Copyright © 2026 Johann Stumpenhusen (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2607.14961 (`arXiv:2607.14961v1`); arXiv math.NT (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all original definitions, propositions, lemmata, theorems, and examples in Stumpenhusen (`arXiv:2607.14961v1`) under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), stated directly on canonical `Mathlib` (`ArithmeticFunction`, `Polynomial`, `PowerSeries`), `TauCeti` (`PowerSeries.subst`), and `PaperLib` (`IsLogConcaveAt`) carriers inside `namespace Papers.arxiv_2607_14961`.

Two minor quantitative discrepancies in intermediate auxiliary statements in `arXiv:2607.14961v1` (`Proposition 4.3(a)` and `Lemma 4.4`) are documented with Lean counterexamples and sharp amended theorems in `## Formalization Notes`; neither affects the main theorems (`Theorem 2.1` and `Theorem 2.2`).

## Module Structure & Source Mapping

- **[Papers/arxiv_2607_14961.lean](Papers/arxiv_2607_14961/)**: Top-level barrel module re-exporting all formalized declarations.
- **[Basic.lean](Papers/arxiv_2607_14961/Basic.lean)** (Sections 1.1–1.2, 3.1–3.2):
  - Normalised arithmetic functions (`IsNormalised`, `isUnit_iff_exists_normalised_smul`) and standard arithmetic functions ($e = 1$, $E = \zeta$, $I_\ell = \mathrm{pow}\ \ell$, $\sigma_\ell = \sigma\ \ell$).
  - Möbius-rescaled Dirichlet convolution $f_g(n) = \frac{1}{n} \sum_{d \mid n} g(d) \mu(n / d)$ (`moebiusRescaledConv`, `sum_mul_moebiusRescaledConv`, `moebiusRescaledConv_sigma_one`).
  - Renormalised and standard D'Arcais polynomials $A_n^g(X)$ (`dArcaisRenormPoly`), $P_n^g(X)$ (`dArcaisPoly`), their coefficients $a_n^g(k)$ (`dArcaisRenormCoeff`), $p_n^g(k)$ (`dArcaisCoeff`), degrees, recursive relations (`dArcaisRenormPoly_succ`, `dArcaisRenormCoeff_succ`, `dArcaisCoeff_succ`), and exponential generating function $\sum_{n \ge 0} P_n^g(X) q^n = \exp\bigl(X \sum_{n \ge 1} f_g(n) q^n\bigr)$ (`dArcaisSeries_eq_subst_exp`).
- **[LogConcavityDefs.lean](Papers/arxiv_2607_14961/LogConcavityDefs.lean)** (Section 1.3 & Section 2):
  - Horizontal, vertical, and skew log-concavity predicates (`IsHorizLogConcaveAt`, `IsVertLogConcaveAt`, `IsSkewLogConcaveAt`) bridged to `IsLogConcaveAt` (`isSkewLogConcaveAt_iff_isLogConcaveAt`).
  - Non-negativity (`dArcaisRenormCoeff_nonneg`, `dArcaisCoeff_nonneg`) and renormalisation transfer between $A_n^g(X)$ and $P_n^g(X)$ (`isHorizLogConcaveAt_dArcaisRenormPoly_iff`, `isVertLogConcaveAt_dArcaisPoly_of_renorm`, `isSkewLogConcaveAt_dArcaisPoly_of_renorm`).
- **[PolyRepresentation.lean](Papers/arxiv_2607_14961/PolyRepresentation.lean)** (Section 4.1):
  - Discrete polynomial antidifference lemma (`exists_poly_of_diff_eq`, `exists_poly_of_diff_eq_from`, corresponding to `\label{lem:DifferenceIsAPolynomial}`).
  - Closed-form solution $a_n = n + \lfloor n / (\kappa - 1) \rfloor$ of the auxiliary max-recurrence (`specialRecurrence`, `specialRecurrence_eq`, corresponding to `\label{lem:SpecialRecurrenceSolution}`).
  - Polynomiality, degree bounds, and leading coefficients of diagonal-offset coefficients $a_n^g(n - k) = c_k^g(n)$ (`dArcaisRenormCoeff_sub_diff`, `dArcaisRenormCoeff_sub_eq_of_eq_zero`, `exists_poly_dArcaisRenormCoeff_kappa_two`, `exists_poly_dArcaisRenormCoeff_of_nonneg`, corresponding to `\label{prop:DegreeOfPolynomials}`).
- **[MainTheorems.lean](Papers/arxiv_2607_14961/MainTheorems.lean)** (Sections 2, 4.2, 4.3):
  - **Theorem 2.1**: `general_logConcavity` and `general_logConcavity_int`.
  - **Lemma 4.4**: `poly_sq_sub_shift_mul` and `errata_lemma_4_4_counterexample`.
  - **Theorem 2.2**: `skewLogConcavity_part_a_sharp`, `skewLogConcavity_part_a`, `skewLogConcavity_all_nonneg`, and `skewLogConcavity_part_b`.
- **[Examples.lean](Papers/arxiv_2607_14961/Examples.lean)** (Section 5 & Benchmarks):
  - Section 5.1 closed-form table for $a_n^g(n - 1)$ and $a_n^g(n - 2)$ for general $g$, $e$, $E$, $I_\ell$, and $\sigma_\ell$ (`dArcaisRenormCoeff_sub_one`, `dArcaisRenormCoeff_sub_two`, and specialized corollaries).
  - Section 5.2 four-term log-concavity inequality and anti-skew interdependence criterion (`four_term_logConcave_ineq`, `isSkewLogConcaveAt_of_vert_horiz_antiSkew`).
  - Formalization notes witness (`errata_prop_4_3_a_counterexample`) and non-vacuity benchmark on $\sigma_1$ (`nonvacuity_sigma_one_dArcais`).
