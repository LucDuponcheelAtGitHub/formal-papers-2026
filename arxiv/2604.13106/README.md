# Weighted Product Inequalities for the Sine Function: A Gamma-Function Approach and Sharp Comparisons

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the compiled results in `arXiv:2604.13106v1` (`BLWilliams.tex`).

## Formalization Notes

All items below refer to the compiled source `BLWilliams.tex` of `arXiv:2604.13106v1`. The
domain clarification for Lemma 2.1 and Theorem 3.1 is formalized in
[`GammaSineInequalities.lean`](Papers/arxiv_2604_13106/GammaSineInequalities.lean), and the verified counterexamples and
amended statements for Subsections 4.3–4.4 are formalized in
[`LowDimSpecializations.lean`](Papers/arxiv_2604_13106/LowDimSpecializations.lean).

### Domain clarification for Lemma 2.1 and Theorem 3.1

- **Source statement**: In Lemma 2.1 (Section 2, `BLWilliams.tex:133-142`) and Theorem 3.1
  (Section 3, `BLWilliams.tex:154-165`), the source writes $a_1, \ldots, a_n \in [0, 1]$ while
  defining Euler's Gamma function $\Gamma(x)$ only for $x > 0$ (`BLWilliams.tex:115-118`) and
  stating log-convexity on $(0, \infty)$ (`BLWilliams.tex:128-131`).
- **Note**: At $a_i = 0$ (and $a_i = 1$ in Theorem 3.1), $\Gamma(0)$ is a pole outside the domain
  $(0, \infty)$ of $\Gamma$. Under Mathlib's totalization `Real.Gamma 0 = 0`, the unguarded
  $[0, 1]$ statements fail (verified by `gamma_weighted_boundary_zero_counterexample` and
  `gamma_reflection_boundary_zero_counterexample`). To ensure every Gamma evaluation lies in
  $(0, \infty)$, the formalization states Lemma 2.1 (`gamma_weighted_le_prod_rpow`, together with
  its $(0, 1]$ specialization `gamma_weighted_le_prod_rpow_Ioc`) on $a_i \in (0, \infty)$ and
  Theorem 3.1 (`gamma_reflection_weighted_le_prod_rpow`) on the open interval $a_i \in (0, 1)$
  (where both $a_i$ and $1 - a_i$ are strictly positive).

### 1. Strict comparison signs in Corollary 4.3 (Section 4.3)

- **Source statement**: For $0 < x, y < 1$, the source states $A(x,y) < B(x,y)$ when
  $(x - \tfrac{1}{2})(y - \tfrac{1}{2}) < 0$ and $A(x,y) > B(x,y)$ when
  $(x - \tfrac{1}{2})(y - \tfrac{1}{2}) > 0$.
- **Note**: In the reduction from Theorem 4.1 with $n = 2$,
  $\lambda_1 = 1 - x$, and $\lambda_2 = y$, one has $S = A(x,y)$ and $T = B(x,y)$ (rather than
  $S = B$ and $T = A$), and $\delta_2 = y(1 - 2(1 - x)) = y(2x - 1)$. Thus
  $$A(x,y) \ge B(x,y) \iff y(2x - 1)(2y - 1) \le 0 \iff (x - \tfrac{1}{2})(y - \tfrac{1}{2}) \le 0,$$
  so the two strict inequalities have reversed signs.
- **Counterexample and formalization**: At $(x, y) = (\tfrac{3}{4}, \tfrac{3}{4}) \in (0, 1)^2$,
  $(x - \tfrac{1}{2})(y - \tfrac{1}{2}) = \tfrac{1}{16} > 0$, whereas
  $A(\tfrac{3}{4}, \tfrac{3}{4}) = \sin(\tfrac{3\pi}{4}) = \tfrac{\sqrt{2}}{2} < \sin(\tfrac{3\pi}{8}) = B(\tfrac{3}{4}, \tfrac{3}{4})$
  (`compare2D_source_counterexample`). The repaired trichotomy is proved in
  `twoDimBoundA_compare_twoDimBoundB`.

### 2. Branch ordering in Corollary 4.7 (Section 4.4)

- **Source statement**: For $0 < x, z < 1$, the source bounds
  $(\sin(\pi x))^{x+z}(\sin(\pi z))^x$ by $S(x,x,z)$ when
  $(x - \tfrac{1}{2})(z - \tfrac{1}{2}) \ge 0$ and by $T(x,x,z)$ when
  $(x - \tfrac{1}{2})(z - \tfrac{1}{2}) \le 0$, stating in the proof that $\min\{S, T\} = S$ in
  the former region (and equality holds when $x = \tfrac{1}{2}$ or $z = \tfrac{1}{2}$).
- **Note**: Setting $y = x$ gives $\delta = (x + z)(1 - 2x)$, so by Corollary 4.6,
  $$S(x,x,z) \ge T(x,x,z) \iff (x + z)(1 - 2x)(2z - 1) \le 0 \iff (x - \tfrac{1}{2})(z - \tfrac{1}{2}) \ge 0,$$
  with equality $S(x,x,z) = T(x,x,z) \iff x = \tfrac{1}{2} \lor z = \tfrac{1}{2}$
  (`threeDimBoundS_xxz_eq_T_iff`, `diagonal_xxz_rhs_eq_iff`).
  Hence $\min\{S(x,x,z), T(x,x,z)\} = T(x,x,z)$ when $(x - \tfrac{1}{2})(z - \tfrac{1}{2}) \ge 0$
  and $S(x,x,z)$ when $(x - \tfrac{1}{2})(z - \tfrac{1}{2}) \le 0$. Because the product is bounded
  by $\min\{S, T\} \le \max\{S, T\}$, the stated inequality itself still holds (`prod_diagonal_xxz_le_source`),
  while the sharp bound swaps the two branches (`prod_diagonal_xxz_le_sharp`).
- **Counterexample**: At $(x, z) = (\tfrac{3}{4}, \tfrac{3}{4})$,
  $(x - \tfrac{1}{2})(z - \tfrac{1}{2}) = \tfrac{1}{16} > 0$ and
  $T(\tfrac{3}{4}, \tfrac{3}{4}, \tfrac{3}{4}) < S(\tfrac{3}{4}, \tfrac{3}{4}, \tfrac{3}{4})$
  (`diagonal3D_branch_counterexample`).

### 3. Branch ordering in Corollary 4.8 (Section 4.4)

- **Source statement**: For $0 < x, y < 1$, the source bounds
  $(\sin(\pi x))^y(\sin(\pi y))^{x+y}$ by $S(x,y,y)$ when $(x + y - 1)(2y - 1) \ge 0$ and by
  $T(x,y,y)$ when $(x + y - 1)(2y - 1) \le 0$, with equality when $y = \tfrac{1}{2}$ or $x + y = 1$.
- **Note**: Setting $z = y$ gives $\delta = 2y(1 - x - y)$, so
  $$S(x,y,y) \ge T(x,y,y) \iff 2y(1 - x - y)(2y - 1) \le 0 \iff (x + y - 1)(2y - 1) \ge 0,$$
  with equality $S(x,y,y) = T(x,y,y) \iff y = \tfrac{1}{2} \lor x + y = 1$
  (`threeDimBoundS_xyy_eq_T_iff`, `diagonal_xyy_rhs_eq_iff`).
  Thus $\min\{S(x,y,y), T(x,y,y)\}$ equals $T(x,y,y)$ when $(x + y - 1)(2y - 1) \ge 0$ and
  $S(x,y,y)$ when $(x + y - 1)(2y - 1) \le 0$ (`prod_diagonal_xyy_le_sharp`), while the unswapped
  upper bound also remains valid (`prod_diagonal_xyy_le_source`).
- **Counterexample**: At $(x, y) = (\tfrac{3}{4}, \tfrac{3}{4})$,
  $(x + y - 1)(2y - 1) = \tfrac{1}{4} > 0$ and
  $T(\tfrac{3}{4}, \tfrac{3}{4}, \tfrac{3}{4}) < S(\tfrac{3}{4}, \tfrac{3}{4}, \tfrac{3}{4})$
  (`diagonal3D2_branch_counterexample`).

### 4. Branch ordering in Corollary 4.9 (Section 4.4)

- **Source statement**: For $0 < x, y < 1$, the source bounds
  $(\sin(\pi x))^{x+y}(\sin(\pi y))^x$ by $S(x,y,x)$ when $(4xy - x - y)(2x - 1) \ge 0$ and by
  $T(x,y,x)$ when $(4xy - x - y)(2x - 1) \le 0$, with equality when $x = \tfrac{1}{2}$ or $4xy = x + y$.
- **Note**: Setting $z = x$ gives $\delta = x + y - 4xy$, so
  $$S(x,y,x) \ge T(x,y,x) \iff (x + y - 4xy)(2x - 1) \le 0 \iff (4xy - x - y)(2x - 1) \ge 0,$$
  with equality $S(x,y,x) = T(x,y,x) \iff x = \tfrac{1}{2} \lor 4xy = x + y$
  (`threeDimBoundS_xyx_eq_T_iff`, `diagonal_xyx_rhs_eq_iff`).
  Thus $\min\{S(x,y,x), T(x,y,x)\}$ equals $T(x,y,x)$ when $(4xy - x - y)(2x - 1) \ge 0$ and
  $S(x,y,x)$ when $(4xy - x - y)(2x - 1) \le 0$ (`prod_diagonal_xyx_le_sharp`), while the unswapped
  upper bound also remains valid (`prod_diagonal_xyx_le_source`).
- **Counterexample**: At $(x, y) = (\tfrac{3}{4}, \tfrac{3}{4})$,
  $(4xy - x - y)(2x - 1) = \tfrac{3}{8} > 0$ and
  $T(\tfrac{3}{4}, \tfrac{3}{4}, \tfrac{3}{4}) < S(\tfrac{3}{4}, \tfrac{3}{4}, \tfrac{3}{4})$
  (`diagonal3D3_branch_counterexample`).

### 5. Second branch in Corollary 4.10 (Section 4.4)

- **Source statement**: For $0 < x < 1$, the source states
  $$\sin(\pi x) \le \begin{cases} \sin(2\pi x(1-x)) & \text{if } x \in (0, \tfrac{1}{3}], \\ \sin(\tfrac{\pi}{3}(1 + 2x)) & \text{if } x \in [\tfrac{1}{3}, 1). \end{cases}$$
- **Note**: Setting $x = y = z$ in Corollaries 4.7–4.9 yields
  $S(x,x,x) = \bigl(\sin(\tfrac{\pi}{3}(2 - x))\bigr)^{3x} = \bigl(\sin(\tfrac{\pi}{3}(1 + x))\bigr)^{3x}$,
  not $\bigl(\sin(\tfrac{2\pi}{3}(1 - x))\bigr)^{3x} = \bigl(\sin(\tfrac{\pi}{3}(1 + 2x))\bigr)^{3x}$.
  Comparing $\sin(2\pi x(1 - x))$ with the genuine candidate $\sin(\tfrac{\pi}{3}(1 + x))$ gives
  $$\sin(\pi x) \le \begin{cases} \sin(2\pi x(1 - x)) & \text{if } x \in (0, \tfrac{1}{3}] \cup [\tfrac{2}{3}, 1), \\ \sin(\tfrac{\pi}{3}(1 + x)) & \text{if } x \in [\tfrac{1}{3}, \tfrac{2}{3}]. \end{cases}$$
- **Counterexample and formalization**: At $x = \tfrac{3}{4} \in [\tfrac{1}{3}, 1)$,
  $\sin(\tfrac{\pi}{3}(1 + 2x)) = \sin(\tfrac{5\pi}{6}) = \tfrac{1}{2} < \tfrac{\sqrt{2}}{2} = \sin(\tfrac{3\pi}{4})$
  (`cor_3Dto1D_source_counterexample`). The amended bound is proved in
  `sin_pi_le_piecewise_repaired`.

## Source & Attribution

- **Title**: *Weighted Product Inequalities for the Sine Function: A Gamma-Function Approach and Sharp Comparisons*
- **Author(s)**: Augustine L. Mahu, Benoît F. Sehba, Cecilia D. Williams
- **Copyright**: Copyright © 2026 Augustine L. Mahu, Benoît F. Sehba, Cecilia D. Williams (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2604.13106 (`arXiv:2604.13106v1`); arXiv math.GM (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every compiled lemma, proposition, theorem, and corollary in Sections 2–4 of `arXiv:2604.13106v1`
is formalized and proved in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`), with no `sorry`s and no additional axioms. Domain clarifications for Lemma 2.1 and
Theorem 3.1, together with five minor sign/branch discrepancies in Subsections 4.3–4.4 of the
preprint, are documented with verified counterexamples and repaired theorems in
[Formalization Notes](#formalization-notes).

## Module Overview

- [`GammaSineInequalities.lean`](Papers/arxiv_2604_13106/GammaSineInequalities.lean) (Sections 2–3):
  - `gamma_weighted_le_prod_rpow`, `gamma_weighted_le_prod_rpow_Ioc`, and
    `gamma_weighted_boundary_zero_counterexample` (Lemma 2.1): weighted geometric-mean convexity
    inequality for `Real.Gamma` and boundary-zero witness.
  - `gamma_reflection_weighted_le_prod_rpow` and
    `gamma_reflection_boundary_zero_counterexample` (Theorem 3.1): symmetric paired Gamma
    inequality and boundary-zero witness.
  - `prod_sin_pi_rpow_le` and `prod_sin_rpow_le_of_pos` (Corollary 3.1, eq. (3)):
    weighted sine product inequality via Euler's reflection formula.
  - `evenBoundP`, `evenBoundQ`, `prod_even_sin_le_evenBoundP`, and
    `prod_even_sin_le_evenBoundQ` (Propositions 3.1–3.2): competing upper
    bounds for `2k`-angle sine products.
  - `cyclicBoundS`, `cyclicBoundT`, `prod_cyclic_sin_le_cyclicBoundS`,
    `prod_cyclic_sin_le_cyclicBoundT`, `prod_cyclic_repeatLast_le_S`, and
    `prod_cyclic_repeatLast_le_T` (Propositions 3.3–3.4, Corollary 3.2):
    competing upper bounds for general `n`-angle cyclic products and repeated-endpoint
    variations.
- [`GeneralComparisons.lean`](Papers/arxiv_2604_13106/GeneralComparisons.lean) (Subsections 4.1–4.2):
  - `sin_pi_div_ge_iff`, `sin_pi_div_eq_iff`, and `sin_pi_div_gt_iff` (Lemma 4.1):
    elementary comparison criterion for $\sin(\pi\sigma/\lambda)$ versus $\sin(\pi\tau/\lambda)$
    on $(0, \lambda)$.
  - `cyclicDiscriminant`, `cyclicBoundS_ge_cyclicBoundT_iff`, and
    `cyclicBoundS_eq_cyclicBoundT_iff` (Theorem 4.1): exact comparison and equality
    criteria for $S$ and $T$ in the general $n$-angle case.
  - `evenDiscriminantDelta`, `evenDiscriminantSigma`, `evenBoundP_ge_evenBoundQ_iff`, and
    `evenBoundP_eq_evenBoundQ_iff` (Theorem 4.2): exact comparison and equality
    criteria for $P$ and $Q$ in the general $2n$-angle case.
- [`LowDimSpecializations.lean`](Papers/arxiv_2604_13106/LowDimSpecializations.lean) (Subsections 4.3–4.4):
  - `twoDimBoundA`, `twoDimBoundB`, and `prod_twoDim_sin_le_min` (Corollary 4.1):
    two-variable upper bounds $A(x,y)$ and $B(x,y)$.
  - `sin_mul_sin_pow_le_piecewise` and `sin_two_pi_mul_sin_sq_le` (Corollary 4.2, eq. (24)):
    one-parameter specialization $x = 1 - ky$ and $k = 2$.
  - `twoDimBoundA_ge_twoDimBoundB_iff`, `twoDimBoundA_compare_twoDimBoundB`, and
    `compare2D_source_counterexample` (Corollary 4.3): repaired strict comparison
    between $A(x,y)$ and $B(x,y)$ with counterexample.
  - `sin_pi_le_sin_two_pi_mul_one_sub` and `sin_pi_eq_sin_two_pi_mul_one_sub_iff`
    (Corollary 4.4): diagonal inequality $\sin(\pi x) \le \sin(2\pi x(1-x))$.
  - `threeDimBoundS`, `threeDimBoundT`, `threeDimDiscriminant`, `prod_threeDim_sin_le_min`, and
    `threeDimBoundS_compare_threeDimBoundT` (Corollaries 4.5–4.6):
    three-variable cyclic bounds and their five-region comparison.
  - `prod_diagonal_xxz_le_sharp`, `prod_diagonal_xyy_le_sharp`, `prod_diagonal_xyx_le_sharp`,
    `threeDimBoundS_{xxz,xyy,xyx}_eq_T_iff`, `diagonal_{xxz,xyy,xyx}_rhs_eq_iff`,
    and their unswapped counterparts (Corollaries 4.7–4.9):
    two-variable diagonal reductions of the three-variable inequality and their equality criteria.
  - `sin_pi_le_piecewise_repaired` and `cor_3Dto1D_source_counterexample` (Corollary 4.10):
    one-variable piecewise reduction from the three-variable diagonal bounds.
