# A new iterative three-point method for solving systems of nonlinear equations (`arXiv:2601.15323v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

- **Authors**: Carlos E. Cadenas R. and Yorman J. Mendoza N
- **Source**: `arXiv:2601.15323v1` (`math.GM`, CC BY 4.0)
- **Root module**: `Papers.arxiv_2601_15323` (`Papers/arxiv_2601_15323.lean`)
- **Namespace**: `Papers.arxiv_2601_15323`

## Source & Attribution

- **Title**: *A new iterative three-point method for solving systems of nonlinear equations*
- **Author(s)**: Carlos E. Cadenas R., Yorman J. Mendoza N
- **Copyright**: Copyright © 2026 Carlos E. Cadenas R., Yorman J. Mendoza N (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2601.15323 (`arXiv:2601.15323v1`); arXiv math.GM (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview and Scope

This directory contains a `sorry`-free Lean 4 formalization of `arXiv:2601.15323v1`, proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

The paper extends the scalar sixth-order three-point root-finding method of Parhi and Gupta (2008) to systems of nonlinear equations $F(x) = 0$ on $\mathbb{R}^n$ (formalized here on general Banach spaces $E$ and specialized to `EuclideanSpace ℝ (Fin n)`), studies its local convergence and error equation via Taylor expansions with integral remainder, tests the method on two nonlinear systems, and analyzes its Ostrowski computational efficiency index $E = p^{1/C}$ relative to two competing three-point methods $\phi^{(5)}_1$ and $\phi^{(6)}_2$.

Two mathematical discrepancies occur in Section 3, Theorem 1 (`ARTICULO_YORMAN__CARLOSARXIV.tex:166-171` and `345-350`, `arXiv:2601.15323v1`):

1. In general dimensions $n \ge 2$ without associativity of the normalized second Fréchet derivative $A_2 = \frac{1}{2} F'(\alpha)^{-1} F''(\alpha)$, the multivariate method has local convergence order $5$ rather than $6$ (`OrderFiveConvergence.lean`), with order $6$ holding when $A_2$ is associative (`OrderSixConvergence.lean`).
2. In the scalar case ($n = 1$), the true leading 6th-order error coefficient is $a_2^5 - 2 a_2^3 a_3 - \frac{5}{4} a_2 a_3^2$ rather than the polynomial printed in Theorem 1 (`ScalarOrderSixConvergence.lean`).

Both claims from Section 3, Theorem 1 are refuted under all standing and local smoothness, root, and Jacobian invertibility hypotheses by explicit $C^\infty$ counterexamples in [`Counterexamples.lean`](Papers/arxiv_2601_15323/Counterexamples.lean), [`ScalarCounterexamples.lean`](Papers/arxiv_2601_15323/ScalarCounterexamples.lean), and [`Theorem1Refutation.lean`](Papers/arxiv_2601_15323/Theorem1Refutation.lean), alongside the sharp repaired convergence theorems in [`OrderFiveConvergence.lean`](Papers/arxiv_2601_15323/OrderFiveConvergence.lean), [`OrderSixConvergence.lean`](Papers/arxiv_2601_15323/OrderSixConvergence.lean), and [`ScalarOrderSixConvergence.lean`](Papers/arxiv_2601_15323/ScalarOrderSixConvergence.lean).
Downstream unconditioned order-6 claims (unconditioned order-6 convergence for general non-associative multivariate systems and the unconditioned $p = 6$ multivariate efficiency conclusion of Section 5 Affirmation for generic non-associative $n \ge 21$ systems) and conditional wrappers assuming the refuted claims are not formalized; the sharp repaired theorems and efficiency bounds are proved unconditionally under their exact hypotheses.

## Formalization Notes

### 1. Multivariate Convergence Order in Section 3, Theorem 1 (`ARTICULO_YORMAN__CARLOSARXIV.tex:166-171, 345-350`)

- **Source statement**: Theorem 1 (`arXiv:2601.15323v1`, lines 166–171; note also the dimension typo $\mathbb{R}^n \to \mathbb{R}^m$ for $\mathbb{R}^n \to \mathbb{R}^n$ and implicit local ball around $\boldsymbol{\alpha}$) states that for any sufficiently smooth map $\mathbf{F} : D \subseteq \mathbb{R}^n \to \mathbb{R}^n$ with $\mathbf{F}(\boldsymbol{\alpha}) = \mathbf{0}$ and $\mathbf{F}'$ continuous and nonsingular on an open ball $B(\boldsymbol{\alpha}, r) \subset D$, the three-point iteration (eq. (5), lines 138–146)
  $$\begin{aligned}
  \mathbf{y}^{(k)} &= \mathbf{x}^{(k)} - \mathbf{F}'(\mathbf{x}^{(k)})^{-1}\mathbf{F}(\mathbf{x}^{(k)}), \\
  \mathbf{z}^{(k)} &= \mathbf{x}^{(k)} - 2\bigl[\mathbf{F}'(\mathbf{x}^{(k)}) + \mathbf{F}'(\mathbf{y}^{(k)})\bigr]^{-1}\mathbf{F}(\mathbf{x}^{(k)}), \\
  \mathbf{x}^{(k+1)} &= \mathbf{z}^{(k)} - \bigl[3\mathbf{F}'(\mathbf{y}^{(k)}) - \mathbf{F}'(\mathbf{x}^{(k)})\bigr]^{-1}\bigl[\mathbf{F}'(\mathbf{x}^{(k)}) + \mathbf{F}'(\mathbf{y}^{(k)})\bigr]\mathbf{F}'(\mathbf{x}^{(k)})^{-1}\mathbf{F}(\mathbf{z}^{(k)})
  \end{aligned}$$
  converges to $\boldsymbol{\alpha}$ with order of convergence $6$ and error equation $\mathbf{e}_{k+1} = L\,\mathbf{e}_k^6 + O(\mathbf{e}_k^7)$.
- **Mathematical observation**: In the proof of Theorem 1 (lines 345–348), the cancellation of the fifth-order error term $(\mathbf{R}_5 - \Phi_5)\mathbf{e}_k^5$ relies on equating $A_2(z_3(e), A_2(e, e))$ with $A_2(A_2(z_3(e), e), e)$, where $A_2 = \frac{1}{2}\mathbf{F}'(\boldsymbol{\alpha})^{-1}\mathbf{F}''(\boldsymbol{\alpha})$ and $z_3(e) = \frac{1}{2}A_3(e, e, e) + A_2(A_2(e, e), e)$. For $n \ge 2$, the symmetric bilinear operator $A_2 : \mathbb{R}^n \times \mathbb{R}^n \to \mathbb{R}^n$ is generally non-associative, so the fifth-order term
  $$L_5(e, e, e, e, e) = 2 A_2\bigl(z_3(e), A_2(e, e)\bigr) - 2 A_2\bigl(A_2(z_3(e), e), e\bigr)$$
  does not vanish identically. Consequently, the multivariate iteration has local convergence order $5$ in general, and attains order $6$ when $A_2$ is associative (in particular, in dimension $n = 1$ or for decoupled/diagonal systems).
- **Lean counterexample & refutation**: In [`Counterexamples.lean`](Papers/arxiv_2601_15323/Counterexamples.lean) and [`Theorem1Refutation.lean`](Papers/arxiv_2601_15323/Theorem1Refutation.lean), the smooth polynomial map `counterexample2DMap : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)` given by $F(x_1, x_2) = (x_1 + 2 x_1 x_2,\; x_2 + x_1^2)$ satisfies $F(0, 0) = (0, 0)$ and $F'(0) = I$ (`counterexample2DMap_root`, `counterexample2DMap_fderiv_zero`), with $F'(x)$ continuous and invertible on `Metric.ball 0 (1 / 4)` (`counterexample2DMap_fderiv_isUnit_ball`). Along the diagonal $x = (t, t)$ for $0 < t \le 2^{-20}$, `norm_threePointStep_counterexample2DMap_diag_ge` proves $\|\Phi(t, t)\| \ge \frac{1}{4}\|(t, t)\|^5$; `Papers.arxiv_2601_15323.not_local_orderSix_counterexample2D` proves that every ball `Metric.ball 0 δ` (`δ > 0`) contains initial points whose iterates converge to $0$ without order $6$ (see also `Papers.arxiv_2601_15323.exists_not_convergesOfOrder_six_counterexample2D`); and `Papers.arxiv_2601_15323.refutation_theorem1_multivariate_orderSix` formally refutes the unconditioned multivariate order-6 claim under all standing and local hypotheses (with joint standing-hypothesis non-vacuity verified in `Papers.arxiv_2601_15323.theorem1_hypotheses_nonvacuous`).
- **Repaired statements**:
  - General multivariate order $5$: `threePointIter_hasErrorEquation_five` and `Papers.arxiv_2601_15323.threePointIter_convergesOfOrder_five` in [`OrderFiveConvergence.lean`](Papers/arxiv_2601_15323/OrderFiveConvergence.lean) (and `threePointIter_convergesOfOrder_five_euclidean` on `EuclideanSpace ℝ (Fin n)`).
  - Associative multivariate order $6$: `threePointIter_hasErrorEquation_five_zero_of_isAssociative` and `Papers.arxiv_2601_15323.threePointIter_convergesOfOrder_six_of_isAssociative` in [`OrderSixConvergence.lean`](Papers/arxiv_2601_15323/OrderSixConvergence.lean) whenever `IsAssociativeBilinear (coeffA2 F α)` holds (with non-degenerate 2D witness `orderSix_associative_nonvacuous`).
- **Downstream results not formalized**: Unconditioned local order-6 convergence for general non-associative multivariate systems $F : D \subseteq \mathbb{R}^n \to \mathbb{R}^n$ ($n \ge 2$) and the unconditioned $p = 6$ multivariate efficiency conclusion of Section 5 Affirmation (`ARTICULO_YORMAN__CARLOSARXIV.tex:516-518`) for generic non-associative $n \ge 21$ systems depend on the unconditioned Section 3, Theorem 1 claims and are not formalized; their sharp repaired counterparts are proved in `Papers.arxiv_2601_15323.threePointIter_convergesOfOrder_five`, `Papers.arxiv_2601_15323.threePointIter_convergesOfOrder_six_of_isAssociative`, `Papers.arxiv_2601_15323.scalarParhiGuptaIter_hasErrorEquation_six`, `Papers.arxiv_2601_15323.affirmation_phi6_1_more_efficient_phi5_1`, and `Papers.arxiv_2601_15323.orderFive_efficiencyPhi6_1_lt_efficiencyPhi5_1`.

### 2. Leading 6th-Order Error-Equation Coefficient in Section 3, Theorem 1 (`ARTICULO_YORMAN__CARLOSARXIV.tex:169, 350`)

- **Source statement**: Line 169 and line 350 of `arXiv:2601.15323v1` state the 6th-order error equation as
  $$\mathbf{e}_{k+1} = \left(9\mathbf{A}_3\mathbf{A}_2 + \frac{4}{3}\mathbf{A}_2^3 - \frac{34}{3}\mathbf{A}_2\mathbf{A}_3 - \frac{3}{4}\mathbf{A}_2^3\mathbf{A}_3 - \frac{2}{3}\mathbf{A}_4 - 6\mathbf{A}_3\right)\left(\mathbf{A}_3 + \frac{3}{4}\mathbf{A}_2^2\mathbf{A}_3\right)\mathbf{e}_k^6 + O(\mathbf{e}_k^7).$$
- **Mathematical observation**: In the scalar case ($n = 1$, where $a_j = f^{(j)}(\alpha)/(j!\, f'(\alpha)) \in \mathbb{R}$), the stated polynomial (`paperStatedScalarCoeff6 a₂ a₃ a₄` in [`ScalarCounterexamples.lean`](Papers/arxiv_2601_15323/ScalarCounterexamples.lean)) simplifies to
  $$\left(-\frac{7}{3} a_2 a_3 + \frac{4}{3} a_2^3 - \frac{3}{4} a_2^3 a_3 - \frac{2}{3} a_4 - 6 a_3\right)\left(a_3 + \frac{3}{4} a_2^2 a_3\right),$$
  whereas expanding the scalar three-point iteration (eq. (3), lines 98–105) directly to order $6$ yields the true 6th-order error equation
  $$e_{k+1} = \left(a_2^5 - 2 a_2^3 a_3 - \frac{5}{4} a_2 a_3^2\right) e_k^6 + O(e_k^7).$$
  In particular, at $(a_2, a_3, a_4) = (1, 0, 0)$ (`counterexample1DQuad`, $f(x) = x + x^2$), the printed coefficient vanishes while the true 6th-order coefficient is $1 \neq 0$ (`Papers.arxiv_2601_15323.not_hasErrorEquation_six_zero_counterexample1DQuad`); at $(a_2, a_3, a_4) = (0, 1, 0)$ (`counterexample1DCubic`, $f(x) = x + x^3$), the printed coefficient is $-6 \neq 0$ while the true 6th-order coefficient vanishes and the method achieves order $7$ (`hasErrorEquation_six_zero_counterexample1DCubic`, `Papers.arxiv_2601_15323.not_hasErrorEquation_paperStated_counterexample1DCubic`, `Papers.arxiv_2601_15323.not_local_paperStated_counterexample1DCubic`, and `Papers.arxiv_2601_15323.refutation_theorem1_scalar_errorEquation`).
- **Repaired statement**: `scalarOrderSixCoeff` (in [`ScalarOrderSixStages.lean`](Papers/arxiv_2601_15323/ScalarOrderSixStages.lean)) and `Papers.arxiv_2601_15323.scalarParhiGuptaIter_hasErrorEquation_six` / `scalarParhiGuptaIter_convergesOfOrder_six` (in [`ScalarOrderSixConvergence.lean`](Papers/arxiv_2601_15323/ScalarOrderSixConvergence.lean)) establish the exact 6th-order error equation with leading coefficient $a_2^5 - 2 a_2^3 a_3 - \frac{5}{4} a_2 a_3^2$.

### 3. Additional Source Notes (Sections 4 and 5)

- **Section 4, Problem 2 (`ARTICULO_YORMAN__CARLOSARXIV.tex:394-400`)**: In the general finite-difference equation (line 394), each component has constant term $-\frac{h^2}{2}$, whereas the $n = 7$, $j = 6$ display (line 399) prints $+\frac{h^2}{2}$ by a typographical sign slip; `problem2Discretization` in [`NumericalAndEfficiency.lean`](Papers/arxiv_2601_15323/NumericalAndEfficiency.lean) implements the general discretization (line 394) consistently for all $n$ and $j$.
- **Section 5, Computational Efficiency (`ARTICULO_YORMAN__CARLOSARXIV.tex:442-544`)**: The operation counts, cost formulas (`CC1`, `CC2`, `CC3`), threshold inequality (`Papers.arxiv_2601_15323.affirmation_phi6_1_more_efficient_phi5_1` for $n \ge 21$, sharp at $n = 20$ via `exists_efficiencyPhi6_1_lt_efficiencyPhi5_1_at_20`), and same-order comparison (`efficiencyPhi6_1_lt_efficiencyPhi6_2` for $n \ge 2$, $l \ge 1$) hold unconditionally as algebraic/analytic statements for the defined indices $E^{(6)}_1 = 6^{1/C^{(6)}_1}$, $E^{(5)}_1 = 5^{1/C^{(5)}_1}$, and $E^{(6)}_2 = 6^{1/C^{(6)}_2}$. For generic non-associative $n \ge 2$ systems where the convergence order is $5$, `Papers.arxiv_2601_15323.orderFive_efficiencyPhi6_1_lt_efficiencyPhi5_1` shows $5^{1/C^{(6)}_1} < 5^{1/C^{(5)}_1}$ since $C^{(6)}_1 - C^{(5)}_1 = 3n^2 > 0$.

## Module Map

| Paper Section | Source Reference (`arXiv:2601.15323v1`) | Lean Module | Key Declarations |
| :--- | :--- | :--- | :--- |
| Section 2 | Definitions 2.1–2.2, eq. (1), eq. (4) | [`ConvergenceDefs.lean`](Papers/arxiv_2601_15323/ConvergenceDefs.lean) | `ConvergesLinearlyTo`, `ConvergesQuadraticallyTo`, `ConvergesOfOrder`, `HasErrorEquation`, `HasErrorEquation.convergesOfOrder`, `HasErrorEquation.eq_zero_of_convergesOfOrder_succ` |
| Section 3 | Lemma 1 (Taylor expansion & remainder) | [`Taylor.lean`](Papers/arxiv_2601_15323/Taylor.lean) | `taylorPolyEval`, `taylorIntegralRemainder`, `eq_taylorPolyEval_add_integralRemainder`, `norm_taylorIntegralRemainder_le`, `exists_ball_taylorPolyEval_sub_le` |
| Section 3 | Operators $A_j$, $F'$, and 5th-order error | [`TaylorOperators.lean`](Papers/arxiv_2601_15323/TaylorOperators.lean) | `coeffA`, `coeffA2`, `coeffA3`, `dirOpB`, `threePointInnerOp3`, `threePointErrorOp5` |
| Section 1, 3 | Eq. (3) (scalar) & eq. (5) (vector) | [`Method.lean`](Papers/arxiv_2601_15323/Method.lean) | `scalarParhiGuptaStep`, `threePointStep`, `ThreePointAdmissible`, `exists_ball_threePointAdmissible`, `inverse_one_add_expansion` |
| Section 3 | Theorem 1 (multivariate order 5) | [`OrderFiveConvergence.lean`](Papers/arxiv_2601_15323/OrderFiveConvergence.lean) | `threePointStep_sub_root_norm_le_order5`, `threePointIter_hasErrorEquation_five`, `threePointIter_convergesOfOrder_five`, `threePointIter_convergesOfOrder_five_euclidean` |
| Section 3 | Theorem 1 (associative multivariate order 6) | [`OrderSixConvergence.lean`](Papers/arxiv_2601_15323/OrderSixConvergence.lean) | `IsAssociativeBilinear`, `threePointIter_hasErrorEquation_five_zero_of_isAssociative`, `threePointIter_convergesOfOrder_six_of_isAssociative`, `orderSix_associative_nonvacuous` |
| Section 1, 3 | Scalar coefficients & stage bounds | [`ScalarOrderSixStages.lean`](Papers/arxiv_2601_15323/ScalarOrderSixStages.lean) | `scalarTaylorCoeff`, `scalarOrderSixCoeff`, `scalarOrderSixOp`, `scalarNormRes` |
| Section 1, 3 | Theorem 1 (scalar order 6) | [`ScalarOrderSixConvergence.lean`](Papers/arxiv_2601_15323/ScalarOrderSixConvergence.lean) | `scalarParhiGuptaStep_sub_root_order6`, `scalarParhiGuptaIter_hasErrorEquation_six`, `scalarParhiGuptaIter_convergesOfOrder_six` |
| Section 4 | Problems 1–2, COC (`lines 352–440`) | [`NumericalAndEfficiency.lean`](Papers/arxiv_2601_15323/NumericalAndEfficiency.lean) | `cocApprox`, `problem1Map`, `problem1Map_step_two_two_zero`, `problem2Discretization`, `problem2Discretization_seven_eq` |
| Section 5 | Cost & Ostrowski efficiency (`CC1`–`CC3`, `BC`, `BC2`) | [`ComputationalEfficiency.lean`](Papers/arxiv_2601_15323/ComputationalEfficiency.lean) | `ostrowskiEfficiency`, `costPhi6_1`, `costPhi5_1`, `costPhi6_2`, `affirmation_phi6_1_more_efficient_phi5_1`, `efficiencyPhi6_1_lt_efficiencyPhi6_2` |
| Section 3 | Theorem 1 multivariate counterexample | [`Counterexamples.lean`](Papers/arxiv_2601_15323/Counterexamples.lean) | `counterexample2DMap`, `norm_threePointStep_counterexample2DMap_diag_ge`, `exists_not_convergesOfOrder_six_counterexample2D` |
| Section 3 | Theorem 1 scalar counterexamples | [`ScalarCounterexamples.lean`](Papers/arxiv_2601_15323/ScalarCounterexamples.lean) | `paperStatedScalarCoeff6`, `not_hasErrorEquation_six_zero_counterexample1DQuad`, `not_hasErrorEquation_paperStated_counterexample1DCubic` |
| Section 3 | Literal Theorem 1 refutations & non-vacuity | [`Theorem1Refutation.lean`](Papers/arxiv_2601_15323/Theorem1Refutation.lean) | `counterexample2DMap_fderiv_isUnit_ball`, `not_local_orderSix_counterexample2D`, `refutation_theorem1_multivariate_orderSix`, `theorem1_hypotheses_nonvacuous`, `refutation_theorem1_scalar_errorEquation` |
