# Exact Formula for the 2-Marginal Second Moment Function of the Multidimensional Symmetric Markov Random Flight

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Alexander D. Kolesnik's paper (*Exact formula for the 2-marginal second moment function of the multidimensional symmetric Markov random flight*, `arXiv:2604.26432v1`), proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Exact formula for the 2-marginal second moment function of the multidimensional symmetric Markov random flight*
- **Author(s)**: Alexander D. Kolesnik
- **Copyright**: Copyright © 2026 Alexander D. Kolesnik (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2604.26432 (`arXiv:2604.26432v1`); arXiv `math.PR` (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Module Map

The symmetric Markov random flight $\mathbf{X}(t) = (X_1(t), \dots, X_m(t))$ in $\mathbb{R}^m$ moves at constant speed $c$ and chooses an initial direction and each subsequent direction independently and uniformly on the unit sphere $S^{m-1} \subset \mathbb{R}^m$ at the jump times of a homogeneous Poisson process of intensity $\lambda > 0$.

### Paper Formalization (`Papers/arxiv_2604_26432/`)

All declarations live in `namespace Papers.arxiv_2604_26432` and are re-exported by [`Papers/arxiv_2604_26432.lean`](Papers/arxiv_2604_26432/):

- **[`AppendixSeries.lean`](Papers/arxiv_2604_26432/AppendixSeries.lean)** — Closed-form shifted exponential series identities used in the moment derivations:
  - First-order shifted exponential series (`hasSum_pow_add_two_div_factorial_mul_sub_one`, `tsum_pow_add_two_div_factorial_mul_sub_one`) for the `1`-marginal second moment (Eq. (1)).
  - **Appendix Lemma A1** (Eq. (42)): `hasSum_pow_div_factorial_mul_sub_three_mul_add_two`, `tsum_pow_div_factorial_mul_sub_three_mul_add_two` (and `0`-indexed shifted variants).
  - **Appendix Lemma A2** (Eq. (43)): `hasSum_pow_div_factorial_mul_sub_three_mul_sub_four`, `tsum_pow_div_factorial_mul_sub_three_mul_sub_four` (and `0`-indexed shifted variants).
- **[`PolynomialCoeffs.lean`](Papers/arxiv_2604_26432/PolynomialCoeffs.lean)** — Low-index evaluations and exact coefficient formulas for Kolesnik's radial polynomials $\gamma_n(\|\boldsymbol{\alpha}\|)$ (Eqs. (7)–(12)):
  - Pochhammer ratios (Eqs. (18) and (28)), initial trigonometric/radial polynomials $\theta_3, \theta_5, \theta_7$ (Eq. (11)), and $\gamma_2, \dots, \gamma_8$ (Eq. (12)).
  - **Proposition 1** (Eq. (14)): `coeff_flightGammaPoly_one` ($K_{\|\boldsymbol{\alpha}\|^2}(\gamma_n) = -\frac{n-2}{m} c^2 \lambda^{n-3}$ for $n \ge 3$).
  - **Proposition 2** (Eq. (23)): `coeff_flightGammaPoly_two` ($K_{\|\boldsymbol{\alpha}\|^4}(\gamma_n) = \frac{c^4 \lambda^{n-5}(n-4)}{m^2(m+2)}\bigl[\frac{n+1}{2} m + (n-5)\bigr]$ for $n \ge 5$).
- **[`CharacteristicMoments.lean`](Papers/arxiv_2604_26432/CharacteristicMoments.lean)** — Mixed moments and characteristic-function differentiation (Eqs. (4)–(5) and (37)–(40)):
  - `mixedMoment` (Eq. (4)) and `mixedMoment_eq_iteratedFDeriv_charFun` (Eq. (5)) expressing $\mu_{\mathbf{q}}(t)$ via `MeasureTheory.iteratedFDeriv` of `MeasureTheory.charFun` at the origin.
  - `secondPartialAtZero`, `secondPartialAtZero_charFun_eq_neg_mixedMoment`, `secondPartialAtZero_norm_pow`, and `mixedMoment_single_two_eq_tsum`.
  - Kolesnik's mixed fourth-order differential operator `mixedFourthPartialAtZero` (Eq. (38)), its relation to $\mu_{(0,\dots,2,\dots,2,\dots,0)}(t)$ (`mixedFourthPartialAtZero_charFun_eq_mixedMoment`, Eq. (37)), its evaluation on $\|\boldsymbol{\alpha}\|^{2k}$ (`mixedFourthPartialAtZero_norm_pow`, Eq. (40)), and its series expansion (`mixedFourthPartialAtZero_charFun_eq_tsum`, Eq. (39), and `mixedMoment_pair_two_eq_tsum`).
- **[`SecondMoment.lean`](Papers/arxiv_2604_26432/SecondMoment.lean)** — Main theorem and remarks (Eqs. (1)–(2), (36), and (41)):
  - **1-marginal second moments**: `oneMarginalSecondMoment_eq` (Eq. (1)) and `oneMarginalSecondMoment_three` (Eq. (2)).
  - **Theorem 1** (Eq. (36)): `twoMarginalSecondMoment_eq` (valid for every pair of distinct coordinates $j_1 \ne j_2$) and `twoMarginalSecondMoment_first_two` (specializing to $(2, 2, 0, \dots, 0)$ for $m \ge 3$).
  - **Remark 1 (Kac scaling limit)**: `tendsto_twoMarginalSecondMoment_kac` proving convergence to $(2\rho t/m)^2$ as $\lambda \to \infty$ with $c^2/\lambda \to \rho$, and `twoMarginalSecondMoment_kac_eq_mul_variance_gaussianReal` identifying $(2\rho t/m)^2$ with the product of variances of two independent one-dimensional centered Brownian motion coordinates of diffusion coefficient $\sigma^2 = 2\rho/m$.
  - **Remark 2 (3D specialization and monotonicity)**: `twoMarginalSecondMoment_three` (Eq. (41)), `twoMarginalSecondMoment_nonneg`, and `strictMonoOn_twoMarginalSecondMoment` (strict monotonicity on $[0, \infty)$ for $c \ne 0$, $\lambda > 0$).

### Supporting Shared Random-Flight Modules (`PaperLib/Probability/RandomFlight/`)

- `PaperLib.Probability.RandomFlight.Polynomials`: Pochhammer ratios, spherical harmonic expectations on `TauCeti.Probability.uniformSphereMeasure`, radial polynomials $\theta_n$ and $\gamma_n$, and coefficient/growth bounds.
- `PaperLib.Probability.RandomFlight.Basic`: Dirichlet unit-simplex jump-time law, fixed-jump-count symmetric random-flight kernel, Poisson-mixture law `ProbabilityTheory.randomFlightMeasure`, support in the closed ball of radius $|c|t$, and Kolesnik's characteristic-function series expansion (`charFun_randomFlightMeasure`).

## Scope

- Every theorem, proposition, lemma, and remark in `arXiv:2604.26432v1` is formalized and proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero custom axioms.
- Figure 1 in the paper is an illustrative plot of the three-dimensional formula (Eq. (41)) on $t \in [0, 5]$ for $\lambda = 1, c = 2$; its analytical properties (exact formula, nonnegativity, and strict monotonicity on $[0, \infty)$) are proved in `SecondMoment.lean`.

## Formalization Notes

- **Dimension generality (Propositions 1–2, Theorem 1, and Eq. (1))**: In `arXiv:2604.26432v1`, Propositions 1 and 2 (Eqs. (14) and (23)), the 1-marginal second moment formula (Eq. (1)), and Theorem 1 (Eq. (36)) are stated for dimension $m \ge 3$. Because the underlying algebraic recurrences and closed-form identities hold without the restriction $m \ge 3$, the formalization proves Propositions 1 and 2 and Eq. (1) for all $m \ge 1$, and proves Theorem 1 for all $m \ge 2$ and arbitrary distinct coordinates $j_1 \ne j_2$ (with `twoMarginalSecondMoment_first_two` specializing explicitly to $(2, 2, 0, \dots, 0)$ for $m \ge 3$).
- **Minor typographical slips in the proofs of Propositions 1 and 2**: In `arXiv:2604.26432v1`, the proof of Proposition 1 writes "we will prove (12) separately for even numbers $n \ge 6$ and odd numbers $n \ge 5$" where Eq. (14) is intended, and concludes the even-$n$ case (headed $n \ge 6$) with "proving (14) for even $n \ge 4$". In the proof of Proposition 2, Eq. (27) writes $K_{\|\boldsymbol{\alpha}\|^4}(\theta_3)$ where $K_{\|\boldsymbol{\alpha}\|^4}(\theta_5)$ is intended (matching the left-hand side $\gamma_{2n-5}\theta_5$ and the evaluated right-hand side $\frac{3}{m(m+2)} c^4 \lambda^{2n-6}$). None of these slips affect the statements or validity of Propositions 1 and 2.
