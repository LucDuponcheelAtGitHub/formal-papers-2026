# Derivative of the Jacobi Polynomials with Respect to Their Order and Applications to Indefinite Integration

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Axel Schulze-Halberg, *"Derivative of the Jacobi polynomials with respect to their order and applications to indefinite integration"* (`arXiv:2606.28619v1`, `jac_par.tex`).

## Formalization Notes

Compiled source discrepancies identified during the formalization of Axel Schulze-Halberg, *"Derivative of the Jacobi polynomials with respect to their order and applications to indefinite integration"* (`arXiv:2606.28619v1`, `jac_par.tex`):

1. **Section 2, line 232 ($n = 0, a = b = 1$ special case logarithm argument)**:
   - *Source text*: Prints $[\partial_\mu P_\mu^{(1,1)}(x)]_{\mu=0} = \frac{1+3x}{2(x+1)} + \log\left(\frac{1-x}{2}\right)$.
   - *Discrepancy*: Expanding ${}_3F_2(1,1,4;2,3;(1-x)/2)$ yields $\frac{1}{3(1-z)} - \frac{2\log(1-z)}{3z}$ with $z = (1-x)/2$, so the logarithmic term is $\log(1 - z) = \log\left(\frac{1+x}{2}\right)$ (matching lines 337–338), not $\log\left(\frac{1-x}{2}\right)$.
   - *Counterexample & repair*: Disproved at $x = 1/2$ in `Papers.arxiv_2606_28619.erratum_special_case_one_one_log_counterexample` (`ErrataCounterexamples.lean`); repaired on $(-1, 3)$ in `Papers.arxiv_2606_28619.jacobiOrderDeriv_zero_one_one` (`SpecialCases.lean`).
   - *Note on lines 234–237*: The prose sentence on lines 234–235 mentions setting $a = b = -1/2$ (which would make the third parameter of ${}_3F_2$ equal to $1$), whereas the displayed identity on lines 237–238 states and evaluates $a = -1/2, b = 1/2$ (where the third parameter is $2$); the displayed identity is exact and proved in `Papers.arxiv_2606_28619.jacobiOrderDeriv_zero_neg_half_half`.

2. **Section 3, line 280 (Liouville Schrödinger potential $V(x, \mu)$)**:
   - *Source text*: Prints the third term of $V(x, \mu)$ as $-\frac{(1+a)(1+b) - 2\mu(1+a+b) - 2\mu^2}{4(x-1)}$.
   - *Discrepancy*: Both $u_{xx} + V(x, \mu)u = 0$ for $u(x,\mu) = (1-x)^{(a+1)/2}(1+x)^{(b+1)/2} P_\mu^{(a,b)}(x)$ and the identity $\partial_\mu V(x, \mu) = \frac{1+a+b+2\mu}{1-x^2}$ (line 286) require $+2\mu(1+a+b) + 2\mu^2$ inside the $4(x-1)$ numerator, i.e., $-\frac{(1+a)(1+b) + 2\mu(1+a+b) + 2\mu^2}{4(x-1)}$.
   - *Counterexample & repair*: Disproved at $a = b = 0, \mu = 1, x = 1/2$ in `Papers.arxiv_2606_28619.erratum_schrodinger_potential_sign_counterexample` (`ErrataCounterexamples.lean`); repaired in `Papers.arxiv_2606_28619.jacobiSchrodingerPotential` (`Defs.lean`), `jacobiSchrodingerSol_ode`, and `deriv_jacobiSchrodingerPotential_mu` (`WronskianIntegral.lean`).

3. **Section 3, Equation (20) (line 310, spatial derivative $\partial_x u(x, \mu)$)**:
   - *Source text*: Prints the first bracket inside $\partial_x u(x, \mu)$ as $(1 + a + b + \mu)(x^2 - 1) P_{\mu-1}^{(a+1,b+1)}(x)$.
   - *Discrepancy*: Differentiating $P_\mu^{(a,b)}(x)$ with respect to $x$ produces $+\frac{a+b+\mu+1}{2} P_{\mu-1}^{(a+1,b+1)}(x)$, which after factoring out $\frac{1}{2}(1-x)^{(a-1)/2}(1+x)^{(b-1)/2}$ yields $(1 + a + b + \mu)(1 - x^2) P_{\mu-1}^{(a+1,b+1)}(x)$ rather than $(x^2 - 1)$.
   - *Counterexample & repair*: Disproved at $a = b = 0, \mu = 1, x = 0$ in `Papers.arxiv_2606_28619.erratum_dux_sign_counterexample` (`ErrataCounterexamples.lean`); repaired in `Papers.arxiv_2606_28619.deriv_jacobiSchrodingerSol_x` (`WronskianIntegral.lean`).

4. **Section 3, line 324 (Worked example $a = b = 1, n = 2$ integrand sign)**:
   - *Source text*: Prints the left-hand side of the worked integral as $7 \int^x (t^2 - 1) P_2^{(1,1)}(t)^2\, dt$.
   - *Discrepancy*: Specializing Equation (17) (line 291) to $a = b = 1, n = 2$ gives $(1-t)^1(1+t)^1 = 1 - t^2$, matching the polynomial expansion $\frac{1}{16}\int^x (63 - 693 t^2 + 2205 t^4 - 1575 t^6)\, dt$ on the right-hand side.
   - *Counterexample & repair*: Disproved at $t = 0$ in `Papers.arxiv_2606_28619.erratum_example_integrand_sign_counterexample` (`ErrataCounterexamples.lean`); repaired in `Papers.arxiv_2606_28619.example_integrand_eq` (`JacobiIntegralExample.lean`).

5. **Section 3, Equation (21) (lines 330–333, intermediate Wronskian representation for $a = b = 1, n = 2$)**:
   - *Source text*: Prints $W_{\partial_\mu u, u}(x, 2) = \frac{1}{2}(x^2 - 1)^2 \Bigg\{-\Bigg[5 P_2^{(1,1)}(x) \left(\frac{\partial}{\partial \mu} P_\mu^{(2,2)}(x)\right)_{\mu=1} + P_1^{(2,2)}(x)\bigg[-P_2^{(1,1)}(x) + 5\left[\frac{\partial}{\partial \mu} P_\mu^{(1,1)}(x)\right]_{\mu=2}\bigg]\Bigg]\Bigg\}$.
   - *Discrepancy*: The outer minus sign negates both brackets instead of only the first term; expanding $W_{\partial_\mu u, u}(x, 2)$ and matching Equation (22) (line 343) requires $-5 P_2^{(1,1)}(x)[\partial_\mu P_\mu^{(2,2)}(x)]_{\mu=1} + P_1^{(2,2)}(x)[-P_2^{(1,1)}(x) + 5[\partial_\mu P_\mu^{(1,1)}(x)]_{\mu=2}]$.
   - *Counterexample & repair*: Disproved at $x = 1/2$ in `Papers.arxiv_2606_28619.erratum_example_wronskian_intermediate_sign_counterexample` (`ErrataCounterexamples.lean`); repaired in `Papers.arxiv_2606_28619.example_wronskian_intermediate_eq` (`JacobiIntegralExample.lean`).

6. **Section 4, Equation (23) (line 358, alternative hypergeometric representation around $(1+x)/2$)**:
   - *Source text*: States $P_\mu^{(a,b)}(x) = \frac{\Gamma(-b)}{\Gamma(\mu+1)\Gamma(-\mu-b)} {}_2F_1(-\mu, a+b+\mu+1, b+1, \frac{1+x}{2})$ for real order $\mu$ and $b \notin \mathbb{Z}$.
   - *Discrepancy*: By the ${}_2F_1$ linear transformation around $1 - z = (1+x)/2$ (DLMF 15.8.4), the full connection formula has two hypergeometric terms; the second term carries the factor $1/\Gamma(-\mu)$ and vanishes only at nonnegative integer orders $\mu = n \in \mathbb{N}$.
   - *Counterexample & repair*: Disproved at $\mu = 1/2, a = 1, b = -3/2 \notin \mathbb{Z}, x = 0$ in `Papers.arxiv_2606_28619.erratum_alt_rep_non_integer_order_counterexample` (`ErrataCounterexamples.lean`); proved at nonnegative integer orders $\mu = n \in \mathbb{N}$ for all $b \notin \mathbb{Z}$ (including negative integers $a$) in `Papers.arxiv_2606_28619.jacobiOrderExtAlt_natCast_eq_jacobiPoly` and `jacobiOrderExtAlt_natCast_eq` (`SpecialCases.lean`).

7. **Section 4, lines 392 and 405 (Chebyshev first- and second-kind order-derivative denominators)**:
   - *Source text*: Prints $\frac{1}{P_n^{(-1/2,-1/2)}(x)} \left[\frac{\partial}{\partial \mu} P_\mu^{(-1/2,-1/2)}(x)\right]_{\mu=n}$ on line 392 and $\frac{n+1}{P_n^{(1/2,1/2)}(x)} \left[\frac{\partial}{\partial \mu} P_\mu^{(1/2,1/2)}(x)\right]_{\mu=n}$ on line 405.
   - *Discrepancy*: Differentiating $T_\mu(x) = P_\mu^{(-1/2,-1/2)}(x) / P_\mu^{(-1/2,-1/2)}(1)$ and $U_\mu(x) = (\mu+1) P_\mu^{(1/2,1/2)}(x) / P_\mu^{(1/2,1/2)}(1)$ via the quotient rule leaves $P_n^{(\mp 1/2, \mp 1/2)}(1)$ (not $P_n^{(\mp 1/2, \mp 1/2)}(x)$, which vanishes at zeros of $T_n$ or $U_n$) in the denominator.
   - *Counterexample & repair*: Disproved at the non-singular point $n = 1, x = 1/2$ (where $P_1^{(-1/2,-1/2)}(1/2) = 1/4 \ne 0$ and $P_1^{(1/2,1/2)}(1/2) = 3/4 \ne 0$) in `Papers.arxiv_2606_28619.erratum_chebyshevT_denom_counterexample` and `erratum_chebyshevU_denom_counterexample` (`ErrataCounterexamples.lean`); repaired in `Papers.arxiv_2606_28619.hasDerivAt_chebyshevTOrderExt_natCast` and `hasDerivAt_chebyshevUOrderExt_natCast` (`SpecialCases.lean`).

## Source & Attribution

- **Title**: *Derivative of the Jacobi polynomials with respect to their order and applications to indefinite integration*
- **Author(s)**: Axel Schulze-Halberg
- **Copyright**: Copyright © 2026 Axel Schulze-Halberg (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2606.28619 (`arXiv:2606.28619v1`); arXiv math.GM (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Module Map

All declarations live inside `namespace Papers.arxiv_2606_28619` and are located in [`Papers/arxiv_2606_28619/`](Papers/arxiv_2606_28619/). Every theorem is proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- [`Defs.lean`](Papers/arxiv_2606_28619/Defs.lean): Real-order hypergeometric extension $P_\mu^{(a,b)}(x)$ (`jacobiOrderExt`), alternative representation around $(1+x)/2$ (`jacobiOrderExtAlt`), closed-form order derivative formula (`jacobiOrderDeriv`), Liouville Schrödinger gauge wavefunction (`jacobiSchrodingerSol`) and potential (`jacobiSchrodingerPotential`), parametric Wronskian (`paramWronskian`), and real-order extensions of Gegenbauer (`gegenbauerOrderExt`), Legendre (`legendreOrderExt`), and Chebyshev polynomials (`chebyshevTOrderExt`, `chebyshevUOrderExt`).
- [`OrderDerivative.lean`](Papers/arxiv_2606_28619/OrderDerivative.lean): Termwise order differentiation of ${}_2F_1(-\mu, a+b+\mu+1, a+1, (1-x)/2)$ at nonnegative integer orders $\mu = n \in \mathbb{N}$ via digamma difference/residue limits (`tendsto_digamma_sub_of_le`, `tendsto_sub_mul_digamma_sub_of_gt`) and ${}_3F_2$ tail reduction (`tail_series_eq_generalized3F2`), establishing `hasDerivAt_jacobiOrderExt_natCast` and `deriv_jacobiOrderExt_natCast`.
- [`SpecialCases.lean`](Papers/arxiv_2606_28619/SpecialCases.lean): Reduction of `jacobiOrderExt` to `Polynomial.jacobiPoly` (`jacobiOrderExt_natCast_eq_jacobiPoly`), finite Pochhammer sum expansion (`jacobiPoly_eval_eq_paper_sum`), the three elementary $n = 0$ specializations (`jacobiOrderDeriv_zero_neg_sub_three`, `jacobiOrderDeriv_zero_one_one`, `jacobiOrderDeriv_zero_neg_half_half`), integer-order agreement of `jacobiOrderExtAlt` for non-integer $b$ (`jacobiOrderExtAlt_natCast_eq`), and order derivatives of Gegenbauer, Legendre, and Chebyshev polynomials.
- [`WronskianIntegral.lean`](Papers/arxiv_2606_28619/WronskianIntegral.lean): General parametric Wronskian differentiation (`deriv_paramWronskian_eq`) and indefinite integral identity (`wronskian_integral_formula`), spatial derivatives and second-order ODE of `jacobiOrderExt` (`hasDerivAt_jacobiOrderExt_x`, `jacobiOrderExt_ode`), and Liouville Schrödinger gauge derivatives and ODE (`deriv_jacobiSchrodingerSol_x`, `deriv_jacobiSchrodingerSol_mu`, `jacobiSchrodingerSol_ode`, `deriv_jacobiSchrodingerPotential_mu`).
- [`JacobiWeightIntegral.lean`](Papers/arxiv_2606_28619/JacobiWeightIntegral.lean): Mixed-partial regularity of `jacobiSchrodingerSol` in $(x, \mu)$ and proof of the weighted Jacobi indefinite integral identity (`jacobi_weight_integral_eq_wronskian`).
- [`JacobiIntegralExample.lean`](Papers/arxiv_2606_28619/JacobiIntegralExample.lean): Complete closed-form evaluation of the Section 3 worked example $a = b = 1, n = 2$, including `jacobiOrderDeriv_two_two_one`, `jacobiOrderDeriv_one_one_two`, `example_wronskian_intermediate_eq`, `example_wronskian_eq`, and `example_integral_eq`.
- [`ErrataCounterexamples.lean`](Papers/arxiv_2606_28619/ErrataCounterexamples.lean): Explicit counterexamples on genuine carriers for the compiled formula discrepancies documented in `## Formalization Notes`.

## Scope

Every equation, special case, ODE transformation, Wronskian integral identity, worked example, and orthogonal-polynomial corollary in `jac_par.tex` (`arXiv:2606.28619v1`) is formalized. Where a compiled formula contains a sign, argument, denominator, or integer-order restriction discrepancy, `## Formalization Notes` documents the exact source location, [`ErrataCounterexamples.lean`](Papers/arxiv_2606_28619/ErrataCounterexamples.lean) provides a counterexample to the literal formula, and the main modules prove the amended statement.
