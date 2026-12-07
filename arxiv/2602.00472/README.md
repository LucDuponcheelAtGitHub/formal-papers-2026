# A note on Leibniz rule for difference quotient (`arXiv:2602.00472`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 under standard Lean axioms of *A note on Leibniz rule for difference quotient* by Taekyun Kim and Dae San Kim (`arXiv:2602.00472`).

## Scope

All results in Section 1 of `arXiv:2602.00472`—including the difference-quotient product rule, the $r$-th order two-function Leibniz rule (Theorem 1.1), its $\lambda \to 0$ limit to the classical Leibniz rule (Remark 1.2), the multiplicative shift operator $L_\lambda = I + \lambda \delta_\lambda$, operator power identities for $\delta_\lambda^r$ and $L_\lambda^k$, the $r$-th order $n$-fold product Leibniz rule (Theorem 1.3) and its explicit and fully expanded $(r,n) = (1,3)$ and $(2,3)$ specializations, two-way binomial inversion, and the formal and analytic exponential generating function characterization $\bar{A}_n(t) = e^t A_n(t)$ (Remark 1.4)—are formalized without `sorry`.

## Module Overview

- [`Papers/arxiv_2602_00472.lean`](Papers/arxiv_2602_00472/): Umbrella module re-exporting all formalization modules for `arXiv:2602.00472`.
- [`Papers/arxiv_2602_00472/LeibnizRule.lean`](Papers/arxiv_2602_00472/LeibnizRule.lean):
  - Difference quotient $(\delta_\lambda f)(x) = (f(x + \lambda) - f(x)) / \lambda$ and $\mathbb{C}$-linearity (`diffQuot`, `diffQuotLinearMap`, `diffQuot_add`, `diffQuot_smul`, eq. `(1)`).
  - Difference-quotient product rule $\delta_\lambda(fg) = \lambda(\delta_\lambda f)(\delta_\lambda g) + (\delta_\lambda f)g + f(\delta_\lambda g)$ (`diffQuot_mul_apply`, `diffQuot_mul`, eqs. `(2)`–`(3)`).
  - Higher-order Leibniz rule for two functions (`diffQuot_mul_iterate_term`, `sum_choose_diffQuot_mul_step`, `iterate_diffQuot_mul`, `iterate_diffQuot_mul_apply`, Theorem 1.1, eqs. `(4)`–`(7)`) and unshifted forward-difference bridge (`iterate_diffQuot_mul_eq_tauCeti_unshifted`).
  - Limit as $\lambda \to 0$ ($\lambda \neq 0$) recovering the classical Leibniz rule for $C^r$ functions (`tendsto_iterate_diffQuot_nhdsWithin_zero`, `tendsto_leibniz_diffQuot_sum`, `classical_leibniz_of_diffQuot_limit`, Remark 1.2).
- [`Papers/arxiv_2602_00472/MultifoldLeibniz.lean`](Papers/arxiv_2602_00472/MultifoldLeibniz.lean):
  - Shift operator $L_\lambda = I + \lambda \delta_\lambda$ (`shiftOp`, `shiftOpLinearMap`, `shiftOp_eq_translate`, eq. `(8)`), equivalence between $L_\lambda(fg) = L_\lambda(f)L_\lambda(g)$ and the product rule (`shiftOp_mul_eq_iff_diffQuot_mul`, `shiftOp_mul`), and multiplicativity over finite products (`iterate_shiftOp_mul`, `iterate_shiftOp_prod`, eq. `(9)`).
  - Operator power identities and binomial expansions of $\delta_\lambda^r$ and $L_\lambda^k$ (`diffQuotLinearMap_eq_inv_smul_sub_one`, `diffQuotLinearMap_pow_eq_inv_pow_smul_sub_one_pow`, `shiftOpLinearMap_eq_one_add_smul`, `shiftOpLinearMap_pow_eq_one_add_smul_pow`, `iterate_diffQuot_eq_inv_pow_smul_sum_shiftOp`, `iterate_shiftOp_eq_sum_choose`, eq. `(10)`), the $n$-fold product Leibniz rule (`iterate_diffQuot_prod`, `iterate_diffQuot_prod_apply`, `iterate_diffQuot_prod_expanded`, Theorem 1.3, eq. `(11)`), and explicit and fully expanded $(r,n) = (1,3)$ and $(2,3)$ evaluations (`diffQuot_prod_three`, `iterate_diffQuot_two_prod_three`, `iterate_diffQuot_two_prod_three_expanded`).
  - Two-way binomial inversion (`lam_pow_smul_iterate_diffQuot_prod`, `lam_pow_smul_iterate_diffQuot_prod_eq_sum_shiftOp_prod`, `binomial_inversion`, `binomial_inversion_iff`, `iterate_shiftOp_prod_eq_sum_choose`, Remark 1.4, eqs. `(12)`–`(13)`), formal and analytic exponential generating function characterizations $\bar{A}_n(t) = e^t A_n(t)$ (`coeff_diffQuotProdEGF`, `coeff_shiftOpProdEGF`, `shiftOpProdEGF_eq_exp_mul_diffQuotProdEGF`, `egf_eq_exp_mul_iff_binomial`, `hasSum_shiftOp_egf_of_summable_norm`, `tsum_shiftOp_egf_of_bounded`), and a smooth bounded oscillatory intended-domain witness (`intended_domain_oscillatory_witness`).
- `## Formalization Notes`: Record of source discrepancies (`None.`).

## Source Correspondence

All declarations correspond to `NoteLeibniz3.tex` (`arXiv:2602.00472`):

| Source Reference | Lean Declaration(s) | Module |
|:--- |:--- |:--- |
| Section 1, eq. `(1)` | `diffQuot`, `diffQuotLinearMap`, `diffQuot_add`, `diffQuot_smul` | `LeibnizRule.lean` |
| Section 1, eqs. `(2)`–`(3)` | `diffQuot_mul_apply`, `diffQuot_mul_apply_expand`, `diffQuot_mul` | `LeibnizRule.lean` |
| Section 1, Theorem 1.1, eqs. `(4)`–`(7)` | `diffQuot_mul_iterate_term`, `sum_choose_diffQuot_mul_step`, `iterate_diffQuot_mul`, `iterate_diffQuot_mul_apply` | `LeibnizRule.lean` |
| Section 1, Remark 1.2 | `tendsto_iterate_diffQuot_nhdsWithin_zero`, `tendsto_leibniz_diffQuot_sum`, `classical_leibniz_of_diffQuot_limit` | `LeibnizRule.lean` |
| Section 1, eq. `(8)` | `shiftOp`, `shiftOp_eq_translate`, `shiftOp_mul_eq_iff_diffQuot_mul`, `shiftOp_mul` | `MultifoldLeibniz.lean` |
| Section 1, eq. `(9)` | `iterate_shiftOp_mul`, `iterate_shiftOp_prod` | `MultifoldLeibniz.lean` |
| Section 1, eq. `(10)`, $(1,3)$ & $(2,3)$ examples | `diffQuotLinearMap_eq_inv_smul_sub_one`, `diffQuotLinearMap_pow_eq_inv_pow_smul_sub_one_pow`, `shiftOpLinearMap_eq_one_add_smul`, `shiftOpLinearMap_pow_eq_one_add_smul_pow`, `iterate_diffQuot_eq_inv_pow_smul_sum_shiftOp`, `iterate_shiftOp_eq_sum_choose`, `diffQuot_prod_three`, `iterate_diffQuot_two_prod_three`, `iterate_diffQuot_two_prod_three_expanded` | `MultifoldLeibniz.lean` |
| Section 1, Theorem 1.3, eq. `(11)` | `iterate_diffQuot_prod`, `iterate_diffQuot_prod_apply`, `iterate_diffQuot_prod_expanded` | `MultifoldLeibniz.lean` |
| Section 1, Remark 1.4, eqs. `(12)`–`(13)` | `lam_pow_smul_iterate_diffQuot_prod`, `lam_pow_smul_iterate_diffQuot_prod_eq_sum_shiftOp_prod`, `binomial_inversion`, `binomial_inversion_iff`, `iterate_shiftOp_prod_eq_sum_choose`, `coeff_diffQuotProdEGF`, `coeff_shiftOpProdEGF`, `shiftOpProdEGF_eq_exp_mul_diffQuotProdEGF`, `egf_eq_exp_mul_iff_binomial`, `hasSum_shiftOp_egf_of_summable_norm`, `tsum_shiftOp_egf_of_bounded` | `MultifoldLeibniz.lean` |

## Source & Attribution

- **Title**: *A note on Leibniz rule for difference quotient*
- **Author(s)**: Taekyun Kim, Dae san Kim
- **Copyright**: Copyright © 2026 Taekyun Kim, Dae san Kim (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2602.00472 (`arXiv:2602.00472v1`); arXiv math.NT (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
