# Wallis-Type Products with Polynomial Exponents and the Dirichlet Beta Function at Negative Integers

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Joshua W. E. Farrell's paper *Wallis-type products with polynomial exponents and the Dirichlet beta function at negative integers* (`arXiv:2608.29741`).

All results in this formalization are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Wallis-type products with polynomial exponents and the Dirichlet beta function at negative integers*
- **Author(s)**: Joshua W. E. Farrell
- **Copyright**: Copyright © 2026 Joshua W. E. Farrell (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2608.29741 (`arXiv:2608.29741v1`); arXiv math.NT (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

Every compiled definition, lemma, proposition, theorem, example, and mathematical remark in `beta-conjecture-proof.tex` is formalized in `namespace Papers.arxiv_2608_29741` and re-exported by `Papers/arxiv_2608_29741.lean`. In addition, the paper's sketched even top-power moment defect identity (Section 8) and even-$n$ divergence argument (Remark 11.2) are proved completely.

In classical analysis, convergence of an infinite product means convergence of partial products to a **nonzero** finite limit (equivalently, summability of termwise logarithms). For even $n \ge 2$, Remark 11.2 is formalized both as non-summability of the binomial-weighted block-logarithm series (`eulerianProd_log_series_diverges_of_even`) and as nonexistence of any nonzero product limit (`eulerianProd_not_hasProd_ne_zero_of_even`). The finite gamma template identity `main_finite_template` holds for all $n \in \mathbb{N}$ (generalizing $n \ge 1$ to include $n = 0$).

## Module Map

### Paper Modules (`Papers/arxiv_2608_29741/`)

| Module | Source Coverage | Key Public Declarations (`Papers.arxiv_2608_29741`) |
| :--- | :--- | :--- |
| `Part1Products.lean` | Part I, §§2–3: Gamma & Barnes $G$ Weierstrass products, Type-1 and Type-2 products, double product, Type-1→Type-2 analogue finder, and explicit evaluations | `gamma_add_one_weierstrass`, `gamma_weierstrass`, `type1_product`, `type1_product_alt`, `wallis_product`, `golden_ratio_product`, `nestedRadical`, `nested_radical_product`, `rational_pq_product`, `barnesG_weierstrass`, `catalanConstant_eq_tsum`, `hasSum_catalanConstant`, `glaisherKinkelinConstant_eq`, `type2_product`, `exponential_catalan_product`, `type2_rational_product`, `type2_double_product`, `root2_type2_product`, `type1_to_type2_analogue`, `wallis_type2_product` |
| `Part1PolynomialPowers.lean` | Part I, §§4–5: Vigneras multiple gamma bridge, Type-$N$ products (standard, shifted, weighted), binomial criterion, analogue finder, shift lemma, and $\pi^{M!}$ family | `multGamma_one`, `multGamma_two`, `multGamma_eval_one`, `multGamma_succ_add_one`, `typeN_product`, `typeN_product_weighted`, `typeN_product_shifted`, `typeN_product_shifted_weighted`, `binomial_power_sum_criterion`, `gamma_eq_prod_multGamma`, `typeN_analogue_finder`, `wallisBlock`, `wallis_typeN_product`, `sameBlockW`, `same_block_exp1`, `same_block_exp_k`, `same_block_exp_quad`, `shift_type_lemma`, `square_exponent_product`, `cube_exponent_pi6_product`, `pi_factorial_power_products` |
| `Defs.lean` | Part II, §§6–8: generalized Eulerian weights $T(n,k)$, slots $u_k, v_k$, template $\mathcal{S}_n$, block ratio $B_{n,k}$, product $P_n$, and FE coefficients/remainders | `eulerianT`, `uSlot`, `vSlot`, `finiteTemplate`, `blockRatio`, `blockLog`, `eulerianProd`, `feCoeff`, `feRem`, `expansionCoeff` |
| `EulerianToolkit.lean` | Part II, §8: $T$-sum identities, moment vanishing, $\beta(-n)$ values, even top-power defect, odd top power, quarter-integer FE expansion, rational tail cancellation, closed $A_{m,r}$, and binomial $E_{\ell,b}$ | `sum_eulerianT`, `eulerianT_moment_eq_zero`, `eulerianT_low_power_sum`, `beta_neg_nat`, `eulerNumber_two_mul_ne_zero`, `eulerianT_top_power_defect`, `eulerianT_top_power_odd`, `eulerianT_top_power_shift`, `multGamma_quarter_expansion`, `feRem_closed_form`, `rational_tail_cancellation`, `feCoeff_closed_form`, `finiteTemplate_eq_expansionCoeff`, `expansionCoeff_one_eq_binomial`, `expansionCoeff_three_eq_binomial` |
| `QuarterIntClosure.lean` | Part II, §§9–10: Duke side $\mathcal{D}_n$, Duke–Imamoğlu formula, $\beta'(-1)=2K/\pi$, $n=1$ base case, Eulerian–Duke binomial identity, and $\mathcal{S}_n = \mathcal{D}_n$ closure | `dukeSide`, `dukePoly_two_one`, `dukePoly_two_two`, `duke_imamoglu_LFunction_formula`, `dukeSide_eq_beta_deriv_add`, `deriv_betaLFunction_neg_one_eq_catalan`, `expansionCoeff_base_case`, `eulerian_duke_binomial_one`, `eulerian_duke_binomial_three`, `expansionCoeff_eq_dukePoly_one`, `expansionCoeff_eq_dukePoly_three`, `finiteTemplate_eq_dukeSide` |
| `MainTheorems.lean` | Part II, §§6, 11–12: finite gamma template theorem, odd-$n$ absolute convergence, even-$n$ divergence, Type-$N$ evaluation, normal form, and odd-$n$ beta product | `main_finite_template`, `eulerianProd_summable_abs_log_of_odd`, `eulerianProd_hasProd_of_odd`, `eulerianProd_pos_of_odd`, `eulerianProd_log_eq_tsum_of_odd`, `eulerianProd_log_series_diverges_of_even`, `eulerianProd_not_hasProd_ne_zero_of_even`, `typeN_product_odd`, `log_eulerianProd_eq_finiteTemplate_of_odd`, `main_odd_product`, `main_odd_product_complex`, `main_odd_one_eq_exponential_catalan`, `exponential_catalan_product_eq_exp_beta_deriv` |

### Reusable Background Infrastructure (`PaperLib/`)

| Module | Mathematical Content |
| :--- | :--- |
| `PaperLib/Analysis/SpecialFunctions/MultipleGamma/Basic.lean` | Vigneras/Barnes/Choi–Srivastava multiple gamma functions $\Gamma_n(z)$ and $\Gamma_n(z)^{-1}$, Weierstrass product, shift equation, positivity, smoothness, and log-derivative series |
| `PaperLib/NumberTheory/LSeries/HurwitzEulerMaclaurin.lean` | Positively shifted Hurwitz zeta $\zeta(s, x)$, Euler–Maclaurin analytic continuation, Bernoulli evaluations at negative integers, and $x$-derivatives of $\partial_s \zeta(s, x)\big|_{s = 1 - k}$ |
| `PaperLib/Analysis/SpecialFunctions/MultipleGamma/Adamchik.lean` | Duke polynomials $D_{k,\ell}(z)$, binomial recombination, Adamchik's identity on $(0, \infty)$, and the Duke–Imamoğlu formula for Dirichlet $L$-functions |
| `PaperLib/NumberTheory/LSeries/BetaNegativeValues.lean` | Conductor-$4$ primitivity, Gauss sum, root number, Hurwitz zeta decomposition, $L(0, \chi_4) = 1 / 2$, and negative-integer Euler-number evaluations $L(-n, \chi_4) = E_n / 2$ for the modulo-$4$ Dirichlet beta $L$-function |
| `PaperLib/Analysis/SpecialFunctions/BarnesGRatio.lean` | Definite Catalan log-trigonometric and log-Gamma integrals on $[0, \pi / 4]$ and $[1 / 4, 3 / 4]$, and the exact logarithmic Barnes $G(3/4)/G(1/4)$ ratio |
