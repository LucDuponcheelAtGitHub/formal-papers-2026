# A Bessel-Zero Obstruction to Hyperbolic Complete Monotonicity of Noncentral Chi-Square Densities

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Domingos S. P. Salazar, *A Bessel-zero obstruction to hyperbolic complete monotonicity of noncentral chi-square densities* (`arXiv:2606.22066`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *A Bessel-zero obstruction to hyperbolic complete monotonicity of noncentral chi-square densities*
- **Author(s)**: Domingos S. P. Salazar
- **Copyright**: Copyright © 2026 Domingos S. P. Salazar (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2606.22066 (`arXiv:2606.22066v1`); arXiv math.PR (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Summary & Scope

Every formalizable definition, proposition, lemma, theorem, corollary, and remark in `arXiv:2606.22066` is formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) inside `namespace Papers.arxiv_2606_22066`:

- **${}_0F_1$-gamma deformation family and Poisson-gamma representation**: defines $p_{a,b,\theta}(x) = \frac{b^a e^{-\theta}}{\Gamma(a)} x^{a-1} e^{-bx} {}_0F_1(; a; b\theta x)$ on $(0, \infty)$, establishes its Poisson shape-mixture identity $p_{a,b,\theta}(x) = e^{-\theta}\sum_{m=0}^\infty \frac{\theta^m}{m!}\gamma_{a+m,b}(x)$ and unit mass on $(0, \infty)$, identifies the noncentral chi-square density $\chi_{\mu,\lambda}$ with $p_{\mu/2, 1/2, \lambda/2}$, and proves that central gamma densities ($\theta = 0$) are hyperbolically completely monotone (HCM).
- **Complete Bell polynomials, generalized Laguerre bridge, and Bessel-zero obstruction**: defines complete exponential Bell polynomials $\mathcal{B}_n$, proves the exponential derivative formula $(\exp \circ g)^{(n)} = (\exp \circ g)\mathcal{B}_n(g', \dots, g^{(n)})$, derives the entire signed generating function $\sum_{n=0}^\infty (-1)^n \mathcal{B}_n(d_1,\dots,d_n)\frac{t^n}{n!} = e^{bt}{}_0F_1(; a; -b\theta t) = \sum_{n=0}^\infty \frac{b^n}{(a)_n} L_n^{(a-1)}(\theta) t^n$, and constructs the explicit positive zero $t_0 = j_{a-1,1}^2 / (4 b \theta) > 0$ from the first positive zero $j_{a-1,1}$ of $J_{a-1}$.
- **Small-$u$ hyperbolic derivative asymptotics**: establishes the uniform $O(u^{n+1})$ expansion of $H_u^{(n)}(w) / H_u(w)$ on compact subintervals $[\alpha, \beta] \subset (2, \infty)$ using the hyperbolic Chebyshev polynomials $P_m(w) = v^m + v^{-m}$, deducing $(-1)^n \mathcal{B}_n(d_1,\dots,d_n) \ge 0$ whenever $p_{a,b,\theta}$ is HCM.
- **Main classification and probabilistic corollaries**: proves $p_{a,b,\theta} \in \mathrm{HCM} \iff \theta = 0$, deduces $\chi_{\mu,\lambda} \in \mathrm{HCM} \iff \lambda = 0$ (answering the range problem of Baricz, Prabhu K, Singh, and Vijesh), shows that fixed-rate Poisson shape-mixtures of HCM gamma densities fail to be HCM for $\theta > 0$, and derives the finite-order Laguerre sign violation $L_n^{(a-1)}(\theta) < 0$.

## Module & Section Correspondence

| Paper Item (`arXiv:2606.22066`) | Module | Key Lean Declarations (`Papers.arxiv_2606_22066`) |
|:--- |:--- |:--- |
| Section 1 & Eq. (`eq:p-abtheta`): ${}_0F_1$-gamma density $p_{a,b,\theta}$ | `Papers/arxiv-2606.22066/Density.lean` | `zeroOneF1GammaPDFReal`, `zeroOneF1GammaPDFReal_of_pos`, `zeroOneF1GammaPDFReal_zero_theta` |
| Proposition 1 (`prop:poisson-gamma`): Poisson-gamma mixture & density normalization | `Papers/arxiv-2606.22066/Density.lean` | `hasSum_poisson_mul_gammaPDFReal`, `zeroOneF1GammaPDFReal_eq_tsum_poisson_gamma`, `integral_Ioi_zeroOneF1GammaPDFReal_eq_one`, `integral_zeroOneF1GammaPDFReal_eq_one` |
| Section 1–2: Noncentral chi-square specialization & Definition 2 (HCM on $(2, \infty)$) | `Papers/arxiv-2606.22066/Density.lean` | `noncentralChiSquaredPDFReal_eq_zeroOneF1GammaPDFReal`, `isHyperbolicallyCompletelyMonotone_gammaPDFReal`, `isHyperbolicallyCompletelyMonotone_iff_contDiffOn_Ioi_two` |
| Section 3 (`eq:bell-def`, `eq:log-Fa`): Complete Bell polynomials & $\log {}_0F_1$ Taylor series | `Papers/arxiv-2606.22066/BellGenerating.lean` | `completeBellPoly`, `completeBellPoly_pow_mul`, `exists_bound_completeBellPoly_sub`, `iteratedDeriv_realExp_comp`, `logHypergeometric0F1Coeff`, `logHypergeometric0F1Coeff_one`, `exists_ball_log_hypergeometric0F1` |
| Lemma 1 (`lem:bell-generating`): Signed Bell generating function & Laguerre identity | `Papers/arxiv-2606.22066/BellGenerating.lean` | `bellObstructionSeq`, `hasSum_completeBellPoly_bellObstructionSeq_complex`, `hasSum_neg_one_pow_completeBellPoly_bellObstructionSeq`, `hasSum_genLaguerre_bellGenerator`, `neg_one_pow_completeBellPoly_eq_genLaguerre` |
| Lemma 2 (`lem:positive-zero`): Positive Bessel zero of signed generator | `Papers/arxiv-2606.22066/BellGenerating.lean` | `exists_pos_zero_signedBellGenerator` |
| Section 3 & Proposition 2 (`prop:bell-obstruction`): Hyperbolic polynomials $P_m$ & small-$u$ Bell obstruction | `Papers/arxiv-2606.22066/SmallUAsymptotics.lean` | `hyperbolicChebyshevPoly`, `eval_hyperbolicChebyshevPoly_of_two_lt`, `exists_uniform_bound_iteratedDeriv_hyperbolicProd_div`, `neg_one_pow_mul_completeBellPoly_nonneg_of_hcm` |
| Theorem 1 (`thm:main`, `sec:proof-main`): Bessel-zero obstruction for $p_{a,b,\theta}$ | `Papers/arxiv-2606.22066/MainTheorem.lean` | `not_isHyperbolicallyCompletelyMonotone_zeroOneF1GammaPDFReal`, `isHyperbolicallyCompletelyMonotone_zeroOneF1GammaPDFReal_iff` |
| Corollary 1 (`cor:noncentral-chi-square`): Noncentral chi-square HCM range | `Papers/arxiv-2606.22066/MainTheorem.lean` | `noncentralChiSquaredPDFReal_besselI_eq_zeroOneF1GammaPDFReal`, `isHyperbolicallyCompletelyMonotone_noncentralChiSquaredPDFReal_iff`, `isHyperbolicallyCompletelyMonotone_noncentralChiSquaredPDFReal_real_iff` |
| Corollary 2 (`cor:poisson-mixture-not-hcm`): Poisson shape-mixtures of gamma densities | `Papers/arxiv-2606.22066/MainTheorem.lean` | `poisson_gamma_mixture_not_hcm` |
| Section 5 Remark 1: Laguerre sign obstruction & finite-order derivative violation | `Papers/arxiv-2606.22066/MainTheorem.lean` | `exists_genLaguerre_eval_neg`, `exists_small_u_hyperbolicProd_deriv_sign_violation` |
| Top-level umbrella export | `Papers/arxiv-2606.22066.lean` | Re-exports `Density`, `BellGenerating`, `SmallUAsymptotics`, and `MainTheorem` |
