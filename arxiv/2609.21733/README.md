# An Explicit Counterexample to the Hinrichs--Vybíral Conjecture

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Jan Vybíral, *An explicit counterexample to the Hinrichs--Vybíral conjecture* (`arXiv:2609.21733`).

## Source & Attribution

- **Title**: *An explicit counterexample to the Hinrichs--Vybiral conjecture*
- **Author(s)**: Jan Vybiral
- **Copyright**: Copyright © 2026 Jan Vybiral (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.21733 (`arXiv:2609.21733v1`); arXiv math.FA (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All results are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), building on `Mathlib` and `TauCeti` (`TauCeti.IsPositiveDefiniteSub`). Every theorem, proposition, construction, and intermediate proof step from the compiled source (`HV_Conjecure.tex`) is formalized inside `namespace Papers.arxiv_2609_21733`.

## Module Map

- [`Papers/arxiv_2609_21733.lean`](Papers/arxiv_2609_21733/): Root umbrella module re-exporting all submodules.
- [`Papers/arxiv_2609_21733/Defs.lean`](Papers/arxiv_2609_21733/Defs.lean): Difference-kernel matrices `kernelMatrix` and `realKernelMatrix`, the all-ones matrix `allOnesMatrix`, positive definiteness (`IsRealPositiveDefinite`) and quadratic-form / Loewner-order characterizations, `HinrichsVybiralConjecture`, elementary symmetric polynomials `elemSymm`, the polynomial `counterexamplePoly` $P(y)$, the trigonometric polynomial `counterexampleFun` $f(x)$, the eight points `counterexamplePoints` $x_0, \dots, x_7$, and the weights `counterexampleWeights` $c_0, \dots, c_7$.
- [`Papers/arxiv_2609_21733/MultiaffineCube.lean`](Papers/arxiv_2609_21733/MultiaffineCube.lean): Multiaffine interpolation on $[-1, 1]^d$, Walsh–Fourier orthogonality on $\{-1, 1\}^d$, the vertex generating identity $\sum_{k=0}^d E_k(\varepsilon) t^k = (1 + t)^{d - r}(1 - t)^r$, Newton's identities on $\{-1, 1\}^d$, and the exact vertex formula $P(\varepsilon) = (r - 2)(r - 3)(r - 7)(r - 10) / 420$ on $\{-1, 1\}^7$.
- [`Papers/arxiv_2609_21733/SquaredBound.lean`](Papers/arxiv_2609_21733/SquaredBound.lean): Proposition 2 (`normSq_isPositiveDefiniteSub_hvBound`), establishing $K_{|g|^2}(X) \succeq \frac{1}{r} J_n \succeq \frac{1}{n} J_n$ for normalized positive definite functions $g$ where $r = \mathrm{rank}(K_g(X))$, convex-combination stability (`convex_comb_preserves_hvBound`), Novak's quadrature kernel (`novakKernel_hvBound`), and the general-$d$ symmetric multiaffine star-configuration quadratic form (`symmCosineTestFun_star_quadForm`).
- [`Papers/arxiv_2609_21733/Counterexample.lean`](Papers/arxiv_2609_21733/Counterexample.lean): Cosine-product Fourier expansion (`prod_cos_eq_fourier_sum`), verification that $f$ is bounded, continuous, nonnegative, positive definite, and satisfies $f(0) = 1$, explicit evaluation of the $8 \times 8$ kernel matrix and the quadratic-form violation $-1/10$ (`main_counterexample_theorem`), refutation of the conjecture (`not_hinrichsVybiralConjecture`), the strictly positive perturbation $f_\delta = (1 - \delta) f + \delta$ for $0 < \delta < 1/316$ (`perturbedCounterexampleFun_loewner_violation`), and non-representability of $f$ as $|g|^2$ (`counterexampleFun_ne_normSq`) or as a convex combination of normalized squared positive definite functions (`counterexampleFun_ne_convex_comb_normSq`).
