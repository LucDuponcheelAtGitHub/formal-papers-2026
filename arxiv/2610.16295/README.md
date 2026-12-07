# On the Complexity of Finding Stationary Points of $p$-th Order Hölder Smooth Functions in One Dimension

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Huanjian Zhou and Taiji Suzuki, *On the Complexity of Finding Stationary Points of $p$-th Order Hölder Smooth Functions in One Dimension* (`arXiv:2610.16295v1`, `arXiv:2610.16295`).

## Formalization Notes

Source: Huanjian Zhou and Taiji Suzuki, *On the Complexity of Finding Stationary Points of $p$-th Order Hölder Smooth Functions in One Dimension* (`arXiv:2610.16295`, `arXiv:2610.16295v1`).

None.

## Source & Attribution

- **Title**: *On the Complexity of Finding Stationary Points of $p$-th Order Hölder Smooth Functions in One Dimension*
- **Author(s)**: Huanjian Zhou, Taiji Suzuki
- **Copyright**: Copyright © 2026 Huanjian Zhou, Taiji Suzuki (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2610.16295 (`arXiv:2610.16295`, `arXiv:2610.16295v1`); arXiv math.OC (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

Every definition, algorithm, lemma, and theorem in `arXiv:2610.16295v1` (Sections 2–7 and Appendices A–F) is formalized inside `namespace Papers.arxiv_2610_16295` and proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no external megatheorems or conditional conjecture hypotheses.

The formalization covers:

1. **Function classes, local oracles, and adaptive query complexity (Section 2 & Appendix A)**:
   - One-dimensional $p$-th order Hölder smooth objectives $\mathcal{F}_{\mathcal{I},\boldsymbol{\beta}}(\mathbf{L},\Delta)$ (`MemHolderSmoothClass`), strict $\varepsilon$-stationarity $|f'(x)| < \varepsilon$ (`IsEpsStationary`), and all five local oracle models $\mathcal{O}^0, \mathcal{O}^1, \mathcal{O}^{0:1}, \mathcal{O}^{1:p}, \mathcal{O}^{0:p}$ (`oracle0`, `oracle1`, `oracle01`, `oracle1ToP`, `oracle0ToP`).
   - Adaptive deterministic and randomized query algorithms (`QueryAlgorithm`, `RandQueryAlgorithm`) and worst-case query complexities $\mathcal{C}_{\mathrm{det}}, \mathcal{C}_{\mathrm{rand}} \in \mathbb{N}_0 \cup \{+\infty\}$ (`detQueryComplexity`, `randQueryComplexity`).
   - Rescaling normalization (`lmm:normal`: `detQueryComplexity_normalization_oracle*` and `randQueryComplexity_normalization_oracle*`).
2. **Randomized derivative-only lower bound (Section 3 & Appendix B)**:
   - Periodic $C^p$ polynomial hard family (`randHardFun`, `lem:hard-family-properties`: `randHardFamily_properties`) and $\Omega_p(\min_{r\in\mathcal{I}} L_r^{1/\nu_r}\Delta^{(\nu_r-1)/\nu_r}\varepsilon^{-1})$ randomized lower bound against $\mathcal{O}^{1:p}$ and $\mathcal{O}^1$ (`thm:randomized-derivative-lower-bound`: `randomized_derivative_lower_bound_ofReal`, `randomized_derivative_lower_bound`).
3. **Deterministic derivative-only lower bound (Section 4 & Appendix C)**:
   - Convolved $C^\infty$ monotone hard family (`detHardFun`, `lmm:derivative-hard-family`: `detHardFamily_properties`) and $\Omega_{p,\boldsymbol{\beta}}(\min_{1\le r\le p} L_r^{1/(\nu_r-1)}\Delta\varepsilon^{-\nu_r/(\nu_r-1)})$ deterministic lower bound against $\mathcal{O}^{1:p}$ and $\mathcal{O}^1$ (`thm:deterministic-derivative-jet-lower`: `deterministic_derivative_lower_bound`, `deterministic_derivative_lower_bound_general`).
4. **Derivative-only upper bounds (Section 5 & Appendix D)**:
   - Piecewise Lagrange polynomial derivative approximation (`PiecewisePoly`, `lmm:derivative-interpolation`: `approxDerivativeTree_spec`, `derivative_interpolation_approx`), inverse-CDF importance sampling (`ImportanceSampling`), bracket refinement (`alg:refine-bracket`: `refineBracketTree`), deterministic and randomized derivative search (`alg:derivative-search`: `detDerivNormTree`, `randDerivNormAlg`), and matching $\mathcal{O}^1$ upper bounds (`thm:randomized-derivative-upper-bound`: `derivative_only_upper_bounds_uniform`, `derivative_only_upper_bounds`).
5. **Randomized full-information lower bound (Section 6 & Appendix E)**:
   - Smooth $C^\infty$ periodic hard family (`fullHardFun`, `lmm:randomized-hard-family`: `fullHardFamily_properties`), ternary full-jet indistinguishability, $3^N$ decision-tree leaf counting, and $\Omega_{p,\boldsymbol{\beta}}(\log(\min_{1\le r\le p} L_r^{1/\nu_r}\Delta^{(\nu_r-1)/\nu_r}\varepsilon^{-1}))$ randomized lower bound against $\mathcal{O}^{0:p}$ (`thm:randomized-full-jet-lower-bound`: `randomized_full_jet_lower_bound_ofReal`, `randomized_full_jet_lower_bound`, `randomized_full_jet_lower_bound_general`).
6. **Deterministic zeroth-order upper bound (Section 7 & Appendix F)**:
   - Equispaced function-value polynomial derivative estimation (`lmm:value-interpolation`: `approxValueTree_spec`, `value_interpolation_approx`), sign-and-secant bisection (`alg:secant-search`: `secantLoopTree`, `zerothOrderNormTree`), and $O_{\mathcal{I},\boldsymbol{\beta}}(1 + \log_+(\min_{r\in\mathcal{I}} L_r^{1/\nu_r}\Delta^{(\nu_r-1)/\nu_r}\varepsilon^{-1}))$ deterministic upper bound using $\mathcal{O}^0$ (`thm:deterministic-zeroth-order-upper`: `deterministic_zeroth_order_upper_bound_uniform`, `deterministic_zeroth_order_upper_bound`).

## Module Map

- `Papers/arxiv_2610_16295.lean` — Top-level umbrella module re-exporting all formalization modules.
- `Papers/arxiv_2610_16295/Defs.lean` — Smoothness classes, stationarity, local oracles, adaptive algorithms, query complexity, and non-convex class inhabitation.
- `Papers/arxiv_2610_16295/Mollifier.lean` — Polynomial Beta step `etaP`, compactly supported mollifier `mollifierPhi`, and smooth step `smoothStepPhi`.
- `Papers/arxiv_2610_16295/Normalization.lean` — Rescaling equivalences and `lmm:normal` across all five oracle models.
- `Papers/arxiv_2610_16295/QueryProg.lean` — Compositional `QueryTree` combinators, `QueryAlgorithm` compilation, and `ℝ≥0∞` complexity bound principles.
- `Papers/arxiv_2610_16295/RandomizedDerivativeLower.lean` — Section 3 & Appendix B (`lem:hard-family-properties`, `thm:randomized-derivative-lower-bound`).
- `Papers/arxiv_2610_16295/DeterministicDerivativeLower.lean` — Section 4 & Appendix C (`lmm:derivative-hard-family`, `thm:deterministic-derivative-jet-lower`).
- `Papers/arxiv_2610_16295/Interpolation.lean` — Equispaced Lagrange interpolation, `PiecewisePoly`, `lmm:derivative-interpolation`, and `lmm:value-interpolation`.
- `Papers/arxiv_2610_16295/ImportanceSampling.lean` — Inverse-CDF quantile sampling on $[0, 1]^N$ and product-measure hit probability bounds.
- `Papers/arxiv_2610_16295/DerivativeUpper.lean` — Section 5 & Appendix D.1 (`alg:refine-bracket`, `alg:derivative-search`, `thm:randomized-derivative-upper-bound`).
- `Papers/arxiv_2610_16295/FullInfoLower.lean` — Section 6 & Appendix E (`lmm:randomized-hard-family`, `thm:randomized-full-jet-lower-bound`).
- `Papers/arxiv_2610_16295/ZerothOrderUpper.lean` — Section 7 & Appendix F.2 (`alg:secant-search`, `thm:deterministic-zeroth-order-upper`).
- `## Formalization Notes` — Statement discrepancy log (`None.`).
