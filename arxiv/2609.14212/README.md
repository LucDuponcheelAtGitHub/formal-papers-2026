# Gaussian Normalized Coordinates and Risk-Neutral CDF Deformations

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Jian Sun**, *"Gaussian Normalized Coordinates and Risk-Neutral CDF Deformations"*, `arXiv:2609.14212v1` (2026).

## Formalization Notes

None. Every compiled theorem, proposition, corollary, and example in `arXiv:2609.14212v1` (`Gaussian_Normalized_Coordinates.tex`) holds as stated under the paper's standing regularity and orientation assumptions.

## Source & Attribution

- **Title**: *Gaussian Normalized Coordinates and Risk-Neutral CDF Deformations*
- **Author(s)**: Jian Sun
- **Copyright**: Copyright © 2026 Jian Sun (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.14212 (`arXiv:2609.14212v1`); arXiv q-fin.MF (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every theorem in this formalization is proved in Lean 4 under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s, zero custom axioms, zero open-conjecture hypotheses, and zero external `megatheorem`s.

- **Covered mathematical content**: All definitions, identities, propositions, theorems, corollaries, examples, and proofs across Sections 1–7 of `arXiv:2609.14212v1`, including:
  - General Gaussian CDF deformation $\eta(z) = (h(z) - \Phi(z)) / \phi(z)$ and density deformation $\mathcal{M}_z(\eta) = 1 + \eta'(z) - z\,\eta(z)$, complete characterization of $\mathcal{M}_z(\eta) \ge 0$ via CDF monotonicity and unit-mass Gaussian-relative density reconstruction, digital Mills-ratio barriers $-R(-z) \le \eta(z) \le R(z)$, and classification of zero-density curves $\eta_c(z) = (c - \Phi(z)) / \phi(z)$ (Section 2).
  - Measure-theoretic European call/put payoff expectations, Radon–Nikodym share measure, put-call parity, share-measure put decomposition, and Breeden–Litzenberger right-derivative theorems in strike and log-moneyness coordinates (Sections 3–4).
  - Bachelier normalized coordinates $y(K) = (K - F) / s(K)$, identification $\eta(y) = s'(K(y))$, reciprocal implied scale $q(y) = 1 / s(K(y))$, linear operator $\mathcal{L}q = q'' + y\,q' - q$, linear butterfly convexity criterion $C''(K) \ge 0 \iff \mathcal{L}q(y) \le 0$, fundamental pair $(c, p)$ with Wronskian $W(c, p)(y) = \phi(y) > 0$, constant normal volatility benchmark, and an explicit non-Gaussian skewed witness (Section 3).
  - Black Fukasawa coordinates $a(k) = k / v(k) - v(k) / 2$ and $b(k) = k / v(k) + v(k) / 2$, simultaneous pricing-measure and share-measure CDF deformations for $\eta(k) = v'(k)$, two-sided Mills-ratio barriers, Black butterfly factor identity $b'(k)\,m_b(b(k)) = a'(k)\,m_a(a(k)) = v''(k) + v(k)\,a'(k)\,b'(k)$, constant Black volatility benchmark, skewed smile witness, and one-coordinate reconstruction formulas (Sections 4–5).
  - 2D Implicit Function Theorem construction for Bachelier implied-volatility surfaces, Bachelier and Black Dupire local-variance formulas, Bachelier and Black calendar monotonicity equivalences, the Section 7 Black–Bachelier deformation dictionary, and an explicit non-Gaussian skewed surface witness (Sections 6–7).
- **Statement discrepancies**: None (see `## Formalization Notes`).

## Section-to-Module Mapping

| Paper section (`arXiv:2609.14212v1`) | Lean module | Key declarations (`namespace Papers.arxiv_2609_14212`) |
|:--- |:--- |:--- |
| Section 2 (Theorem 2.1, Proposition 2.2, Proposition 2.3) | `Papers/arxiv-2609.14212/GaussianDeformation.lean` | `stdNormPDF`, `stdNormCDF`, `millsRatio`, `gaussianCDFDeformation`, `cdfFromGaussianDeformation`, `gaussianDensityDeformation`, `zeroDensityCurve`, `gaussian_cdf_density_deformation`, `eq_stdNormCDF_iff_gaussianCDFDeformation_eq_zero`, `gaussianDensityDeformation_nonneg_iff_monotone`, `gaussianDensityDeformation_integrable_and_integral_eq_one`, `cdf_and_deformation_of_densityRatio`, `cdf_bounds_iff_millsRatio_bounds`, `gaussianDensityDeformation_eq_zero_iff`, `gaussianDensityDeformation_eq_zero_on_convex_iff` |
| Sections 3–4 (Measure-theoretic option pricing & Breeden–Litzenberger) | `Papers/arxiv-2609.14212/BreedenLitzenberger.lean` | `callExpectation`, `putExpectation`, `shareMeasure`, `putExpectation_sub_callExpectation`, `isProbabilityMeasure_shareMeasure`, `putExpectation_eq_mul_prob_sub_shareMeasure`, `hasDerivWithinAt_callExpectation_Ioi`, `one_add_deriv_callExpectation_eq_prob`, `hasDerivWithinAt_callExpectation_exp_Ioi`, `one_add_exp_neg_mul_deriv_callExpectation_exp`, `putExpectation_exp_eq_mul_prob_sub_shareMeasure` |
| Section 3 (Proposition 3.1, Proposition 3.2, Theorem 3.3, Proposition 3.4, Example 3.5) | `Papers/arxiv-2609.14212/Bachelier.lean` | `bachelierCallKernel`, `bachelierPutKernel`, `bachelierCoord`, `bachelierCallPrice`, `bachelierPutPrice`, `hasDerivAt_bachelierCallPrice`, `bachelier_cdf_deformation`, `bachelier_prob_cdf_deformation`, `bachelierLinearOp`, `bachelierStrikeFromQ`, `bachelier_reciprocal_scale_of_inverse`, `bachelier_reciprocal_scale`, `bachelier_linear_butterfly_criterion`, `wronskian_bachelierCallKernel_bachelierPutKernel`, `bachelierLinearOp_eq_zero_on_convex_iff`, `bachelierLinearOp_eq_zero_iff`, `bachelier_const_volatility_example`, `bachelier_skewed_witness` |
| Sections 4–5 (Proposition 4.1, Theorem 4.2, Example 4.3, Proposition 5.1) | `Papers/arxiv-2609.14212/Black.lean` | `fukasawaA`, `fukasawaB`, `stdNormPDF_fukasawaA`, `blackCallPrice`, `blackPutPrice`, `black_analytic_cdf_deformations`, `black_cdf_deformations`, `black_millsRatio_bounds`, `blackButterflyFactor`, `black_density_deformation`, `black_const_volatility_example`, `black_skewed_witness`, `blackVolFromFukasawaA`, `logStrikeFromFukasawaA`, `logStrikeFromBlackVol`, `black_one_coordinate_deformation`, `black_reconstruction_ode`, `black_reconstruction_ode_iff` |
| Sections 6–7 (Proposition 6.1, Corollary 6.2, Proposition 6.3, Corollary 6.4, Black–Bachelier dictionary) | `Papers/arxiv-2609.14212/LocalVolatility.lean` | `bachelierSurfaceMap`, `bachelierSurfaceEquiv`, `bachelierSurfaceLocalInv`, `bachelierCoordSurface`, `bachelierCallSurface`, `bachelier_surface_implicit`, `bachelier_local_variance`, `bachelier_calendar_monotonicity`, `blackCallOfVol`, `hasDerivAt_blackCallOfVol`, `blackCallSurface`, `deriv_deriv_blackCallPrice_sub`, `black_local_variance`, `black_calendar_monotonicity`, `black_bachelier_dictionary`, `skewed_surface_witness` |
