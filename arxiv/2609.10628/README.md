# Convexity of a Ratio Function Involving Polygamma Functions and Monotonicity of the Sectional Curvature of the Fisher--Rao Manifold

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Feng Qi**, *Convexity of a ratio function involving polygamma functions and monotonicity of the sectional curvature of the Fisher--Rao manifold*, `arXiv:2609.10628v2` (`Alice-curv-decr.tex`).

## Formalization Notes

Source: Feng Qi, *Convexity of a ratio function involving polygamma functions and monotonicity of the sectional curvature of the Fisher--Rao manifold*, `arXiv:2609.10628v2` (`Alice-curv-decr.tex`).

None.

## Source & Attribution

- **Title**: *Convexity of a ratio function involving polygamma functions and monotonicity of the sectional curvature of the Fisher--Rao manifold*
- **Author(s)**: Feng Qi
- **Copyright**: Copyright © 2026 Feng Qi (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.10628 (`arXiv:2609.10628v2`); arXiv math.GM (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All results in this formalization are proved unconditionally in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), including the cited polygamma Turán ratio monotonicity and range theorem (`Real.strictAntiOn_polygammaTuranRatio`, `Real.range_polygammaTuranRatio_Ioi`) and the sharp trigamma--tetragamma bound `-1 < ψ''(x) / (ψ'(x))^2 < 0` (`Real.strictAntiOn_polygamma_two_div_polygamma_one_sq`, `Real.range_polygamma_two_div_polygamma_one_sq_Ioi`) established in `PaperLib.Analysis.SpecialFunctions.DigammaBounds.PolygammaTuranRatio`. Open Conjecture 1.1 (`Papers.arxiv_2609_10628.fisherRaoLowerBoundConjecture`) is formalized as a `Prop` definition together with its reduction to the monotonicity of `Q(x, y)` in Remark 4.3 (`Papers.arxiv_2609_10628.antitoneOn_curvatureReductionRatio_implies_monotone`).

## Module Map

- [`Papers/arxiv-2609.10628.lean`](Papers/arxiv_2609_10628/): Root umbrella re-exporting all formalization modules under `namespace Papers.arxiv_2609_10628`.
- [`Papers/arxiv-2609.10628/RatioConvexity.lean`](Papers/arxiv_2609_10628/RatioConvexity.lean): General strict convexity criterion for the shifted ratio $F_a(x) = 1 / (1 - f(x + a) / f(x))$ on $(0, \infty)$ (Lemma 2.1, `strictConvexOn_shiftedRatio`), monotonicity of $\coth z$ and $z \coth z$ on $(0, \infty)$, and counterexamples $f(x) = x^{-1/2}$ and $f(x) = x^{-1}$ showing sharpness of $H'(x) < 1$ (Remark 2.1).
- [`Papers/arxiv-2609.10628/PolygammaRatio.lean`](Papers/arxiv_2609_10628/PolygammaRatio.lean): Strict convexity and strict increase of $\Phi_{n,\alpha}(x) = 1 / (1 - \psi^{(n)}(x + \alpha) / \psi^{(n)}(x))$ on $(0, \infty)$ for $n \ge 1$ and $\alpha > 0$ (Lemma 2.2, `strictConvexOn_polygammaRatio`, `strictMonoOn_polygammaRatio`), third-order polygamma quotient inequality (Remark 2.2, `polygamma_quotient_ineq`), alternative Laplace-transform monotonicity proof (Remark 2.4, `strictMonoOn_polygammaRatio_of_laplace`), duplication identities for $\psi'(2x)$ and $\psi''(2x)$, and strict increase and exact range $(0, 2)$ of the third factor in $\mathcal{K}(x)$ (`curvatureThirdFactor`).
- [`Papers/arxiv-2609.10628/SectionalCurvature.lean`](Papers/arxiv_2609_10628/SectionalCurvature.lean): Positive-definite Fisher--Rao metric tensor on $M = (0, \infty) \times (0, \infty)$ (`betaFisherMetric`, `betaFisherMetric_posDef`), sectional curvature $K(x, y)$ (`fisherRaoSectionalCurvature`, `brioschiCurvature_betaFisherMetric_eq`, `fisherRaoSectionalCurvature_neg`), Conjecture 1.1 (`fisherRaoLowerBoundConjecture`), diagonal sectional curvature $\mathcal{K}(x) = K(x, x)$ (`diagonalSectionalCurvature`), main Theorem 3.1 establishing strict decrease of $\mathcal{K}(x)$ on $(0, \infty)$ and sharpness of $-1/2 < \mathcal{K}(x) < 0$ (`strictAntiOn_diagonalSectionalCurvature`, `diagonalSectionalCurvature_mem_Ioo`, `tendsto_diagonalSectionalCurvature_nhdsGT_zero`, `tendsto_diagonalSectionalCurvature_atTop`), and Remark 4.3 reduction via $Q(x, y)$ (`curvatureReductionRatio`).
