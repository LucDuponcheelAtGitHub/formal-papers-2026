# Formalization of `arXiv:2606.21637`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete Lean 4 formalization of:

> **A Critical-Scale Extension of Zhizhiashvili's Theorem for Rectangular Fourier Series**
> Ushangi Goginava (`arXiv:2606.21637`, 2026)

## Scope

Every compiled definition, lemma, proposition, theorem, corollary, and remark in
`MRL_Zhizhiashvili_endpoint.tex` — including the cited
Kaczmarz–Kojima product-logarithmic convergence theorem (Theorem 2.1) and its supporting
Fejér and Kolmogorov–Seliverstov–Plessner $L^2$ maximal inequalities — is proved in Lean 4
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Module Map

### Paper Modules (`Papers/arxiv_2606_21637/`)

- [`Papers/arxiv_2606_21637.lean`](Papers/arxiv_2606_21637/) — Umbrella entry point exporting all paper modules.
- [`Defs.lean`](Papers/arxiv_2606_21637/Defs.lean) — The $2\pi$-periodic torus `TwoPiTorus d` (`Fin d → AddCircle (2 * Real.pi)`), normalized Haar probability measure `haarTwoPiTorus d`, Euclidean shift norm `torusShiftNorm`, $L^2$ modulus of continuity `l2Modulus`, and coordinate difference operator `coordDiff` with its Fourier multiplier and Plancherel identities.
- [`Oscillation.lean`](Papers/arxiv_2606_21637/Oscillation.lean) — Lemma 3.1 (`lem:oscillation`): weighted oscillatory lower bound `Papers.arxiv_2606_21637.integral_oscillation_weight_ge`.
- [`DifferenceToProduct.lean`](Papers/arxiv_2606_21637/DifferenceToProduct.lean) — Proposition 3.2 (`prop:difference-to-product`): Tonelli interchange, single-coordinate logarithmic coefficient control, AM–GM inequality, and product-logarithmic summability `Papers.arxiv_2606_21637.summable_prod_log_of_coord_dini`.
- [`EndpointClasses.lean`](Papers/arxiv_2606_21637/EndpointClasses.lean) — Smoothness-class implications (`zhizhiashvili_implies_dini`, `double_log_implies_dini`), strict scale separation (`not_isBigO_double_log_rpow`), and the explicit continuous $L^2(\mathbb{T}^d)$ gap witness `endpointGapWitness`.
- [`MainTheorems.lean`](Papers/arxiv_2606_21637/MainTheorems.lean) — Theorem 2.1 (`kaczmarz_kojima_product_log`), Theorem 1.1 (`endpoint_zhizhiashvili_dini` and `endpoint_zhizhiashvili_dini_of_lintegral`), Corollary 1.2 (`double_log_endpoint`), Corollary 4.1 (`recover_zhizhiashvili`), and the concluding Remark / joint non-vacuity witnesses (`exists_endpoint_gap_function`, `exists_zhizhiashvili_witness`).

### Reusable Library Modules (`PaperLib/`)

- `PaperLib/Analysis/Fourier/RectangularPartialSum.lean` — Multivariate torus Fourier series on `ι → AddCircle T`, Plancherel theorem, rectangular partial sums, Dirichlet kernel product representation, and Pringsheim filter equivalence (`AddCircle.tendsto_atTop_pi_nat_iff_min_ge`).
- `PaperLib/Analysis/Fourier/FejerMaximal.lean` — Fejér kernel pointwise decay, $L^2$ maximal inequality for Cesàro means (`AddCircle.lintegral_iSup_circleCesaroMean_sq_le`), and lacunary square-function bounds.
- `PaperLib/Analysis/HarmonicAnalysis/KolmogorovSeliverstovPlessner.lean` — One-dimensional Dirichlet kernel orthogonality and logarithmic majorant estimates, and the multidimensional Kolmogorov–Seliverstov–Plessner $L^2$ maximal inequality (`AddCircle.exists_lintegral_sup_rectPartialSum_div_sqrt_log_sq_le`).
- `PaperLib/Analysis/HarmonicAnalysis/KaczmarzKojima.lean` — Multidimensional Kaczmarz–Kojima $L^2$ maximal inequality (`AddCircle.exists_lintegral_iSup_rectPartialSum_sq_le_tsum_prod_log`) and almost-everywhere Pringsheim convergence (`AddCircle.kaczmarz_kojima_ae_tendsto_rectPartialSum`).

## Statement Correspondence

| Source Result (`MRL_Zhizhiashvili_endpoint.tex`) | Lean Declaration |
| --- | --- |
| Theorem 1.1 (`thm:main`, L107–118) | `Papers.arxiv_2606_21637.endpoint_zhizhiashvili_dini` (`endpoint_zhizhiashvili_dini_of_lintegral`) |
| Corollary 1.2 (`cor:double-log`, L122–132) | `Papers.arxiv_2606_21637.double_log_endpoint` |
| Theorem 2.1 (`thm:KK`, L152–158) | `Papers.arxiv_2606_21637.kaczmarz_kojima_product_log` (`AddCircle.kaczmarz_kojima_ae_tendsto_rectPartialSum`) |
| Lemma 3.1 (`lem:oscillation`, L166–172) | `Papers.arxiv_2606_21637.integral_oscillation_weight_ge` |
| Proposition 3.2 (`prop:difference-to-product`, L193–202) | `Papers.arxiv_2606_21637.summable_prod_log_of_coord_dini` |
| Corollary 4.1 (`cor:recover-zh`, L258–260) | `Papers.arxiv_2606_21637.recover_zhizhiashvili` |
| Remark & strict endpoint separation (L134–138, L270–272) | `Papers.arxiv_2606_21637.not_isBigO_double_log_rpow`, `Papers.arxiv_2606_21637.exists_endpoint_gap_function` |

## Formalization Notes

See [Formalization Notes](#formalization-notes) (`None.`).

Paper: Ushangi Goginava, *A Critical-Scale Extension of Zhizhiashvili's Theorem for Rectangular
Fourier Series*, `arXiv:2606.21637` (`MRL_Zhizhiashvili_endpoint.tex`).

## Source & Attribution

- **Title**: *A Critical-Scale Extension of Zhizhiashvili's Theorem for Rectangular Fourier Series*
- **Author(s)**: Ushangi Goginava
- **Copyright**: Copyright © 2026 Ushangi Goginava (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2606.21637 (`arXiv:2606.21637v1`); arXiv math.CA (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
