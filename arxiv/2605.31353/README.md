# Formalization of `arXiv:2605.31353v1`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Yi Geng and Wenyi Zhang, *"Sensing with Random Signals: The Role of Time Sharing"* (`arXiv:2605.31353v1`, `cs.IT`, 2026).

## Source & Attribution

- **Title**: *Sensing with Random Signals: The Role of Time Sharing*
- **Author(s)**: Yi Geng, Wenyi Zhang
- **Copyright**: Copyright © 2026 Yi Geng, Wenyi Zhang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2605.31353 (`arXiv:2605.31353v1`); arXiv cs.IT (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` (`## Formalization Notes`) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview and Formalized Scope

This package formalizes all definitions, lemmas, propositions, theorems, and analytical derivations from `full_v1.tex` (`arXiv:2605.31353v1`):

- **Discrete symbol-unaware ISAC model and single-letter region (§II–III, App. A–B)**:
  - Marginal invariance of blockwise reliability and symbol-unaware sensing performance (**Proposition 1**: `prop_marginal_invariance_block`, `prop_marginal_invariance`).
  - Constant-composition random coding theorem for discrete memoryless channels (`exists_constComp_blockCode_of_lt_isConstantComposition`, `exists_constComp_blockCode_of_lt`).
  - Convexity of the single-letter symbol-unaware sensing mutual information $D(P_X) = I(S; V)$ in $P_X$ (**Lemma 1**: `lemma_sensRate_convex`, `sensRate_bind_le`).
  - Exact single-letter characterization of the capacity--sensing region with binary time-sharing cardinality bound $|\mathcal{Q}| \le 2$ via Fenchel--Eggleston Carathéodory, upper concave envelope characterization of the dominant frontier, and a non-degenerate witness (**Theorem 1**: `thm_main_region`, `mem_singleLetterISACRegion_iff_upperConcaveFrontier`, `witness_thm_main_region`).
- **BPSK-AWGN kernel curvature and MLR ordering (§IV-A, App. D–E)**:
  - Weak and strict monotone likelihood-ratio (MLR) ordering inequalities and tilted-density corollaries (**Lemma 3**: `mlr_integral_le`, `mlr_integral_lt`, `mlr_tilted_integral_le`, `mlr_tilted_integral_lt`).
  - Differentiation under the integral sign for the BPSK-AWGN mutual-information kernel $J(p, \gamma)$, folded-normal/$\tanh$ MLR monotonicity, and strict monotonicity of $\gamma \mapsto \kappa_p(\gamma) = J_{pp}(p, \gamma)/J_p(p, \gamma)$ on $(0, \infty)$ (**Lemma 2**: `lemma_kappa_strictMono`).
- **Gaussian/Rayleigh/SIMO mutual-information reductions and frontier classifications (§IV-A–C, App. C)**:
  - Mutual-information invariance, tensorization, complex CSCG AWGN mutual information, SIMO maximal-ratio combining (MRC) sufficiency, and integral representations for scalar Rayleigh-BPSK and i.i.d. SIMO-BPSK (`rayleighCommMI_eq_integral`, `rayleighSensMI_eq_sub_integral`, `simoCommMI_eq_integral`, `simoSensMI_eq_sub_integral`).
  - General MLR curvature criterion (`concaveOn_bpskSingleModeFrontier_of_mlr`, `strictConcaveOn_bpskSingleModeFrontier_of_mlr`, `convexOn_bpskSingleModeFrontier_of_anti_mlr`, `strictConvexOn_bpskSingleModeFrontier_of_anti_mlr`).
  - Three-regime classification for scalar Rayleigh-fading BPSK with explicit upper concave envelope conclusions (**Theorem 2**: `thm_scalar_bpsk_classification`, `witness_thm_scalar_bpsk_classification`).
  - Four-regime classification for i.i.d. SIMO-BPSK including non-monotonicity of the Gamma likelihood ratio in the mixed regimes (**Theorem 3**: `thm_simo_bpsk_classification`, `witness_thm_simo_bpsk_classification`).
- **Curvature boundedness, SNR limits, and normalized geometry (App. F)**:
  - Strict and non-strict low-/high-SNR bounds and exact limits $\lim_{\gamma \to 0^+} \kappa_p(\gamma) = \frac{2}{2p-1}$ and $\lim_{\gamma \to \infty} \kappa_p(\gamma) = \frac{1}{p(1-p)\ln\frac{p}{1-p}}$ (`bpskCurvatureRatio_strict_bounds`, `bpskCurvatureRatio_bounds`, `tendsto_bpskCurvatureRatio_nhdsGT_zero`, `tendsto_bpskCurvatureRatio_atTop`).
  - Normalized coordinates, first/second derivatives, sign equivalence of normalized geometric curvature $\widetilde{\mathcal{K}}(p)$ with $C_0''(G(p))$, endpoint chord-deviation regime identities for $\Delta_{\mathrm{TS,n}}$ and $\Delta_{\mathrm{ch,n}}$, and witness (`normSignedCurvature_sign_iff`, `normChordDev_concave_regime`, `normChordDev_strictConvex_regime`, `normChordDev_linear_regime`, `witness_curvature_limits`).
  - *Note on numerical illustrations*: Table I and Figures 2–3 report numerical Gauss--Hermite / Gauss--Laguerre quadrature illustrations; all underlying analytical formulas, sign criteria, chord-deviation identities, and asymptotic limits/bounds are formally proved.

## Module Layout

- `Papers/arxiv_2605_31353.lean`: Root umbrella module re-exporting all submodules.
- `Papers/arxiv_2605_31353/DiscreteDefs.lean`: Discrete ISAC channel marginals, block joint law, sensing metric, achievability, single-letter region, and upper concave frontier definitions (§II–III).
- `Papers/arxiv_2605_31353/ConstantComposition.lean`: Constant-composition coding theorem for discrete memoryless channels (App. B-A).
- `Papers/arxiv_2605_31353/RegionTheorem.lean`: Proposition 1, Lemma 1, Theorem 1 (achievability, converse, `|Q| ≤ 2`, concave envelope), and witness.
- `Papers/arxiv_2605_31353/BPSKDefs.lean`: BPSK-AWGN kernel, curvature ratio, tilted density, scalar Rayleigh and i.i.d. SIMO-BPSK link laws, frontier, marginal cost, and normalized geometry definitions (§IV, App. C–F).
- `Papers/arxiv_2605_31353/MLROrdering.lean`: Lemma 3 weak and strict MLR ordering inequalities and tilted-density corollaries (§IV-A, App. E).
- `Papers/arxiv_2605_31353/BPSKConvexity.lean`: BPSK-AWGN kernel derivatives, folded-normal MLR monotonicity, and Lemma 2 (§IV-A, App. D).
- `Papers/arxiv_2605_31353/GaussianMI.lean`: Continuous mutual-information invariance, tensorization, CSCG AWGN mutual information, and SIMO MRC sufficiency (§IV-B, App. C).
- `Papers/arxiv_2605_31353/GaussianReduction.lean`: Integral reductions for scalar Rayleigh-BPSK and i.i.d. SIMO-BPSK mutual informations (§IV-A–B, App. C).
- `Papers/arxiv_2605_31353/ScalarSIMO.lean`: Frontier calculus, general MLR curvature criterion, Theorem 2, Theorem 3, and witnesses (§IV-A–C, App. C).
- `Papers/arxiv_2605_31353/CurvatureLimits.lean`: Low-/high-SNR limits and bounds of `κ_p(γ)`, normalized curvature and chord-deviation identities, and witness (App. F).

## Formalization Notes

None.
