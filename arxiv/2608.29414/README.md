# Secrecy Outage Analysis over Correlated Composite Generalized-Gamma Fading Channels

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`, `module` system) formalization of the analytical fading channel model, Mellin--Barnes Fox-$H$ calculus, correlated composite density expansions, and secrecy outage / PNZSC theorems from `arXiv:2608.29414v1`.

## Formalization Notes

Source inspected: `SOP_Composite_GG.tex` (*Secrecy Outage Analysis over Correlated Composite Generalized-Gamma Fading Channels*, Muhammad Adil, Pranavkumar Pathak, Salman A. Alqahtani, `arXiv:2608.29414v1`).

None.

## Source & Attribution

- **Title**: *Secrecy Outage Analysis over Correlated Composite Generalized-Gamma Fading Channels*
- **Author(s)**: Muhammad Adil, Pranavkumar Pathak, Salman A. Alqahtani
- **Copyright**: Copyright © 2026 Muhammad Adil, Pranavkumar Pathak, Salman A. Alqahtani (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2608.29414 (`arXiv:2608.29414v1`); arXiv cs.IT (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope & Verification

- **Source version**: `arXiv:2608.29414v1` (`SOP_Composite_GG.tex`).
- **Axioms**: Every definition and theorem in `namespace Papers.arxiv_2608_29414` is verified unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and no additional axioms.
- **Coverage boundary**: Sections 2–5 (system model, parameter normalizations, single-link Mellin transform and $H^{2,0}_{0,2}$ PDF, correlated bivariate Gamma mixture, joint GG/GG density for both $k_B \le k_E$ and $k_E < k_B$, $H^{3,0}_{1,3}$ survival function, $H^{3,2}_{3,3}$ zero-rate conditional success probability $Q_{ij}$, closed-form $\mathrm{PNZSC}$, and exact double-series general-rate $P_o(r)$) and the analytical behavior illustrated in Section 6 (rate monotonicity, high-rate saturation $P_o(r) \to 1$, symmetric-link identity $P_o(0) = \mathrm{PNZSC} = 1/2$, Nakagami-$m$/GG and Nakagami-$m$/Gamma reductions, and joint consistency on the benchmark parameter setup) are proved in Lean. The Section 6 Monte Carlo simulation plots and numerical evaluation points themselves are empirical numerical data rather than formal mathematical theorems.

## Module Structure

| Module | Source sections / labels | Main declarations |
|:--- |:--- |:--- |
| [`Papers.arxiv_2608_29414.FoxH`](Papers/arxiv_2608_29414/FoxH.lean) | Sections 3 & 5 (`prop:1prime`, `prop:3prime`, `prop:4prime`) | `foxHKernel`, `IsFoxHStrip`, `foxH`, `foxHReal`, `differentiableOn_foxHKernel`, `exists_exp_decay_foxHKernel`, `foxHReal_eq_of_isFoxHStrip`, `hasMellin_foxHReal_of_isFoxHStrip`, `analyticOnNhd_foxHReal`, `isFoxHStrip_{two_zero,three_zero,three_two}` |
| [`Papers.arxiv_2608_29414.BivariateGamma`](Papers/arxiv_2608_29414/BivariateGamma.lean) | Sections 2 & 4 (`eq:shadowing_model`, `eq:corrected_weights`, `eq:weights_normalization`) | `bivariateGammaWeight`, `inv_ascPochhammer_mul_inv_gamma_eq`, `tsum_bivariateGammaWeight`, `bivariateGammaMeasure`, `bivariateGammaMeasure_of_{le,gt}`, `bivariateGammaMeasure_map_{fst,snd,swap}`, `correlation_bivariateGammaMeasure` |
| [`Papers.arxiv_2608_29414.ChannelModel`](Papers/arxiv_2608_29414/ChannelModel.lean) | Sections 2 & 3 (`eq:received_signals`–`eq:PDFgggg`, `prop:1prime`, Remark 1) | `receivedSNR`, `tauOfMean`, `averageSNR`, `thetaOfSNR`, `condScale`, `compositeScale`, `singleLinkLaw`, `singleLinkKappa`, `hasMellin_singleLinkKappa`, `singleLinkLaw_eq_withDensity`, `singleLinkLaw_nakagami_{gg,gamma}` |
| [`Papers.arxiv_2608_29414.JointChannel`](Papers/arxiv_2608_29414/JointChannel.lean) | Sections 2 & 4 (`eq:gammadef`, `sec:jointpdf`, `eq:jointgggg`) | `jointChannelLaw`, `jointChannelLaw_of_{le,gt}`, `jointChannelLaw_zero_rho`, `jointChannelLaw_map_{fst,snd,swap}`, `jointGGPDF`, `summable_jointGGPDF_term`, `jointChannelLaw_eq_withDensity`, `integral_jointGGPDF_eq_one`, `jointChannelLaw_nakagami_{gg,gamma}` |
| [`Papers.arxiv_2608_29414.SecrecyOutage`](Papers/arxiv_2608_29414/SecrecyOutage.lean) | Sections 2, 5, & 6 (`eq:SOP_PNZSC_def`, `prop:3prime`–`eq:SOPgen`, `fig:Fig_1`–`fig:Fig_2`) | `singleLinkG`, `hasMellin_singleLinkG`, `singleLinkG_eq_foxHReal`, `conditionalSuccessProb`, `conditionalSuccessProb_eq_mellin_parseval`, `conditionalSuccessProb_eq_foxHReal`, `secrecyOutageProb`, `pnzsc`, `secrecyOutageProb_eq_one_sub_tsum_of_{le,gt}`, `pnzsc_eq_foxHReal_tsum_of_{le,gt}`, `secrecyOutageProb_mono_rate`, `tendsto_secrecyOutageProb_atTop`, `secrecyOutageProb_zero_symm`, `fig1_secrecyOutage_witness` |
| [`Papers.arxiv_2608_29414`](Papers/arxiv_2608_29414/) | Full paper (`arXiv:2608.29414v1`) | Re-exports all five submodules above |

## Highlights & Key Theorems

- **Single-link composite GG/GG Fox-$H$ density (`prop:1prime`)**: `singleLinkLaw_eq_withDensity` proves that the product SNR $Z = Y^{1/\beta} V^{1/\kappa_{\mathrm e}}$ of independent Gamma powers has Lebesgue PDF `singleLinkKappa` given by $(D\Gamma(k)\Gamma(m))^{-1} H^{2,0}_{0,2}[z/D \mid -; (k-1/\beta, 1/\beta), (m-1/\kappa_{\mathrm e}, 1/\kappa_{\mathrm e})]$, proved from multiplicative Mellin convolution and vertical strip uniqueness.
- **Correlated joint law & PDF (`sec:jointpdf`)**: `jointChannelLaw_eq_withDensity` proves that the correlated GG/GG wiretap SNR pair $(\gamma_B, \gamma_E)$ has bivariate Lebesgue density `jointGGPDF` for both parameter orderings ($k_B \le k_E$ and $k_E < k_B$), with Pochhammer absorption `inv_ascPochhammer_mul_inv_gamma_eq` and shape-uniform $O(z^{-1})$ kernel bounds guaranteeing Fubini--Tonelli and dominated summability.
- **Composite survival function (`prop:3prime`)**: `hasMellin_singleLinkG` derives the complex survival Mellin transform via Fubini on $(0, \infty)^2$, and `singleLinkG_eq_foxHReal` establishes its $H^{3,0}_{1,3}$ closed form along arbitrary vertical contours `c > 0` (`singleLinkG_eq_foxHReal_contour`).
- **Zero-rate conditional success & PNZSC (`prop:4prime`)**: `conditionalSuccessProb_eq_mellin_parseval` verifies weighted $L^2$ Mellin--Parseval membership across the strip $0 < c < \min\{\kappa_E m_E, \beta_E s_E\}$, `conditionalSuccessProb_eq_foxHReal` obtains the $H^{3,2}_{3,3}$ formula for $Q_{ij}$, and `pnzsc_eq_foxHReal_tsum_of_{le,gt}` expresses $\mathrm{PNZSC} = 1 - P_o(0)$ as the exact $w_{ij}$-weighted Fox-$H$ double series.
- **General-rate SOP & behavioral guarantees (`eq:SOPgen`, `fig:Fig_1`–`fig:Fig_2`)**: `secrecyOutageProb_eq_one_sub_tsum_of_{le,gt}` derives the exact double-series integral representation for $P_o(r)$; `secrecyOutageProb_mono_rate`, `tendsto_secrecyOutageProb_atTop`, `secrecyOutageProb_zero_symm`, `secrecyOutageProb_nakagami_{gg,gamma}`, and `fig1_secrecyOutage_witness` confirm monotonicity, high-rate saturation, symmetric zero-rate identity $1/2$, special-case reductions, and joint non-vacuity on the Section 6 benchmark configuration.

## Verification

```bash
lake build
lake exe runLinter --no-build
lake exe module-system 'Papers.arxiv_2608_29414'
lake exe axioms --module 'Papers.arxiv_2608_29414'
```
