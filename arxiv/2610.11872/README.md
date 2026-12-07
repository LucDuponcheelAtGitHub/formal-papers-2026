# Explicit Upper Bounds on the Threshold of One-Dimensional Long-Range Percolation (`arXiv:2610.11872`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Guy Amit's paper *"Explicit upper bounds on the threshold of one-dimensional long-range percolation"* (`arXiv:2610.11872`), proved entirely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

The notes below record statement discrepancies encountered while formalizing Guy Amit, *"Explicit upper bounds on the threshold of one-dimensional long-range percolation"* (`arXiv:2610.11872`, compiled source `lr_upper_bound_arxiv.tex`).

### 1. Infimum vs. Minimum over $(\sigma/2, 1/2)$ in Corollary `cor:bound` (`\eqref{eq:CU}` and `\eqref{eq:Ccf}`)

- **Source location**: `lr_upper_bound_arxiv.tex`, Corollary `cor:bound`, equations `\eqref{eq:CU}` and `\eqref{eq:Ccf}` (lines 330–342).
- **Source statement**: For all $0 < \sigma < 1$, the source defines
  $$C^U(\sigma) := \min_{\sigma/2 < \alpha < 1/2} \frac{\sum_{r \ge 1} \pi_\alpha(r)^2 r^{1+\sigma}}{\dfrac{\Gamma(1-\alpha)^2}{\Gamma(1-2\alpha)} + \dfrac{\Gamma(1+2\alpha)}{\Gamma(1+\alpha)^2} - 1}$$
  and
  $$C^{\mathrm{cf}}(\sigma) := \min_{\sigma/2 < \alpha < 1/2} \frac{\alpha^2 \zeta(1 + 2\alpha - \sigma)}{\dfrac{\Gamma(1-\alpha)^2}{\Gamma(1-2\alpha)} + \dfrac{\Gamma(1+2\alpha)}{\Gamma(1+\alpha)^2} - 1}.$$
- **Note**: On the open interval $(\sigma/2, 1/2)$, the denominator
  $$D(\alpha) = \frac{\Gamma(1-\alpha)^2}{\Gamma(1-2\alpha)} + \frac{\Gamma(1+2\alpha)}{\Gamma(1+\alpha)^2} - 1$$
  extends analytically across $\alpha = 1/2$ with $D(1/2) = \frac{4}{\pi} - 1 > 0$, while the numerator $\alpha^2 \zeta(1 + 2\alpha - \sigma)$ stays finite and positive at $\alpha = 1/2$ (since $1 + 2(1/2) - \sigma = 2 - \sigma > 1$). When $\sigma \in (0, 1)$ is sufficiently close to $1$, the objective ratio $f_\sigma(\alpha) = \alpha^2 \zeta(1 + 2\alpha - \sigma) / D(\alpha)$ has strictly negative derivative at $\alpha = 1/2$ and is strictly decreasing near $1/2$, so its infimum on the open interval $(\sigma/2, 1/2)$ is approached strictly from above as $\alpha \to (1/2)^-$ and is **not attained** at any $\alpha \in (\sigma/2, 1/2)$.
- **Formalization resolution & counterexample**:
  - In `Papers/arxiv_2610_11872/ExplicitBounds.lean`, `cU` and `cCf` are defined via `sInf` over `Set.Ioo (σ / 2) (1 / 2)` (`cU_def`, `cCf_def`), preserving all inequalities in `cor:bound` (`critC_le_critCOriented_le_cU`, `cU_le_cCf`, `cCf_le_simpleBound`).
  - The formal theorem `Papers.arxiv_2610_11872.exists_cCf_not_attained` (in `Papers/arxiv_2610_11872/ExplicitBounds.lean`) proves:
    $$\exists \sigma \in (0, 1),\ \forall \alpha \in (\sigma/2, 1/2),\quad C^{\mathrm{cf}}(\sigma) < \frac{\alpha^2 \zeta(1 + 2\alpha - \sigma)}{D(\alpha)},$$
    confirming that the infimum is not attained as a minimum on $(\sigma/2, 1/2)$ across the full range $0 < \sigma < 1$.

## Source & Attribution

- **Title**: *Explicit upper bounds on the threshold of one-dimensional long-range percolation*
- **Author(s)**: Guy Amit
- **Copyright**: Copyright © 2026 Guy Amit (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2610.11872 (`arXiv:2610.11872v1`); arXiv math.PR (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Compiled source**: `lr_upper_bound_arxiv.tex` (`arXiv:2610.11872`, submitted 2026-10-08).
- **Namespace**: All declarations live inside `namespace Papers.arxiv_2610_11872` and are re-exported by `Papers/arxiv_2610_11872.lean`.
- **Formalization note (`## Formalization Notes`)**: In Corollary `cor:bound` (`\eqref{eq:CU}` and `\eqref{eq:Ccf}`), the source writes $\min_{\sigma/2 < \alpha < 1/2}$ for all $0 < \sigma < 1$. Because the infimum in `\eqref{eq:Ccf}` is approached strictly from above as $\alpha \to (1/2)^-$ for $\sigma$ close to $1$, `cU` and `cCf` are defined using `sInf` on `Set.Ioo (σ / 2) (1 / 2)`, and `exists_cCf_not_attained` formally exhibits $\sigma \in (0, 1)$ where no minimizer exists in $(\sigma / 2, 1 / 2)$. See `## Formalization Notes`.

## Module Overview

| Module | Source correspondence | Key declarations |
|:--- |:--- |:--- |
| `Papers.arxiv_2610_11872.Model` | §1–§2 (`eq:pr`, `eq:order`, `prop:lower`) | `LRBond`, `lrProb`, `lrMeasure`, `theta`, `thetaOriented`, `critC`, `critCOriented`, `critC_le_critCOriented`, `critCOriented_le_one`, `critCOriented_ge_inv_zeta`, `critC_ge_inv_two_mul_zeta` |
| `Papers.arxiv_2610_11872.SibuyaSteps` | §2 & §6.1 (`eq:gf`, `lem:sibuya` (S1)–(S4)) | `sibuyaStep`, `sibuyaStep_eq_prod`, `hasSum_sibuyaStep`, `sibuyaStep_pgf`, `sibuyaStep_le_alpha_mul_rpow`, `renewalSeq`, `sibuyaRenewalSeq_eq_gamma`, `isEquivalent_sibuyaRenewalSeq`, `hasSum_sibuyaRenewalSeq_sq`, `not_summable_sibuyaRenewalSeq_sq`, `hasSum_sibuyaStep_sq`, `tsum_sibuyaStep_sq_mul_rpow_le` |
| `Papers.arxiv_2610_11872.PathSegments` | §4 (`eq:W`, path renewal measure & pair weights) | `pathSpaceMeasure`, `twoPathMeasure`, `pathSpaceMeasure_visitsSite`, `overlapSum`, `segPairWeight`, `lintegral_segPairWeight_twoPathMeasure` |
| `Papers.arxiv_2610_11872.MonotonePathSecondMoment` | §2 & §4 (`thm:main`, `eq:main`) | `percolatesFromZero_ge_second_moment`, `thetaOriented_ge_second_moment`, `theta_ge_second_moment`, `critCOriented_le_of_second_moment`, `critC_le_of_second_moment`, `sibuya_second_moment_nonvacuous_witness` |
| `Papers.arxiv_2610_11872.BlockRenormalization` | §3 & §5 (`eq:pL`, `thm:block`, `eq:block`) | `blockSites`, `isGoodBlock`, `goodBlockProb`, `blocksLinked`, `blockLinkProb`, `lrMeasure_isGoodBlock_eq`, `lrMeasure_blocksLinked_eq`, `goodBlockProb_ge_pow`, `iIndepFun_blockGood_blockLink`, `percolatesFromZero_block_subset_cluster_infinite`, `theta_ge_block_second_moment`, `critC_le_of_block_second_moment` |
| `Papers.arxiv_2610_11872.ExplicitBounds` | §2, §6.2 & §7 (`cor:bound`, `eq:CU`, `eq:Ccf`, `eq:simple`, Cauchy–Schwarz barrier) | `sibuyaDenom`, `cUAlpha`, `cU`, `cCfAlpha`, `cCf`, `simpleBound`, `critC_le_critCOriented_le_cU`, `cU_le_cCf`, `cCf_le_simpleBound`, `tsum_step_sq_le_one_sub_inv_overlapSum`, `inv_mul_zeta_le_tsum_sq_div_lrProb`, `second_moment_requires_gt_inv_zeta`, `exists_cCf_not_attained`, `cCf_quarter_lt_one` |
| `Papers.arxiv_2610_11872.AsymptoticBounds` | §2, §6.2 & §7 (`eq:simple`, `eq:asym`, Gamma expansion) | `riemannZeta_one_add_re_sub_inv_sub_euler_isBigO`, `gamma_ratio_sub_one_isBigO`, `simpleBound_isBigO`, `mul_zeta_simpleBound_isBigO`, `one_le_zeta_mul_critCOriented`, `one_half_le_zeta_mul_critC`, `zeta_mul_critCOriented_asymp`, `zeta_mul_critC_asymp`, `tendsto_critCOriented_div_self`, `one_sub_sibuyaDenom_isBigO` |
| `Papers.arxiv_2610_11872.BlockBounds` | §3 & §5 (`lem:ingredients` (B1)–(B3), `cor:less1`) | `blockMeanDeg`, `goodBlockProb_ge_prod`, `blockMeanDeg_ge`, `one_sub_blockLinkProb_le_exp`, `inv_blockLinkProb_sub_one_le`, `smallestBlockSize`, `critC_le_one_sub_of_blockSize`, `critC_le_smallestBlockSize`, `critC_lt_one`, `block_coarse_graining_nonvacuous_witness` |
