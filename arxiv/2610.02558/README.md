# Bias-Corrected Estimators for Joint Entropy, Conditional Entropy, and Mutual Information in the Discrete Bivariate Case (`arXiv:2610.02558`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Amadou Diadié Bâ, *"Bias-Corrected Estimators for Joint Entropy, Conditional Entropy, and Mutual Information in the Discrete Bivariate Case: Theory and an Application to Motor Insurance"* ([arXiv:2610.02558](https://arxiv.org/abs/2610.02558)). All definitions, theorems, corollaries, remarks, Wilks' theorem connections, and actuarial/simulation witnesses in `Bivar_entropy_mi.tex` are proved completely under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`.

## Source & Attribution

- **Title**: *Bias-Corrected Estimators for Joint Entropy, Conditional Entropy, and Mutual Information in the Discrete Bivariate Case: Theory and an Application to Motor Insurance*
- **Author(s)**: Amadou Diadié Bâ
- **Copyright**: Copyright © 2026 Amadou Diadié Bâ (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2610.02558 (`arXiv:2610.02558v1`); arXiv math.ST
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` form an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Formalized results**: Every formalizable definition, bias theorem, asymptotic equivalence, transfer property, SLLN/Gaussian CLT statement, independence characterization, Wilks' theorem, and numerical/actuarial benchmark from `Bivar_entropy_mi.tex` is formalized in `namespace Papers.arxiv_2610_02558`.
- **Diagnostic figures**: The six JPEG figures (`Figure1BIV.jpeg`, `Figure2BIV_H_Y_X.jpeg`, `Figure3BIV_I_XY.jpeg`, `independence_combinedBIV.jpeg`, `wilksBIV_n500.jpeg`, `wilksBIV_qq_n500.jpeg`) are empirical Monte Carlo diagnostic plots; their underlying finite-sample bias formulas, asymptotic limits, and Table 2 / Table 3 theoretical values are proved directly on active `Measure.infinitePi` product probability spaces.
- **Formalization notes**: See `## Formalization Notes` below.

## Module Map

| Module | Paper Section | Contents |
|:--- |:--- |:--- |
| `Papers.arxiv_2610_02558` (`Papers/arxiv_2610_02558.lean`) | — | Umbrella module exporting all five leaf modules. |
| `Papers.arxiv_2610_02558.Defs` (`Papers/arxiv_2610_02558/Defs.lean`) | §2 (§2.1–§2.4, Definition 1) | `0`- and `1`-based univariate reduction bijections, joint/marginal PMFs, bivariate entropies & mutual information, plug-in estimators, and univariate reduction identities. |
| `Papers.arxiv_2610_02558.Bias` (`Papers/arxiv_2610_02558/Bias.lean`) | §3 (Theorems 1–3, Table 1) | Bias-corrected estimators (`corrJointEntropy`, `corrCondEntropy`, `corrMutualInfo`), integrability, support-card and full-support `O(n⁻²)` / `o(1/n)` bias formulas, and summary table. |
| `Papers.arxiv_2610_02558.Asymptotics` (`Papers/arxiv_2610_02558/Asymptotics.lean`) | §4.1–§4.2 (Theorem 4, Corollary 1, Remarks 1–2) | `C/(2n)` and `√n`-equivalence, transfer of consistency/normality/Studentized limits/CI coverage, empirical SLLN, and multivariate-delta Gaussian CLT with closed-form variances. |
| `Papers.arxiv_2610_02558.IndependenceWilks` (`Papers/arxiv_2610_02558/IndependenceWilks.lean`) | §4.3–§4.4 (Independence & Wilks' theorem, Eq. (22)) | `bivarMutualInfo = 0 ↔ IndepFun`, positive finite-sample MI bias, Wilks' theorem (`Λ_n →_d χ²_{(r-1)(s-1)}`, `Λ_n^{(corr)} →_d χ² - df`), expectation link `E[Λ_n] → df`, shifted critical-value decision equivalence, level-`α` calibration, and `2 × 2` (`df = 1`, `α = 0.05`) quantile bounds. |
| `Papers.arxiv_2610_02558.Portfolio` (`Papers/arxiv_2610_02558/Portfolio.lean`) | §5 (§5.3–§5.6, Tables 2–3) | `3 × 4` motor insurance portfolio (`portfolioPMF`), exact marginals, prime-log entropy enclosures (`1.9776 < H(X,Y) < 1.9777`, `1.0797 < H(Y|X) < 1.0798`, `0.0097 < I(X;Y) < 0.0098`), `n = 100` bias magnitudes, uniform `r × s` independence witness, and `Measure.infinitePi` non-vacuity witnesses. |

## Paper-to-Lean Correspondence

| Paper Item | Lean Declaration(s) in `Papers.arxiv_2610_02558` |
|:--- |:--- |
| §2.1 Univariate reduction (Eqs. (1)–(3)) | `finOneEquiv`, `deltaOneBased`, `jointToUnivPMF`, `univToJointPMF`, `probReal_univ_eq_probReal_pair`, `probReal_univOneBased_eq` |
| §2.2–§2.3 Definition 1 & entropy equivalences (Eqs. (4)–(6)) | `jointEntropy`, `condEntropy`, `bivarMutualInfo`, `condEntropy_eq_jointEntropy_sub_marginalFst`, `bivarMutualInfo_eq_add_sub_jointEntropy`, `jointEntropy_eq_shannon_jointToUnivPMF` |
| §2.4 Plug-in estimators (Eqs. (7)–(13)) | `empiricalJointPMFFromUniv`, `plugInJointEntropy`, `plugInCondEntropy`, `plugInMutualInfo`, `plugInJointEntropy_comp_symm` |
| Theorem 1 (§3.1, Eqs. (14)–(15)) | `corrJointEntropy`, `exists_bound_integral_plugInJointEntropy_sub_of_pos`, `isLittleO_integral_plugInJointEntropy_sub_of_pos`, `exists_bound_integral_corrJointEntropy_sub_of_pos`, `isLittleO_integral_corrJointEntropy_sub_of_pos` |
| Theorem 2 (§3.2, Eqs. (16)–(17)) | `corrCondEntropy`, `exists_bound_integral_plugInCondEntropy_sub_of_pos`, `isLittleO_integral_plugInCondEntropy_sub_of_pos`, `exists_bound_integral_corrCondEntropy_sub_of_pos`, `isLittleO_integral_corrCondEntropy_sub_of_pos` |
| Theorem 3 (§3.3, Eqs. (18)–(19)) | `corrMutualInfo`, `exists_bound_integral_plugInMutualInfo_sub_of_pos`, `isLittleO_integral_plugInMutualInfo_sub_of_pos`, `exists_bound_integral_corrMutualInfo_sub_of_pos`, `isLittleO_integral_corrMutualInfo_sub_of_pos` |
| Table 1 (§3.4, Summary of bias formulas) | `bias_summary_table` |
| Theorem 4 (§4.1, Eqs. (20)–(21)) | `asymp_equiv_of_eq_div`, `asymp_equiv_of_abs_le_div`, `thm_asymp_joint`, `thm_asymp_cond`, `thm_asymp_mi` |
| Corollary 1 (§4.2, parts 1–4) & Remark 1 | `transfer_consistency_prob`, `transfer_consistency_inMeasure`, `transfer_consistency_ae`, `transfer_tendstoInDistribution`, `transfer_asymptotic_normality`, `transfer_variance_estimation`, `tendsto_measureReal_mem_Icc_ci_plugIn`, `tendsto_measureReal_mem_Icc_ci_corr`, `transfer_ci_coverage` |
| Remark 2 (§4.2, transfer of `[Ba2019a, Ba2020]`: SLLN & delta-method CLT) | `ae_tendsto_toReal_empiricalPMF`, `ae_tendsto_{plugIn,corr}*`, `tendstoInDistribution_sqrt_mul_*_sub`, `asympVarJoint`, `asympVarCond`, `asympVarMutual` |
| §4.3 Independence & finite-sample positive MI bias | `bivarMutualInfo_eq_zero_iff_indep`, `plugInMutualInfo_eq_zero_iff`, `exists_bound_integral_plugInMutualInfo_sub_of_indep`, `exists_bound_integral_corrMutualInfo_of_indep`, `eventually_abs_integral_corrMutualInfo_lt_integral_plugInMutualInfo` |
| §4.4 Wilks' theorem (Eq. (22)) | `wilksStat`, `corrWilksStat`, `tendstoInDistribution_wilksStat_chiSquared`, `tendstoInDistribution_corrWilksStat_sub_chiSquared`, `tendsto_integral_wilksStat`, `tendsto_integral_corrWilksStat`, `corrWilksStat_gt_sub_iff`, `tendsto_measureReal_gt_wilksStat`, `tendsto_measureReal_gt_corrWilksStat`, `chiSquaredMeasure_one_quantile_nineteen_div_twenty_mem_Ioo`, `illustrative_example_two_by_two` |
| §5.3–§5.4 Motor insurance portfolio (Table 2) | `portfolioPMF`, `toReal_marginalFst_portfolioPMF`, `toReal_marginalSnd_portfolioPMF`, `bivarMutualInfo_portfolioPMF_pos`, `jointEntropy_portfolioPMF_bounds`, `condEntropy_portfolioPMF_bounds`, `bivarMutualInfo_portfolioPMF_bounds`, `portfolio_n100_mi_bias_gt_three_mul_true`, `portfolioMeasure_finite_sample_bias_bounds`, `portfolioMeasure_ae_tendsto`, `portfolioMeasure_clt` |
| §5.5–§5.6 Uniform independence & `2 × 2` Wilks (Table 3) | `uniformJointPMF`, `uniformJointMeasure_indep_bias`, `variance_corrWilksStat_eq_wilksStat`, `chiSquaredMeasure_one_moments`, `uniformTwoByTwoMeasure_wilks_tendstoInDistribution`, `uniformTwoByTwoMeasure_wilks_moments_and_bias`, `uniformTwoByTwoMeasure_wilks_calibration` |

## Formalization Notes

None.

## Building & Checking

```bash
lake build
lake exe axioms --module Papers.arxiv_2610_02558
```
