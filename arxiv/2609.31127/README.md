# Large and Moderate Deviations for Conservative Tail-Index Estimation

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete Lean 4 formalization of Martijn Gösgens, Bart P. G. van Parys, and Bert Zwart, *Large and Moderate Deviations for Conservative Tail-Index Estimation* (`arXiv:2609.31127`). Every compiled definition, lemma, proposition, theorem, corollary, and remark in the source archive (`main-extremes.tex`, `abstract.tex`, `body.tex`, `appendix.tex`) is proved without `sorry` solely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Large and Moderate Deviations for Conservative Tail-Index Estimation*
- **Author(s)**: Martijn Gösgens, Bart P. G. van Parys, Bert Zwart
- **Copyright**: Copyright © 2026 Martijn Gösgens, Bart P. G. van Parys, Bert Zwart (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.31127v1 (`arXiv:2609.31127v1`); arXiv math.ST (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Axioms**: Standard Lean axioms only (`propext`, `Classical.choice`, `Quot.sound`). Even the cited uniform second-order regular-variation theorem (de Haan–Ferreira, Theorem 2.3.9) is proved directly in Lean under standard Lean axioms (`exists_secondOrderAux_haan` in `SecondOrderRV.lean`).

## Formalization Notes

No substantive deviations from the source paper were required. Standard implicit domain and measurability hypotheses (such as positivity of $\alpha$, monotonicity and measurability of $U$ on $(1, \infty)$, and $\theta \in (0, 1)$ for the lower tail and rescaled Hill decay rate) are made explicit in the Lean theorem signatures.

## Module Map

| Module | Contents |
|:--- |:--- |
| `Papers/arxiv_2609_31127.lean` | Umbrella re-exporting all formalization modules. |
| `Papers/arxiv_2609_31127/Defs.lean` | Core definitions: tail quantile function, `rvLaw`, `IsTailQuantileClass`, `IsIntermediateSeq`, order statistics, Hill and rescaled Hill estimators (with bridge to `ProbabilityTheory.hillEstimator`), second-order conditions, conservativeness notions, `rateFun`, `potterRate`, `IsScaleInvariant`, `IsNormalizedRegularlyVarying`, bias-corrected Hill, non-scale-invariant, and Pickands estimators. |
| `Papers/arxiv_2609_31127/Coupling.lean` | Exponential-spacing coupling (`eq:exp-spacing-coupling`), Rényi representation of decreasing order statistics and the Hill estimator, independence of upper spacings from $E_{k,n}$, Gamma law of prefix sums, and equivalence of pointwise and uniform conservativeness. |
| `Papers/arxiv_2609_31127/GammaAndBinomial.lean` | Rate-function calculus, Cramér large and moderate deviations for Gamma sums (`lem:gamma-cramer`, `cor:gamma-cramer-md`), intermediate exponential order-statistic large deviations (`lem:intermediate-ld`), conditioning transfer (`cor:conditioning`), and Stirling–KL binomial lower bound (`lem:bin-lower`). |
| `Papers/arxiv_2609_31127/MainHillBounds.lean` | Potter-rate existence/convergence (`lem:potter-rewritten`), Hill sandwich inequality (`lem:hill-bound`), and Gamma along-filter deviation bounds. |
| `Papers/arxiv_2609_31127/MainHill.lean` | Upper and lower deviation bounds (`thm:upper-bounds`, `thm:lower-bounds`), main Hill deviation theorem (`thm:main-hill`), large-deviation corollaries (`cor:hill-ld`, `cor:rescaled-hill-ld`), and Lambert $W$ inversion (`rem:lambert`). |
| `Papers/arxiv_2609_31127/OptimalityCore.lean` | Power-transformed quantile classes, order-statistic Jacobian change-of-measure, and optimality witness (`thm_hill_optimality_witness`). |
| `Papers/arxiv_2609_31127/Optimality.lean` | Optimality of the rescaled Hill estimator among scale-invariant estimators (`thm:hill-optimality`), non-scale-invariant counterexample (`lem:non-scale-invariant`), and consistency vs. conservativeness (`cor:conservativeness-consistency`). |
| `Papers/arxiv_2609_31127/SecondOrderAux.lean` | Auxiliary second-order ratio, Egorov eventual constant sign, and the $\rho < 0$ uniform second-order expansion. |
| `Papers/arxiv_2609_31127/SecondOrderRV.lean` | Direct proof of de Haan–Ferreira Theorem 2.3.9 (`exists_secondOrderAux_haan`, both $\rho < 0$ and $\rho = 0$), monotone majorant $A^*$, and `lem:potter-soc`. |
| `Papers/arxiv_2609_31127/BiasCorrectedBounds.lean` | Bounds and expectation of $q_\rho$ (`eq:qrho-bounds`), signed second-order expansion (`lem:signed-soc`), and concentration of $E_{k,n}$ and $Q_k$ (`lem:ekn-concentration`, `lem:correction-concentration`). |
| `Papers/arxiv_2609_31127/BiasCorrected.lean` | Moderate deviations for $\rho < 0$ (`cor:hill-rho-neg`), bias-corrected Hill moderate deviations (`thm:hill-bias-corrected`), and conservative/unadjusted Hill decay rates (`cor:bias-corrected-conservative`, `eq:original-hill-decay`). |
| `Papers/arxiv_2609_31127/ModerateRhoZeroAux.lean` | Rewritten $\rho = 0$ second-order inequalities (`eq:haan-soc-rewritten`, `eq:haan-soc-rewritten-upper`), conditional Chernoff lemma, prefix exponential tilting, and Chebyshev helpers. |
| `Papers/arxiv_2609_31127/ModerateRhoZeroLower.lean` | Lower-tail moderate deviations for $\rho = 0$ (`thm_hill_rho0_lowerTail`). |
| `Papers/arxiv_2609_31127/ModerateRhoZero.lean` | Upper-tail and combined moderate deviations for $\rho = 0$ (`thm_hill_rho0_upperTail`, `thm_hill_rho0`). |
| `Papers/arxiv_2609_31127/Pickands.lean` | Weak consistency of Pickands estimator, strict sub-optimality of its rate (`lem:pickands-rate`), and large-deviation decay-rate upper bound (`thm:pickands`). |

## Source-to-Lean Correspondence

All declarations live in `namespace Papers.arxiv_2609_31127`.

| Paper Label (the source archive) | Lean Declaration(s) |
|:--- |:--- |
| `def:rescaled-hill` (`body.tex:48`) | `rescaledHillEstimator`, `hillStat_eq_hillEstimator` (`Defs.lean`) |
| `def:soc`, `eq:soc` (`body.tex:60`) | `SatisfiesSecondOrderCond`, `secondOrderKernel`, `IsSignedRegularlyVarying` (`Defs.lean`) |
| `def:conservative`, `eq:conservative-single` (`body.tex:75`) | `IsConservativeAtRate`, `AchievesDecayRate`, `IsUniformlyConservativeAtRate`, `IsConservativeAtRateOnSOC` (`Defs.lean`), `tendsto_prob_zero_of_isUniformlyConservativeAtRate` (`Coupling.lean`) |
| `lem:potter-rewritten` (`body.tex:176`) | `potterRate` (`Defs.lean`), `potterSet_nonempty_and_tendsto_potterRate`, `potterRate_bounds` (`MainHillBounds.lean`) |
| `thm:main-hill` (`body.tex:193`) | `thm_main_hill_upperTail`, `thm_main_hill_lowerTail`, `thm_main_hill_upperTail_of_inv_sqrt`, `thm_main_hill_lowerTail_of_inv_sqrt`, `thm_main_hill_upperTail_of_rpow`, `thm_main_hill_lowerTail_of_rpow`, `thm_main_hill_upperTail_md`, `thm_main_hill_lowerTail_md` (`MainHill.lean`) |
| `lem:hill-bound` (`body.tex:223`) | `lem_hill_bound` (`MainHillBounds.lean`) |
| `lem:intermediate-ld` (`body.tex:253`) | `intermediate_exp_orderStat_ld`, `intermediate_exp_orderStat_ld_real`, `exists_eta_intermediate_exp_orderStat_ld`, `intermediate_exp_orderStat_ld_of_littleO` (`GammaAndBinomial.lean`) |
| `cor:conditioning` (`body.tex:278`) | `tendsto_measure_one_of_compl_ld`, `limsup_log_div_le_neg_one_of_cond`, `liminf_log_div_ge_neg_one_of_cond`, `liminf_neg_log_div_ge_one_of_cond`, `limsup_neg_log_div_le_one_of_cond`, `tendsto_neg_log_div_of_cond` (`GammaAndBinomial.lean`) |
| `lem:gamma-cramer` (`body.tex:319`) | `gammaMeasure_real_{ge,gt,le,lt}_le`, `tendsto_inv_mul_log_gammaMeasure_{ge,gt,le,lt}` (`GammaAndBinomial.lean`) |
| `cor:gamma-cramer-md` (`body.tex:347`) | `tendsto_inv_mul_sq_log_gammaMeasure_{ge,gt,le,lt}` (`GammaAndBinomial.lean`) |
| `thm:upper-bounds` (`body.tex:366`) | `thm_upper_bounds_upperTail`, `thm_upper_bounds_lowerTail` (`MainHill.lean`) |
| `thm:lower-bounds` (`body.tex:409`) | `thm_lower_bounds_upperTail`, `thm_lower_bounds_lowerTail` (`MainHill.lean`) |
| `cor:hill-ld` (`body.tex:434`) | `cor_hill_ld_upperTail`, `cor_hill_ld_lowerTail` (`MainHill.lean`) |
| `rem:lambert` (`body.tex:445`) | `rem_lambert_pos`, `rem_lambert_neg` (`MainHill.lean`) |
| `cor:rescaled-hill-ld` (`body.tex:457`) | `cor_rescaled_hill_ld` (`MainHill.lean`) |
| `def:scale-invariant` (`body.tex:465`) | `IsScaleInvariant` (`Defs.lean`) |
| `def:nrv` (`body.tex:472`) | `IsNormalizedRegularlyVarying` (`Defs.lean`) |
| `thm:hill-optimality` (`body.tex:479`) | `thm_hill_optimality_witness` (`OptimalityCore.lean`), `thm_hill_optimality`, `not_isConservativeAtRate_mul_rateFun_add` (`Optimality.lean`) |
| `lem:non-scale-invariant`, `eq:non-scale-invariant` (`body.tex:614`) | `nonScaleInvariantEstimator` (`Defs.lean`), `lem_non_scale_invariant` (`Optimality.lean`) |
| `cor:conservativeness-consistency` (`body.tex:647`) | `cor_conservativeness_consistency`, `cor_conservativeness_consistency_one_sided` (`Optimality.lean`) |
| `lem:potter-soc` (`body.tex:673`) | `exists_secondOrderAux_haan`, `potterRate_isBigO_of_soc` (`SecondOrderRV.lean`) |
| `cor:hill-rho-neg` (`body.tex:715`) | `cor_hill_rho_neg_upperTail`, `cor_hill_rho_neg_lowerTail` (`BiasCorrected.lean`) |
| `eq:qrho-bounds` (`body.tex:732`) | `qRho_nonneg`, `qRho_le_inv_abs`, `integral_qRho_expMeasure` (`BiasCorrectedBounds.lean`) |
| `lem:signed-soc` (`body.tex:739`) | `lem_signed_soc`, `lem_signed_soc_exists` (`BiasCorrectedBounds.lean`) |
| `lem:ekn-concentration` (`body.tex:773`) | `lem_ekn_concentration` (`BiasCorrectedBounds.lean`) |
| `lem:correction-concentration` (`body.tex:801`) | `correctionTerm`, `lem_correction_concentration` (`BiasCorrectedBounds.lean`) |
| `thm:hill-bias-corrected` (`body.tex:829`) | `thm_hill_bias_corrected_upperTail`, `thm_hill_bias_corrected_lowerTail` (`BiasCorrected.lean`) |
| `cor:bias-corrected-conservative`, `eq:original-hill-decay` (`body.tex:895`) | `cor_bias_corrected_conservative_part1`, `cor_bias_corrected_conservative_part2`, `cor_bias_corrected_conservative_part3`, `cor_bias_corrected_isConservativeAtRateOnSOC` (`BiasCorrected.lean`) |
| `thm:hill-rho0` (`body.tex:932`) | `lem_haan_soc_rewritten_lower`, `lem_haan_soc_rewritten_upper` (`ModerateRhoZeroAux.lean`), `thm_hill_rho0_lowerTail` (`ModerateRhoZeroLower.lean`), `thm_hill_rho0_upperTail`, `thm_hill_rho0` (`ModerateRhoZero.lean`) |
| `thm:pickands` (`appendix.tex:9`) | `pickands_consistent`, `thm_pickands_limsup`, `thm_pickands`, `not_isConservativeAtRate_rescaledPickandsEstimator_of_gt` (`Pickands.lean`) |
| `lem:pickands-rate` (`appendix.tex:70`) | `pickandsRateFun`, `lem_pickands_rate` (`Pickands.lean`) |
| `lem:bin-lower` (`appendix.tex:96`) | `binomial_real_singleton_ge_exp_neg_binaryKLDiv` (`GammaAndBinomial.lean`) |
