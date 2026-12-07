# How Many Trees in a Random Forest? A Revisited Approach With Plateau Search and Optuna Integration

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **arXiv:2606.03549v2** (`Papers.arxiv_2606_03549`).

## Formalization Notes

Source: Vadim A. Porvatov, Andrey A. Dukhovny, and Andrey M. Lange, *How Many Trees in a Random Forest? A Revisited Approach With Plateau Search and Optuna Integration*, [arXiv:2606.03549v2](https://arxiv.org/abs/2606.03549) (*IEEE Access* 14, 2026, pp. 93670–93693; DOI: `10.1109/ACCESS.2026.3705574`).

None.

## Source & Attribution

- **Title**: *How Many Trees in a Random Forest? A Revisited Approach With Plateau Search and Optuna Integration*
- **Author(s)**: Vadim A. Porvatov, Andrey A. Dukhovny, and Andrey M. Lange
- **Copyright**: Copyright © 2026 the authors, retained under Creative Commons Attribution 4.0 International.
- **Source**: [arXiv:2606.03549v2](https://arxiv.org/abs/2606.03549) (`https://arxiv.org/abs/2606.03549`), published in *IEEE Access* 14 (2026), pp. 93670–93693, DOI: `10.1109/ACCESS.2026.3705574` (`https://doi.org/10.1109/ACCESS.2026.3705574`).
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0), [https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/) (legal code: [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Disclaimer of Warranties**: Both the original preprint and this adaptation are provided on an "as-is" basis without warranties or representations of any kind, as set forth in Section 5 of CC BY 4.0 ([https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Modifications / Adaptation Notice**: The Lean 4 modules under `Papers/arxiv-2606.03549/`, `Papers/arxiv-2606.03549.lean`, and `README.md` are an AI-generated formalization adapted from `arXiv:2606.03549v2`, translating and proving the theoretical mathematical statements in Lean 4. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Overview & Scope

All formalized definitions and theorems are proved from first principles **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with no `sorry` or extra axioms.

- **Formalized scope**: Every formalizable theoretical definition, equation, algorithm, lemma, and proposition in Section 1.1, Section 3.1–3.4, and the Appendix is formalized, together with quantitative `L²`-Gaussian coupling bounds and constructive non-Gaussian nested Random Forest witnesses on the infinite Rademacher product space establishing joint non-vacuity of all asymptotic theorems.
- **Outside the formal scope**: Empirical benchmark experiments on 12 UCI/Kaggle/scikit-learn datasets (Section 4, Tables `tab:datasets`–`tab:joint_hb_sf`, and empirical charts) and Python/Optuna library implementation engineering (Section 3.5) are not formalized.

## Module Correspondence

| Source section / label | Description | Lean module(s) | Key declarations |
|:--- |:--- |:--- |:--- |
| Section 1.1 (`eq:rf_def`, `eq:var`) | Random Forest ensemble predictor `\hat{y}_{\mathrm{RF}}`, conditional variance identity `σ² / T`, and `O(1 / T)` variance / `O(T^(-1/2))` std decay | [`EnsembleVariance.lean`](Papers/arxiv_2606_03549/EnsembleVariance.lean) | `rfPrediction`, `variance_rfPrediction`, `variance_rfPrediction_of_indepFun`, `isBigO_variance_rfPrediction`, `isBigO_std_rfPrediction`, `tendsto_variance_rfPrediction`, `gaussianEnsemble_variance_eq` |
| Section 3.1–3.2 (`plat_L_R`, `fig:plateau`, `alg:tune_rf_oob_plateau`) | Four-regime classification, real/integer triplet updates, optimization and revisit phases, and signed vs. absolute drift elimination | [`Defs.lean`](Papers/arxiv_2606_03549/Defs.lean), [`PlateauAlgorithm.lean`](Papers/arxiv_2606_03549/PlateauAlgorithm.lean) | `PlateauRegime`, `TripletAction`, `platLeft`, `platRight`, `classifyRegime`, `actionOfRegime`, `initRealTriplet`, `RealTriplet.shiftRight`, `RealTriplet.shiftLeft`, `roundTreeCount`, `runOptimizationPhase`, `mem_runOptimizationPhase_spec`, `selectBestTrial`, `selectBestTrial_mem`, `le_score_selectBestTrial`, `runRevisitPhase`, `runPlateauSearch`, `runPlateauSearch_eq_some_spec`, `signedAction_drift_probabilities` |
| Section 3.3 & Appendix (`eq:score_tail_alpha`, `prop:plateau_limit_alpha`, `eq:eps_inf`) | Power-law residual tail `S_T = S_∞ + c T^(-γ) + o(T^(-γ))`, limiting gap equivalence, relative tolerance bound `ε / (1 - sf^(-γ))`, and one-sided score bounds | [`PowerLawLimit.lean`](Papers/arxiv_2606_03549/PowerLawLimit.lean) | `HasPowerLawTail`, `epsInf`, `plateau_limit_alpha_signed_equiv`, `plateau_limit_alpha_equiv`, `plateau_limit_alpha_equiv_mul`, `plateau_limit_alpha_rel_bound`, `plateau_limit_alpha_rel_bound_mul`, `plateau_limit_alpha_upper_of_neg`, `plateau_limit_alpha_lower_of_pos`, `nat_plateau_limit_alpha_equiv`, `nat_plateau_limit_alpha_rel_bound` |
| Section 3.3 & Appendix (`lemma:delta`, `eq:delta_mean_G`, `eq:delta_var_G`) | First- and second-order Taylor approximations for `g(x, y) = (y - x) / x` and rigorous `o(B⁻¹)` delta-method mean and variance bounds | [`DeltaMethod.lean`](Papers/arxiv_2606_03549/DeltaMethod.lean) | `relDiff`, `taylor1RelDiff`, `taylor2RelDiff`, `hasFDerivAt_relDiff`, `relDiff_sub_taylor1RelDiff`, `relDiff_sub_taylor2RelDiff`, `integral_taylor1RelDiff`, `integral_taylor2RelDiff`, `variance_taylor1RelDiff`, `isLittleO_integral_relDiff_sub_taylor2`, `isLittleO_variance_relDiff_sub_taylor1` |
| Section 3.3 & Appendix (`eq:remark`, `prop:delta_asymptotic`, `eq:prop2_signed`) | First-order variance–covariance scaling, inter-forest correlation `1 / √sf`, signed relative variance asymptotics, and vanishing ratio `ρ_B → 0` | [`VarianceAsymptotics.lean`](Papers/arxiv_2606_03549/VarianceAsymptotics.lean) | `HasFirstOrderVarScaling`, `HasFirstOrderVarScalingNat`, `nestedRF_hasFirstOrderVarScalingNat`, `tendsto_correlation_inv_sqrt`, `deltaVarRelDiff`, `variance_relDiff_isEquivalent`, `isBigO_integral_relDiff_of_powerLaw`, `tendsto_meanToStdRatio_relDiff_zero` |
| Section 3.3 & Appendix (`prop:absolute_variance`, `eq:prop3_main`) | Folded-normal variance factor `1 - 2 / π`, `L²`-Gaussian coupling bound, `TendstoInDistribution` asymptotic-normality sufficiency, and absolute relative plateau variance asymptotics | [`FoldedNormalAsymptotics.lean`](Papers/arxiv_2606_03549/FoldedNormalAsymptotics.lean), [`GaussianCoupling.lean`](Papers/arxiv_2606_03549/GaussianCoupling.lean) | `foldedNormalVarFactor`, `foldedNormalVarFactor_zero`, `variance_abs_gaussianReal`, `variance_abs_relDiff_isEquivalent`, `variance_abs_relDiff_isEquivalent_of_powerLaw`, `abs_integral_sub_gaussian_le_of_coupling`, `variance_abs_relDiff_isEquivalent_of_coupling`, `tendsto_integral_abs_of_tendstoInDistribution`, `variance_abs_relDiff_isEquivalent_of_tendstoInDistribution`, `variance_abs_relDiff_isEquivalent_of_powerLaw_of_tendstoInDistribution` |
| Section 3.3 (Non-Gaussian Witness) | Infinite product space over `TauCeti.Probability.rademacherMeasure`, symmetric random walk moments, Stirling's equivalence, CLT convergence, and non-Gaussian nested forest witness | [`RademacherWalk.lean`](Papers/arxiv_2606_03549/RademacherWalk.lean), [`VarianceWitnesses.lean`](Papers/arxiv_2606_03549/VarianceWitnesses.lean) | `rademacherProduct`, `rademacherWalk`, `integral_abs_rademacherWalk_two_mul`, `centralBinom_div_four_pow_isEquivalent`, `rademacherSB`, `rademacherSR`, `rademacher_not_gaussian`, `rademacher_tendstoInDistribution_relDiff`, `rademacher_variance_relDiff_isEquivalent`, `rademacher_variance_abs_relDiff_isEquivalent`, `rademacher_variance_abs_relDiff_isEquivalent_via_clt` |
| Section 3.4 (`eq:eps_acc`–`eq:eps_auc_ovo_balanced`) | Accuracy (`ProbabilityTheory.classificationAccuracy`) and binary/multiclass OvR & OvO ROC-AUC (`ProbabilityTheory.empiricalAuc`) quantization scales, balanced `K`-class reductions, and `Θ(1/n)` vs. `Θ(1/n²)` scaling | [`ToleranceScales.lean`](Papers/arxiv_2606_03549/ToleranceScales.lean) | `empiricalAccuracy`, `epsAcc`, `empiricalAccuracy_flip_one_abs_sub`, `epsAuc`, `empiricalAuc_swap_one_abs_sub`, `exists_distinct_rocIndicator_empiricalAuc_eq`, `macroOvrAuc`, `macroOvrAuc_swap_one_pair_bounds`, `macroOvrAuc_shared_swap_one_sub`, `exists_macroOvrAuc_swap_one_witness`, `macroOvoAuc`, `handTillOvoAuc`, `handTillOvoAuc_eq_macroOvoAuc`, `macroOvoAuc_swap_one_pair_bounds`, `exists_macroOvoAuc_swap_one_witness`, `epsAucOvr`, `epsAucOvo`, `epsAucOvr_balanced`, `epsAucOvo_balanced`, `epsAucOvo_two_const_eq_epsAuc`, `exists_balanced_classSize_witness`, `isTheta_epsAcc_inv`, `isTheta_epsAucOvo_balanced_inv_sq` |

## Verification

Built and checked under Lean `v4.36.0` (`Papers.arxiv_2606_03549`):

- Scoped build: `lake build`
- Linter: `lake exe runLinter --no-build`
- Module system: `lake exe module-system 'Papers.arxiv_2606_03549'`
- Axioms: `lake exe axioms --module 'Papers.arxiv_2606_03549'` (`propext`, `Classical.choice`, `Quot.sound` only)
