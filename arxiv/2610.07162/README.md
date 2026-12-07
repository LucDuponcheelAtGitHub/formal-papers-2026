# Adversarial Training for Deep Hedging in Nonstationary Markets (`arXiv:2610.07162v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical theory of *Adversarial Training for Deep Hedging in Nonstationary Markets* by Philipp J. Schneider, Lukas Looser, Antoine Garin, Shuhan Liu, and Daniel Kuhn (`arXiv:2610.07162v1`).

## Source & Attribution

- **Title**: *Adversarial Training for Deep Hedging in Nonstationary Markets*
- **Author(s)**: Philipp J. Schneider, Lukas Looser, Antoine Garin, Shuhan Liu, Daniel Kuhn
- **Copyright**: Copyright © 2026 Philipp J. Schneider, Lukas Looser, Antoine Garin, Shuhan Liu, Daniel Kuhn (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2610.07162 (`arXiv:2610.07162v1`); arXiv cs.LG (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Axioms**: Every formalized definition, lemma, proposition, and theorem in `Papers/arxiv_2610_07162/` is proved under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero custom axioms, zero megatheorems, and zero `sorry`s. In particular, the i.i.d. empirical $p$-Wasserstein convergence rate $\mathbb{E}[W_p(\bar P_k, P)^p] \le C k^{-\nu}$ with $\nu = p / (2(p + d(T+1) + 1)) \in (0, 1/2)$ on bounded subsets of $(\mathbb{R}^{d(T+1)}, d_{\kappa,\lambda})$ used in Appendix C.2.1 is proved directly from first principles via Cartesian grid quantization.
- **Namespace**: All declarations live inside `namespace Papers.arxiv_2610_07162` and are exported via `Papers/arxiv_2610_07162.lean`.
- **Coverage boundary**: Sections 2, 3, and 4 (Algorithms 1 and 2) together with Appendices B, C, and the analytical definitions and remarks of Appendix D (Appendices D.1–D.3, D.5–D.6, equations (44)–(46), and Remark D.1) are formalized. Section 5 and Appendices D.4, D.7, and E report Monte Carlo simulation benchmarks, neural-network training curves, and empirical tables for Heston and generalized affine diffusion (GAD) experiments and are outside mathematical formalization scope.

## Section-to-Module Mapping

| Paper Section / Appendix (`arXiv:2610.07162v1`) | Lean Module | Principal Declarations |
|:--- |:--- |:--- |
| Sec. 2, Sec. 2.1–2.2 (core carriers & drift definitions) | `Papers/arxiv_2610_07162/Defs.lean` | `WeightedTrajectory`, `pathNorm`, `pathDist`, `pathDualNorm`, `pathDualMaximizer`, `pnl`, `pnlWithCost`, `turnover`, `IsOCELoss`, `oceRisk`, `dhLoss`, `IsPathSpace`, `wassersteinBall`, `wassersteinRobustValue`, `effSampleSize`, `driftIndex`, `NonstationarySamplingDrift`, `calibratedRadius` |
| Sec. 3.1–3.3, App. B.3 (Remark B.4), divergence bridges | `Papers/arxiv_2610_07162/TwoBudgetSet.lean` | `IsEntropyFunction`, `IsLocallyRegularEntropy`, `klEntropy`, `chiSqEntropy`, `phiDivergence`, `phiDivergence_klEntropy_eq_klDiv`, `phiDivergence_chiSqEntropy_eq_chiSqDiv`, `phiDivergence_ofReal_eq_fDiv`, `twoBudgetBall`, `twoBudgetRobustValue`, `anchorReweightSet`, `innerTransportValue`, `pureReweightValue`, `LossRegularity`, `weightedLossStd`, `transportSensitivity`, `tiltStep`, `structuredWeights`, `structuredPaths`, `structuredAttackLaw` |
| Sec. 2, App. B.1, Remark B.1, App. D.1–D.2, D.5–D.6 (eqs. (45)–(46)) | `Papers/arxiv_2610_07162/MarketRisk.lean` | `measurable_holdingsAt_of_adapted`, `measurable_pnl_of_adapted`, `measurable_pnlWithCost_of_adapted`, `dhLoss_integral_inf_eq_oceRisk`, `isConvexRiskMeasure_bcfOCERisk`, `oceRisk_cvarOCELoss_eq_expectedShortfall`, `oceRisk_entropicOCELoss_eq_entropicRisk`, `oceRisk_meanCVaR_eq`, `lipschitzWith_europeanCallPayoff`, `lipschitzWith_asianCallPayoff`, `isOCELoss_smoothCVaROCELoss`, `tendsto_smoothCVaROCELoss_atTop` |
| Sec. 2.1, Prop. 3.4, App. B.2, Remarks B.2–B.3, App. C.1, App. C.2.2 (Prop. C.3) | `Papers/arxiv_2610_07162/DualGeometry.lean` | `weighted_path_dual_geometry`, `norm_pathDualMaximizer`, `pathInner_pathDualMaximizer`, `norm_pathPairingCLM`, `fderiv_eq_pathInner_pathGrad`, `IsPathSpace.measurableSet`, `wassersteinEDist_top_le_iff_exists_isCoupling_ae_dist_le`, `weighted_coupling_bound` |
| App. C.2.1 (empirical $W_p^p$ rate, Lemma C.1, Prop. C.2) | `Papers/arxiv_2610_07162/EmpiricalGridRate.lean`, `Papers/arxiv_2610_07162/EmpiricalConcentration.lean` | `one_le_effSampleSize`, `effSampleSize_le_natCast`, `integral_wassersteinEDist_uniformProbMeasure_rpow_le`, `expectation_bound_effSampleSize`, `concentration_bound_effSampleSize` |
| Sec. 2.2, Theorem 2.3, App. C.2.2–C.2.4 (Lemma C.4, Theorem C.5, Remark C.6) | `Papers/arxiv_2610_07162/DriftCoverage.lean` | `drift_aware_wasserstein_bound`, `dlb_coverage`, `drift_aware_next_period_risk`, `drift_aware_next_period_risk_real`, `exists_maximizer_calibrationObjective`, `truncatedPolyWeights`, `isWeightVec_truncatedPolyWeights` |
| Sec. 3.1, Defs. 3.1–3.2, Remark 3.3, App. C.3.1 (Prop. C.7) | `Papers/arxiv_2610_07162/TwoBudgetReduction.lean` | `IsEntropyFunction.jensen_integral`, `local_quadratic_bounds_of_isLocallyRegularEntropy`, `isLocallyRegularEntropy_klEntropy`, `isLocallyRegularEntropy_chiSqEntropy`, `wassersteinBall_subset_twoBudgetBall`, `twoBudgetBall_zero_tau_eq_wassersteinBall`, `twoBudgetRobustValue_zero_eps_eq_pureReweightValue`, `two_budget_exact_reduction` |
| App. B.3 (Remark B.4), App. C.3.1 (Lemma C.8) | `Papers/arxiv_2610_07162/UniformOTExpansion.lean` | `transportSensitivity_mul_bounds_of_mem_supportSmallReweightSet`, `innerTransportValue_zero`, `perturbation_loss_expansion`, `uniform_ot_supportSmallReweight_expansion`, `uniform_ot_reweighted_expansion` |
| Sec. 3.2, Theorem 3.6, App. C.3.1 (Lemma C.9) | `Papers/arxiv_2610_07162/JointExpansion.lean` | `phi_reweighting_expansion`, `two_budget_joint_first_order_expansion`, `two_budget_ot_phi_taylor_dhLoss`, `wassersteinRobustValueReal_first_order_expansion`, `twoBudgetRobustValue_zero_eps_first_order_expansion` |
| Sec. 4 (Alg. 1), App. D.3 (Alg. 2), App. D.6 (eq. (44), Remark D.1), market witness | `Papers/arxiv_2610_07162/WrapAlgorithms.lean` | `isGreatest_tiltStep`, `structuredMultipliers_mem_anchorReweightSet`, `advBatchObjective_univ_eq_integral`, `wrapOneStepBatch_uniform_zero_tau_eq_wpgd`, `wrapMultiStep_invariants`, `wrapMultiStep_mem_twoBudgetBall`, `wrapMultiStep_zero_tau`, `wrapMultiStep_zero_eps`, `isLittleO_expTiltMultipliers`, `exists_nonstationary_market_joint_witness` |
| Sec. 3.3 (Theorem 3.7), App. C.3.2 & end-to-end synthesis | `Papers/arxiv_2610_07162/AdversarialAttack.lean` | `tiltStep_asymptotic`, `eventually_structuredAttackLaw_mem_twoBudgetBall`, `integral_structuredAttackLaw_expansion`, `structured_phi_ot_first_order_attack`, `structured_phi_ot_first_order_attack_dhLoss`, `wasserstein_oneStep_attack_first_order_optimal`, `phi_oneStep_attack_first_order_optimal`, `nonstationary_deep_hedging_end_to_end_witness` |

## Verification

```bash
lake build
lake exe runLinter --no-build
lake exe module-system 'Papers.arxiv_2610_07162'
lake exe axioms --module 'Papers.arxiv_2610_07162'
```
