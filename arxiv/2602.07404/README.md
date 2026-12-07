# Formalization of Rosenman & Hunter (2026), *Adaptive Experimental Design Using Shrinkage Estimators*

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Adaptive Experimental Design Using Shrinkage Estimators*
- **Author(s)**: Evan T. R. Rosenman, Kristen B. Hunter
- **Copyright**: Copyright © 2026 Evan T. R. Rosenman, Kristen B. Hunter (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2602.07404 (`arXiv:2602.07404v2`); arXiv stat.ME (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

---

## Mathematical Scope

All mathematical definitions, lemmas, risk identities, minimax domination theorems, optimization
results, low-SNR regularization derivative ordering and Satterthwaite approximations, univariate
integral representations, adaptive optimization steps, and Empirical Bayes / FAB confidence interval
constructions in `revision_v2.tex` (`arXiv:2602.07404v2`) are
formalized with zero `sorry`s in `Papers.arxiv_2602_07404`.

Reusable multivariate Gaussian quadratic-form moments and Bao–Kan (2013) univariate Laplace-integral
identities for inverse Gaussian quadratic-form expectations are contributed in the paper-independent
module `PaperLib.Statistics.JamesStein.QuadraticRatioMoments`. Canonical largest-eigenvalue and
Mahalanobis quadratic-form definitions (`Matrix.lambdaMax` from
`PaperLib.Probability.Concentration.MatrixBernstein.Intrinsic` and
`ProbabilityTheory.mahalanobisForm` from `PaperLib.Statistics.Asymptotic.WaldWilks.Basic`) are
reused directly in `Defs.lean`. Two minor statement discrepancies in `arXiv:2602.07404v2`
(`eq:domCondition` for general `S` in Lemma 3, and the upper-endpoint sign typo in Appendix
`appendix:fab` at `revision_v2.tex:1769`) are documented with concrete counterexamples and sharp
repairs in [Formalization Notes](#formalization-notes). Section 4.2.3 defers the risk-minimizing
allocation for Dimmery's estimator to empirical analysis (`revision_v2.tex:435–436`). Sections
4.3.2–4.3.3, 5.3, 6, Appendices I–J, and Table `tab:k12-fab-high-hetero-high-v` report empirical
Monte Carlo simulations, runtime measurements, and plots; the deterministic optimization procedures
underlying those sections (`greedyAlgorithm`, sequential greedy assignment), the concrete
`K = 6, N = 1000` design witness, and the `K = 6, α = 1 / 20` FAB coverage witness are formalized
alongside joint non-vacuity witnesses.

---

## Module Map

| Module | Lines | Summary of Contents |
| :--- | ---: | :--- |
| `PaperLib.Statistics.JamesStein.QuadraticRatioMoments` | 865 | Searle Gaussian quadratic-form mean and variance; Bao–Kan univariate Laplace-integral identities |
| `Papers.arxiv-2602.07404.Defs` | 816 | Multi-arm potential-outcomes trial model, `diffInMeans` moments/covariance, `trialCovMatrix`, `Matrix.lambdaMax` spectral bounds (`PaperLib.Probability.Concentration.MatrixBernstein.Intrinsic`), `tildeP`, `sureEstimate`, candidate shrinkers, `neymanAlloc`, `snr` (aliasing `ProbabilityTheory.mahalanobisForm` in `PaperLib.Statistics.Asymptotic.WaldWilks.Basic`) |
| `Papers.arxiv-2602.07404.SteinRisk` | 473 | Spectral SURE identity (Lemma 1), `eq:risk`/`eq:SURE`, linear shrinkage SURE minimizer |
| `Papers.arxiv-2602.07404.QuadraticRatioSURE` | 525 | Quadratic-denominator SURE corollary for `3 ≤ K` and positive-definite covariance matrices |
| `Papers.arxiv-2602.07404.Domination` | 772 | Integrability, exact finite-sample risks (`eq:riskStatement`/`eq:bockRisk`, `eq:riskStatementSteinMin`, Appendix C Dimmery risk), Lemmas 2–3, `K = 2` counterexample |
| `Papers.arxiv-2602.07404.NeymanAlloc` | 1465 | Modified Neyman allocation (Lemma 4), Bunch–Nielsen–Sørensen eigenanalysis, `claim:bockMinAlloc` (`K ≥ 2`), `tildeP < K`, linearized KKT (`eq:solApprox`) |
| `Papers.arxiv-2602.07404.BockNullAndIntegrals` | 558 | Null-signal Bock risk (`eq:bockApproxRisk`) & `tildeP` monotonicity, Section 5.1 Bao–Kan univariate integrals (`eq:integrals1`) |
| `Papers.arxiv-2602.07404.BockRiskZero` | 753 | Parametric Bao–Kan integral derivatives, `snr` matrix-inverse derivatives, continuity at `τ = 0` & derivative ordering (`Lemma 5`, `lemma:bockRiskZero`), `K = 3, N = 100` joint non-vacuity |
| `Papers.arxiv-2602.07404.SUREMinAndDimmeryLowSNR` | 740 | Satterthwaite Gamma proxy (`eq:steinminRiskLowSNR`), `Tr(S²)` derivatives (`eq:trSigSqDerivs`), `eq:solApprox` gradient cancellation & `K = 9` witness |
| `Papers.arxiv-2602.07404.GreedyAdaptive` | 883 | Swap neighborhood `swapSet` (`card = K * (K + 1)`), static & positivity-preserving greedy swaps (`greedyAlgorithm`, `S^(j)`), sequential greedy step, `K = 6, N = 1000` joint non-vacuity |
| `Papers.arxiv-2602.07404.FABIntervals` | 728 | Implied Empirical Bayes prior (`eq:impliedModel`), moment scale `â`, Pratt / Yu–Hoff FAB spending function & inverse, `1 - α` coverage, interval sign-typo note, `K = 6, α = 1 / 20` witness |
| `Papers.arxiv_2602_07404` | 29 | Root public export module (`Papers/arxiv-2602.07404.lean`) re-exporting all ten paper modules |

---

## Source-to-Lean Correspondence

### Section 3 — SURE and Candidate Estimators (`revision_v2.tex:211–340`, Appendices A–C `1188–1271`)

- **Section 3.1–3.2 (Potential Outcomes & Difference-in-Means)**:
  `armMean`, `armVar`, `treatmentEffectVec`, `armCount`, `observedOutcome`, `diffInMeans`,
  `integral_diffInMeans_observedOutcome`, `variance_diffInMeans_observedOutcome`,
  `covariance_diffInMeans_observedOutcome_of_ne`, `covMatrix_diffInMeans_observedOutcome`,
  `trialCovMatrix`, `posDef_trialCovMatrix` (`Defs.lean`).
- **Spectral Bounds, Effective Dimension & Gaussian Risk**:
  `Matrix.lambdaMax` (`PaperLib.Probability.Concentration.MatrixBernstein.Intrinsic`);
  `exists_unit_eigenvector_lambdaMax`, `inner_toEuclideanLin_le_lambdaMax_mul_norm_sq`,
  `diag_le_lambdaMax`, `lambdaMax_pos`, `norm_toEuclideanLin_le_lambdaMax_mul_norm`,
  `lambdaMax_le_trace`, `trace_le_card_mul_lambdaMax`, `lambdaMax_le_of_forall_inner_le`,
  `tildeP`, `gaussianRisk`, `gaussianRisk_id`, `Dominates` (`Defs.lean`).
- **Lemma 1 (`lemma:sure`, `eq:risk`, `eq:SURE`, Appendix A `sec:proofSureLemma`)**:
  `jacobianMatrix`, `sureEstimate` (`Defs.lean`); `sure_risk_identity`, `sure_unbiased`
  (`SteinRisk.lean`); singular quadratic-denominator corollary `sure_quadratic_ratio` for `3 ≤ K`
  (`QuadraticRatioSURE.lean`).
- **Section 3.4 (Candidate Estimators & Linear Shrinkage)**:
  `bockEstimator`, `linearShrinkageEstimator`, `sureMinEstimator`, `dimmeryEstimator`
  (`Defs.lean`); `sureEstimate_linearShrinkage`, `linearShrinkage_sure_min` (`SteinRisk.lean`).
- **Exact Finite-Sample Risk Identities (`eq:riskStatement`/`eq:bockRisk`, Appendix H `eq:riskStatementSteinMin`, Appendix C `revision_v2.tex:1245–1248`)**:
  `gaussianRisk_bockEstimator`, `gaussianRisk_sureMinEstimator`, `gaussianRisk_dimmeryEstimator`
  (`Domination.lean`).
- **Minimax Dominance for Bock's Estimator**:
  `bockEstimator_dominates` (`Domination.lean`).
- **Lemma 2 (`lemma:riskBound_deltas`, Appendix B `sec:proof_deltas`)**:
  `sureMinEstimator_dominates` (`Domination.lean`).
- **Lemma 3 (`lemma:riskBound_deltad`, `eq:domCondition`, Appendix C `sec:proof_deltad`)**:
  `dimmeryEstimator_dominates` (repaired with `3 ≤ K`), `dimmeryEstimator_dominates_trialCovMatrix`
  (unconditional for `1 ≤ K` on `trialCovMatrix` with `0 < V 0`), and
  `dimmery_domination_counterexample_card_two` (`Domination.lean`; see [Formalization Notes](#formalization-notes)).

### Section 4 — Oracle Designs (`revision_v2.tex:341–826`, Appendices D–H `1272–1525`)

- **Lemma 4 (`lemma:neymanAlloc`, `eq:opt-prob`, `eq:opt-prob-enhanced`, Appendix D `sec:proof_neymanAlloc`)**:
  `feasibleAllocSet`, `neymanScale`, `neymanAlloc`, `neymanCovMatrix`, `snr` (aliasing
  `ProbabilityTheory.mahalanobisForm` in `PaperLib.Statistics.Asymptotic.WaldWilks.Basic`)
  (`Defs.lean`); `enhanced_risk_objective_eq` (`SteinRisk.lean`);
  `gaussianRisk_diffInMeans_eq_trace`, `neyman_stationarity`, `neymanAlloc_isMinOn`,
  `neymanAlloc_unique_minimizer`, `neyman_constrained_first_variation_zero` (`NeymanAlloc.lean`).
- **Approximation `eq:solApprox` (`revision_v2.tex:404–406`, Appendix E `appendix:solApprox` `1298–1348`)**:
  `traceGradTrialCov`, `hasDerivAt_trace_trialCovMatrix_zero`, `hasDerivAt_trace_trialCovMatrix_succ`,
  `traceGradTrialCov_neyman`, `hasFDerivAt_traceGradTrialCov_neyman`, `solApprox_linearized_kkt`
  (`NeymanAlloc.lean`).
- **Lemma 5 (`lemma:bockRiskZero`, `eq:riskConditionBock`, `revision_v2.tex:414–425`, Appendix F `sec:proofBockRisk` `1349–1425`) & Claim `claim:bockMinAlloc` (Appendix G `1427–1451`)**:
  `bockNullRiskFactor`, `map_inner_inv_multivariateGaussian_zero`, `integral_inv_inner_inv_zero`,
  `integral_norm_sq_div_inner_inv_sq_zero`, `gaussianRisk_bockEstimator_zero`,
  `bockNullRiskFactor_strictAntiOn`, `gaussianRisk_bockEstimator_zero_strictAnti_tildeP`
  (`BockNullAndIntegrals.lean`);
  `neyman_bunchNielsenSorensen`, `neyman_lambdaMax_bounds`, `neyman_eigenvector_ratio_le_two`,
  `hasDerivAt_tildeP_neyman_zero`, `hasDerivAt_tildeP_neyman_succ`, `bockMinAlloc_deriv_gt`,
  `bockMinAlloc_deriv_ge`, `claim_bockMinAlloc`, `tildeP_neymanCovMatrix_lt_card` (`NeymanAlloc.lean`);
  `bockRegTerm`, `bockRegTerm_zero`, `bockRegTerm_eq_integral_Ioi`,
  `hasDerivAt_bockInvQuadIntegral`, `hasDerivAt_bockRatioIntegral1`,
  `hasDerivAt_snr_trialCovMatrix_update`, `hasDerivAt_bockRegTerm_neyman_zero`,
  `hasDerivAt_bockRegTerm_neyman_succ`, `continuousAt_bockRegTermDeriv_zero`,
  `bockRegTerm_deriv_zero_ordering`, `lemma_bockRiskZero`, `bockRiskZero_nonvacuity_witness`
  (`BockRiskZero.lean`, using `snr` / `ProbabilityTheory.mahalanobisForm`).
- **Section 4.2.3 (SURE-Min Low-SNR Proxy & Gradient Cancellation, `eq:steinminRiskLowSNR`, `eq:trSigSqDerivs`, Appendix H `sec:riskApprox`)**:
  `satterthwaiteShape`, `satterthwaiteRate`, `integral_id_gammaMeasure_satterthwaite`,
  `variance_id_gammaMeasure_satterthwaite`, `integral_inv_gammaMeasure_satterthwaite`,
  `satterthwaite_inv_moment_eq`, `integral_inner_div_norm_pow_four_smul_one`,
  `sureMinSatterthwaiteRisk`, `sureMinSatterthwaiteRisk_eq`,
  `sureMinSatterthwaiteRisk_strictMonoOn`, `sureMinSatterthwaiteDelta`,
  `sureMinSatterthwaiteRisk_eq_add_delta`, `hasDerivAt_sureMinSatterthwaiteDelta_trSSq`,
  `deriv_sureMinSatterthwaiteDelta_trSSq_pos`, `trace_trialCovMatrix_sq`,
  `hasDerivAt_trace_trialCovMatrix_sq_zero`, `hasDerivAt_trace_trialCovMatrix_sq_succ`,
  `hasDerivAt_trace_neymanCovMatrix_sq_zero`, `hasDerivAt_trace_neymanCovMatrix_sq_succ`,
  `trace_neymanCovMatrix_sq_deriv_succ_strictAnti`,
  `trace_neymanCovMatrix_sq_deriv_zero_lt_succ`, `solApprox_sureMin_trace_cancellation`,
  `sureMin_lowSNR_ney_approx_pos_control`, `sureMin_lowSNR_ney_approx_pos_control_witness`
  (`SUREMinAndDimmeryLowSNR.lean`).
- **Sections 4.3.1–4.3.2 (Greedy Swapping & Simulation Setup, `greedyAlgorithm`, `S^(j)`, `sec:simSetup`)**:
  `trialEstimatorRisk`, `swapAlloc`, `swapSet`, `card_swapSet`, `greedySwapStep`, `greedySwapIter`,
  `posSwapSet`, `greedyPosSwapStep`, `greedyPosSwapIter`, `joint_nonvacuity_six_arms_thousand_units`,
  `joint_nonvacuity_neymanCovMatrix_six_arms_thousand_units` (`GreedyAdaptive.lean`).

### Section 5 — Adaptive Risk Minimization (`revision_v2.tex:827–1105`)

- **Section 5.1 (Bao–Kan Univariate Integrals, `eq:integrals1`)**:
  `bockRatioIntegrand`, `bockInvQuadIntegrand`, `bockRatioIntegral1`, `bockInvQuadIntegral`,
  `integrableOn_bockInvQuadIntegrand`, `integrableOn_bockRatioIntegrand`,
  `integral_inv_inner_inv_eq_integral_Ioi`,
  `integral_norm_sq_div_inner_inv_sq_eq_integral_Ioi`,
  `gaussianRisk_bockEstimator_eq_integral_Ioi` (`BockNullAndIntegrals.lean`).
- **Section 5.2 (Online Sequential Greedy Step & Warm-Up `N_{warm-up}`)**:
  `sequentialGreedyStep`, `sequentialGreedyStep_isMin`, `armCount_snoc`,
  `armCount_snoc_sequentialGreedyStep_eq`, `armCount_snoc_sequentialGreedyStep_isMin`
  (`GreedyAdaptive.lean`).

### Section 6 & Appendix K — Empirical Bayes FAB Confidence Intervals (`revision_v2.tex:1106–1167, 1744–1818`)

- **Implied Empirical Bayes Prior (`eq:impliedModel`)**:
  `ebImpliedPrior_eq_iff`, `ebImpliedPrior_forward`, `ebPosteriorCov_eq`, `ebMarginal_law`,
  `ebPriorScale_moment_eq`, `ebPriorScaleEst`, `ebPriorScaleEst_nonneg` (`FABIntervals.lean`).
- **Yu–Hoff / Pratt FAB Spending Function & Confidence Set**:
  `fabSpendFun`, `fabSpendFun_symm`, `fabSpendFun_half`, `fabSpendFun_strictMonoOn`,
  `continuousOn_fabSpendFun`, `tendsto_fabSpendFun_nhdsGT_zero`, `tendsto_fabSpendFun_nhdsLT_one`,
  `existsUnique_fabSpendFun`, `fabSpendInv`, `fabSpendFun_fabSpendInv`, `fabSpendInv_fabSpendFun`,
  `strictMono_fabSpendInv`, `continuous_fabSpendInv`, `fabSpendingTrial`,
  `strictMono_fabSpendingTrial`, `continuous_fabSpendingTrial`, `fabConfidenceSet`,
  `fabConfidenceSet_coverage`, `fabConfidenceSet_eq_Ioo`, `fab_literal_sign_typo_empty`,
  `fabConfidenceSet_nonvacuity_trial` (`FABIntervals.lean`; see [Formalization Notes](#formalization-notes)).

---

## Build & Verification

```bash
lake build PaperLib.Statistics.JamesStein.QuadraticRatioMoments
lake exe runLinter --no-build PaperLib.Statistics.JamesStein.QuadraticRatioMoments
lake exe module-system 'Papers.arxiv_2602_07404' PaperLib.Statistics.JamesStein.QuadraticRatioMoments
lake exe axioms --module 'Papers.arxiv_2602_07404' PaperLib.Statistics.JamesStein.QuadraticRatioMoments
```

## Formalization Notes

This section records two minor statement discrepancies observed while formalizing Evan T. R.
Rosenman and Kristen B. Hunter, *"Adaptive Experimental Design Using Shrinkage Estimators"*
(`arXiv:2602.07404v2`, `revision_v2.tex`) under standard Lean
axioms. For each item, we exhibit a concrete counterexample strictly under the literal published
statement together with the sharp repaired theorem formalized in `Papers/arxiv-2602.07404/`.

---

### 1. Dimension Requirement in Lemma 3 (`lemma:riskBound_deltad`, `revision_v2.tex:326–331`)

- **Compiled statement**: Lemma 3 asserts that $\delta_D$ dominates $\hat{\tau}$ whenever
  $$\frac{1}{2}\left(\max_k \sigma_k^2\right)\left((K - 2)\left(\max_k \sigma_k^2\right) + 4\lambda_{\max}\right) \leq \sum_{k=1}^K \sigma_k^4,$$
  without explicitly stating $K \geq 3$ in the lemma statement.
- **Discrepancy**: For a general positive-definite covariance matrix $\Sigma$, the inequality holds at
  $K = 2$ whenever $\Sigma = I_2$ ($2 \leq 2$), yet at $K = 2$ Dimmery's estimator
  `dimmeryEstimator S x = x - (((K : ℝ) - 2) / ‖x‖ ^ 2) • (Matrix.diagonal S.diag).toEuclideanLin x`
  reduces identically to the unshrunk identity $\hat{\tau}$, so its risk equals that of $\hat{\tau}$
  rather than strictly dominating it.
- **Verified counterexample (`Domination.lean`)**:
  `Papers.arxiv_2602_07404.dimmery_domination_counterexample_card_two` exhibits `K = 2`,
  `S = 1 : Matrix (Fin 2) (Fin 2) ℝ`, showing `S.PosDef`, the inequality `eq:domCondition` holds,
  `dimmeryEstimator S = id`, and `¬ Dominates S (dimmeryEstimator S) id`.
- **Sharp repair & trial-covariance reconciliation**:
  - For arbitrary positive-definite `S`, adding `3 ≤ K` yields strict dominance
    (`Papers.arxiv_2602_07404.dimmeryEstimator_dominates`).
  - For the paper's actual trial covariance matrix `trialCovMatrix V n` with positive control
    variance `0 < V 0`, treatment variances `0 < V k.succ`, and `0 < n k`, the off-diagonal
    entries `V 0 / n 0 > 0` force `max_k σ_k² < λ_max` at `K = 2` (and `σ_1² = λ_max` at `K = 1`),
    so `eq:domCondition` is unsatisfiable for `K = 1, 2`. Hence
    `Papers.arxiv_2602_07404.dimmeryEstimator_dominates_trialCovMatrix` holds unconditionally for
    all `1 ≤ K` without an extra `3 ≤ K` hypothesis.

---

### 2. Upper-Endpoint Sign Typo in Yu–Hoff FAB Interval (`revision_v2.tex:1769`)

- **Compiled statement**: In Appendix `appendix:fab` (`revision_v2.tex:1768–1770`), the FAB interval
  for $Y \sim \mathcal{N}(\theta, \sigma^2)$ is printed as
  $$\left( Y + \sigma z_{\alpha(1 - w(\theta))},\; Y + \sigma z_{\alpha w(\theta)} \right),$$
  with a $+$ sign before $\sigma z_{\alpha w(\theta)}$ in the upper endpoint.
- **Discrepancy**: In Yu & Hoff (2018) (Eq. (2)), the acceptance region is
  $(Y + \sigma z_{\alpha(1 - w(\theta))},\; Y - \sigma z_{\alpha w(\theta)})$ (since $z_{\alpha w} < 0$
  for $\alpha w < 1/2$, subtracting $\sigma z_{\alpha w(\theta)}$ places the upper endpoint above $Y$).
  With the printed $+$ sign, at $w(\theta) = 1/2$ the endpoints coincide and the open interval
  collapses to $\emptyset$.
- **Verified counterexample & sharp repair (`FABIntervals.lean`)**:
  - `Papers.arxiv_2602_07404.fab_literal_sign_typo_empty` proves that for any `0 < α < 1`, `0 < σ`,
    and constant `w ≡ 1 / 2`, the literal open interval `Set.Ioo (y + σ * Φ⁻¹(α(1 - w θ))) (y + σ * Φ⁻¹(α w θ))`
    is `∅`, whereas the repaired `fabConfidenceSet σ α w y` contains `y`.
  - `Papers.arxiv_2602_07404.fabConfidenceSet` implements the repaired Yu–Hoff acceptance set
    `{θ | y + σ * Φ⁻¹(α(1 - w θ)) < θ ∧ θ < y - σ * Φ⁻¹(α w θ)}`, with exact `1 - α` coverage
    proved in `fabConfidenceSet_coverage` and nonempty open-interval representation proved in
    `fabConfidenceSet_eq_Ioo`.
