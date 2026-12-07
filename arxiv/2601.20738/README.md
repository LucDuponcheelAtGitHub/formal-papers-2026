# SA-PEF: Step-Ahead Partial Error Feedback for Efficient Federated Learning (`arXiv:2601.20738v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical definitions, algorithmic dynamics, residual contraction theory, full- and partial-participation nonconvex convergence guarantees, hyperparameter monotonicity properties, and contractive compressors from *SA-PEF: Step-Ahead Partial Error Feedback for Efficient Federated Learning* (`arXiv:2601.20738v1`).

## Formalization Notes

The notes below record discrepancies encountered while formalizing *SA-PEF: Step-Ahead Partial Error Feedback for Efficient Federated Learning* (`iclr2026_conference.tex`, `arXiv:2601.20738v1`) under standard Lean axioms, together with compiling counterexamples in [`Errata.lean`](Papers/arxiv_2601_20738/Errata.lean) and sharp amended theorems.

### 1. Constant-Stepsize Specialization Displays (Theorem 1, Appendix A.1.3, Appendix A.3, and Remark 1)

- **Source locations (`arXiv:2601.20738v1`)**:
  - Theorem 1 (`iclr2026_conference.tex:324–342`), repeated in Appendix A.1.3 (`iclr2026_conference.tex:1043–1058`).
  - Appendix A.3 constant-stepsize partial-participation display (`iclr2026_conference.tex:1574–1580`, `1585`) and Remark 1 (`iclr2026_conference.tex:357–360`).
- **Note**:
  In Appendix A.1.2 (`iclr2026_conference.tex:1024–1037`), the general decaying-stepsize bound derives
  $$\frac{1}{R}\sum_{r=0}^{R-1}\mathbb{E}\|\nabla f(w_r)\|^2 \le \phi_R \frac{32}{\eta S_R}\Big[(f(w_0)-f_\star) + \sum_{r=0}^{R-1} V_r\sigma^2 + \sum_{r=0}^{R-1} H_r\nu^2 + \frac{\mathcal{E}_{\max}}{1-\rho_{\max}}\Bigl(1-\frac{1}{\delta}\Bigr)\sum_{r=0}^{R-1} B_r^{(\nu,\sigma)}\Big].$$
  When specializing to a constant inner stepsize $\eta_r \equiv \eta_0$ ($S_R = R\eta_0 T$, $\phi_R = 1$), the displayed constant-stepsize formulas introduce three algebraic discrepancies:
  1. The compression factor $(1 - 1/\delta)$ is placed in front of the entire variance/heterogeneity bracket $[C_\sigma \eta_0^2 L^2 T \sigma^2 + C_\nu \eta_0^2 L^2 T^2 \nu^2]$, which suppresses the uncompressed local-SGD drift contributions inside $V_0 \sigma^2$ and $H_0 \nu^2$ (making the bracket vanish at $\delta = 1$).
  2. The displayed coefficients $C_\sigma$ and $C_\nu$ are multiplied a second time by $\eta_0^2 L^2 T$ and $\eta_0^2 L^2 T^2$, and omit consistent division by $\eta_0 T$ across both brackets; in the Appendix A.3 constant-stepsize partial-participation display, an extra factor $\frac{32}{\eta p}$ also appears before $(1-1/\delta)$ and the mini-batch term carries $(\eta p m)^{-1}$ instead of $m^{-1}$.
  3. Under $\eta \le 1$, replacing $128 L\eta\eta_0\sigma^2/K$ with $128 L\eta_0\sigma^2/K$ (and similarly in partial participation) holds when $\eta \le 1$, though the literal inequality displayed without assuming $\eta \le 1$ drops $\eta$.
- **Compiling counterexamples (`Papers.arxiv_2601_20738`)**:
  - `exists_const_stepsize_lossless_counterexample` ([`Errata.lean`](Papers/arxiv_2601_20738/Errata.lean)) constructs a two-client heterogeneous smooth instance on `EuclideanSpace ℝ (Fin 2)` with lossless identity compression ($\delta = 1$), $\sigma = 0$, $\nu = 2 > 0$, interior $\alpha_r = 1/2$, and $w_0 = 0$ satisfying all hypotheses of Theorem 1, where `displayedConstRhs` equals $0$ while the average squared global gradient norm is strictly positive.
  - `exists_const_stepsize_displayed_bound_counterexample` ([`Errata.lean`](Papers/arxiv_2601_20738/Errata.lean)) constructs a strictly biased Top-$(d - 1)$ instance (`Optimization.topKApply`, $\delta = d/(d-1) > 1$) on `EuclideanSpace ℝ (Fin (2^60))` with exact suprema $E_{\max} = \mathcal{E}_0$ and $\rho_{\max} = \rho_0$, satisfying all hypotheses while strictly exceeding both `displayedConstRhs` and `displayedPPConstRhs` (even at full participation $p = 1$).
- **Amended Lean theorems**:
  - Full participation: `stationary_point_bound_const_stepsize_le` (exact specialization of Appendix A.1.2) and `stationary_point_bound_const_stepsize_eta_le_one` (with $\eta \le 1$) in [`Convergence.lean`](Papers/arxiv_2601_20738/Convergence.lean), jointly inhabited by `exists_intended_domain_const_stepsize_instance`.
  - Partial participation: `stationary_point_bound_ppNorm_const_stepsize_le`, `stationary_point_bound_ppNorm_const_stepsize_eta_le_one`, and `stationary_point_bound_ppSapef_const_stepsize_le` in [`PartialParticipationRates.lean`](Papers/arxiv_2601_20738/PartialParticipationRates.lean), jointly inhabited by `exists_intended_domain_pp_const_stepsize_instance` in [`PartialParticipationNonVacuity.lean`](Papers/arxiv_2601_20738/PartialParticipationNonVacuity.lean).

### 2. Unrescaled Virtual Iterate in One-Round Partial-Participation Descent (Lemma 7)

- **Source locations (`arXiv:2601.20738v1`)**:
  - Lemma 7 (Appendix A.3, `iclr2026_conference.tex:1498–1519`).
- **Note**:
  Under the unmodified partial-participation server step $w_{r+1} = w_r - \eta \bar{C}_{r+1}$ ($\bar{C}_{r+1} = \frac{1}{m}\sum_{k\in\mathcal{M}_r} C(u_{r+1}^{(k)})$) and unrescaled virtual iterate $x_r = w_r - \eta \tilde{e}_r$, Lemma 5 gives
  $$x_{r+1} - x_r = \eta\bigl[p(\alpha_r\bar{e}_r - \bar{g}_r) - (1-p)\bar{C}_{r+1}\bigr].$$
  Because Definition 1 guarantees only $\delta$-contraction $\mathbb{E}\|x - C(x)\|^2 \le (1 - 1/\delta)\|x\|^2$ without unbiasedness or inner-product alignment, the linear smoothness contribution $-\eta(1-p)\langle \nabla f(w_r), \bar{C}_{r+1}\rangle$ need not be nonpositive or negligible when $p < 1$ and $\delta > 1$. Consequently, the one-round descent inequality in Lemma 7 does not hold in general for the unrescaled pair $(w_{r+1}, x_r)$, even when $e_r = 0$, $\sigma = 0$, $\nu = 0$, and `(C1)`–`(C2)` hold.
- **Compiling counterexample (`Papers.arxiv_2601_20738`)**:
  - `exists_pp_unrescaled_virtualIterate_descent_counterexample` ([`Errata.lean`](Papers/arxiv_2601_20738/Errata.lean)) constructs a Borel-measurable deterministic contractive compressor ($\delta = 100 > 1$) on `EuclideanSpace ℝ (Fin 2)` with $K = 10$ clients, $m = 1$ active client ($p = 1/10$), $T = 1$, $e_r = 0$, $\sigma = 0$, $\nu = 0$, and `(C1)`–`(C2)` satisfied, showing that $\mathbb{E}[f(x_{r+1}) - f(x_r)] > 0$ along `virtualIterate`, giving a counterexample to Lemma 7 for every $c > 0$ and every $\widehat{\mathcal{E}}_r, \widehat{\mathcal{V}}_r, \widehat{\mathcal{H}}_r \in \mathbb{R}$.
- **Amended Lean theorems**:
  1. **Normalized server step (`ppNormNextGlobalModel`)**: scaling the server aggregation by $1/K$ instead of $1/m$ removes the $(1-p)\bar{C}_{r+1}$ term cleanly (`virtualIterate_ppNormNextGlobalModel_sub_eq` in [`PartialParticipation.lean`](Papers/arxiv_2601_20738/PartialParticipation.lean)), proving one-round descent (`one_round_ppNorm_virtualIterate_descent_le` and `exists_pos_one_round_ppNorm_descent_of_c1` in [`PartialParticipationDescent.lean`](Papers/arxiv_2601_20738/PartialParticipationDescent.lean)) and full convergence (`stationary_point_bound_ppNorm_const_stepsize_le`).
  2. **Rescaled virtual iterate (`ppScaledVirtualIterate`)**: for the unmodified server step `ppNextGlobalModel`, rescaling the virtual iterate to $x_r^{\mathrm{PP}} = w_r - \frac{\eta}{p}\tilde{e}_r$ cancels the $(1-p)\bar{C}_{r+1}$ drift term (`ppScaledVirtualIterate_ppNextGlobalModel_sub_eq` in [`PartialParticipation.lean`](Papers/arxiv_2601_20738/PartialParticipation.lean)), proving one-round descent (`one_round_ppScaledVirtualIterate_descent_le` in [`PartialParticipationDescent.lean`](Papers/arxiv_2601_20738/PartialParticipationDescent.lean)) and multi-round convergence (`avg_grad_norm_sq_ppSapef_decaying_stepsize_le` and `stationary_point_bound_ppSapef_const_stepsize_le` in [`PartialParticipationRates.lean`](Papers/arxiv_2601_20738/PartialParticipationRates.lean)).

## Source & Attribution

- **Title**: *SA-PEF: Step-Ahead Partial Error Feedback for Efficient Federated Learning*
- **Author(s)**: Dawit Kiros Redie, Reza Arablouei, Stefan Werner
- **Copyright**: Copyright © 2026 Dawit Kiros Redie, Reza Arablouei, Stefan Werner (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2601.20738 (`arXiv:2601.20738v1`); Transactions on Machine Learning Research, 2026
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Verification Summary

- **Axioms**: Every theorem in `Papers.arxiv_2601_20738` is proved **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero additional axioms.
- **Mathematical coverage**: All mathematical items in `iclr2026_conference.tex` (`arXiv:2601.20738v1`) are formalized in `namespace Papers.arxiv_2601_20738`, building directly on `TauCeti.HasLipschitzGrad`, `MeasureTheory.IsMartingaleDifference`, `EuclideanSpace ℝ (Fin d)`, and `Measure.infinitePi`.
- **Empirical exclusions**: Empirical image-classification experiments, deep neural network benchmarks, hyperparameter search grids, summary tables, and figure plots (`Plots/*.pdf`) are out of scope.
- **Source repairs**: Two algebraic and scaling discrepancies in the source preprint's constant-stepsize display (Theorem 1 / Appendix A.1.3 / Appendix A.3 / Remark 1) and unrescaled one-round partial-participation descent (Lemma 7) are shown not to hold as stated via counterexample in [`Papers/arxiv_2601_20738/Errata.lean`](Papers/arxiv_2601_20738/Errata.lean) and replaced by sharp amended theorems; see `## Formalization Notes`.

## Module Map

| File | Role |
|:--- |:--- |
| [`Papers/arxiv_2601_20738.lean`](Papers/arxiv_2601_20738/) | Umbrella module re-exporting all twelve submodules |
| [`Algorithm.lean`](Papers/arxiv_2601_20738/Algorithm.lean) | Smoothness, contractive compressors (`Optimization.topKApply`, `scaledSignCompressor`), Assumptions 1–3, SA-PEF dynamics (Algorithm 1), virtual iterate, residual contraction (Proposition 1) |
| [`IteratesMeasurability.lean`](Papers/arxiv_2601_20738/IteratesMeasurability.lean) | Filtration strong measurability, $L^2(\mu; E)$ propagation, and $L^1(\mu)$ objective integrability |
| [`LocalDrift.lean`](Papers/arxiv_2601_20738/LocalDrift.lean) | Per-step and $T$-summed local SGD drift bounds (Lemma 2) |
| [`MomentsAndResiduals.lean`](Papers/arxiv_2601_20738/MomentsAndResiduals.lean) | Second moments of $\bar{g}_r$ and $\alpha_r \bar{e}_r - \bar{g}_r$ (Lemma 3), residual energy recursion (Lemma 4) |
| [`Descent.lean`](Papers/arxiv_2601_20738/Descent.lean) | Per-round descent coefficients, one-round virtual-iterate descent, $R$-round telescoping, sufficient stepsize conditions (Lemma 1) |
| [`Convergence.lean`](Papers/arxiv_2601_20738/Convergence.lean) | Multi-round residual unrolling, decaying-stepsize rate (Appendix A.1.2), sharp constant-stepsize bound (Theorem 1), monotonicity (Appendix A.3), and intended-domain non-vacuity witness |
| [`PartialParticipation.lean`](Papers/arxiv_2601_20738/PartialParticipation.lean) | Uniform without-replacement sampling (`IsUniformClientSample`), PP dynamics and virtual-iterate identities (Lemma 5), active compression second moments (Lemma 6), PP residual recursion (Lemma 8), stalling vs. step-ahead |
| [`PartialParticipationMoments.lean`](Papers/arxiv_2601_20738/PartialParticipationMoments.lean) | Active-subset $1/m$ stochastic noise reduction, $L^2(\mu)$ membership, and active shifted-update second moments |
| [`PartialParticipationDescent.lean`](Papers/arxiv_2601_20738/PartialParticipationDescent.lean) | Repaired one-round PP virtual-iterate descent bounds (`one_round_ppNorm_virtualIterate_descent_le`, `one_round_ppScaledVirtualIterate_descent_le`) |
| [`PartialParticipationRates.lean`](Papers/arxiv_2601_20738/PartialParticipationRates.lean) | Multi-round PP residual unrolling, decaying- and constant-stepsize PP convergence rates (Remark 1, Appendix A.3), and PP hyperparameter monotonicity |
| [`PartialParticipationNonVacuity.lean`](Papers/arxiv_2601_20738/PartialParticipationNonVacuity.lean) | Intended-domain joint non-vacuity witness on an infinite-product uniform client-sampling space |
| [`Errata.lean`](Papers/arxiv_2601_20738/Errata.lean) | Counterexample witnesses for the literal displayed constant-stepsize formula and unrescaled one-round PP descent inequality |

## Source Correspondence

- **Problem & Assumptions (Eq. (1), Definition 1, Eq. (4), Assumptions 1–3)**: `globalObj`, `globalGrad`, `globalObjInf`, `hasLipschitzGrad_globalObj`, `IsContractiveCompressor`, `IsDetContractiveCompressor`, `IsRandomContractiveCompressor`, `IsLocalStochasticNoise`, `IsGradientDissimilar` in [`Algorithm.lean`](Papers/arxiv_2601_20738/Algorithm.lean).
- **Algorithm & Contraction (Algorithm 1, Section 3, Section 5.4, Proposition 1)**: `localDisplacementError_le`, `avgGradMismatchSq_le`, `sapefModel`, `sapefResidual`, `sapefVirtualIterate`, `virtualIterate_nextGlobalModel_sub_eq`, `rhoFactor_sub_rhoEF_lt_zero_of_lt_optAlpha`, `optAlpha_gt_84_of_le_one_eighth`, `rhoMin_le_rhoFactor`, `tendsto_rhoMin_zero`, `tendsto_rhoMin_div_rhoEF_zero` in [`Algorithm.lean`](Papers/arxiv_2601_20738/Algorithm.lean).
- **Concrete Compressors (Lemma 9, Appendix B.1–B.2)**: `isDetContractiveCompressor_topKApply` (on `Optimization.topKApply`) and `isDetContractiveCompressor_scaledSignCompressor` in [`Algorithm.lean`](Papers/arxiv_2601_20738/Algorithm.lean).
- **Full-Participation Analysis (Lemma 2, Lemma 3, Lemma 4, Lemma 1, Appendix A.1.2, Theorem 1, Appendix A.3)**: `sum_local_model_drift_le` ([`LocalDrift.lean`](Papers/arxiv_2601_20738/LocalDrift.lean)), `shifted_avg_update_second_moment_le` and `residual_energy_recursion_le` ([`MomentsAndResiduals.lean`](Papers/arxiv_2601_20738/MomentsAndResiduals.lean)), `one_round_virtualIterate_descent_le`, `telescoped_sapef_descent_le`, and `descentGradCoeff_le` ([`Descent.lean`](Papers/arxiv_2601_20738/Descent.lean)), `avg_grad_norm_sq_decaying_stepsize_le`, `stationary_point_bound_const_stepsize_le`, `stationary_point_bound_const_stepsize_eta_le_one`, `rhoFactor_mono_*`, `constTheta_mono_*`, and `exists_intended_domain_const_stepsize_instance` ([`Convergence.lean`](Papers/arxiv_2601_20738/Convergence.lean)).
- **Partial-Participation Analysis (Remark 1, Lemma 5, Lemma 6, Lemma 7, Lemma 8, Appendix A.3)**: `IsUniformClientSample`, `exists_isUniformClientSample`, `virtualIterate_ppNormNextGlobalModel_sub_eq`, `ppScaledVirtualIterate_ppNextGlobalModel_sub_eq`, `subset_avg_comp_second_moment_le`, `pp_residual_energy_recursion_le`, `ppRhoFactor_lt_zero_alpha` ([`PartialParticipation.lean`](Papers/arxiv_2601_20738/PartialParticipation.lean)), `ppActiveShiftedUpdate_second_moment_le` ([`PartialParticipationMoments.lean`](Papers/arxiv_2601_20738/PartialParticipationMoments.lean)), `one_round_ppNorm_virtualIterate_descent_le`, `exists_pos_one_round_ppNorm_descent_of_c1`, `one_round_ppScaledVirtualIterate_descent_le` ([`PartialParticipationDescent.lean`](Papers/arxiv_2601_20738/PartialParticipationDescent.lean)), `avg_grad_norm_sq_ppNorm_decaying_stepsize_le`, `avg_grad_norm_sq_ppSapef_decaying_stepsize_le`, `stationary_point_bound_ppNorm_const_stepsize_le`, `stationary_point_bound_ppNorm_const_stepsize_eta_le_one`, `stationary_point_bound_ppSapef_const_stepsize_le`, `ppRhoFactor_mono_*`, `ppConstTheta_*` ([`PartialParticipationRates.lean`](Papers/arxiv_2601_20738/PartialParticipationRates.lean)), and `exists_intended_domain_pp_const_stepsize_instance` ([`PartialParticipationNonVacuity.lean`](Papers/arxiv_2601_20738/PartialParticipationNonVacuity.lean)).
