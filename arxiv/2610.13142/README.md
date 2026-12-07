# `arxiv-2610.13142`: Structure-Aware Online Optimization of the Age of Information with Unknown System Statistics

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of:

* **Authors**: Yoshiaki Inoue, Michel Mandjes, and Liron Ravner
* **Title**: *Structure-Aware Online Optimization of the Age of Information with Unknown System Statistics*
* **Preprint**: `arXiv:2610.13142v1` (`cs.IT` / `math.IT` / `math.OC`, 2026-10-09, updated 2026-10-12), [https://arxiv.org/abs/2610.13142](https://arxiv.org/abs/2610.13142)
* **Compiled source**: `AoI_Opt_main.tex`

## Source & Attribution

- **Title**: *Structure-Aware Online Optimization of the Age of Information with Unknown System Statistics*
- **Author(s)**: Yoshiaki Inoue, Michel Mandjes, Liron Ravner
- **Copyright**: Copyright © 2026 Yoshiaki Inoue, Michel Mandjes, Liron Ravner (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2610.13142 (`arXiv:2610.13142v1`); arXiv cs.IT (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

---

## Scope

* **Formalized mathematical content (`AoI_Opt_main.tex:132–1476`, `2094–3468`)**:
  * Section II: General information-update model, informative packet extraction, AoI sample-path process $A_t$, trapezoid integral decomposition, decision-epoch cost decomposition, long-run $\limsup$ objective $Q$, and structural gradient models for Examples 1–4.
  * Section III (Figure 1, Assumption 1, Theorem 1): Closed-loop projected SGD algorithm, Robbins–Monro bias-variance-projection analysis, almost-sure convergence under global minimality (`IsMinOn`) or strict convexity, and boundary-inclusive convergence.
  * Section IV & Appendices A–D: Strict convexity for FCFS dedicated (Theorem 2, Appendix A Lemma 10) and background-traffic queues (Theorem 6 on the subcritical region, Appendix B Corollary 11, which is unlabeled in `AoI_Opt_main.tex`), Lipschitz and $O(1/n)$ MSE bounds (Lemmas 3, 4, 7, 8, and Appendix C Lemma 12), closed-loop convergence for Examples 1–4 (Propositions 5 and 9, Algorithm 1, plus Examples 3 and 4), and Appendix D multivariate delta-method asymptotic normality and Studentized confidence intervals.
  * **Example 2 tagged-packet model (`Example2TaggedBase.lean`–`Example2Convergence.lean`)**: Formalizes the genuine Bernoulli($p = \lambda / (\lambda + \lambda_{\mathrm{bg}})$)-thinned $M(\lambda) + M(\lambda_{\mathrm{bg}})/GI/1$ tagged-packet sojourn process (`mmg1BaseLaw`, `mmg1TaggedSojournFromDelay`), the tagged-sojourn recovery counter `bgRecoveryCount` and initial delay transition `bgNextInitDelay` under tagged rate $\lambda_{\min}$ (`0 < μH (Set.Iic w)`), and the coupled per-epoch update and recovery streams `(U, V)` in `alg_background_convergence`.
* **Out-of-scope empirical content (`AoI_Opt_main.tex:1477–2088`)**: Section V reports numerical Monte Carlo experiments, trajectory and benchmark plots, summary tables, and safeguarded heuristic rules whose convergence proof is explicitly disclaimed by the authors (`AoI_Opt_main.tex:1852–1854`); these numerical experiments and disclaimed heuristic variants are excluded from formalization.
* **Indexing and explicitness conventions**: Epoch indices start at $k = 0$ (so the polynomial schedules use $(k + 1)^{-\alpha}$ and integer sample counts $n^{\langle k \rangle} \ge c_2 (k + 1)^\beta$ via `sgdSampleScale`/`sgdSampleCount`); standard tacit domain conditions (`0 < E[H]`, `MemLp id 2 μH`, `0 ≤ λ_bg`, `0 < λ_min`, `0 < μH (Set.Iic w)`) are recorded explicitly; in Lemma 4 (proof at `AoI_Opt_main.tex:2873–2888`) the formalization proves the sharper bounded-difference truncation bound rather than the intermediate factor `12` vs. `6` slip in the paper's proof text; and in Lemma 12(ii) (`lem_D_mixing_part2`), the pointwise derivative in $\sup_\ell \lvert \mathrm{d}/\mathrm{d}\ell\, f_\ell \rvert$ is formalized via `HasDerivWithinAt` on $[l_1, l_2]$ with a jointly measurable bounded derivative.

---

## Module Map

* **Top-level export**: [`Papers/arxiv_2610_13142.lean`](Papers/arxiv_2610_13142/) — re-exports all 16 submodules below.

| Module | Paper Coverage | Key Declarations (`Papers.arxiv_2610_13142.*`) |
| --- | --- | --- |
| [`AoIModel.lean`](Papers/arxiv_2610_13142/AoIModel.lean) | Sec. II, Assump. 1 | `arrivalTime`, `receptionTime`, `informativePackets`, `aoiProcess`, `stationaryMeanAoIFormula`, `tendsto_timeAvg_aoiProcess`, `cumulativeAoI_decisionTime_eq_sum`, `latestDecisionEpoch`, `sourceRealizedAvgCost`, `realizedAvgCost`, `longRunObjective`, `tendsto_realizedAvgCost_sub_timeAvg_zero`, `sourceRealizedAvgCost_diverges_counterexample`, `RegularityAssumptions`, `exists_regularityAssumptions_witness` |
| [`SGDConvergence.lean`](Papers/arxiv_2610_13142/SGDConvergence.lean) | Sec. III, Fig. 1, Thm. 1 | `sgdStepSize`, `sgdSampleCount`, `sgdStep`, `thm_SGD_convergence_general`, `thm_SGD_convergence_2`, `thm_SGD_convergence_of_strictConvexOn`, `not_converge_to_lamStar_without_isMinOn_counterexample`, `exists_sgd_convergence_witness` |
| [`Convexity.lean`](Papers/arxiv_2610_13142/Convexity.lean) | Sec. IV-A/B, Thms. 2, 6, App. A–B | `lem_ineq`, `fcfsMeanAoI`, `thm_FD_convex_region`, `thm_FD_convex`, `cor_zeta_ineq`, `bgMeanAoI`, `bgGradScalar`, `bgGradReduced`, `thm_FB_convex_region`, `thm_FB_convex`, `not_convexOn_bgMeanAoI_unadjusted_Ioo`, `aoi_convexity_expMeasure_two_witness` |
| [`Example1.lean`](Papers/arxiv_2610_13142/Example1.lean) | Sec. IV-A (Ex. 1, Lem. 3) | `fcfsDelay`, `fcfsRecoveredService`, `fcfsParamSpace`, `fcfsTrueParam_mem_fcfsParamSpace`, `fcfsRawEstimator`, `fcfsTruncEstimator`, `fcfsTruncEstimator_mem_fcfsParamSpace`, `fcfs_g_lip` |
| [`Example1Convergence.lean`](Papers/arxiv_2610_13142/Example1Convergence.lean) | Sec. IV-A, App. C (Lem. 4, Prop. 5) | `meas_fcfsTruncEvent_le`, `fcfs_theta_MSE`, `fcfs_condExp_theta_MSE`, `regularityAssumptions_fcfs`, `prop_FD_convergence`, `prop_FD_convergence_of_recovered`, `exists_fcfs_convergence_witness` |
| [`Example1CLTCov.lean`](Papers/arxiv_2610_13142/Example1CLTCov.lean) | App. D (CLT cov. & consistency) | `fcfsCovMatrix`, `fcfs_rawEstimator_clt`, `fcfsSampleCovMatrix`, `tendsto_ae_fcfsTruncEstimator`, `tendsto_ae_fcfsSampleCovMatrix` |
| [`Example1CLT.lean`](Papers/arxiv_2610_13142/Example1CLT.lean) | App. D (Delta-method CLT & CI) | `fcfsGradJacobian`, `fcfsMeanAoIJacobian`, `fcfs_grad_clt_raw`, `fcfs_grad_clt_trunc`, `fcfs_meanAoI_clt_trunc`, `fcfs_grad_studentized_clt_and_ci_trunc`, `fcfs_meanAoI_studentized_clt_and_ci_trunc`, `exists_fcfs_clt_witness` |
| [`Example2MixingBase.lean`](Papers/arxiv_2610_13142/Example2MixingBase.lean) | Sec. IV-B, App. C (PASTA & cycles) | `mg1EpochStepSpace`, `mg1BaseLaw`, `mg1WaitFromDelay`, `mg1SojournFromDelay`, `integral_exp_neg_mg1SojournLaw_totalRate`, `mg1RegenTop`, `shiftAtRegen`, `mg1CycleLen` |
| [`Example2TaggedBase.lean`](Papers/arxiv_2610_13142/Example2TaggedBase.lean) | Sec. IV-B, App. C (Thinned $M+M/GI/1$ tagged process) | `mmg1EpochStepSpace`, `unitUniformMeasure`, `mmg1MarkLaw`, `mmg1BaseLaw`, `mmg1TagProb`, `mmg1TaggedIdxFromWait`, `mmg1TaggedSojournFromDelay`, `mmg1TaggedCenteredEmpiricalFromDelay`, `taggedPrefixFiltration`, `taggedRegenTop`, `taggedShiftAtRegen`, `mmg1CycleSum` |
| [`Example2Mixing.lean`](Papers/arxiv_2610_13142/Example2Mixing.lean) | App. C, Lem. 12 | `lem_D_mixing_part1_uniform`, `lem_D_mixing_part1`, `lem_D_mixing_part2`, `mg1_sojourn_mixing_expMeasure_witness` |
| [`Example2.lean`](Papers/arxiv_2610_13142/Example2.lean) | Sec. IV-B (Ex. 2, Lem. 7, Alg. 1) | `bgParamSpace`, `lem_g_lip_bg`, `bgEmpPsi`, `existsUnique_bgEmpPsi_eq_zero`, `bgRawEstimator`, `bgTruncEstimator`, `ae_exists_mmg1TaggedSojournFromDelay_le`, `bgRecoveryCount`, `bgNextInitDelay`, `bgNextInitDelay_ae_eq_find` |
| [`Example2MSE.lean`](Papers/arxiv_2610_13142/Example2MSE.lean) | Sec. IV-B, App. C (Lem. 8) | `bg_theta_MSE_of_le`, `bg_theta_MSE`, `bg_condExp_theta_MSE_of_le`, `bg_condExp_theta_MSE` |
| [`Example2Convergence.lean`](Papers/arxiv_2610_13142/Example2Convergence.lean) | Sec. IV-B (Alg. 1, Prop. 9) | `regularityAssumptions_bg`, `existsUnique_minimizer_bg`, `prop_BG_convergence`, `prop_BG_convergence_region`, `alg_background_convergence`, `exists_bg_convergence_witness` |
| [`Example3.lean`](Papers/arxiv_2610_13142/Example3.lean) | Sec. II-C, IV-C (Ex. 3) | `lcfsMeanAoI`, `lcfsGrad`, `lcfsObsVec`, `integral_norm_lcfsObsVec_sq_le_censoring`, `lcfsTruncEstimator`, `lcfs_g_lip`, `lcfs_theta_MSE`, `prop_LCFS_convergence`, `exists_lcfs_convergence_witness` |
| [`Example4.lean`](Papers/arxiv_2610_13142/Example4.lean) | Sec. II-C (Ex. 4 differentiation) | `gawWait`, `gawInterGen`, `strictMono_gaw_receptionTime`, `gawMeanAoI`, `gawMeanAoI_eq_stationaryMeanAoIFormula`, `gawTrueParam`, `gawGrad`, `hasDerivAt_gawMeanAoI`, `hasDerivAt_gawMeanAoI_of_ac`, `contDiffOn_gawMeanAoI` |
| [`Example4Convergence.lean`](Papers/arxiv_2610_13142/Example4Convergence.lean) | Sec. IV-D (Ex. 4 SGD) | `gawObsVec`, `gawParamSpace`, `gawTruncEstimator`, `gaw_g_lip`, `gaw_theta_MSE`, `prop_GAW_convergence`, `prop_GAW_convergence_of_ac`, `exists_gaw_convergence_witness` |

Supporting paper-independent modules in `PaperLib` (all verified under standard Lean axioms):

* `PaperLib.Probability.StochasticApproximation.ProjectedRobbinsMonro`: Hilbert/interval projected Robbins–Monro convergence and 1D convex-derivative optimality equivalence.
* `PaperLib.Probability.Queueing.MG1BusyTransform`: Takács fixed-point equation $\zeta(s, \lambda)$, positivity, Lipschitz continuity, and first/second derivatives.
* `PaperLib.Probability.Queueing.MG1BusyPeriod`: $M/G/1$ busy-period probability law, first moment $\mathbb{E}[H]/(1 - \lambda\mathbb{E}[H])$, Laplace transform $\zeta$, and sojourn Laplace identity.
* `PaperLib.Probability.Queueing.LindleyCycleMoment`: Uniform second-moment bounds on Lindley busy-cycle lengths for subcritical $M/G/1$ queues under $\mathbb{E}[H^2] < \infty$.

---

## Formalization Notes

Three mathematical refinements identified against the compiled LaTeX source (`AoI_Opt_main.tex` of `arXiv:2610.13142v1`) are recorded collegially below with genuine-carrier counterexamples and proved repairs under standard Lean axioms:

### 1. Problem Statement Objective Summation Index (Eq. (5))

* **Compiled source location**: `AoI_Opt_main.tex:367,371,380` (Section II-B, Eq. (5)) and `AoI_Opt_main.tex:1522`.
* **Claimed statement**: Defines the finite-horizon cumulative objective sum over decision epochs up to $M_\tau$ (the index of the latest informative packet received by time $\tau$), while identifying its long-run time average with the stationary AoI plus operational cost.
* **Issue**: In the general epoch model ($\ell^{\langle k \rangle}$ informative packets per decision epoch), $M_\tau$ counts *packets* (`latestInformativePacket βDag τ`) rather than *decision epochs* (`latestDecisionEpoch βDag ℓStep τ`, denoted $K_\tau$). Whenever multiple informative packets occur per epoch, summing epoch costs up to $M_\tau$ instead of $K_\tau$ includes far more epochs than occur in $[0, \tau]$ and can diverge even on deterministic systems with bounded AoI.
* **Lean counterexample**:
  * `Papers.arxiv_2610_13142.sourceRealizedAvgCost_diverges_counterexample` (`Papers/arxiv_2610_13142/AoIModel.lean`)

  For deterministic unit-rate arrivals/receptions $\alpha^\dagger_\ell = \beta^\dagger_\ell = \ell$ (`G_n = 1`, `D_n = 0`), $\kappa \equiv 0$, and decision-epoch boundaries $\ell^{\langle k \rangle} = k^2$, the true time-average AoI converges to $1/2$, yet the verbatim source expression `sourceRealizedAvgCost` diverges to $+\infty$ (`sourceLongRunObjective = ⊤`).
* **Sharp repair**: Replacing the packet upper bound $M_\tau$ with the decision-epoch upper bound $K_\tau = \mathrm{latestDecisionEpoch}(\beta^\dagger, \ell, \tau)$ in `realizedAvgCost` and `longRunObjective` matches the integral decomposition over $[0, \beta^\dagger_{\ell^{\langle K_\tau \rangle}}]$ and yields `longRunObjective = 1/2` on the same example, as well as the general asymptotic equivalence `tendsto_realizedAvgCost_sub_timeAvg_zero` whenever the trailing partial-epoch ratio vanishes.

---

### 2. Theorem 6: Strict-Convexity Domain for FCFS with Background Traffic

* **Compiled source location**: `AoI_Opt_main.tex:1226–1228` (Section IV-B, Theorem 6).
* **Claimed statement**: The stationary mean AoI Eq. (10) (`bgMeanAoI μH lamBg`) is a strictly convex function of $\lambda \in (0, 1/\mathbb{E}[H])$.
* **Issue**: When the background Poisson arrival rate $\lambda_{\mathrm{bg}}$ is strictly positive, the subcritical stability condition Eq. (9) is $(\lambda + \lambda_{\mathrm{bg}})\mathbb{E}[H] < 1$, i.e., $\lambda \in (0, 1/\mathbb{E}[H] - \lambda_{\mathrm{bg}})$ (which Appendix B uses in Corollary 11, unlabeled in `AoI_Opt_main.tex`, and Proposition 9 uses via $\lambda_{\mathrm{bg}} + \lambda_{\max} < 1/\mathbb{E}[H] - \epsilon$). For $\lambda \in (1/\mathbb{E}[H] - \lambda_{\mathrm{bg}}, 1/\mathbb{E}[H])$, the factor $1 - (\lambda + \lambda_{\mathrm{bg}})\mathbb{E}[H]$ in Eq. (10) turns negative after crossing the pole at $\lambda = 1/\mathbb{E}[H] - \lambda_{\mathrm{bg}}$, so Eq. (10) fails to be convex on $(0, 1/\mathbb{E}[H])$ even on pole-free subintervals where the Takács fixed point remains uniquely defined.
* **Lean counterexamples**:
  * `Papers.arxiv_2610_13142.not_convexOn_bgMeanAoI_unadjusted_Ioo` (`Papers/arxiv_2610_13142/Convexity.lean`)
  * `Papers.arxiv_2610_13142.not_strictConvexOn_bgMeanAoI_unadjusted_Ioo` (`Papers/arxiv_2610_13142/Convexity.lean`)

  These take the intended unit-rate exponential service distribution $\mu_H = \mathrm{Exp}(1)$ ($\mathbb{E}[H] = 1$, $\mathbb{E}[H^2] = 2$, `MemLp id 2 μH`, supported on $[0, \infty)$) with subcritical background rate $\lambda_{\mathrm{bg}} = 1/2$ ($\lambda_{\mathrm{bg}}\mathbb{E}[H] = 1/2 < 1$), and refute convexity on $(0, 1) = (0, 1/\mathbb{E}[H])$ using the three pole-free points $15/28, 3/4, 51/55 \in (1/2, 1)$ where $\zeta(\lambda, 1/2)$ equals $4/7, 1/2, 5/11$ respectively.
* **Sharp repair**: Strict convexity holds under `0 ≤ lamBg`, `MemLp id 2 μH`, and nonnegative service support on the exact subcritical stability region $\{\lambda > 0 \mid (\lambda + \lambda_{\mathrm{bg}})\mathbb{E}[H] < 1\}$ (and, when $0 < \mathbb{E}[H]$, on $(0, 1/\mathbb{E}[H] - \lambda_{\mathrm{bg}})$), proved in:
  * `Papers.arxiv_2610_13142.thm_FB_convex_region` (`Papers/arxiv_2610_13142/Convexity.lean`)
  * `Papers.arxiv_2610_13142.thm_FB_convex` (`Papers/arxiv_2610_13142/Convexity.lean`)

---

### 3. Assumption 1(iii) and Theorem 1: Unique Stationary Point vs. Global Minimizer

* **Compiled source location**: `AoI_Opt_main.tex:824–827` (Section III, Assumption 1(iii)), `AoI_Opt_main.tex:848–861` (Eqs. (22)–(23)), and `AoI_Opt_main.tex:876–884` (Theorem 1).
* **Claimed statement**: Assumption 1(iii) asks only that there exists a unique $\lambda_* \in \mathcal{L}$ satisfying $g(\lambda_*; \bm{\theta}_{\lambda_*}) + \kappa'(\lambda_*) = 0$ (Eq. (23)), the text at lines 856–861 asserts that under Assumption 1(i)–(iii) the global minimizer Eq. (22) is equivalently characterized as this unique zero-gradient point, and Theorem 1 concludes $\lambda^{\langle k \rangle} \to \lambda_*$ almost surely under Assumption 1 alone.
* **Issue**: Without either convexity of $\mathbb{E}_\lambda[A] + \kappa(\lambda)$ or an explicit optimality condition (`IsMinOn (stationaryObjective meanAoI κ) (allowableInterval lamMin lamMax) lamStar`), a unique interior zero of the continuous derivative $F'(\lambda) = g(\lambda; \bm{\theta}_\lambda) + \kappa'(\lambda)$ on $\mathcal{L} = [\lambda_{\min}, \lambda_{\max}]$ can be a strict global maximizer (or inflection point) of $F = \mathbb{E}_\lambda[A] + \kappa(\lambda)$. In that case, projected gradient descent moves away from $\lambda_*$ toward the boundary of $\mathcal{L}$.
* **Lean counterexample**:
  * `Papers.arxiv_2610_13142.not_converge_to_lamStar_without_isMinOn_counterexample` (`Papers/arxiv_2610_13142/SGDConvergence.lean`)

  This constructs a genuine non-overtaking information-update system on $\mathcal{L} = [1, 3]$ with inter-generation times $G_n \equiv 2$, positive delays $D_n(\lambda) \equiv 9 - (\lambda - 2)^2$, cost $\kappa \equiv 0$, and stationary mean AoI $\mathbb{E}_\lambda[A] = 10 - (\lambda - 2)^2$ (matching Eq. (2) and sample-path time-average convergence for every $\lambda \in [1, 3]$). All fields of `RegularityAssumptions` (Assumption 1(i)–(v)) hold with unique stationary point $\lambda_* = 2$, yet $\lambda_* = 2$ is not a minimizer (`¬ IsMinOn ... 2`), and the projected SGD trajectory starting at $\lambda^{\langle 0 \rangle} = 5/2$ converges to $3 \ne 2$.
* **Sharp repair**: Assuming global minimality `IsMinOn (stationaryObjective meanAoI κ) (allowableInterval lamMin lamMax) lamStar` (Eq. (22)) alongside Assumption 1 (`RegularityAssumptions.isMinOn_iff_coercive`), or assuming strict convexity of $\mathbb{E}_\lambda[A]$ on $\mathcal{L}$ (which automatically produces a unique global minimizer including boundary cases, via `RegularityAssumptions.isMinOn_stationaryObjective_of_convexOn` and `existsUnique_isMinOn_stationaryObjective_of_strictConvexOn`), ensures almost-sure convergence $\lambda^{\langle k \rangle} \to \lambda_*$:
  * `Papers.arxiv_2610_13142.thm_SGD_convergence_general` (`Papers/arxiv_2610_13142/SGDConvergence.lean`)
  * `Papers.arxiv_2610_13142.thm_SGD_convergence_2` (`Papers/arxiv_2610_13142/SGDConvergence.lean`)
  * `Papers.arxiv_2610_13142.thm_SGD_convergence_2_sgdSampleCount` (`Papers/arxiv_2610_13142/SGDConvergence.lean`)
  * `Papers.arxiv_2610_13142.thm_SGD_convergence_general_of_strictConvexOn` (`Papers/arxiv_2610_13142/SGDConvergence.lean`)
  * `Papers.arxiv_2610_13142.thm_SGD_convergence_of_strictConvexOn` (`Papers/arxiv_2610_13142/SGDConvergence.lean`)

## Verification

```bash
lake build
lake exe runLinter --no-build
lake env .lake/build/bin/module-system Papers.arxiv_2610_13142
```
