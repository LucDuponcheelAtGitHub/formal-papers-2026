# Formalization of *Bandit Convex Optimization with Gradient Prediction Adaptivity*

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Bandit Convex Optimization with Gradient Prediction Adaptivity*
- **Author(s)**: Shuche Wang, Adarsh Barik, Vincent Y. F. Tan
- **Copyright**: Copyright © 2026 Shuche Wang, Adarsh Barik, Vincent Y. F. Tan (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2605.22191 (`arXiv:2605.22191v1`); arXiv cs.LG (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

---

## Scope

All compiled mathematical definitions, constructions, lemmas, propositions, theorems, and
corollaries in `arXiv:2605.22191v1` (`BCO_TIT.tex`, traced through
`\end{document}`) are formalized in Lean 4 with zero `sorry`s.

- The compiled source contains no external figures or ancillary mathematical code files.
- Commented-out draft blocks (`\iffalse ... \fi` and `%`-commented material such as `thm:pf-dyn`,
  `sec:sea`, `thm:sea`, `lem:sea-decompose-ST`, `lem:tight-ogd`, `lem:deltaH-anytime`, and
  `rmk:comp_chiang`) are outside the compiled paper and excluded.
- The concluding section (`\section{Conclusion and Future Work}`, `BCO_TIT.tex:181-185`) states
  open research directions with no formal theorems.
- Three source proof/exposition discrepancies identified during formalization are repaired under
  standard Lean axioms and documented in [Formalization Notes](#formalization-notes).

---

## Module Map & Source Correspondence

### Shared Library Extension (`PaperLib/`)

| Module | Contents & Correspondence |
| :--- | :--- |
| [OptimisticHedge.lean](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Probability/Decision/OnlineRegret/OptimisticHedge.lean) | Paper-independent Optimistic Hedge / multiplicative-weights forecaster (`gibbsUpdate`, `optimisticHedgeForecaster`), KL three-point identity (`gibbsUpdate_three_point_kl`), discrete Pinsker bound (`pmf_l1_sq_le_two_mul_discreteKLDiv`), scalar and inner-product Optimistic Hedge regret bounds (`optimistic_hedge_regret_le`, `sum_optimisticHedge_inner_sub_le`), exact-prediction theorem, and concrete witnesses. |

### Paper Formalization (`Papers/arxiv_2605_22191/`)

| Module | Contents & Source Correspondence |
| :--- | :--- |
| [../arxiv-2605.22191.lean](Papers/arxiv_2605_22191/) | Top-level export umbrella for `Papers.arxiv_2605_22191`. |
| [Defs.lean](Papers/arxiv_2605_22191/Defs.lean) | Well-rounded convex sets (`BcoDomain`, `unitBallDomain`), shrunken feasibility (`shrunkSet`, `projShrunk`), `L`-Lipschitz `β`-smooth convex losses (`SmoothConvexLoss`, Assumptions `ass:lipschitz` & `ass:smoothness`), clipped causal predictors (`AdmissiblePredictor`), static/dynamic regret (`staticRegret`, `worstStaticRegret`, `dynamicRegret`), path length (`pathLength`), and prediction sensitivity (`predErrorSum`, `expectedPredError`). |
| [SinglePoint.lean](Papers/arxiv_2605_22191/SinglePoint.lean) | Smoothness necessity counterexample (`prop:linear-remainder-no-smooth` via `prop_linear_remainder_no_smooth`), TV/KL/Pinsker/Gaussian KL lemmas (`def:tv`, `def:kl`, `lem:pinsker`, `fact:kl-gaussian`), and single-point `Ω(σ √T)` regret barrier (`thm:single_point_barrier` via `thm_single_point_barrier_universal`, `thm_single_point_barrier`, non-vacuity witness `single_point_barrier_nonvacuity`, and zero-prediction-error witness `singlePointBarrier_predErrorSum_zero`). |
| [TwoPointVRAux.lean](Papers/arxiv_2605_22191/TwoPointVRAux.lean) | Smoothness remainder (`lem:smoothness-remainder`, `abs_diffRemainder_le`), gradient stability (`lem:gradient-stability`, `norm_grad_sub_sq_le_of_add`), regret shrinking decomposition (`lem:regret-decomposition`, `staticRegret_le_shrunk`), optimistic projected-gradient inequalities (`lem:optimistic-ogd`, `optimistic_ogd_sum`, `optimistic_ogd_sum_tight`), uniform sphere covariance (`lem:sphere-covariance`, `sphereCovarianceMatrix_eq`), and canonical infinite-product sphere probability space (`sphereSampleSpace`, `sphereFiltration`, `sphereMeasure`). |
| [TwoPointVR.lean](Papers/arxiv_2605_22191/TwoPointVR.lean) | Filtered conditional bias (`lem:bias`: `condExp_sphereZeroMean_eq_zero`, `norm_condExp_smoothnessBias_le`) and second-moment bounds (`lem:second-moment-center`, `cor:second-moment-play`), `TP-VR-Opt` rollout (`alg:tp-vr-opt`), general `(η, δ)` bound (`thm:exp-regret`: `exp_staticRegret_le`, `exp_regret_le`), tuned `O(D √(d S_bar_T))` static regret (`thm:two_point`: `two_point_regret_exact`, `two_point_regret`), and non-vacuity witness `two_point_nonvacuous`. |
| [Minimax.lean](Papers/arxiv_2605_22191/Minimax.lean) | Rademacher linear-loss lower bound (`thm:lb-linear`, `eqn:lower_bd_S`): diameter-attaining pair (`exists_diam_attaining_pair`), product causal filtration, direct binomial Khintchine lower bound (`khintchine_abs_rademacherWalk_ge`), explicit `1/(2 √2) D √S` lower bound (`minimax_linear_lower_bound`, `exists_minimax_linear_lower_bound`), and non-vacuity witness `minimax_linear_nonvacuity`. |
| [Dynamic.lean](Papers/arxiv_2605_22191/Dynamic.lean) | Dynamic optimistic OGD (`lem:epoch-dynamic-optimistic`: `epoch_dynamic_optimistic_ico`; `lem:dynamic_optimistic_ineq`: `dynamic_optimistic_ineq`), dynamic regret bound for `TP-VR-Opt` (`thm:dynamic_regret`: `dynamic_regret_exact`, `dynamic_regret`), and non-constant comparator witness `dynamic_nonvacuous`. |
| [ChiangDefs.lean](Papers/arxiv_2605_22191/ChiangDefs.lean) | Gradient variation $D_T$ (`gradVariation`), coordinate finite-difference slope, coordinate-persistent predictor rollout (`alg:variant_tpvr`: `chiangCenter`, `chiangPred`, `chiangPlay`, `chiangGrad`), and history representation `hatD`. |
| [ChiangHatD.lean](Papers/arxiv_2605_22191/ChiangHatD.lean) | Cumulative residual bound (`sum_integral_chiangGrad_sub_pred_sq_le`) and unconditional expectation proof of `eq:hatD` (`sum_integral_hatD_le`, `app_two_point.tex:526`). |
| [Chiang.lean](Papers/arxiv_2605_22191/Chiang.lean) | Stability-retaining optimistic OGD (`chiang_ogd_stability_sum_le`), general `(η, δ)` bound (`chiang_exp_regret_le`), explicit gradually evolving worlds bound (`chiang_gradually_evolving_regret`), canonical infinite-product coordinate space (`coordMeasure`), and non-vacuity witness `chiang_nonvacuous`. |
| [EpochRollout.lean](Papers/arxiv_2605_22191/EpochRollout.lean) | Shared doubling phase schedule (`H_k = 2^k`), causal sensitivity-doubling rollout, one-step and epoch residual bounds (`lem:oneshot-residual-anytime`), geometric sensitivity sums (`lem:sum-epochs-in-phase`), final budget domination (`lem:finalS-phase`), and deterministic epoch-count cap `phaseLastEpoch_lt_bound`. |
| [EpochLyapunov.lean](Papers/arxiv_2605_22191/EpochLyapunov.lean) | Phase Lyapunov residual/budget bounds (`lem:phase-residual-vs-Sbar`: `expected_phaseObsResidual_le`, `expected_finalBudget_le`), full-epoch bias decomposition and trigger control (`expected_epochRounds_bias_le`, `sum_trigger_norm_le_sqrt`), and `d = 9` counterexample `exists_goodPrefix_condBias_exceeds` to unadjusted `J^\circ` conditioning. |
| [AdaptiveAux.lean](Papers/arxiv_2605_22191/AdaptiveAux.lean) | Anytime `TP-VR-Opt+` rollout (`alg:tp-vr-adaptive`), measurability, feasibility, and repaired epoch regret bounds (`lem:epoch-regret-anytime`: `epoch_regret_anytime_trigger`, `epoch_regret_anytime`). |
| [Adaptive.lean](Papers/arxiv_2605_22191/Adaptive.lean) | Phase regret aggregation (`lem:phase-regret`: `phase_staticRegret_le`, `phase_regret_le`), horizon-free adaptive static regret (`thm:tp-vr-adaptive`: `tpvr_adaptive_staticRegret_le`, `tpvr_adaptive_regret_phases`, `tpvr_adaptive_regret`), and two-phase non-vacuity witness `tpvr_adaptive_nonvacuous`. |
| [DynamicAdaptiveAux.lean](Papers/arxiv_2605_22191/DynamicAdaptiveAux.lean) | Geometric expert grid (`metaBaseStep`, `metaNumExperts`, `metaExpertStep`), non-uniform prior (`metaPrior`), Optimistic Hedge wrapper (`lem:optimistic-hedge-geometric`: `lem_optimistic_hedge_geometric`), epoch path-length subadditivity, and causal `TP-VR-Opt++` rollout (`alg:tp-vr-opt-pp`). |
| [DynamicAdaptiveEpoch.lean](Papers/arxiv_2605_22191/DynamicAdaptiveEpoch.lean) | Grid-selection algebra and repaired meta-expert epoch dynamic regret (`lem:dyn-epoch`: `pathwise_meta_epoch_regret_le`, `lem_dyn_epoch`, `lem_dyn_epoch_standalone`). |
| [DynamicAdaptive.lean](Papers/arxiv_2605_22191/DynamicAdaptive.lean) | Phase dynamic regret aggregation (`lem:dyn-phase`: `lem_dyn_phase`), horizon-free adaptive dynamic regret (`thm:tp-vr-opt-pp`: `tpvr_opt_pp_polylog_bounds`, `tpvr_opt_pp_dynamic_regret_phases`, `tpvr_opt_pp_dynamic_regret`), and two-phase non-constant comparator witness `tpvr_opt_pp_nonvacuous`. |

---

## Formalization Notes

- **Stopping-round conditioning (`app_two_point.tex:699`, `app_implications.tex:192`)**: Conditioning
  on good-prefix membership `t ∈ J_{k,e}^\circ` breaks `v_t` independence; refuted by
  `Papers.arxiv_2605_22191.exists_goodPrefix_condBias_exceeds` on `unitBallDomain 9` and repaired
  via full-epoch bias evaluation + stopping-round trigger control (`(2 d + 3) L D` standalone
  epoch constant; full `Õ` phase/cumulative bounds preserved).
- **Initialization `S_{\min}` and epoch-count cap (`twopoint_vr.tex:264`,
  `app_two_point.tex:585,1193`)**: Explicit `S_{\min} = \max\{1, L^2\}` and
  `⌈\log_2(d H_k + 2)⌉` epoch cap used throughout.
- **Expectation operator in Appendix B.3 (`app_two_point.tex:556`)**: Explicit expectation placed
  around `∑_{t=2}^T ‖y_t - y_{t-1}‖^2` in `chiang_exp_regret_le`, and explicit non-asymptotic
  constants retained in `chiang_gradually_evolving_regret`.

See [Formalization Notes](#formalization-notes) for complete mathematical details.

Paper: Shuche Wang, Adarsh Barik, Vincent Y. F. Tan,
*Bandit Convex Optimization with Gradient Prediction Adaptivity*,
`arXiv:2605.22191v1` ([https://arxiv.org/abs/2605.22191](https://arxiv.org/abs/2605.22191)).

All repairs below are formalized under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`) in `Papers/arxiv_2605_22191/`.

---

### 1. Stopping-Round Conditioning in `lem:epoch-regret-anytime` and `lem:dyn-epoch`

- **Source locations**: `app_two_point.tex:696-723` (`lem:epoch-regret-anytime`) and
  `app_implications.tex:182-197` (`lem:dyn-epoch`), `arXiv:2605.22191v1`.
- **Issue**: Both proofs split an epoch's executed rounds $J_{k,e} = J_{k,e}^{\circ} \cup O_{k,e}$,
  where $O_{k,e}$ contains at most the residual-exceeding stopping round $\tau_{k,e}$ and
  $J_{k,e}^{\circ} = J_{k,e} \setminus O_{k,e}$ is the good prefix, and apply the fixed-horizon
  unconditional gradient-bias expectation bound
  $$\mathbb{E}\!\left[\sum_{t \in J_{k,e}^{\circ}} \langle \nabla f_t(y_t) - \hat{g}_t, y_t - u'_t \rangle\right] \le \frac{D d \beta \delta}{2} \mathbb{E}[|J_{k,e}^{\circ}|]$$
  directly to the good prefix $J_{k,e}^{\circ}$. However, membership $t \in J_{k,e}^{\circ}$
  depends on the current direction $v_t$ through the epoch continuation test
  $\sum_{s \le t} \|\hat{g}_s - m_s\|^2 \le 8 d S_{k,e}$. Hence $v_t$ is not conditionally
  $\mathrm{Unif}(\mathbb{S}^{d-1})$ given $\{t \in J_{k,e}^{\circ}\}$ and the history
  $\mathcal{F}_t$, and restricting the expectation to $J_{k,e}^{\circ}$ introduces selection
  bias that can violate the inequality.
- **Counterexample (`Papers.arxiv_2605_22191.exists_goodPrefix_condBias_exceeds`,
  `Papers/arxiv_2605_22191/EpochLyapunov.lean`)**:
  Formalized on the genuine canonical domain `unitBallDomain 9` ($d = 9$, $L = 1$, $H = 1$,
  $S = \max\{1, L^2\} = 1$), with linear $1$-Lipschitz $\beta$-smooth convex loss
  $f_0(x) = \langle \mu e_0, x \rangle$ (for small $\beta > 0$ so $\delta = \min\{\dots\}$ places
  the estimator norm near the trigger threshold), $y_0 = 0$, $m_0 = 0$, comparator
  $x^{\star} = -e_0$, and $y^{\star} = (1 - \delta/r) x^{\star}$: the good-prefix indicator
  selects directions $v_0$ with smaller $|v_{0,0}|$, making the $J^{\circ}$-restricted expected
  gradient-bias inner product strictly exceed $(D d \beta \delta / 2) \, \mathbb{E}[|J^{\circ}|]$
  (in fact the smoothness bias of a linear function vanishes while the variance-reduction bias over
  $J^{\circ}$ is strictly positive).
- **Repair**:
  - In `Papers/arxiv_2605_22191/EpochLyapunov.lean`,
    `sum_goodRounds_eq_sum_rounds_sub_trigger`, `expected_epochRounds_bias_le`, and
    `expected_epochRounds_bias_le_sqrt` evaluate the gradient-bias expectation over the full
    $\mathcal{F}_t$-measurable epoch index set $J_{k,e}$ (since entering round $t$ in epoch $e$
    depends only on past residuals before $v_t$ is drawn, so $v_t$ remains independent of
    $\mathcal{F}_t$ on $\{t \in J_{k,e}\}$), and control the subtracted trigger-round residual
    $\langle \hat{g}_t - \nabla f_t(y_t), y_t - u'_t \rangle$ via Cauchy–Schwarz and
    $\|\hat{g}_t - m_t\| \le 2 d L$ (`sum_trigger_inner_le`).
  - **Trigger-aware epoch bounds** (`epoch_regret_anytime_trigger` in `AdaptiveAux.lean` and
    `lem_dyn_epoch` in `DynamicAdaptiveEpoch.lean`) isolate the exact trigger terms
    $D \mathbb{E}[\sum_{t \in O_{k,e}} \|\hat{g}_t - m_t\|] + 3 L D \mathbb{E}[|O_{k,e}|]$.
  - **Standalone single-epoch bounds** (`epoch_regret_anytime` in `AdaptiveAux.lean` and
    `lem_dyn_epoch_standalone` in `DynamicAdaptiveEpoch.lean`) replace the trailing $+ L D$ in
    `lem:epoch-regret-anytime` (`app_two_point.tex:690`) and `lem:dyn-epoch`
    (`app_implications.tex:173`) with $(2 d + 3) L D$.
  - **Phase and cumulative bounds unchanged in order**: Across all epochs $e < M_k$ of phase $k$,
    `sum_trigger_norm_le_sqrt` applies Cauchy–Schwarz to bound
    $\sum_e \sum_{t \in O_{k,e}} \|\hat{g}_t - m_t\| \le \sqrt{M_k R_k^{\mathrm{obs}}}$, which is
    absorbed into the $\sqrt{M_k d \Lambda_k}$ / $\sqrt{M_k d \Lambda_k (D^2 + D P_k)}$ rate
    in `phase_staticRegret_le`, `phase_regret_le`, `tpvr_adaptive_regret`, `lem_dyn_phase`, and
    `tpvr_opt_pp_dynamic_regret`.
- **Minor notation clarification in `lem:dyn-epoch` (`app_implications.tex:169-173`)**:
  Line 169 introduces $R_{k,e} = \sum_{t \in J_{k,e}} \|\hat{g}_t - m_t\|^2$, whereas the statement
  display on line 173 writes $R_{k,e}^{\circ}$ (defined on line 181 as
  $\sum_{t \in J_{k,e}^{\circ}} \|\hat{g}_t - m_t\|^2$). Our formalization uses $R_{k,e}^{\circ}$
  over `phaseEpochGoodRounds`.

---

### 2. Sensitivity Budget Initialization $S_{\min}$ and Epoch-Count Bound

- **Source locations**: `twopoint_vr.tex:264`, `app_two_point.tex:585`, and
  `app_two_point.tex:1193`, `arXiv:2605.22191v1`.
- **Clarification / Repair**:
  - The prose in `twopoint_vr.tex:264` initializes $S = 1$ and `app_two_point.tex:585` writes
    $S_{k,e} = 2^{e-1}$, whereas `alg:tp-vr-adaptive` (`twopoint_vr.tex:280-281`) and
    `lem:sum-epochs-in-phase` (`app_two_point.tex:727`) use
    $S_{k,e} = S_{\min} \cdot 2^{e-1}$ with $S_{\min} = \max\{1, L^2\}$ (`adaptiveSmin L`). The
    floor $S_{\min} \ge L^2$ is needed for the deterministic epoch-count cap
    $E_k < \lceil \log_2(d H_k + 2) \rceil$ (`phaseLastEpoch_lt_bound` in `EpochRollout.lean`),
    since each round adds at most $4 d^2 L^2 \le 4 d^2 S_{\min}$ to the observed residual.
  - In the proof of `lem:phase-regret` (`app_two_point.tex:1193`), the last term $L D E_k$ from
    line 1186 is replaced by $L D \log T$. When $d H_k$ is large relative to $T$ (e.g., $d \ge T$),
    $E_k$ scales with $\lceil \log_2(d H_k + 2) \rceil$ rather than $\log T$. The formalization
    uses the explicit cap `maxPhaseEpochs d (phaseLen k) = Nat.clog 2 (d * phaseLen k + 2)` in
    `phase_staticRegret_le`, `phase_regret_le`, `tpvr_adaptive_regret`, `lem_dyn_phase`, and
    `tpvr_opt_pp_dynamic_regret`.

---

### 3. Missing Expectation Operator in Appendix B.3 (`app:comp_chiang`)

- **Source location**: `app_two_point.tex:556` (and asymptotic display at
  `twopoint_vr.tex:222`, `app_two_point.tex:567`), `arXiv:2605.22191v1`.
- **Clarification / Repair**:
  - In `app_two_point.tex:556`, the upper bound on $\mathbb{E}[\regret_T]$ writes
    $(\eta \cdot 24 d^3 \beta^2 \log T - \frac{1}{4\eta}) \sum_{t=2}^T \|y_t - y_{t-1}\|^2$
    without an expectation $\mathbb{E}[\cdot]$ around the random center-movement sum
    $\sum_{t=2}^T \|y_t - y_{t-1}\|^2$. In `Papers/arxiv_2605_22191/Chiang.lean`,
    `chiang_exp_regret_le` explicitly includes the expectation `∫ ω, ∑ t ∈ range (T - 1), ... ∂P`.
  - Under the tuned parameters in `twopoint_vr.tex:217-218` and `app_two_point.tex:562-563`,
    `chiang_gradually_evolving_regret` retains the explicit $\sqrt{D_T + 1}$ offset and the
    additive $8 D^2 \beta d^{3/2} \sqrt{\log T}$ term (from $D^2/(2\eta)$ when the second branch
    of $\eta$ achieves the minimum), which are suppressed in the $\widetilde{O}(D d^2 \sqrt{D_T})$
    notation of `twopoint_vr.tex:222` and `app_two_point.tex:567`.
