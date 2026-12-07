# Formalization of `arXiv:2608.18391v1`: Quickest Change Detection in Parametric Models With 1-Bit Measurements

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Liyan Xie and Martina Cardone, *"Quickest Change Detection in Parametric
Models With 1-Bit Measurements"*, `arXiv:2608.18391v1`
(`ITW_Final_Final.tex`).

## Source & Attribution

- **Title**: *Quickest Change Detection in Parametric Models With 1-Bit Measurements*
- **Author(s)**: Liyan Xie, Martina Cardone
- **Copyright**: Copyright © 2026 Liyan Xie, Martina Cardone (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2608.18391 (`arXiv:2608.18391v1`); arXiv cs.IT (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` file are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Summary & Scope

Every compiled definition, algorithm, theorem, lemma, remark, and distribution family example in
`ITW_Final_Final.tex` (lines 184–874) is formalized in Lean 4
inside `namespace Papers.arxiv_2608_18391` and exported by `Papers/arxiv_2608_18391.lean`:

- **Problem Setup & Information-Theoretic Lower Bound (Section II, `ITW_Final_Final.tex:227-408`):**
  1-bit quantization mechanism (`quantize1Bit`), adaptive quantization policies
  (`QuantizationPolicy`), generated filtrations (`bitFiltration`), change-point product measures
  (`changeMeasure`, `preChangeMeasure`), ARL (`arl`), Lorden's WADD (`wadd`), 1-bit KL divergence
  (`oneBitKL`, `maxOneBitKL`), and Lai's asymptotic lower bound (Theorem 1, Eq. (5),
  formalized as `wadd_lower_bound_asymptotic` and `inf_wadd_ge_lower_bound`).
- **`AQuTe-CUSUM` Algorithm, ARL, and Repaired Worst-Case Delay (Section III, `ITW_Final_Final.tex:411-544`):**
  Sliding-window 1-bit MLE (`windowLogLik`, `aquteMLE`), KL-maximizing threshold selection
  (`aquteOptThresh`), adaptive `AQuTe-CUSUM` policy/statistic/stopping time (Algorithm 1,
  `aqutePolicy`, `aquteStat`, `aquteStop`), ARL lower bound $\mathsf{E}_\infty[\mathsf{T}] > \gamma$
  (Lemma 1, `aquteStop_arl_gt`), literal counterexample to the deterministic-prefix formulation of
  Lemma 2 (`worst_case_literal_counterexample`), and sharp causal-policy repair
  (`aqute_condDelay_le_sup_init`, `aqute_wadd_le_sup_init`; see `## Formalization Notes` below).
- **Regularity Assumptions & First-Order Asymptotic Optimality (Eq. (13), Theorem 2, `ITW_Final_Final.tex:553-709`):**
  Regularity conditions `(A1)`–`(A6)` (`AssumptionA1`–`AssumptionA6`), sliding-window MLE
  consistency and $O(w^{-1})$ conditional MSE bound (`aquteEst_cond_mse_le`), implicit-function
  local Lipschitz stability of $\tau^\star(\theta)$ (`aquteOptThresh_lipschitz_near`), WADD upper
  bound (`aqute_wadd_upper_bound_asymptotic`), and first-order asymptotic optimality
  (`aqute_first_order_asymptotic_optimality`), instantiated unconditionally on a concrete joint
  `(A1)`–`(A6)` Gaussian witness (`gaussian_joint_aqute_optimality`).
- **Identifiability Remarks (Remarks 1–2, `ITW_Final_Final.tex:711-727`):**
  Unidentifiability of Gaussian scale $\mathcal{N}(0, \sigma^2)$ under threshold $\tau = 0$
  (`gaussian_scale_not_A4`, `gaussian_scale_not_A5`, `gaussian_scale_bitPrefix_map_eq`) and of
  joint Gaussian mean-variance $\mathcal{N}(\mu, \sigma^2)$ under any fixed constant threshold
  (`gaussian_mean_var_fixed_thresh_unidentifiable`, `gaussian_mean_var_fixed_thresh_deriv_zero`).
- **Distribution Examples (Section IV, `ITW_Final_Final.tex:740-844`):**
  - *Gaussian location family $\mathcal{N}(\theta, 1)$ (Section IV-A):* verification of `(A1)`–`(A6)`
    and joint witness (`GaussianCdfBounds.lean`, `Examples.lean`, `GaussianWitness.lean`).
  - *Poisson family $\mathsf{Poi}(\theta)$ (Section IV-B):* integer-cutoff reduction of 1-bit KL
    (`poisson_exists_int_opt_thresh`), verification of `(A3)`–`(A5)`, discrete-threshold stability
    (`poisson_opt_cutoff_stable_near`), $O(w^{-1})$ MLE rate (`poisson_aquteEst_cond_mse_le`), and
    first-order asymptotic optimality (`poisson_first_order_asymptotic_optimality`).

## Paper-to-Lean Correspondence

| Paper Item | Source Location | Lean Declaration(s) | Module |
| --- | --- | --- | --- |
| 1-bit quantizer $B_t$, $p_B(b;\theta,\tau)$, $\mathsf{KL}(\theta,\tau)$, $\mathsf{KL}_M$ | `ITW_Final_Final.tex:301-372` | `quantize1Bit`, `bitProb`, `oneBitKL`, `maxOneBitKL` | `Papers/arxiv_2608_18391/Model.lean` |
| Joint procedure $(\pi, \mathsf{T})$, $\mathscr{F}_t$, ARL, WADD | `ITW_Final_Final.tex:332-347` | `QuantizationPolicy`, `bitFiltration`, `changeMeasure`, `arl`, `condDelay`, `wadd` | `Papers/arxiv_2608_18391/Model.lean` |
| Theorem 1 (Eq. (5)) | `ITW_Final_Final.tex:361-404` | `wadd_lower_bound_asymptotic`, `inf_wadd_ge_lower_bound` | `Papers/arxiv_2608_18391/LowerBound.lean` |
| Algorithm 1 (`AQuTe-CUSUM`) | `ITW_Final_Final.tex:413-460` | `aquteMLE`, `aquteOptThresh`, `aqutePolicy`, `aquteStat`, `aquteStop` | `Papers/arxiv_2608_18391/Method.lean` |
| Lemma 1 | `ITW_Final_Final.tex:463-508` | `aquteStop_arl_gt`, `aquteStop_arl_gt_of_A1_A2_A3` | `Papers/arxiv_2608_18391/AQuTeBounds.lean` |
| Lemma 2 (literal counterexample) | `ITW_Final_Final.tex:514-522` | `cex_sup_constPrefix_le`, `cex_condDelay_one_gt`, `worst_case_literal_counterexample` | `Papers/arxiv_2608_18391/WorstCasePrefixBound.lean`, `WorstCaseCounterexampleProof.lean` |
| Lemma 2 (repaired causal bound) | `ITW_Final_Final.tex:514-543` | `aqute_condDelay_le_sup_init`, `aqute_wadd_le_sup_init` | `Papers/arxiv_2608_18391/AQuTeBounds.lean` |
| Assumptions `(A1)`–`(A6)` (Eq. (13)) | `ITW_Final_Final.tex:553-592` | `AssumptionA1`–`AssumptionA6` | `Papers/arxiv_2608_18391/Method.lean` |
| Theorem 2, Step 1 (MLE rate, Eq. (15)) | `ITW_Final_Final.tex:619-650` | `aquteEst_cond_mse_le`, `condExp_aquteEst_sq_sub_le` | `Papers/arxiv_2608_18391/EstimatorConsistency.lean` |
| Theorem 2, Step 2 ($\tau^\star$ stability, Eqs. (17)–(18)) | `ITW_Final_Final.tex:671-693` | `klDistance_le_const_mul_sq`, `aquteOptThresh_lipschitz_near`, `maxOneBitKL_sub_aquteOptThresh_le_const_mul_sq` | `Papers/arxiv_2608_18391/ThresholdStability.lean` |
| Theorem 2 (Eq. (14)) | `ITW_Final_Final.tex:603-709` | `aqute_wadd_upper_bound_asymptotic`, `aqute_first_order_asymptotic_optimality`, `gaussian_joint_aqute_optimality` | `Papers/arxiv_2608_18391/AsymptoticOptimality.lean` |
| Remark 1 ($\mathcal{N}(0, \sigma^2)$ with $\tau_t = 0$) | `ITW_Final_Final.tex:711-717` | `gaussian_scale_not_A4`, `gaussian_scale_not_A5`, `gaussian_scale_bitPrefix_map_eq` | `Papers/arxiv_2608_18391/PoissonAndRemarks.lean` |
| Remark 2 ($\mathcal{N}(\mu, \sigma^2)$ with constant $\tau$) | `ITW_Final_Final.tex:719-727` | `gaussian_mean_var_fixed_thresh_unidentifiable`, `gaussian_mean_var_const_thresh_bitPrefix_map_eq` | `Papers/arxiv_2608_18391/PoissonAndRemarks.lean` |
| Section IV-A ($\mathcal{N}(\theta, 1)$) | `ITW_Final_Final.tex:751-789` | `gaussian_satisfies_A2`–`A5`, `gaussian_joint_A1_to_A6`, `gaussian_joint_prechange_regularity` | `Papers/arxiv_2608_18391/Examples.lean`, `GaussianWitness.lean` |
| Section IV-B ($\mathsf{Poi}(\theta)$) | `ITW_Final_Final.tex:807-841` | `poisson_exists_int_opt_thresh`, `poisson_satisfies_A3`–`A5`, `poisson_aquteEst_cond_mse_le`, `poisson_first_order_asymptotic_optimality` | `Papers/arxiv_2608_18391/Examples.lean`, `PoissonConsistency.lean`, `PoissonOptimality.lean` |

## Formalization Notes

- **Lemma 2 (`ITW_Final_Final.tex:514-522`, proof at lines 523–543, `arXiv:2608.18391v1`) — Deterministic vs. Causal Initial Thresholds:**
  The stated bound in Lemma 2 (Eq. (12)) writes
  $$\mathrm{ess}\sup \mathsf{E}_\kappa^\theta[(\mathsf{T} - \kappa)^+ \mid \mathscr{F}_\kappa] \le \sup_{c_1,\ldots,c_w} \mathsf{E}_0^\theta[\mathsf{T} \mid \tau_1 = c_1, \ldots, \tau_w = c_w].$$
  For a change-point $\kappa \ge 1$, restarting the window-limited CUSUM statistic at time $\kappa + w + 1$ uses the thresholds $\tau_{\kappa+1}, \ldots, \tau_{\kappa+w}$ during the first $w$ post-change steps. Under `AQuTe-CUSUM`, whenever $\kappa + j > w$ ($1 \le j \le w$), $\tau_{\kappa+j}$ is an $\mathscr{F}_{\kappa+j-1}$-measurable random variable selected from the sliding-window MLE $\hat{\theta}_{\kappa+j-1}$, which depends both on the pre-change history $\mathscr{F}_\kappa$ and on the intermediate post-change bits $B_{\kappa+1}, \ldots, B_{\kappa+j-1}$. Consequently, conditioning on $\tau_{\kappa+1}, \ldots, \tau_{\kappa+w}$ does not reduce the conditional delay bound to a supremum over *deterministic* initial thresholds $(c_1, \ldots, c_w) \in [\tau_{\min}, \tau_{\max}]^w$ under $\mathsf{P}_0^\theta$.
  - **Verified counterexample (standard Lean axioms only):** `Papers.arxiv_2608_18391.worst_case_literal_counterexample` (`Papers/arxiv_2608_18391/WorstCaseCounterexampleProof.lean`), together with `cex_sup_constPrefix_le` (`Papers/arxiv_2608_18391/WorstCasePrefixBound.lean`) and `cex_condDelay_one_gt` (`Papers/arxiv_2608_18391/WorstCaseCounterexampleProof.lean`). On the continuous-density family `cexFamily` on $\mathcal{X} = \mathbb{R}$ with pre-change parameter $\theta_0 = 0$, compact post-change set $\Theta_1 = \{1, 2, 3\}$ ($\theta_0 \notin \Theta_1$), true post-change parameter $\theta_1 = 3 \in \Theta_1$, threshold interval $[\tau_{\min}, \tau_{\max}] = [0, 1]$, window size $w = 2$, detection threshold $\nu = \log(5/2) > 0$, and initial deterministic policy `init1` $= (1, 1)$: (1) every deterministic initial threshold pair $(c_1, c_2) \in [0, 1]^2$ satisfies $\sup_{c_1, c_2 \in [0, 1]} \mathsf{E}_0^3[\mathsf{T} \mid \tau_1 = c_1, \tau_2 = c_2] \le 19/2 = 9.5$; yet (2) at change-point $\kappa = 1$, conditioning on the $\mathscr{F}_1$-measurable event $\{B_1 = 1\}$ (pre-change probability $18/25 > 0$) yields $\mathrm{ess}\sup \mathsf{E}_1^3[(\mathsf{T} - 1)^+ \mid \mathscr{F}_1] \ge \mathsf{E}_1^3[(\mathsf{T} - 1)^+ \mid B_1 = 1] > 191/20 = 9.55 > 19/2$.
  - **Sharp repair and downstream preservation:** `Papers.arxiv_2608_18391.aqute_condDelay_le_sup_init` and `Papers.arxiv_2608_18391.aqute_wadd_le_sup_init` (`Papers/arxiv_2608_18391/AQuTeBounds.lean`). Taking the supremum over all causal initial quantization policies $\mathrm{init}' : \mathrm{QuantizationPolicy}\ \tau_{\min}\ \tau_{\max}$ (all $\mathscr{F}_{t-1}$-measurable initial threshold rules on $[\tau_{\min}, \tau_{\max}]$) yields the sharp bound $\mathrm{ess}\sup \mathsf{E}_\kappa^\theta[(\mathsf{T} - \kappa)^+ \mid \mathscr{F}_\kappa] \le \sup_{\mathrm{init}'} \mathsf{E}_0^{\theta, \mathrm{init}'}[\mathsf{T}]$, and hence $\mathrm{WADD}(\mathsf{T}) \le \sup_{\mathrm{init}'} \mathsf{E}_0^{\theta, \mathrm{init}'}[\mathsf{T}]$. Because Step 1 and Step 2 of Theorem 2 (`ITW_Final_Final.tex:613-709`) hold uniformly over arbitrary causal initial policies $\mathrm{init}'$, Theorem 2 (`aqute_wadd_upper_bound_asymptotic` and `aqute_first_order_asymptotic_optimality` in `Papers/arxiv_2608_18391/AsymptoticOptimality.lean`) remains true and is proved unconditionally.
- **Theorem 2 (`ITW_Final_Final.tex:603-709`) and Theorem 1 (`ITW_Final_Final.tex:361-404`, `arXiv:2608.18391v1`) — Pre-change regularity at $\theta_0$ and implicit well-definedness hypotheses:**
  In the source paper, Assumptions `(A1)`–`(A6)` impose smoothness and interior-$(0,1)$ probability bounds on $q(\theta, \tau) = \mathrm{cdf}(P_X(\theta))(\tau)$ only for $\theta \in \Theta_1$, whereas $\theta_0 \notin \Theta_1$. However, the analysis of $\mathsf{KL}(\theta, \tau)$ and the log-likelihood ratio $\ell_t$ in Theorem 2 requires pre-change probabilities $q(\theta_0, \tau)$ to stay strictly in $(0, 1)$ and to be twice continuously differentiable in $\tau$ near $[\tau_{\min}, \tau_{\max}]$ (for uniform boundedness of $\ell_t^2$, the implicit-function stability of $\tau^\star(\theta)$, and the second-order Taylor expansion of $\tau \mapsto \mathsf{KL}(\theta_1, \tau)$). Accordingly:
  - `aqute_wadd_upper_bound_asymptotic` and `aqute_first_order_asymptotic_optimality` (`Papers/arxiv_2608_18391/AsymptoticOptimality.lean`) include the explicit pre-change regularity hypotheses `h0 : ∀ τ ∈ Set.Icc τ_min τ_max, cdf (P_X θ₀) τ ∈ Set.Ioo 0 1` and `h0_cd : ContDiffOn ℝ 2 (cdf (P_X θ₀)) U₀` (on an open neighborhood `U₀` containing `[τ_min, τ_max]`). Both are discharged concretely for the Gaussian location model in `gaussian_joint_prechange_regularity` (`Papers/arxiv_2608_18391/GaussianWitness.lean`) and `gaussian_joint_aqute_optimality` (`Papers/arxiv_2608_18391/AsymptoticOptimality.lean`).
  - `wadd_lower_bound_asymptotic` and `inf_wadd_ge_lower_bound` (`Papers/arxiv_2608_18391/LowerBound.lean`) likewise make explicit the implicit well-definedness and non-degeneracy conditions for Theorem 1: `h0 : ∀ τ ∈ Set.Icc τ_min τ_max, cdf (P_X θ₀) τ ∈ Set.Ioo 0 1`, `hbdd` (that `τ ↦ oneBitKL P_X θ₀ θ₁ τ` is bounded above on `[τ_min, τ_max]`), and `hKL_pos : 0 < maxOneBitKL P_X θ₀ θ₁ τ_min τ_max`.
