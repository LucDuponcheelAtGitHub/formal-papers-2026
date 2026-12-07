# Why is Normalization Preferred? A Worst-Case Complexity Theory for Stochastically Preconditioned SGD under Heavy-Tailed Noise

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of `arXiv:2602.13413v1` (*Why is Normalization Preferred? A Worst-Case Complexity Theory for Stochastically Preconditioned SGD under Heavy-Tailed Noise* by Yuchen Fang, James Demmel, and Javad Lavaei).

## Source & Attribution

- **Title**: *Why is Normalization Preferred? A Worst-Case Complexity Theory for Stochastically Preconditioned SGD under Heavy-Tailed Noise*
- **Author(s)**: Yuchen Fang, James Demmel, Javad Lavaei
- **Copyright**: Copyright © 2026 Yuchen Fang, James Demmel, Javad Lavaei (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2602.13413 (`arXiv:2602.13413v1`); arXiv cs.LG (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

This package formalizes all algorithms, assumptions, lemmas, main worst-case convergence rate theorems, clipping analyses, and tightness examples of `arXiv:2602.13413v1` in Euclidean space `EuclideanSpace ℝ ι`:

- **Algorithm 1 & Standing Assumptions** (`Papers.arxiv_2602_13413.Defs`, `Papers.arxiv_2602_13413.Preconditioner`):
  - Objective infimum `objInf f` ($f_* = \inf_x f(x)$, Assumption 4.1) and initial gap `initGap f x₁` ($\Delta = f(x_1) - f_*$);
  - $L$-smoothness (`TauCeti.HasLipschitzGrad L f (gradient f)`, Assumption 4.2);
  - Filtered and single-step heavy-tailed $p$-BCM gradient-noise conditions (`IsFilteredPBCM`, `IsStepPBCM` for $p \in (1, 2]$, Assumption 4.3);
  - Bounded-condition-number stochastic preconditioner assumption (`IsBoundedCondPrecond` via `Matrix.l2CondNumber`, Assumption 4.4) and uniform spectral sandwich (`IsUniformBoundedPrecond` / `IsStepUniformPrecond`, $m_D I \preceq D_k \preceq M_D I$, Assumption 5.1), together with `CFC.sqrt` quadratic-form bounds and filtration adaptedness of Algorithm 1 trajectories.
- **Step Normalization & Main Convergence Rates** (`Papers.arxiv_2602_13413.Normalization`, `Papers.arxiv_2602_13413.NormalizationRates`):
  - Scalar and vector-valued Burkholder-type $L^p$ martingale-difference inequalities (`scalar_burkholder_ineq`, `vector_burkholder_ineq`; Lemma 4.10 / Lemmas D.1–D.2);
  - Single-step and accumulated expected gradient-norm robustness bounds controlled by $\sqrt{\kappa_D}$ (`spsgdNormStep_descent_le`, `spsgd_sum_expected_norm_grad_le`; Lemma 4.9 / Lemma B.1);
  - Exact momentum-error unrolling (`spsgdMomentumErr_eq_unroll`), $L^1$ momentum-error bound (`spsgd_expected_momentumErr_le`; Lemma B.2), and combined accumulated gradient-norm bound (`spsgd_accumulated_grad_bound`; Lemma B.3);
  - **Theorem 4.5** (`spsgd_known_params_rate`): parameter-known convergence rate $\mathcal{O}\bigl((\Delta L)^{1/2} / T^{1/2} + \sigma / T^{(p-1)/(2p-1)} + (\Delta L)^{(p-1)/(3p-2)} \sigma^{p/(3p-2)} / T^{(p-1)/(3p-2)}\bigr)$ with explicit prefactor $8 \sqrt{\kappa_D}$;
  - **Theorem 4.6** (`spsgd_unknown_params_rate`): parameter-unknown convergence rate $\mathcal{O}\bigl((\Delta + L) / T^{1/4} + \sigma / T^{(p-1)/(2p)}\bigr)$ with explicit prefactor $6 \sqrt{\kappa_D}$.
- **Step Clipping Failure Analysis** (`Papers.arxiv_2602_13413.ClippingThenPrecond`, `Papers.arxiv_2602_13413.PrecondThenClipping`, `Papers.arxiv_2602_13413.Counterexamples`):
  - **Clipping-Then-Preconditioning** (Section 5.1 & Appendix C.1): large-gradient expected descent (`clipThenPrecond_large_grad_descent`, Lemma 5.2 / Lemma C.4), small-gradient bias/variance bounds (`clipThenPrecond_bias_and_variance_le`, Lemma C.1), small-gradient expected step bound isolating $-\bigl(\eta - L\eta^2 M_D\bigr)\langle \nabla f(x), \mathbb{E}[D \varepsilon^u]\rangle$ (`clipThenPrecond_small_grad_step_bound`, Lemma 5.3 / Lemma C.2), rescaled Young bound (`clip_precond_covariance_young_le`), worst-case small-gradient upper bound (`clipThenPrecond_small_grad_worst_case_bound`, Lemma C.3), and polynomial-threshold divergence (`tendsto_clip_error_atTop`);
  - **Preconditioning-Then-Clipping** (Section 5.2 & Appendix C.2): small-gradient bias/variance bounds with $\Upsilon_1, \Upsilon_2$ (`precondThenClip_bias_and_variance_le`, Lemma C.5), small-gradient step and worst-case bounds (`precondThenClip_small_grad_step_bound`, Lemma C.6; `precondThenClip_small_grad_worst_case_bound`, Lemma 5.7 / Lemma C.7), and large-gradient expected descent (`precondThenClip_large_grad_descent`, Lemma C.8);
  - **Covariance Tightness Example & Stepsize Counterexamples** (`Papers.arxiv_2602_13413.Counterexamples`): explicit 1D stochastic-preconditioner construction (`clipThenPrecond_covariance_tightness_example`, Example 5.5 / Appendix C.3) achieving $\Theta(\eta \mathbb{E}[\|\varepsilon^u\|^2])$ covariance error and strict expected ascent, plus counterexamples showing the necessity of explicit stepsize upper bounds in Section 5 / Appendix C and a joint non-vacuity witness (`spsgd_standing_assumptions_nonvacuous`).

All declarations live strictly in `namespace Papers.arxiv_2602_13413`, are proved without `sorry` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), and include explicit stepsize upper-bound hypotheses in the repaired Section 5 / Appendix C clipping lemmas documented in [Formalization Notes](#formalization-notes).

## Module Map

| Module | Contents |
| :--- | :--- |
| [Papers/arxiv_2602_13413.lean](Papers/arxiv_2602_13413/) | Root umbrella module exporting all paper modules |
| [Papers/arxiv_2602_13413/Defs.lean](Papers/arxiv_2602_13413/Defs.lean) | Algorithm 1 iterates, schedules, $p$-BCM and preconditioner predicates, clipping operators |
| [Papers/arxiv_2602_13413/Preconditioner.lean](Papers/arxiv_2602_13413/Preconditioner.lean) | `CFC.sqrt` quadratic forms, Loewner and condition-number bounds, trajectory measurability |
| [Papers/arxiv_2602_13413/Normalization.lean](Papers/arxiv_2602_13413/Normalization.lean) | Scalar/vector Burkholder inequalities, $\sqrt{\kappa_D}$ descent, momentum-error bounds |
| [Papers/arxiv_2602_13413/NormalizationRates.lean](Papers/arxiv_2602_13413/NormalizationRates.lean) | Parameter-known (`spsgd_known_params_rate`) and parameter-unknown (`spsgd_unknown_params_rate`) rates |
| [Papers/arxiv_2602_13413/ClippingThenPrecond.lean](Papers/arxiv_2602_13413/ClippingThenPrecond.lean) | Small-gradient and large-gradient analysis for Clipping-Then-Preconditioning |
| [Papers/arxiv_2602_13413/PrecondThenClipping.lean](Papers/arxiv_2602_13413/PrecondThenClipping.lean) | Small-gradient and large-gradient analysis for Preconditioning-Then-Clipping |
| [Papers/arxiv_2602_13413/Counterexamples.lean](Papers/arxiv_2602_13413/Counterexamples.lean) | 1D covariance tightness example, Section 5 / Appendix C stepsize counterexamples, non-vacuity |
| [Formalization Notes](#formalization-notes) | Formalization notes and stepsize-bound repairs for Section 5 and Appendix C |

## Formalization Notes

This section records mathematical discrepancies between the compiled LaTeX statements in `arXiv:2602.13413v1` (*Why is Normalization Preferred? A Worst-Case Complexity Theory for Stochastically Preconditioned SGD under Heavy-Tailed Noise*, Yuchen Fang, James Demmel, and Javad Lavaei) and the exact hypotheses required for the stated inequalities to hold universally, together with verified counterexamples and repairs formalized in `Papers.arxiv_2602_13413`.

### 1. Unstated Small-Stepsize Hypothesis in Section 5 / Appendix C Small-Gradient Bounds

- **Source locations (`arXiv:2602.13413v1`)**:
  - `sec/4_analysis.tex:52-60` (Lemma 5.3), `sec/4_analysis.tex:69-85` (Section 5.1 worst-case bound), and `sec/4_analysis.tex:110-117` (Lemma 5.7);
  - `sec/appendix_C.tex:12-18` (Lemma C.2), `sec/appendix_C.tex:54-59` (Lemma C.3), `sec/appendix_C.tex:338-344` (Lemma C.6), and `sec/appendix_C.tex:379-384` (Lemma C.7).
- **Discrepancy**:
  - The statements of the small-gradient expected step bounds ($\|\nabla f(x_k)\| < \tau / 2$ for Clipping-Then-Preconditioning and $\|\nabla f(x_k)\| < \tau / (2 M_D)$ for Preconditioning-Then-Clipping) omit an upper-bound hypothesis on the stepsize $\eta > 0$.
  - In the proof (`sec/appendix_C.tex:44-49` and `sec/appendix_C.tex:369-374`), the authors drop $\frac{1}{2}(\eta - L\eta^2 M_D)\|D_k^{1/2}\varepsilon_k^b\|^2 + \frac{\eta^2 L}{2} M_D^2 \|\varepsilon_k^u + \varepsilon_k^b\|^2$ into $\frac{1}{2}\eta M_D \|\varepsilon_k^b\|^2 + \frac{\eta^2 L}{2} M_D^2 \mathbb{E}_k[\|\varepsilon_k^u\|^2]$ and subsequently bound $(\eta - L\eta^2 M_D) M_D \leq \eta M_D$ (`sec/appendix_C.tex:65-69` and `sec/appendix_C.tex:389-393`). Both steps require $0 \leq \eta - L \eta^2 M_D$, i.e., $0 \leq \eta \leq \frac{1}{L M_D}$. (The parenthetical remark *"where we have implicitly assumed that $M_D > 1$"* in `sec/appendix_C.tex:49,374` is neither sufficient when $\eta > \frac{1}{L M_D}$ nor needed once $0 \leq \eta \leq \frac{1}{L M_D}$ is stated explicitly.)
- **Counterexample & Repair**:
  - `Papers.arxiv_2602_13413.clipThenPrecond_small_grad_step_bound_fails_without_stepsize_bound` (`Papers/arxiv_2602_13413/Counterexamples.lean`) exhibits a 1D quadratic objective $f(x) = \frac{1}{2}\|x\|^2$ ($L = 1$), deterministic gradient ($\sigma = 0$), constant preconditioner $D = 2 I$ ($m_D = 1, M_D = 2 > 1$), $\tau = 4$, and $\eta = 1 > \frac{1}{L M_D} = \frac{1}{2}$, where all stated hypotheses of Lemma 5.3 (Lemma C.2) hold yet the right-hand side evaluates to $-\frac{1}{2}$ while $\mathbb{E}[f(x_{k+1})] = \frac{1}{2}$.
  - The repaired formal statements `clipThenPrecond_small_grad_step_bound`, `clip_precond_covariance_young_le`, `clipThenPrecond_small_grad_intermediate_bound`, `clipThenPrecond_small_grad_worst_case_bound` (`Papers/arxiv_2602_13413/ClippingThenPrecond.lean`) and `precondThenClip_small_grad_step_bound`, `precondThenClip_small_grad_intermediate_bound`, `precondThenClip_small_grad_worst_case_bound` (`Papers/arxiv_2602_13413/PrecondThenClipping.lean`) include `0 ≤ η` and `η ≤ 1 / (L * M_D)` (without needing `M_D > 1`).

### 2. Large-Gradient Stepsize Condition in Lemma 5.2 (Lemma C.4) and Lemma C.8

- **Source locations (`arXiv:2602.13413v1`)**:
  - `sec/4_analysis.tex:38-48` (Lemma 5.2) and `sec/appendix_C.tex:82-91,251-257` (Lemma C.4, Clipping-Then-Preconditioning);
  - `sec/appendix_C.tex:406-415,573-579` (Lemma C.8, Preconditioning-Then-Clipping).
- **Discrepancy**:
  - For Clipping-Then-Preconditioning (Lemma 5.2 / Lemma C.4), the statement writes $\eta < \frac{m_D}{24 L}$, and the concluding display in the proof (`sec/appendix_C.tex:252-255`) also omits the $M_D^2$ factor when bounding $\frac{\eta^2 L}{2}\mathbb{E}_k[\|D_k \widehat{g}_k\|^2]$, writing $\frac{\eta^2 L}{2}\tau^2$ rather than $\frac{\eta^2 L}{2} M_D^2 \tau^2$. Since $\|\widehat{g}_k\| \leq \tau$ and $\|D_k\| \leq M_D$ yield $\frac{\eta^2 L}{2}\|D_k \widehat{g}_k\|^2 \leq \frac{\eta^2 L}{2} M_D^2 \tau^2 \leq \eta^2 L M_D^2 \tau \|\nabla f(x_k)\| \leq \frac{\eta \tau m_D}{24}\|\nabla f(x_k)\|$, closing the descent inequality requires $24 L M_D^2 \eta \leq m_D$, i.e., $0 \leq \eta \leq \frac{m_D}{24 L M_D^2}$ (matching the paper's prose noting that the learning rate depends on both $m_D$ and $M_D$).
  - In Preconditioning-Then-Clipping (Lemma C.8), `sec/appendix_C.tex:407` states $\eta < \frac{m_D}{24 L M_D^2}$, and both lemmas implicitly assume $0 \leq \eta$ (or $0 < \eta$). Moreover, `sec/appendix_C.tex:253-256` and `sec/appendix_C.tex:575-578` have a typographical omission of the leading $f(x_k)$ term on intermediate display lines while keeping it in the conclusion.
- **Counterexamples & Repair**:
  - `Papers.arxiv_2602_13413.clipThenPrecond_large_grad_descent_fails_without_stepsize_bound` (`Papers/arxiv_2602_13413/Counterexamples.lean`) shows that under the literal condition $0 < \eta < \frac{m_D}{24 L}$ (with $L = 1, m_D = 1, M_D = 100, \eta = \frac{1}{25} < \frac{1}{24}$ while $\frac{m_D}{24 L M_D^2} = \frac{1}{240000}$), the large-gradient descent inequality fails ($\mathbb{E}[f(x_{k+1})] = \frac{9}{2} > \frac{149}{300} = f(x_k) - \frac{\eta m_D}{12}\|\nabla f(x_k)\|$); similarly `Papers.arxiv_2602_13413.precondThenClip_large_grad_descent_fails_without_stepsize_bound` shows failure when $\eta > \frac{m_D}{24 L M_D^2}$.
  - The repaired formal statements `clipThenPrecond_large_grad_descent_of_threshold_le`, `clipThenPrecond_large_grad_descent`, `clipThenPrecond_large_grad_descent_lt` (`Papers/arxiv_2602_13413/ClippingThenPrecond.lean`) and `precondThenClip_large_grad_descent_of_threshold_le`, `precondThenClip_large_grad_descent`, `precondThenClip_large_grad_descent_lt` (`Papers/arxiv_2602_13413/PrecondThenClipping.lean`) include `0 ≤ η ≤ m_D / (24 * L * M_D ^ 2)` (and `0 < η` for the strict decrease variant).

### 3. Minor Proof Typos in Section 4 and Appendix B

- **Source locations (`arXiv:2602.13413v1`)**:
  - `sec/3_algo_design.tex:168` and `sec/appendix_B.tex:67,82`: the text refers to Assumption 4.4 when invoking the $p$-BCM moment bound $\mathbb{E}_k[\|\bar{g}_k - \nabla f(x_k)\|^p] \leq \sigma^p$, which is Assumption 4.3.
  - `sec/appendix_B.tex:31`: the proof writes $\sqrt{M_{D,k}} / \sqrt{m_{D,k}} = \kappa(D_k) \leq \kappa_D$, whereas $\kappa(D_k) = M_{D,k} / m_{D,k}$ so $\sqrt{M_{D,k} / m_{D,k}} = \sqrt{\kappa(D_k)} \leq \sqrt{\kappa_D}$, matching the $\sqrt{\kappa_D}$ factor in the statement of Lemma 4.9 and Lemma B.1.
  - `sec/appendix_B.tex:71`: the index $k$ appears in $\|s_t\| \leq L \|x_k - x_{k-1}\| = L \eta$ in place of $t$ ($\|s_t\| \leq L \|x_t - x_{t-1}\| = L \eta$).
- **Resolution**: All three proof-body typos are cleanly resolved in `Papers.arxiv_2602_13413.Normalization` (`Papers/arxiv_2602_13413/Normalization.lean`), and the theorem statements in Section 4 / Appendix B hold verbatim.
