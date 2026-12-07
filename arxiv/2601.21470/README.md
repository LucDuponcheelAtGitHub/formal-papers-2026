# PPI-SVRG: Unifying Prediction-Powered Inference and Variance Reduction for Semi-Supervised Optimization

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

- **Authors**: Ruicheng Ao, Hongyu Chen, Haoyang Liu, David Simchi-Levi, Will Wei Sun
- **Source**: `arXiv:2601.21470v1` (https://arxiv.org/abs/2601.21470)
- **Root Module**: `Papers.arxiv_2601_21470`

## Overview and Scope

This directory contains a Lean 4 formalization of `arXiv:2601.21470v1`, proved strictly under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

The formalization covers all mathematical definitions, algorithmic update rules, theoretical
convergence theorems (with three documented source-paper repairs and formal counterexamples
in `## Formalization Notes` and `Counterexamples.lean`), extreme-case corollaries, and closed-form
statistical estimators across Sections 3–6 and Appendices A–C (following the compiled section
numbering of `main.tex`):

- **Section 3 (Problem Formulation)** and **Section 4.1 (Algorithm 1: `PPI-SVRG`)**:
  population expected loss $L_\theta$ (Eq. (1)), empirical risk $L_\theta^n$
  (Eq. (2)), PPI-augmented objective $L_\theta^{\mathrm{PPI}}$
  (Eq. (3)) in both indexed and coupled `(X, Y, F)` sample form with unbiasedness
  proofs, variance-reduced update direction
  $v_t = \nabla_\theta \ell_{\theta_{t-1}}(X^{i_t}, Y^{i_t}) -
  \nabla_\theta g_{\tilde\theta_s}(X^{i_t}, F^{i_t}) + \tilde\mu_s$, exact structural recovery of
  standard SVRG when $g = \ell$ and $F = Y$, and inner-loop trajectory rollout
  (`Formulation.lean`).
- **Finite-Sample Empirical Moments and Conditional Variance**:
  empirical mean, second moment, variance, bias-variance decomposition, fiberwise conditional
  expectation $\mathbb{E}[\cdot \mid X, F]$ (Eq. (4)), conditional variance
  $\mathrm{Var}(\cdot \mid X, F)$, $L^2$-orthogonality, law of total variance,
  partition-refinement monotonicity, empirical conditional independence ($F \perp Y \mid X$), and
  exact bridges to `ProbabilityTheory.sampleMean`, `ProbabilityTheory.variance`,
  and `MeasureTheory.condExp` (`FiniteCondVar.lean`).
- **Section 5.1 & Appendix A (Convergence under Strong Convexity)**:
  repaired Assumption 5.1 (with component convexity), coercive smoothness gradient-difference bound
  (Appendix A), update-direction second-moment bound (Appendix A), single inner-step contraction
  (Appendix A), $m$-step inner-loop telescoping (Appendix A), law-of-total-variance gradient bound
  (Appendix A), Theorem 5.2, Remark 5.3 for perfect ($F = Y$) and uninformative predictions,
  Remark 5.4, and a concrete non-vacuity witness (`StrongConvexity.lean`).
- **Section 4.2, Section 5.2 & Appendix B (Algorithm 2: `PPI-SVRG++` & General Convexity)**:
  epoch-doubling schedule $m_s = m_0 \cdot 2^{s-1}$, total inner iterations
  $T = \sum_{s=1}^S m_s = m_0(2^S - 1) < 2 m_S$, iterate-averaged snapshot update
  $\tilde\theta_s = \frac{1}{m_s}\sum_{t=0}^{m_s-1} \theta_t^s$ with Jensen's inequality,
  continuation from the last iterate $\theta_0^{s+1} = \theta_{m_s}^s$, PPI snapshot estimation
  bias $\Delta_{\mathrm{PPI}}$, single-step descent (Appendix B),
  epoch-doubling telescoping, Theorem 5.5 for the unbiased unconstrained case (`GeneralConvexity.lean`),
  and the projected repair onto an arbitrary fixed closed Euclidean ball
  `Metric.closedBall c (D / 2)` of diameter $D$ containing $\theta_\star$ and $\theta_0$ via
  `TauCeti.projClosedBall c (D / 2)` (independent of $\theta_\star$) for general
  $\epsilon_{\mathrm{bias}} \ge 0$ (`ProjectedGeneralConvexity.lean`).
- **Documented Source-Paper Counterexamples**:
  formal standard-Lean-axioms disproofs of literal Assumption 5.1 without component convexity
  (both the Appendix A gradient-difference bound and Theorem 5.2), the biased pooled finite-sample
  anchor in Algorithm 1 vs. zero-bias Theorem 5.2, the factor-of-2 constant typo in Appendix B,
  and linear divergence of unconstrained Algorithm 2 when $\epsilon_{\mathrm{bias}} > 0$
  (`Counterexamples.lean`).
- **Section 6 & Appendix C (Mean Estimation, Standard Errors, and Deep Learning Distillation)**:
  quadratic mean estimation loss, naive estimator $\hat\theta_{\mathrm{naive}} = \bar{Y}_{\mathrm{lab}}$
  as the unique global minimizer of $L^n(\theta)$ and its standard error, closed-form PPI estimator
  $\hat\theta_{\mathrm{PPI}} = \bar{Y}_{\mathrm{lab}} + \bar{F}_{\mathrm{all}} -
  \bar{F}_{\mathrm{lab}} = \bar{Y}_{\mathrm{lab}} + w(\bar{F}_{\mathrm{unlab}} -
  \bar{F}_{\mathrm{lab}})$ as the unique global minimizer of $L^{\mathrm{PPI}}(\theta)$,
  standard-error variance decomposition $\widehat{\mathrm{SE}}_{\mathrm{PPI}}^2$, deflated
  bootstrap standard error $\widehat{\mathrm{SE}}_{\mathrm{SVRG}}$, normal-approximation confidence
  intervals, temperature-scaled softmax, distillation soft cross-entropy auxiliary loss, ramp-up
  schedule $\lambda_u(t)$, scaled variance-reduced update (Appendix C.2), and
  `PPI-SVRG-Momentum` / `PPI-SVRG-Adam` update rules (`MeanEstimationAndDeepLearning.lean`).

Empirical numerical executions on the `forest`, `galaxies`, and `MNIST` datasets (Section 6 tables
and learning-curve plots) are experimental evaluations rather than mathematical theorems; their
underlying mathematical estimators, loss functions, and optimizer update equations are formalized in
`MeanEstimationAndDeepLearning.lean`.

## Module Mapping

| Source Section | Lean Module | Key Declarations |
| :--- | :--- | :--- |
| Section 3, Section 4.1 | `Papers/arxiv_2601_21470/Formulation.lean` | `populationLoss`, `empiricalLoss`, `empiricalGrad`, `ppiObjective`, `ppiObjectiveSample`, `ppiGrad`, `ppiSvrgDir`, `ppiSvrgStep`, `svrgDir`, `svrgStep`, `ppiSvrgDir_eq_svrgDir`, `ppiSvrgPath` |
| Sections 5.1–5.2, Appendices A–B | `Papers/arxiv_2601_21470/FiniteCondVar.lean` | `empScalarMean`, `empMean`, `empSecondMoment`, `empVar`, `empiricalProbMeasure`, `condExpFin`, `condExp_empiricalProbMeasure_eq_condExpFin`, `condVarFin`, `empVar_eq_empMean_condVarFin_add_empVar_condExpFin`, `empScalarMean_condVarFin_eq_of_condIndep` |
| Section 5.1, Appendix A | `Papers/arxiv_2601_21470/StrongConvexity.lean` | `firstOrderGap`, `empSecondMoment_grad_sub_le_two_mul_sub`, `empSecondMoment_ppiSvrgDir_le_of_condExpFin`, `empScalarMean_norm_ppiSvrgStep_sub_sq_le`, `ppiSvrg_outer_loop_bound`, `empVar_condExpFin_grad_sub_le`, `ppiSvrgAlpha`, `ppiSvrgBeta`, `ppiSvrg_convergence`, `ppiSvrg_convergence_of_perfect_predictions`, `ppiSvrg_convergence_of_uninformative_predictions`, `ppiSvrg_error_floor_le_feature_floor`, `exists_ppiSvrg_strongConvex_witness` |
| Section 4.2, Section 5.2, Appendix B | `Papers/arxiv_2601_21470/GeneralConvexity.lean` | `ppiSvrgPlusEpochLen`, `ppiSvrgPlusTotalIter`, `ppiSvrgPlusTotalIter_eq`, `ppiSvrgPlusTotalIter_lt_two_mul_last`, `ppiSvrgPlusSnap`, `ppiBias`, `ppiSvrgPlus_one_step_descent_general`, `ppiSvrgPlus_one_step_descent`, `ppiSvrgPlus_telescoping_bound_general`, `ppiSvrgPlus_convergence_unbiased_general`, `ppiSvrgPlus_convergence_unbiased`, `exists_ppiSvrgPlus_generalConvex_witness` |
| Section 5.2, Appendix B (Projected Repair) | `Papers/arxiv_2601_21470/ProjectedGeneralConvexity.lean` | `ppiSvrgPlusProjStep`, `ppiSvrgPlusProjPath`, `ppiSvrgPlusProjSnap`, `ppiSvrgPlusProjState`, `ppiSvrgPlusProjExpGap`, `ppiSvrgPlusProj_one_step_descent`, `ppiSvrgPlusProj_convergence`, `ppiSvrgPlusProj_convergence_O_inv_T`, `ppiSvrgPlusProj_convergence_of_condExpFin`, `exists_ppiSvrgPlusProj_witness` |
| Formalization Notes (Sections 4–5, Appendices A–B) | `Papers/arxiv_2601_21470/Counterexamples.lean` | `not_gradient_diff_upper_bound_without_component_convexity`, `not_ppiSvrg_convergence_without_component_convexity`, `not_ppiSvrg_convergence_with_biased_pooled_anchor`, `not_appendixA2_svrg_var_bound_const_two`, `exists_unconstrained_ppiSvrgPlus_diverges` |
| Section 6, Appendix C | `Papers/arxiv_2601_21470/MeanEstimationAndDeepLearning.lean` | `quadMeanLoss`, `naiveMeanEst`, `isMinOn_naiveMeanEst_iff`, `naiveSe`, `ppiUnlabeledWeight`, `ppiMeanEst`, `ppiMeanEstWeighted`, `ppiMeanEst_eq_ppiMeanEstWeighted`, `isMinOn_ppiObjective_quadMean_iff`, `isMinOn_ppiObjective_quadMean_append_iff`, `ppiSeSq`, `ppiSvrgBootstrapSe`, `normalCi`, `tempSoftmax`, `distillSoftCrossEntropy`, `rampUpCoeff`, `ppiSvrgScaledDir`, `empMean_ppiSvrgScaledDir_eq_empMean_sup`, `ppiSvrgMomentumStep`, `ppiSvrgAdamStep` |

## Formalization Notes

Three genuine mathematical discrepancies in the compiled source of `arXiv:2601.21470v1` are
documented below. Each is backed by a public, `sorry`-free counterexample proved strictly under
standard Lean axioms in `Papers/arxiv_2601_21470/Counterexamples.lean` and paired with its sharp
repair in `StrongConvexity.lean` and `ProjectedGeneralConvexity.lean`:

1. **Omitted component convexity in Assumption 5.1**:
   - *Location*: `sections/04_theory_warmup.tex:8-11` (Assumption 5.1),
     `sections/04_theory_warmup.tex:15-25` (Theorem 5.2), and
     `appendix/A01_proofs_warmup.tex:5-26` (Appendix A gradient-difference bound), `arXiv:2601.21470v1`.
   - *Note*: Assumption 5.1 assumes only that each component loss $\ell_\theta(X^i, Y^i)$ is
     $\lambda$-smooth and that the *average* empirical loss $L_\theta^n$ is $\gamma$-strongly
     convex, without requiring individual component losses $\ell_i$ to be convex. However, the proof
     of Theorem 5.2 defines $h_\theta^i = \ell_\theta(X^i, Y^i) - \ell_{\theta_\star}(X^i, Y^i) -
     \langle \nabla_\theta \ell_{\theta_\star}(X^i, Y^i), \theta - \theta_\star \rangle$ and uses
     $h_{\theta_\star}^i = \min_\theta h_\theta^i = 0$ (`appendix/A01_proofs_warmup.tex:9`), which
     requires convexity of each individual $\ell_i$. Without component convexity, both
     the Appendix A gradient-difference bound and Theorem 5.2 fail:
     - `Papers.arxiv_2601_21470.not_gradient_diff_upper_bound_without_component_convexity`
       constructs $n = 2$ with $\ell_0(\theta) = \theta^2$ and $\ell_1(\theta) = -\frac{1}{2}\theta^2$
       ($2$-smooth components, $\frac{1}{2}$-strongly convex empirical loss $L^2(\theta) =
       \frac{1}{4}\theta^2$), violating the Appendix A gradient-difference bound at $\theta = 1$.
     - `Papers.arxiv_2601_21470.not_ppiSvrg_convergence_without_component_convexity` constructs
       $n = 2$ with $\ell_0(\theta) = \frac{1}{2}\theta^2$, $\ell_1(\theta) = -\frac{49}{100}\theta^2$
       ($\lambda = 1$, $\gamma = \frac{1}{100}$, $\eta = \frac{1}{5}$, $m = 10^6$, $\alpha < 1$, and
       perfect predictions $g = \ell$ so $\mathrm{Var}(\nabla\ell_{\theta_\star} \mid X, F) = 0$),
       where the inner-loop second moment grows exponentially like $(129401/125000)^t$ and strictly
       violates the convergence bound of Theorem 5.2 at $s = 1$.
   - *Repair*: Add component convexity of each $\ell_i$ (matching Theorem 1 of Johnson & Zhang 2013
     and Theorem 5.5 of the paper itself). Under this repaired hypothesis,
     the Appendix A gradient-difference bound, Theorem 5.2, and Remarks 5.3–5.4 are proved in
     `StrongConvexity.lean` (`empSecondMoment_grad_sub_le_two_mul_sub`, `ppiSvrg_convergence`,
     `ppiSvrg_convergence_of_perfect_predictions`, `ppiSvrg_convergence_of_uninformative_predictions`,
     `ppiSvrg_error_floor_le_feature_floor`).

2. **Pooled finite-sample snapshot anchor in Algorithm 1 vs. zero-bias Theorem 5.2**:
   - *Location*: `sections/03_algorithm_warmup.tex:79` (Algorithm 1),
     `sections/04_theory_warmup.tex:15-25` (Theorem 5.2), and
     `appendix/A01_proofs_warmup.tex:27-35`, `arXiv:2601.21470v1`.
   - *Note*: Algorithm 1 sets the snapshot anchor to the finite-sample pooled average
     $\tilde\mu_s = \frac{1}{N+n}\sum_{j=1}^{N+n} \nabla_\theta g_{\tilde\theta_s}(X^j, F^j)$ over
     labeled and unlabeled samples, whereas the proof of Theorem 5.2
     (`appendix/A01_proofs_warmup.tex:32-34`) treats $\tilde\mu_s$ as the exact expectation
     $\mathbb{E}[\nabla_\theta g_{\tilde\theta_s}]$ so that
     $\mathbb{E}_i[v_t] = \nabla_\theta L_{\theta_{t-1}}^n$ has zero bias. When $N > 0$ and the
     finite pooled anchor differs from the labeled empirical average
     $\frac{1}{n}\sum_{i=1}^n \nabla_\theta g_{\tilde\theta_s}(X^i, F^i)$, Algorithm 1 can violate
     the zero-bias bound of Theorem 5.2 even at $\theta_0 = \theta_\star$ with zero
     conditional variance:
     - `Papers.arxiv_2601_21470.not_ppiSvrg_convergence_with_biased_pooled_anchor` exhibits
       $n = 1$, $N = 1$, $\ell_0(\theta) = \frac{1}{2}\theta^2$, $g_0 = \ell_0$,
       $g_1(\theta) = \frac{1}{2}(\theta - 2)^2$, $\theta_0 = \theta_\star = 0$, $\eta = \frac{1}{6}$,
       $m = 20$ ($\alpha < 1$, $\mathrm{Var}(\nabla \ell_{\theta_\star} \mid X, F) = 0$), where
       the pooled anchor $\tilde\mu_0 = -1$ drives the iterates away from $\theta_\star = 0$ and
       yields a strictly positive expected suboptimality gap against a right-hand side of $0$.
   - *Repair*: Theorem 5.2 is proved in `StrongConvexity.lean` under the exact-expectation anchor
     $\tilde\mu_s = \frac{1}{n}\sum_{i=1}^n \nabla_\theta g_{\tilde\theta_s}(X^i, F^i)$
     (`ppiSvrgMultiEpochGap`, `ppiSvrg_convergence`), while separately providing the general anchor
     trajectory `ppiSvrgMultiEpochGapWithAnchor` and explicitly tracking finite-sample PPI snapshot
     bias $\Delta_{\mathrm{PPI}}$ in `GeneralConvexity.lean` and `ProjectedGeneralConvexity.lean`.

3. **Unconstrained Theorem 5.5 divergence for $\epsilon_{\mathrm{bias}} > 0$ and Appendix B constant**:
   - *Location*: `sections/04_theory_general.tex:5-14` (Theorem 5.5),
     `sections/03_algorithm_general.tex:4-39` (Algorithm 2), and
     `appendix/A02_proofs_general.tex:50-55, 99-105`, `arXiv:2601.21470v1`.
   - *Note*:
     - **Factor-of-2 constant in Appendix B**: `appendix/A02_proofs_general.tex:52-54` states
       $\mathbb{E}_t[\|\nabla \ell_{i_t}(\theta_t^s) - \nabla \ell_{i_t}(\tilde\theta_{s-1})\|^2]
       \le 2L(\hat{L}_n(\theta_t^s) - \hat{L}_n(\theta_\star) + \hat{L}_n(\tilde\theta_{s-1}) -
       \hat{L}_n(\theta_\star))$, missing a factor of $2$ (the sharp constant is $4\lambda$,
       matching Lemma A.2 of Allen-Zhu & Yuan 2016). Counterexample:
       `Papers.arxiv_2601_21470.not_appendixA2_svrg_var_bound_const_two`
       ($\ell_0(\theta) = \frac{1}{2}\theta^2$, $x = 1$, $y = -1$: $4 > 2$).
     - **Missing bounded-domain projection in Theorem 5.5**: Algorithm 2 is stated as an
       unconstrained iteration on $\mathbb{R}^d$, yet `appendix/A02_proofs_general.tex:99` bounds
       $-2\eta\langle \Delta_{\mathrm{PPI}}, \theta_t^s - \theta_\star\rangle \le
       2\eta \|\Delta_{\mathrm{PPI}}\| D$ using a finite domain diameter $D$. Without projection
       onto a bounded convex domain (or $\epsilon_{\mathrm{bias}} = 0$), unconstrained Algorithm 2
       can diverge linearly in $T$ when $\epsilon_{\mathrm{bias}} > 0$:
       `Papers.arxiv_2601_21470.exists_unconstrained_ppiSvrgPlus_diverges` constructs $n = 1$,
       $N = 1$, $\ell_0(\theta) = \sqrt{1 + \theta^2} - 1$ (convex, $1$-smooth, unique minimizer
       $\theta_\star = 0$), $g_0 = \ell_0$ ($\sigma_{\mathrm{PPI}}^2 = 0$), and
       $g_1(\theta) = \ell_0(\theta) + 4\theta$ (convex, $1$-smooth, constant bias
       $\epsilon_{\mathrm{bias}} = 2$), showing that from $\theta_0 = \theta_\star = 0$,
       unconstrained `ppiSvrgPlusState` drifts by at least $\eta$ per inner step and violates
       the convergence bound of Theorem 5.5 for every $\eta > 0$, $m_0 > 0$, and finite constants
       $C_0, C, D$.
   - *Repair*:
     - For unconstrained Algorithm 2 with $\epsilon_{\mathrm{bias}} = 0$, `GeneralConvexity.lean`
       proves both the general-control-variate bound (`ppiSvrgPlus_convergence_unbiased_general`,
       requiring $10\lambda\eta \le 1$, accounting for the corrected $4\lambda$ constant) and the
       sharper conditional-expectation bound (`ppiSvrgPlus_convergence_unbiased`, requiring
       $8\lambda\eta \le 1$).
     - For general nonzero PPI snapshot bias $\epsilon_{\mathrm{bias}} \ge 0$,
       `ProjectedGeneralConvexity.lean` equips Algorithm 2 with Euclidean projection onto an
       arbitrary fixed closed ball $\overline{B}(c, D/2)$ of diameter $D$ containing $\theta_\star$
       and $\theta_0$ via `TauCeti.projClosedBall c (D / 2)` (independent of $\theta_\star$) and
       proves the full $O(1/T) + O(\eta\sigma_{\mathrm{PPI}}^2 + D\epsilon_{\mathrm{bias}})$
       convergence theorem (`ppiSvrgPlusProj_convergence`, `ppiSvrgPlusProj_convergence_O_inv_T`,
       `ppiSvrgPlusProj_convergence_of_condExpFin`), together with a concrete non-vacuity witness
       (`exists_ppiSvrgPlusProj_witness`) with $c = 0$, diameter $D = 4$, $\sigma_{\mathrm{PPI}}^2
       = 1$, and $\epsilon_{\mathrm{bias}} = 1/2$ from a pooled $N + n = 4$ sample.

## Source & Attribution

- **Title**: *PPI-SVRG: Unifying Prediction-Powered Inference and Variance Reduction for Semi-Supervised Optimization*
- **Authors / Creators**: Ruicheng Ao, Hongyu Chen, Haoyang Liu, David Simchi-Levi, Will Wei Sun
- **Copyright Notice**: Copyright © 2026 Ruicheng Ao, Hongyu Chen, Haoyang Liu, David Simchi-Levi, Will Wei Sun. Retained under the Creative Commons Attribution 4.0 International license.
- **Source**: https://arxiv.org/abs/2601.21470 (`arXiv:2601.21470v1`)
- **License**: Creative Commons Attribution 4.0 International ([CC BY 4.0](https://creativecommons.org/licenses/by/4.0/); full legal code at https://creativecommons.org/licenses/by/4.0/legalcode).
- **Disclaimer of Warranties**: The original work is provided "as-is" without warranties or conditions of any kind, as set forth in Section 5 of the [CC BY 4.0 legal code](https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modification / Adaptation Notice**: The Lean 4 modules in `Papers/arxiv_2601_21470/` (and `Papers/arxiv_2601_21470.lean`), together with `README.md`, are an AI-generated formalization adapted from the source preprint `arXiv:2601.21470v1` by translating its mathematical definitions, theorems, and proofs into Lean 4.
- **Non-Endorsement Notice**: Nothing in this formalization constitutes or implies permission to assert or imply that the original authors or attribution parties endorse this adaptation or its use.
