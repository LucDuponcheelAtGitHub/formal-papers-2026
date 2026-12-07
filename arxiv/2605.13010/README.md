# Image AID via continuous-time reinforcement learning

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Image AID via continuous-time reinforcement learning*
- **Author(s)**: Yilie Huang, Xun Yu Zhou
- **Copyright**: Copyright © 2026 Yilie Huang, Xun Yu Zhou (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2605.13010 (`arXiv:2605.13010v2`); arXiv cs.CV (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This directory contains a Lean 4 formalization of `arXiv:2605.13010v2` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). It formalizes all mathematical definitions, lemmas, theorems, algorithmic update equations, and appendix derivations from Sections 2–4 and Appendices A–C of the paper (Sections 5–6 and Appendices D–H consist exclusively of empirical image-inpainting experiments, plots, and hyperparameter tables and are outside the scope of mathematical formalization):

1. **Deterministic Continuous-Time Control Formulation for Image Inpainting (Section 2)**:
   - Binary diagonal observation masks $M \in \mathbb{R}^{d \times d}$ (`IsBinaryDiagonalMask`), orthogonal norm-squared splitting $\|x\|^2 = \|M x\|^2 + \|(I - M) x\|^2$ (`IsBinaryDiagonalMask.norm_sq_split`), and observed/supervised image tuples (`ObservableInput`, `SupervisedTuple`).
   - Visible reconstruction loss, hole reconstruction loss, total terminal objective $\Psi(x; \zeta) = \frac{\alpha_{\mathrm{vis}}}{2}\|M(x - x^\dagger)\|^2 + \frac{\alpha_{\mathrm{hole}}}{2}\|(I - M)(x - x^\dagger)\|^2$ (with $y = M x^\dagger$; `visLoss`, `holeLoss`, `terminalLoss`), and equivalence with the conditional posterior-expectation objective $\bar\Psi(x; \xi) = \mathbb{E}[\Psi(x; \zeta) \mid \xi]$ (`condTerminalLoss`, `condTerminalLoss_eq`).
   - Controlled reverse-time probability-flow ODE trajectories $\dot x(t) = b(t, x(t)) + u(t, x(t); \xi)$ (Equation (1); `reverseDrift`, `IsControlledTrajectory`), admissible feedback policies (`IsAdmissibleControl`), deterministic quadratic-effort control cost (Equation (2); `detCost`), and deterministic value function (Equation (3); `detValue`).
   - Deterministic Hamiltonian (`detHamiltonian`), square-completion identity (`detHamiltonian_complete_square`), pointwise minimization (`detHamiltonian_ge`, `detHamiltonian_eq_min_iff`, `sInf_range_detHamiltonian`), classical HJB solutions (Equations (4)–(5); `IsClassicalDetHJB`), optimal feedback guidance $u^*(t, x; \xi) = -\frac{1}{\beta}\nabla_x V(t, x; \xi)$ (`detOptimalFeedback`), and verification/optimality theorems (`IsClassicalDetHJB.verification_le`, `IsClassicalDetHJB.detCost_optimalFeedback_eq`, `IsClassicalDetHJB.eq_detValue`).

2. **Gaussian Exploration Bridge and Policy Equivalence (Section 3 and Appendices A–C)**:
   - Isotropic Gaussian exploration covariance $\Sigma = \frac{2\lambda}{\beta d} I$ (`auxCovMatrix`), positive definiteness (`auxCovMatrix_posDef`), Gaussian feedback policies $\pi^{(\lambda)}(\cdot \mid t, x; \xi) = \mathcal{N}(\mu(t, x; \xi), \frac{2\lambda}{\beta d} I)$ (`gaussianPolicy`), and Gaussian first- and second-moment identities (`integral_gaussianPolicy_id`, `integral_gaussianPolicy_quad`; the standalone second-moment lemma is commented out in v2, with the identity invoked directly in Appendix B).
   - Relaxed drift $\tilde b(t, x, \pi^{(\lambda)}) = b(t, x) + \mu(t, x; \xi)$ (`relaxedDrift`), centered auxiliary objective $J^{\pi^{(\lambda)}}(t, x; \xi)$ (`auxCost`), reduction $J^{\pi^{(\lambda)}}(t, x; \xi) = J^\mu(t, x; \xi) - \lambda t$ (`auxCost_eq_detCost_sub`, Appendix B), auxiliary value function (Equation (6); `auxValue`), auxiliary Hamiltonian (`auxHamiltonian`), and classical auxiliary HJB solutions (Equations (7)–(8); `IsClassicalAuxHJB`).
   - **Lemma 3.1 (Appendix A)**: Value-function shift invariance $V^{(\lambda)}(t, x; \xi) = V(t, x; \xi) - \lambda t$ (`IsClassicalDetHJB.shift_isClassicalAuxHJB`, `value_shift`).
   - **Theorem 3.2 (Equation (9), Appendix B)**: Sufficiency of the optimal deterministic guidance mean — $\pi^{(\lambda),*}(\cdot \mid t, x; \xi) = \mathcal{N}(u^*(t, x; \xi), \frac{2\lambda}{\beta d} I)$ is optimal for the auxiliary problem (`policy_sufficiency`).
   - **Theorem 3.3 (Appendix C)**: Necessity — any continuous admissible optimal Gaussian policy $\pi^{(\lambda),*}$ satisfies $\mu^*(t, x; \xi) = u^*(t, x; \xi)$ on $[0, T] \times \mathbb{R}^d$ (`policy_necessity`).

3. **Amortized Actor–Critic Algorithm and Concrete Verification (Section 4)**:
   - Centered neural critic $\hat V^\theta(t, x; \xi) = NN^\theta(t, x, \xi) - \lambda t$ (`criticParam`), actor mean $\hat\mu^\phi(t, x; \xi) = NN^\phi(t, x, \xi)$ (`actorMean`), and Gaussian exploration policy $\hat\pi^{(\lambda), \phi}$ (`actorGaussianPolicy`).
   - Exact Gaussian log-likelihood score identity $\partial_\phi \log \hat\pi^{(\lambda), \phi}(A \mid t, x; \xi) = \frac{\beta d}{2\lambda}(\partial_\phi \hat\mu^\phi(t, x; \xi))^\top (A - \hat\mu^\phi(t, x; \xi))$ (`log_multivariateGaussianPDFReal_auxCov`, `gradient_log_gaussianPDF_mean`, `gradient_log_actorPolicy_param`) and zero-expectation score property (`integral_gaussian_score_eq_zero`).
   - Discretized time grids $0 = t_0 < t_1 < \dots < t_K = T$ (`TimeGrid`), terminal-anchored critic values (`gridCriticVal`), temporal-difference residuals $\delta_{n, k}$ (`tdResidual`), telescoping sum (`sum_tdResidual_eq`), and coupled stochastic-approximation updates (Equations (10)–(11), Algorithm 1; `criticUpdate`, `actorUpdate`).
   - Explicit closed-form quadratic HJB realization (`quadValue`, `quadValue_isClassicalDetHJB`, `quadOptimalFeedback_isAdmissible`, `quadValue_bridge_witness`) verifying joint satisfiability of `IsClassicalDetHJB`, `IsClassicalAuxHJB`, `IsAdmissibleControl`, and the value-shift bridge.

## Section-to-Module Mapping

| Paper Section | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Section 2 (Equations (1)–(5)) | `Papers/arxiv_2605_13010/Formulation.lean` | `IsBinaryDiagonalMask`, `ObservableInput`, `SupervisedTuple`, `visLoss`, `holeLoss`, `terminalLoss`, `condTerminalLoss_eq`, `IsControlledTrajectory`, `IsAdmissibleControl`, `detCost`, `detValue`, `detHamiltonian`, `detHamiltonian_complete_square`, `IsClassicalDetHJB`, `detOptimalFeedback`, `IsClassicalDetHJB.eq_detValue` |
| Section 3 & Appendices A–C (Lemma 3.1, Theorem 3.2 / Equation (9), Theorem 3.3) | `Papers/arxiv_2605_13010/GaussianBridge.lean` | `auxCovMatrix`, `gaussianPolicy`, `integral_gaussianPolicy_id`, `integral_gaussianPolicy_quad`, `relaxedDrift`, `auxCost`, `auxCost_eq_detCost_sub`, `auxValue`, `auxHamiltonian`, `IsClassicalAuxHJB`, `IsClassicalDetHJB.shift_isClassicalAuxHJB`, `value_shift`, `policy_sufficiency`, `policy_necessity` |
| Section 4 (Equations (10)–(11), Algorithm 1) & Concrete Realization | `Papers/arxiv_2605_13010/ActorCritic.lean` | `criticParam`, `actorMean`, `actorGaussianPolicy`, `log_multivariateGaussianPDFReal_auxCov`, `gradient_log_actorPolicy_param`, `integral_gaussian_score_eq_zero`, `TimeGrid`, `tdResidual`, `sum_tdResidual_eq`, `criticUpdate`, `actorUpdate`, `quadValue`, `quadValue_isClassicalDetHJB`, `quadOptimalFeedback_isAdmissible`, `quadValue_bridge_witness` |

## Formalization Notes

To make the standing well-posedness and regularity conventions of Sections 2–3 fully explicit in Lean, Theorems 3.2 and 3.3 (`policy_sufficiency` and `policy_necessity`) state the following standard hypotheses explicitly:

- **Nonempty ambient dimension (`[Nonempty ι]`)**: Ensures $d \ge 1$ so the isotropic covariance matrix $\frac{2\lambda}{\beta d} I$ is well-defined and the Gaussian second-moment identity (`integral_gaussianPolicy_quad`) holds.
- **Positive time horizon (`0 < T`)**: Stated explicitly in `policy_necessity` (Theorem 3.3), matching the paper's diffusion time horizon $0 = t_0 < \dots < t_K = T$ (at $T = 0$, the running integral vanishes identically and any policy mean is trivially optimal).
- **Joint continuity of the reverse drift `b` and policy mean `μStar`**: `ContinuousOn (Function.uncurry b) (Icc 0 T ×ˢ univ)` is assumed in Theorems 3.2–3.3, and `ContinuousOn (Function.uncurry μStar) (Icc 0 T ×ˢ univ)` is assumed in Theorem 3.3—reflecting the continuity of the HJB residual used in Appendix C and allowing the pointwise identity on $[0, T)$ to extend to the terminal slice $t = T$ by left-hand limit.
- **Admissibility of the optimal deterministic feedback `u*` (`IsAdmissibleControl`)**: Explicitly records that $u^*(t, x) = -\frac{1}{\beta}\nabla_x V(t, x)$ belongs to the admissible feedback class $\mathcal{U}(\xi)$ (existence and uniqueness of controlled trajectories with continuous control along trajectories).
