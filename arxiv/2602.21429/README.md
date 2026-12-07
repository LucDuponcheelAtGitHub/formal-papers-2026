# Provably Safe Generative Sampling with Constricting Barrier Functions

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Darshan Gadginmath, Ahmed Allibhoy, and Fabio Pasqualetti, *Provably Safe Generative Sampling with Constricting Barrier Functions* (`arXiv:2602.21429v3`, Transactions on Machine Learning Research, 2026).

All sound definitions, Proposition 4.1 (`prop:forward_invariance`), Theorem 4.2 (`thm:discrete-invariance`), Remark 2 (`rem:feasibility`), Algorithm 1 (`algo:guided-sampling-algo`), and the Section 5 / Appendix A barrier constructions are formalized under standard Lean axioms. As detailed in `## Formalization Notes` below, **Theorem 4.3 (`thm:discrete-kl`, `eqn:discrete-kl`, `main.tex:394–410`, `arXiv:2602.21429v3`) does not hold as stated** under `eqn:guided-discrete` when the control `u_k(x_k, \xi_k, t_k)` depends on the realized noise `\xi_k`; we commit both explicit Case-2 refutations under all standing hypotheses and the sharp positive discrete-time KL bound under the stronger restriction to state-only controls `u_k(x_k, t_k)`.

## Formalization Notes

1. **Noise-dependent control in discrete-time distribution shift (`main.tex` Section 4.2, `eqn:guided-discrete` and Theorem 4.3 `thm:discrete-kl` / `eqn:discrete-kl`, lines 370–410, `arXiv:2602.21429v3`)**
   - **Compiled source claim**: Under the discrete-time guided update `eqn:guided-discrete` (`main.tex:372–374`),
     $$x_{k-1} = x_k - [f_\theta(x_k, t_k) + u_k]\Delta t + g(t_k)\sqrt{\Delta t}\,\xi_k, \qquad \xi_k \sim \mathcal{N}(0, I),$$
     where $u_k = u_k(x_k, \xi_k, t_k)$ is a measurable function of both the state $x_k$ and the realized noise increment $\xi_k$, Theorem 4.3 (`thm:discrete-kl`, `main.tex:394–401`) asserts
     $$D_{\mathrm{KL}}\!\big(p_{\mathrm{safe}}(0)\,\|\,p(0)\big) \;\le\; \frac{1}{2}\,\mathbb{E}\!\left[\sum_{k=1}^{K} \frac{\|u_k\|^2}{g(t_k)^2}\,\Delta t\right].$$
     The proof (`main.tex:402–410`) conditions on $(x_k, \xi_k)$ at each step and treats the controlled and unconstrained transitions $Q_k(\cdot \mid x_k, \xi_k)$ and $P_k(\cdot \mid x_k, \xi_k)$ as two Gaussians with identical covariance $g(t_k)^2 \Delta t \, I$ and mean shift $u_k \Delta t$.
   - **Mathematical issue**: When $u_k$ depends on $\xi_k$, conditioning on $(x_k, \xi_k)$ makes $x_{k-1}$ deterministic (two Dirac point masses) rather than Gaussian, whereas conditioning on $x_k$ alone yields the pushforward of $\mathcal{N}(0, I)$ under the nonlinear noise map $\xi_k \mapsto x_k - [f_\theta(x_k, t_k) + u_k(x_k, \xi_k, t_k)]\Delta t + g(t_k)\sqrt{\Delta t}\,\xi_k$, which omits the Jacobian / density transformation of $\xi_k \mapsto \xi_k - \frac{\sqrt{\Delta t}}{g(t_k)} u_k(x_k, \xi_k, t_k)$ and need not be Gaussian or even absolutely continuous with respect to $P_k(\cdot \mid x_k)$.
   - **Lean formalization & counterexamples**:
     - *Smooth Gaussian counterexample*: In `Papers.arxiv_2602_21429.not_thm_discrete_kl_smooth` and `Papers.arxiv_2602_21429.not_thm_discrete_kl_guided_sampling` ([`DistributionShift.lean`](Papers/arxiv_2602_21429/DistributionShift.lean)), with standing-hypothesis non-vacuity verified in `Papers.arxiv_2602_21429.discrete_guidedSampling_hypotheses_nonvacuous`, with $n = 1$, $T = 1$, $K = 1$, $p(T) = \mathcal{N}(0, 1)$, $f_\theta \equiv 0$, $g \equiv 1$, and smooth linear feedback $u(x, \xi, t) = \frac{9}{10}(x + \xi)$, the terminal marginals are non-degenerate Gaussians $p_{\mathrm{safe}}(0) = \mathcal{N}(0, 1/50)$ and $p(0) = \mathcal{N}(0, 2)$ satisfying $D_{\mathrm{KL}}(p_{\mathrm{safe}}(0) \parallel p(0)) > \frac{301}{200}$, whereas the right-hand side evaluates to $\frac{81}{100} < \frac{301}{200}$.
     - *Algorithm 1 QP counterexample*: In `Papers.arxiv_2602_21429.not_thm_discrete_kl_algorithm1_qp` ([`DistributionShift.lean`](Papers/arxiv_2602_21429/DistributionShift.lean)), applying Algorithm 1's actual QP controller `discreteQpControl` to $h(y) = y_0$ with $\alpha = \frac{1}{2}$ and linear constriction ($c = \frac{1}{10}$) collapses the negative orthant $\{x_1 < 0, \xi_1 < 0\}$ onto the point $(1/20) e_0$, giving $p_{\mathrm{safe}}(0)$ a point-mass atom and $D_{\mathrm{KL}}(p_{\mathrm{safe}}(0) \parallel p(0)) = \top$ while the expected control energy remains finite.
     - *Sharp state-only theorem*: Under the stronger hypothesis that $u_k = u_k(x_k, t_k)$ depends only on state and time (independent of $\xi_k$), the Markov-chain KL identity and Data Processing terminal bound hold and are proved in `Papers.arxiv_2602_21429.discrete_klDiv_pathMeasure_eq_of_stateControl` and `Papers.arxiv_2602_21429.discrete_klDiv_terminal_le_of_stateControl`, with non-vacuous witness `Papers.arxiv_2602_21429.discrete_klDiv_stateControl_witness` ([`DistributionShift.lean`](Papers/arxiv_2602_21429/DistributionShift.lean)).
     - *Downstream claims*: None (`Proposition 4.1`, `Theorem 4.2`, `Remark 2`, `Algorithm 1`, and all Section 5 / Appendix A constructions are independent of `Theorem 4.3` and are formalized in full).

## Source & Attribution

- **Title**: *Provably Safe Generative Sampling with Constricting Barrier Functions*
- **Author(s)**: Darshan Gadginmath, Ahmed Allibhoy, Fabio Pasqualetti
- **Copyright**: Copyright © 2026 Darshan Gadginmath, Ahmed Allibhoy, Fabio Pasqualetti (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2602.21429 (`arXiv:2602.21429v3`); Transactions on Machine Learning Research, 2026
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All formalized definitions, lemmas, propositions, theorems, and refutations compile with zero `sorry` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), reusing canonical shared carriers (`Dynamics.IsExtendedClassK`, `Dynamics.safeSet`, `Dynamics.nonneg_of_hasDerivAt_ge_neg_classK`, `Dynamics.halfspaceProj`, `InformationTheory.klDiv`, `ProbabilityTheory.multivariateGaussian`, `ProbabilityTheory.gaussianReal`, `TauCeti.klDiv_compProd_eq_add_lintegral`).

- **Section 3.2 & 4.1 (`sec:CBF_prelims`, `def:constrictingCBF`, `prop:forward_invariance`)**: Formalizes continuous and discrete reverse-time CBF conditions (`ReverseCbfCondition`, `DiscreteCbfCondition`, `discrete_reverse_invariance_of_cbf`), `IsConstrictingBarrier` verification for linear/exponential/polynomial schedules, Proposition 4.1 for deterministic reverse invariance (`reverse_invariance_deterministic` with witness `deterministic_constricting_witness`), and the pathwise noise-conditioned constricting invariance theorem (`reverse_invariance_constricting_tube`).
- **Section 4.2 & 4.3 (`thm:discrete-invariance`, `eqn:discrete_cbf_linearized`, `eqn:qp-discrete`, `rem:feasibility`, `algo:guided-sampling-algo`)**: Formalizes Theorem 4.2 (`discrete_reverse_invariance`) for exact discrete-time constricting CBFs, closed-form halfspace projection QP feasibility and uniqueness, linearized discrete CBF constraints with scalar gain `α`, Algorithm 1 multi-step induction (`guidedSamplingOutput_mem_safeSet`), `perStepLinearizationError`, and the affine-barrier witness (`affineGuidedSampling_witness`).
- **Section 4.2 (`thm:discrete-kl`)**: Proves the Markov-chain path KL identity and terminal Data Processing bound under state-only feedback `u_k(x_k, t_k)`, together with Case-2 refutations (`not_thm_discrete_kl_smooth`, `not_thm_discrete_kl_guided_sampling`, `not_thm_discrete_kl_algorithm1_qp`) under noise-dependent `u_k(x_k, \xi_k, t_k)`.
- **Section 5 & Appendix A (`sec:lorenz`, `sec:safe_image`, `sec:pusht_smooth`, `sec:disjunctive-window`, `app:latent_diffusion`)**: Formalizes the Lorenz physics barrier (`lorenzField`, `lorenzTrajectoryBarrier`), per-pixel spatial/color barriers and block-separable QP decomposition (`colorRampMask`, `pixelBarrier`, `separableHalfspaceQp_decomposition`), Push-T second-difference curvature smoothness barrier (`actionSmoothnessBarrier`), disjunctive two-window union barrier and smooth LogSumExp surrogate (`disjunctiveBarrier`, `logSumExpBarrier`, `fderiv_logSumExpBarrier`, `contDiff_logSumExpBarrier`, non-convexity witness `disjunctiveBarrier_nonconvex_witness`, compiled Appendix A.2), latent-diffusion decoder pullback barrier (`latentBarrier`, `fderiv_latentBarrier`, `latent_constricting_safe_decoded`, compiled Appendix A.4), and the 2D planar witness (`exists_constricting_cbf_safe_sampling_witness`). Neural network training and empirical evaluation tables/images in Section 5 and Appendix A are empirical artifacts outside mathematical theorem proving.

## Module Map

| Module | Contents |
|:--- |:--- |
| [`Papers/arxiv_2602_21429.lean`](Papers/arxiv_2602_21429/) | Umbrella module re-exporting all paper modules |
| [`ConstrictingBarrier.lean`](Papers/arxiv_2602_21429/ConstrictingBarrier.lean) | Reverse invariance, discrete CBF, `IsConstrictingBarrier`, schedules, Proposition 4.1 |
| [`QpControlAndDiscrete.lean`](Papers/arxiv_2602_21429/QpControlAndDiscrete.lean) | Theorem 4.2, minimum-norm QP synthesis, Remark 2, linearized CBF, Algorithm 1 |
| [`DistributionShift.lean`](Papers/arxiv_2602_21429/DistributionShift.lean) | Theorem 4.3 state-only Markov KL bound and Case-2 noise-dependent refutations |
| [`Applications.lean`](Papers/arxiv_2602_21429/Applications.lean) | Lorenz, per-pixel barriers, Push-T curvature, disjunctive LogSumExp, latent pullback, 2D witness |
