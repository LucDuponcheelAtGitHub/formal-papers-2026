# Flow Matching for Fast Posterior Sampling in Bayesian Inverse Problems

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical theory, diagnostic inequalities, and exact analytical
constructions in *Flow Matching for Fast Posterior Sampling in Bayesian Inverse Problems*
(`arXiv:2610.02377`). All declarations are isolated inside `namespace Papers.arxiv_2610_02377`
and proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero
`sorry`s and zero external axioms.

## Formalization Notes

The notes below record verified mathematical discrepancies found in the compiled LaTeX source
`paper.tex` of `arXiv:2610.02377` (*Flow Matching for Fast Posterior
Sampling in Bayesian Inverse Problems*, Jan Blechschmidt, Oliver G. Ernst, Moritz Poguntke, and
Björn Sprungk, 2026-10-29).

### 1. Sign of the divergence integral in the backward log-likelihood formula (Equation (11))

- **Source location**: Section 3.2, Equation (11), `paper.tex`, lines 586–591 (`arXiv:2610.02377`).
- **Printed statement**: Following the instantaneous change-of-variables ODE, Equation (10)
  (lines 579–583),
  $$\frac{\partial \log p_t(x(t); y)}{\partial t} = -\nabla \cdot v_\theta(t, x(t); y),$$
  Equation (11) states:
  $$\log \pi_\theta^y(x) = \log \nu_X(x(0)) + \int_0^1 \nabla \cdot v_\theta(t, x(t); y)\,\mathrm{d}t.$$
- **Note**: Integrating Equation (10) along the forward trajectory $t \mapsto x(t)$ from
  $t = 0$ to $t = 1$ (with $x(1) = x$, $p_0(\cdot; y) = \nu_X$, and $p_1(\cdot; y) = \pi_\theta^y$)
  yields
  $$\log \pi_\theta^y(x) - \log \nu_X(x(0)) = -\int_0^1 \nabla \cdot v_\theta(t, x(t); y)\,\mathrm{d}t,$$
  so the integral over $[0, 1]$ carries a minus sign:
  $$\log \pi_\theta^y(x) = \log \nu_X(x(0)) - \int_0^1 \nabla \cdot v_\theta(t, x(t); y)\,\mathrm{d}t
    = \log \nu_X(x(0)) + \int_1^0 \nabla \cdot v_\theta(t, x(t); y)\,\mathrm{d}t.$$
  The `+` sign in Equation (11) appears to arise from writing the forward
  integration limits $\int_0^1$ while keeping the sign of the backward integral $+\int_1^0$.
- **Lean counterexample (on genuine carriers satisfying all standing assumptions)**:
  `Papers.arxiv_2610_02377.counterexample_backward_likelihood_plus_sign` in
  `Papers/arxiv_2610_02377/FlowMatching.lean` constructs on `Fin 1 → ℝ` the standard Gaussian
  reference density $\nu_0(x) = \varphi_{0,1}(x_0)$, smooth uniformly $1$-Lipschitz velocity field
  $v(t, x) = x$, and flow $\Phi(t, x_0) = e^t x_0$. It verifies $\Phi(0) = \mathrm{id}$, the ODE
  $\frac{\mathrm{d}}{\mathrm{d}t}\Phi(t, x_0) = v(t, \Phi(t, x_0))$, constant spatial divergence
  `velocityDiv v t x = 1`, the pushforward density $p_s(y) = \varphi_{0,e^{2s}}(y_0)$ for all
  $s \in [0, 1]$ via `pushforward_density_flow_eq`, the instantaneous change-of-variables ODE via
  `hasDerivWithinAt_log_pushforward_density_flow`, and the time-$1$ identity via
  `log_pushforward_density_flow_one`, showing at $x = \Phi(1, 0) = 0$:
  $$\log p_1(\Phi(1, 0)) = \log \nu_0(0) - \int_0^1 \nabla \cdot v(t, \Phi(t, 0))\,\mathrm{d}t
    \neq \log \nu_0(0) + \int_0^1 \nabla \cdot v(t, \Phi(t, 0))\,\mathrm{d}t.$$
- **Amended statement formalized in Lean**:
  `Papers.arxiv_2610_02377.hasDerivWithinAt_log_pushforward_density_flow` (Equation (10)) and
  `Papers.arxiv_2610_02377.log_pushforward_density_flow_one` (repaired
  Equation (11) with `- ∫ t in (0 : ℝ)..1, velocityDiv v t (Φ t x₀)`) in
  `Papers/arxiv_2610_02377/FlowMatching.lean`.

## Source & Attribution

- **Title**: *Flow Matching for Fast Posterior Sampling in Bayesian Inverse Problems*
- **Author(s)**: Jan Blechschmidt, Oliver G. Ernst, Moritz Poguntke, Björn Sprungk
- **Copyright**: Copyright © 2026 Jan Blechschmidt, Oliver G. Ernst, Moritz Poguntke, Björn Sprungk (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2610.02377 (`arXiv:2610.02377v2`; arXiv math.NA, 2026-10-29)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This formalization covers every formalizable mathematical theorem, proposition, derivation, and
exact analytical formula in the compiled LaTeX source (`paper.tex`,
up to `\end{document}` at line 1760):

- **Fully formalized under standard Lean axioms**:
  - Problem setting & Bayesian inverse problem posterior change-of-measure and density formulas
    (Section 1, Equations (2)–(3)).
  - Metropolis–Hastings, independent Metropolis–Hastings (IMH), and preconditioned Crank–Nicolson
    (pCN) acceptance probabilities, reversibility, posterior invariance, and total-variation
    density representations (Section 2, Equations (4)–(5)).
  - **Theorem 3.1** (Equation (6)): block-triangular measure transport disintegration (proved both
    on general standard Borel spaces and specialized to separable Banach spaces) together with its
    converse, the KL chain rule (Section 3.1), and the equivalence between joint KL minimization
    and expected negative log-likelihood minimization (Equation (8)) (Section 3.1).
  - Conditional flow matching via linear interpolants (Equation (12)), $L^2$-optimality
    and a.e.-uniqueness of the conditional-expectation velocity field
    (Equations (13) and (15)), weak continuity equation and ODE flow
    pushforward (Equation (14)), instantaneous change-of-variables formula
    (Equation (10)), and the sign-corrected backward log-likelihood identity
    (Equation (11), see `## Formalization Notes`) (Section 3.2).
  - Flow-based IMH log-acceptance formula, reversibility, and **Proposition 3.2**
    (Equation (16), Appendix B):
    the two-sided sandwich $1 - 2\,d_{\mathrm{TV}}(q, \pi^y) \le \bar{\alpha} \le
    1 - d_{\mathrm{TV}}(q, \pi^y)$, its reverse form (Equation (17)), and the
    combined Pinsker / $\chi^2$-divergence KL bounds (Equation (19)) (Sections 3.3–3.4).
  - Self-normalized importance weights, scale invariance, finite-sample Cauchy–Schwarz and
    effective sample size bounds $1 \le n \sum_{i=1}^n \bar{W}_i^2 \le n$, and the strong law of
    large numbers convergence $n \sum_{i=1}^n \bar{W}_i^2 \to \rho = 1 + D_{\chi^2}(\pi^y \| \pi_\theta^y)$
    almost surely (Section 3.4 & Remark 3.2).
  - Exact closed-form solutions for the 1D constant-conductivity and distributed-conductivity
    diffusion BVPs (Equations (20a) and (21a)) and the exact Gaussian velocity head
    (Section 4.2), including its ODE flow pushforward and conditional-expectation
    characterization (Sections 4.1–4.2).
- **Outside formal scope (computational studies)**:
  - Numerical quadrature comparisons, neural-network architectures/training hyperparameters, RK4
    discretization schedules, finite-element complete-electrode-model EIT simulations, stochastic
    Lotka–Volterra Gillespie simulations, and empirical tables/figures in Section 4 and
    Appendices C–E.

## Section-to-Module Map

| Paper section / results | Lean module | Main results |
|:--- |:--- |:--- |
| Sec. 3.1 (Theorem 3.1, Eqs. (6), (8), KL chain rule) | `Papers/arxiv_2610_02377/TriangularTransport.lean` | `triangular_transport_disintegration`, `triangular_transport_disintegration_banach`, `map_blockTriangularMap_eq_iff`, `klDiv_map_blockTriangularMap_snd`, `map_blockTriangularMap_withDensity_mul`, `toReal_klDiv_blockTriangular_eq_add_expectedNLL`, `linearGaussian_witness_condKernel_and_klDiv` |
| Sec. 3.2 (Eqs. (9)–(15)) | `Papers/arxiv_2610_02377/FlowMatching.lean` | `flowMatchingLoss_eq_add_sq_norm_sub_condExp`, `bayesianFlowMatchingLoss_ge_condExp`, `bayesianFlowMatchingLoss_eq_condExp_iff`, `exists_velocity_isContinuityEquation_linearInterpolant`, `flow_pushforward_eq_posterior_of_isContinuityEquation`, `hasDerivAt_flowJacobian_of_ode`, `pushforward_density_flow_eq_of_continuous`, `hasDerivWithinAt_log_pushforward_density_flow`, `log_pushforward_density_flow_one`, `counterexample_backward_likelihood_plus_sign` |
| Sec. 2.1, 3.3–3.4, App. B (Proposition 3.2, Eqs. (5), (16)–(17), (19)) | `Papers/arxiv_2610_02377/ImhDiagnostics.lean` | `probTvDist_withDensity_eq_setIntegral_sub`, `isReversible_imhKernel`, `log_toReal_imhAcceptProb_eq_min`, `imh_acceptance_tv_sandwich`, `tv_sandwich_from_imh_acceptance`, `half_sq_one_sub_imhMeanAcceptRate_le_klDiv`, `klDiv_sandwich_imh_chiSq`, `gaussian_imh_kl_sandwich_witness`, `bool_imh_acceptance_upper_sharp` |
| Sec. 3.4 & Remark 3.2 (Eqs. (18)–(19)) | `Papers/arxiv_2610_02377/ImportanceSampling.lean` | `importanceRhoEst_const_mul`, `one_le_importanceRhoEst`, `importanceRhoEst_le_card`, `log_importanceRhoEst_le_log_card`, `sampleEfficiency_eq_inv_importanceRhoEst`, `importanceRhoEst_const`, `importanceRhoEst_single`, `tendsto_importanceRhoSeq_ae`, `klDiv_bounds_imh_importanceRhoSeq`, `gaussian_importanceRhoSeq_witness` |
| Sec. 1, 2.2, 4.1–4.2 (Eqs. (2)–(3), (20a), (21a), Gaussian velocity head) | `Papers/arxiv_2610_02377/InverseModels.lean` | `rnDeriv_gibbsPosterior_covMisfitPotential`, `gibbsAcceptProb_covMisfitPotential_toReal`, `invariant_pcnKernel_zero_covMisfitPotential`, `toyDiffusionSol_ode`, `eq_toyDiffusionSol_of_ode`, `distributedDiffusionSol_exp_bvp`, `hasDerivAt_gaussHeadFlow`, `map_gaussHeadFlow_one_gaussianReal`, `gaussHeadVelocity_eq_condExp` |
| Root export | `Papers/arxiv_2610_02377.lean` | Re-exports all five modules above |
