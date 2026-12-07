# Vortex Stretching in the Navier–Stokes Equations and Information Dissipation in Diffusion Models: A Reformulation from a Partial Differential Equation Viewpoint

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of `arXiv:2602.01071` (*Vortex Stretching in the Navier-Stokes Equations and
Information Dissipation in Diffusion Models: A Reformulation from a Partial Differential Equation
Viewpoint* by Tsuyoshi Yoneda).

## Source & Attribution

- **Title**: *Vortex Stretching in the Navier-Stokes Equations and Information Dissipation in Diffusion Models: A Reformulation from a Partial Differential Equation Viewpoint*
- **Author(s)**: Tsuyoshi Yoneda
- **Copyright**: Copyright © 2026 Tsuyoshi Yoneda (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2602.01071 (`arXiv:2602.01071`); arXiv math.AP (2026), submitted 2026-02-01
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules (`Papers/arxiv_2602_01071.lean` and `Papers/arxiv_2602_01071/*.lean`) and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint `arXiv:2602.01071`. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

Every analytical definition, PDE equivalence, short-time asymptotic expansion, score-function
identity, discrete Lagrangian flow recurrence, DDPM marginal law, score-matching optimality
theorem, characteristic trajectory, and normalized reconstruction error property in the compiled
manuscript (`main.tex`, `arXiv:2602.01071v1`, Sections 1–3) is
formalized in **Lean with standard axioms** (`propext`, `Classical.choice`, `Quot.sound`), with
zero `sorry`s, zero external megatheorem axioms, and zero unproven conjecture hypotheses:

- **Axisymmetric vorticity equation & 2D Fokker–Planck reformulation (Section 2.1)**:
  Cylindrical divergence-free condition $\frac{1}{r}\partial_r(r U_r) + \partial_z U_z = 0$ and its
  equivalence with 3D Cartesian divergence on `IncompressibleNavierStokes.Vec3`, exact pointwise
  equivalence between the axisymmetric $z$-vorticity equation with viscosity (Eq. (1)) and the 2D
  Fokker–Planck reaction-forcing PDE (Eq. (2)) under $B_r = U_r - \nu/r$, $B_z = U_z$,
  $S = \partial_r B_r + 2\partial_z B_z$, and $F = \omega_r \partial_r U_z$, and explicit
  verification on the Burgers-type strain field $(U_r, U_z) = (-a r, 2 a z)$.
- **Time-reversed Fokker–Planck PDE & Lagrangian pullback (Section 2.2 & Remark 1)**:
  Time reversal $\rho^*(\tau, x) = \rho(T - \tau, x)$ on finite-dimensional real inner product
  spaces (Eqs. (3)–(5)), absorption of the backward Laplacian $-\frac{\sigma^2}{2}\Delta_x \rho^*$
  into the score-based drift $\tilde{b} = -f + \frac{\sigma^2}{2}\nabla_x \log \rho^*$ where
  $\rho^* > 0$ (Eqs. (6)–(7)), and characteristic transport derivatives along
  $\partial_\tau \Phi = \tilde{b} \circ \Phi$ (Eqs. (8)–(9)) and $\partial_\tau \Phi = -f \circ \Phi$
  (Remark 1).
- **Heat kernel fundamental solution & discrete Lagrangian flow (Section 2.3)**:
  Viscosity-scaled heat kernel $G_\nu(t, x) = (4\pi\nu t)^{-d/2}\exp(-\|x\|^2/(4\nu t))$,
  Gaussian law and Lebesgue density of the discrete transition
  $\tilde{x} = x + \sqrt{2\nu\Delta t}\,\varepsilon$, exact score-velocity identity
  $\tilde{b}(x, \tilde{x}) = (x - \tilde{x})/\Delta t = 2\nu\nabla_{\tilde{x}}\log\rho =
  -\sqrt{2\nu/\Delta t}\,\varepsilon$, and continuous-limit divergence blow-up
  $\mathrm{div}_{\tilde{x}} \tilde{b} = -d/\Delta t \to -\infty$ as $\Delta t \to 0^+$.
- **Short-time weak expansion & frozen-coefficient parametrix (Section 2.4 & Remark 2)**:
  Integration by parts between the 1D Fokker–Planck generator $L\varphi$ and spatial adjoint
  operator against compactly supported $C^2$ test functions (Eqs. (10)–(11)), $o(\Delta t)$
  short-time weak Taylor expansion (Eq. (12)), explicit fundamental solution of the
  frozen-coefficient PDE with $O(\Delta t^{3/2})$ short-time expansion against $C^3$ test functions
  (Eq. (13)), local Gaussian score and discrete backward drift, and the viscous axisymmetric
  discrete Lagrangian step (Remark 2).
- **Backward discrete flows, DDPM marginals, score matching & error metrics (Section 2.5, Remark 3 & Section 3)**:
  Single-step backward Euler inversion, closed-form DDPM marginal law
  $\mathcal{N}(\sqrt{\bar{\alpha}_t}\,x_0, (1 - \bar{\alpha}_t)I_d)$, Pythagorean decomposition and
  global optimality of the empirical conditional-average predictor $v^\ast$ and population $L^2$
  conditional expectation, Burgers and 2D hyperbolic characteristic flows, and nonnegativity,
  zero-error, terminal-value bound, and scale-invariance properties of the normalized relative MAE
  (Eq. (14)).
  Neural-network architecture descriptions and numerical training plots in Sections 3.2–3.5 are
  empirical experiments in the source paper rather than formal theorems.

## Section-to-Module Mapping

| Paper Section (`arXiv:2602.01071v1`) | Lean Module | Key Formalized Contents |
| :--- | :--- | :--- |
| Section 2.1 (Eqs. (1)–(2), unnumbered cylindrical divergence-free and effective drift/reaction/forcing displays) | `Papers.arxiv_2602_01071.VorticityFokkerPlanck` | `IsCylindricalDivFreeAt`, `isCylindricalDivFreeAt_iff_pointwiseDiv_axisymmetricVecField`, `IsAxisymmetricVorticityEqAt`, `IsFokkerPlanckReactionAt`, `effectiveDriftR`, `effectiveDriftZ`, `effectiveReaction`, `effectiveReactionVel`, `effectiveForcing`, `axisymmetricVorticityEq_iff_fokkerPlanckReaction`, `isCylindricalDivFreeAt_burgers`, `isAxisymmetricVorticityEqAt_burgersVorticityExact`, `exists_counterexample_paperRawReaction` |
| Section 2.2 (Eqs. (3)–(9), Remark 1) | `Papers.arxiv_2602_01071.TimeReversalPDE` | `pointwiseDiv_gradient`, `pointwiseDiv_smul_field`, `timeReverse`, `isForwardFokkerPlanckAt_iff_isTimeReversedFokkerPlanckAt_neg`, `isForwardFokkerPlanckAt_iff_isTimeReversedFokkerPlanckAt`, `scoreDrift`, `divergence_absorption_identity`, `isTimeReversedFokkerPlanckAt_iff_isBackwardTransportPDEAt`, `lagrangianPullback_hasDerivAt`, `deterministicLagrangian_hasDerivAt`, `exists_counterexample_remark1_laplacianOrder`, `exists_counterexample_timeReversal_sourceSign`, `dampedGaussian_witness`, `stationaryGaussian_witness` |
| Section 2.3 (unnumbered heat kernel, score & discrete Lagrangian flow displays) | `Papers.arxiv_2602_01071.HeatKernelFlow` | `scaledHeatKernel`, `scaledHeatKernel_eq`, `scaledHeatKernel_pos`, `integral_scaledHeatKernel`, `hasDerivAt_scaledHeatKernel_heatEq`, `discreteHeatTransition`, `hasLaw_discreteHeatTransition_of_nonneg`, `pdf_discreteHeatTransition`, `discreteBackwardVelocity`, `gradient_log_scaledHeatKernel`, `discreteBackwardVelocity_eq_score`, `discreteBackwardVelocity_eq_noise`, `pointwiseDiv_discreteBackwardVelocity`, `tendsto_pointwiseDiv_discreteBackwardVelocity_atBot` |
| Section 2.4 (Eqs. (10)–(13), unnumbered frozen-coefficient PDE, discrete update, and local Gaussian score displays, Remark 2) | `Papers.arxiv_2602_01071.FokkerPlanckWeakExpansion` | `fpGenerator`, `fpSpatialOp`, `integral_fpSpatialOp_mul_eq_integral_mul_fpGenerator`, `weakPairing_shortTime_isLittleO`, `fokkerPlanck_weakExpansion`, `frozenFokkerPlanckKernel`, `frozenFokkerPlanckKernel_solves_pde`, `integral_frozenKernel_eq_gaussianReal`, `integral_frozenKernel_shortTime_isBigO`, `integral_frozenKernel_shortTime_isBigO_of_hasCompactSupport`, `localGaussianDensity`, `deriv_log_localGaussianDensity`, `discreteBackwardDrift1D_eq_score`, `discreteBackwardDrift1D_eq_noise`, `axisymmetricDiscreteStep`, `tendsto_axisymmetricDiscreteStep_deriv`, `exists_counterexample_remark2_axiDiscreteStep`, `witness_weakExpansion_bump` |
| Section 2.5, Remark 3 & Section 3 (unnumbered backward flow, DDPM marginal, score matching, and hyperbolic characteristic displays; Eq. (14) relative MAE) | `Papers.arxiv_2602_01071.BackwardFlowAndMetrics` | `backwardEulerStep`, `backwardStep_eq_prev`, `ddpmAlpha`, `ddpmAlphaBar`, `ddpmChain`, `ddpmChain_unroll`, `ddpm_variance_telescope`, `hasLaw_ddpmChain`, `hasLaw_ddpmChain_eq_single_noise`, `empiricalScoreLoss`, `empiricalOptimalScore`, `empiricalScoreLoss_pythagorean`, `empiricalScoreLoss_minimizer`, `empiricalScoreLoss_eq_zero_of_injective`, `populationScoreLoss_orthogonal`, `populationScoreLoss_minimizer`, `timeGridStep`, `timeGridPoint`, `burgersCharR`, `burgersCharZ`, `hyperbolic2DCharR`, `hyperbolic2DCharZ`, `exists_counterexample_sec34_2DStep`, `relativeMAE`, `relativeMAE_nonneg`, `relativeMAE_eq_zero_of_eq`, `relativeMAE_terminal_le_one`, `relativeMAE_smul_invariant`, `witness_ddpm_and_empiricalScoreLoss` |
| Top-level paper export | `Papers.arxiv_2602_01071` | Re-exports all five paper modules |

## Formalization Notes

Four minor formula and sign discrepancies in `main.tex` (`arXiv:2602.01071v1`) have machine-checked counterexamples under all standing assumptions of the paper together with sharp repaired formulations proved in Lean:

1. **Reaction coefficient $S$ in terms of effective drift $(B_r, B_z)$** (Section 2.1, Eqs. (1)–(2) and unnumbered effective drift/reaction/forcing display, `arXiv:2602.01071v1`):
   - When rewriting the axisymmetric $z$-vorticity equation into 2D Fokker–Planck form with $B_r = U_r - \nu/r$ and $B_z = U_z$, the source display writes $S = \partial_r B_r + 2\,\partial_z B_z + \nu/r^2$. Because $\partial_r B_r = \partial_r U_r + \nu/r^2$ off the axis ($r \ne 0$), adding $+\nu/r^2$ to $\partial_r B_r$ counts the curvature term $\nu/r^2$ twice.
   - `Papers.arxiv_2602_01071.exists_counterexample_paperRawReaction` (`VorticityFokkerPlanck.lean`) exhibits the failure of `paperRawReaction` on the exact Burgers solution $(U_r, U_z) = (-r, 2z)$ ($a = 1, \nu = 1$, $\omega_z = e^{2t}$, $\omega_r = 0$) at $(t, r, z) = (0, 1, 0)$.
   - `Papers.arxiv_2602_01071.effectiveReaction` ($S = \partial_r B_r + 2\,\partial_z B_z$) agrees with `effectiveReactionVel` ($\partial_r U_r + 2\,\partial_z U_z + \nu/r^2$) for all $r \ne 0$ (`effectiveReaction_eq_effectiveReactionVel`), establishing the exact pointwise equivalence `axisymmetricVorticityEq_iff_fokkerPlanckReaction`.

2. **Source-term sign under time reversal and pre-composition Laplacian order** (Section 2.2, Eqs. (3)–(5) and Remark 1, `arXiv:2602.01071v1`):
   - Differentiating $\rho^*(\tau, x) := \rho(T - \tau, x)$ negates the entire right-hand side of Eq. (3), producing $-S(x)\rho^*(\tau, x)$ rather than $+S(x)\rho^*(\tau, x)$ in Eqs. (4)–(5); both agree whenever $S(x) = 0$. `Papers.arxiv_2602_01071.exists_counterexample_timeReversal_sourceSign` (`TimeReversalPDE.lean`) verifies the mismatch on $\rho(t, x) = e^t$, $f = 0$, $S = 1$, $\sigma = 1$, $T = 2$, $\tau = 1$, while `isForwardFokkerPlanckAt_iff_isTimeReversedFokkerPlanckAt_neg` (general $-S$) and `isForwardFokkerPlanckAt_iff_isTimeReversedFokkerPlanckAt` ($S = 0$) prove the sharp equivalences.
   - In Remark 1 (unnumbered display), the formal expression $\partial_\tau(\rho^* \circ \Phi) = \bigl(-\frac{\sigma^2}{2}\Delta + \nabla\cdot f + S\bigr)(\rho^* \circ \Phi)$ along $\partial_\tau \Phi = -f \circ \Phi$ requires $\Delta$ to act on $\rho^*(\tau, \cdot)$ before composition with $\Phi$, not on $z \mapsto \rho^*(\tau, \Phi(\tau, z))$. `Papers.arxiv_2602_01071.exists_counterexample_remark1_laplacianOrder` verifies $\Delta(z \mapsto \rho^*(1, \Phi(1, z)))(0) = 2 e^2 \ne 2 = (\Delta \rho^*(1))(\Phi(1, 0))$ on the 2D Burgers flow, and `deterministicLagrangian_hasDerivAt` proves the exact pullback identity.

3. **Additive base coordinates in the viscous axisymmetric discrete update** (Section 2.4, Remark 2, unnumbered boxed discrete update, `arXiv:2602.01071v1`):
   - Remark 2 writes $(R_{k+1}, Z_{k+1})$ as the Euler–Maruyama increment without the base state $(R_k, Z_k)$ on the right-hand side, which converges to $(0, 0)$ instead of $(R_k, Z_k)$ as $\Delta t \to 0^+$.
   - `Papers.arxiv_2602_01071.exists_counterexample_remark2_axiDiscreteStep` (`FokkerPlanckWeakExpansion.lean`) verifies this on the Burgers vortex $(U_r, U_z) = (-r, 2z)$ with $\nu = 1$, $R_k = e^4$, $Z_k = 1$, and zero noise, while `axisymmetricDiscreteStep` includes $(R_k, Z_k)$ and `tendsto_axisymmetricDiscreteStep_deriv` proves state consistency and convergence of the difference quotient.

4. **Additive base coordinates in the two-dimensional hyperbolic discrete update** (Section 3.4, unnumbered boxed 2D discrete update, `arXiv:2602.01071v1`):
   - The boxed 2D recurrence for $(-2aR, 2aZ)$ likewise omits the additive base coordinates $(R_k, Z_k)$ on the right-hand side.
   - `Papers.arxiv_2602_01071.exists_counterexample_sec34_2DStep` (`BackwardFlowAndMetrics.lean`) proves collapse to $0 \ne e^{2aT} s$ as $\Delta t \to 0^+$ under deterministic noise, while `hyperbolic2DDiscreteStep` and `tendsto_hyperbolic2DDiscreteStep_deriv` formalize the corrected Euler–Maruyama step matching the characteristic ODEs `hyperbolic2DCharR` and `hyperbolic2DCharZ`.
