# Approximate Relative Entropy Constraints for Nonlinear Covariance Steering Under Distribution Ambiguity (`arXiv:2607.16914v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Trevor N. Wolf and Jay W. McMahon's paper *Approximate Relative Entropy Constraints for Nonlinear Covariance Steering Under Distribution Ambiguity* (`arXiv:2607.16914v1`), verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) and zero `sorry`s.

## Formalization Notes

The notes below record statement discrepancies found while formalizing the compiled text of Trevor N. Wolf and Jay W. McMahon, *Approximate Relative Entropy Constraints for Nonlinear Covariance Steering Under Distribution Ambiguity* (`methods.tex`, `arXiv:2607.16914v1`). Every item below has a compiling counterexample on genuine mathematical carriers in [`ErrataWitnesses.lean`](Papers/arxiv_2607_16914/ErrataWitnesses.lean) and a sharp amended formulation in the corresponding formalization module.

### 1. Diffusion density in the general Fokker–Planck equation (`methods.tex`, Section 3.2, line 266, `arXiv:2607.16914v1`)

- **Note**: In the general Fokker–Planck equation for an evolving probability density $q_t$, line 266 prints
  $$\frac{\partial q_t}{\partial t} = -\nabla_{\boldsymbol{x}_t}\cdot(q_t \boldsymbol{\phi}_t) + \frac{1}{2}\nabla_{\boldsymbol{x}_t}\cdot(D \nabla_{\boldsymbol{x}_t}\pi_t),$$
  substituting the true density $\pi_t$ in place of $q_t$ inside the diffusion term (and writing the drift $\boldsymbol{\phi}_t$ rather than the respective drift of $q_t$). When $q_t \neq \pi_t$, replacing $\nabla_{\boldsymbol{x}_t} q_t$ by $\nabla_{\boldsymbol{x}_t} \pi_t$ violates conservation of probability and fails to reproduce stationary solutions of the diffusion process.
- **Counterexample**: `erratum_fokkerPlanck_wrong_density_counterexample` (`ErrataWitnesses.lean`) exhibits the 1D Ornstein–Uhlenbeck process $\phi(x) = -\frac{1}{2}x$, $D = I_1$ with stationary density $q = \mathcal{N}(0, 1)$ and $\pi = \mathcal{N}(0, 2)$: the true Fokker–Planck operator `fokkerPlanckOperator 1 (fun x ↦ -(1 / 2 : ℝ) • x) q` vanishes at $x = 0$, whereas replacing $\nabla q$ with $\nabla \pi$ evaluates to $\frac{1}{2}(2\pi)^{-1/2} - \frac{1}{8}\pi^{-1/2} \neq 0$.
- **Formalization**: `fokkerPlanckOperator` (`EntropyRate.lean`) uses the evolving density $p$ and its own drift field in both the advection and diffusion terms: $-\nabla\cdot(p\,\mathrm{drift}) + \frac{1}{2}\nabla\cdot(D\nabla p)$.

### 2. Missing density factor $\pi_t$ and logarithm in the relative-entropy dissipation display (`methods.tex`, Section 3.2, lines 283–293, `arXiv:2607.16914v1`)

- **Note**: In the unnumbered relative-entropy time-derivative identity preceding the Young's inequality step, the second integral omits the density weight $\pi_t$ and writes $\nabla_{\boldsymbol{x}_t}\hat{\pi}_t$ instead of $\nabla_{\boldsymbol{x}_t}\ln\hat{\pi}_t$:
  $$-\frac{1}{2}\int_{\mathcal{X}} \left\|D^{1/2}\left(\nabla_{\boldsymbol{x}_t}\ln\pi_t - \nabla_{\boldsymbol{x}_t}\hat{\pi}_t\right)\right\|_2^2 d\boldsymbol{x}_t.$$
  Without the factor $\pi_t$ and the logarithm on $\hat{\pi}_t$, the integral does not vanish even when $\pi_t = \hat{\pi}_t$ (where $\frac{d}{dt}\mathcal{R}(\pi_t\|\hat{\pi}_t) = 0$) and cannot cancel the $\pi_t$-weighted score term in Young's inequality.
- **Counterexample**: `erratum_kl_dissipation_missing_density_and_log_counterexample` (`ErrataWitnesses.lean`) takes $p = q = \mathcal{N}(0, 1)$ in 1D at $x = 1$: the true score difference $\nabla\ln p(1) - \nabla\ln q(1) = 0$, whereas $\nabla\ln p(1) - \nabla q(1) = -1 + (2\pi)^{-1/2}e^{-1/2} \neq 0$.
- **Formalization**: `fokkerPlanck_kl_dissipation_eq` (`EntropyRate.lean`) formalizes the exact $\pi_t$-weighted Fisher-information dissipation term
  $$-\frac{1}{2}\int_{\mathbb{R}^n} p_t(x)\,\left\langle \nabla\ln p_t(x) - \nabla\ln q_t(x),\, D(\nabla\ln p_t(x) - \nabla\ln q_t(x))\right\rangle dx,$$
  which combines directly with Young's inequality in `fokkerPlanck_kl_rate_le`.

### 3. Left-hand inverse factor in the discrete-time FOH closed-loop dynamics (`methods.tex`, Section 3.3.1, line 398, `arXiv:2607.16914v1`)

- **Note**: Line 398 writes the discrete-time First-Order Hold (FOH) closed-loop state update as
  $$\tilde{\boldsymbol{x}}_{k+1} = \left(I - B_k^{-} K_{k+1}\right)^{-1}\left[(A_k + B_k^{-} K_k)\tilde{\boldsymbol{x}}_k + \boldsymbol{w}_k\right],$$
  multiplying $K_{k+1}$ by $B_k^{-}$ instead of $B_k^{+}$. In FOH control interpolation, $\tilde{\boldsymbol{u}}_{k+1} = K_{k+1}\tilde{\boldsymbol{x}}_{k+1}$ is weighted by $\frac{\tau - t_k}{t_{k+1}-t_k}$, whose integral produces $B_k^{+}$; accordingly, the discrete covariance evolution equation `eqn:const_1` (lines 411–413) contains $+ U_{k+1}^\top B_k^{+\top} + B_k^+ U_{k+1} - B_k^+ Y_{k+1} B_k^{+\top}$ with $B_k^{+}$.
- **Counterexample**: `erratum_foh_bminus_vs_bplus_counterexample` (`ErrataWitnesses.lean`) evaluates the 2-state, 1-input double integrator on $[0, 6]$ with $K_1 = \begin{bmatrix}0 & -1/3\end{bmatrix}$: both $I - B_0^- K_1$ and $I - B_0^+ K_1$ are invertible, yet $(I - B_0^- K_1)^{-1} \neq (I - B_0^+ K_1)^{-1}$.
- **Formalization**: `foh_feedback_relation` and `foh_feedback_discrete_dynamics` (`CovarianceSteering.lean`) prove the exact discrete update $\tilde{\boldsymbol{x}}_{k+1} = (I - B_k^+ K_{k+1})^{-1}[(A_k + B_k^- K_k)\tilde{\boldsymbol{x}}_k + \boldsymbol{w}_k]$ from variation of constants.

### 4. Factor of $2$ in the third trace term of $\overline{\partial \psi_k / \partial \lambda_k}$ (`methods.tex`, Section 3.3.3, lines 587–589, `arXiv:2607.16914v1`)

- **Note**: Following `eqn:const_5`, the partial derivative of $\psi_k(\bar{P}_k, \bar{\mathcal{R}}_k^{\mathrm{ub}}, \lambda_k) = \lambda_k \operatorname{tr}[(I - 2\lambda_k \bar{P}_k)^{-1}\bar{P}_k] + \frac{1}{2}\operatorname{logdet}(I - 2\lambda_k \bar{P}_k) - \bar{\mathcal{R}}_k^{\mathrm{ub}}$ with respect to $\lambda_k$ at $\bar{\lambda}_k$ is printed as
  $$\overline{\frac{\partial \psi_k}{\partial \lambda_k}} = \operatorname{tr}\!\left[(I - 2\bar{\lambda}_k\bar{P}_k)^{-1}\bar{P}_k\right] + 2\lambda_k \operatorname{tr}\!\left[(I - 2\bar{\lambda}_k\bar{P}_k)^{-2}\bar{P}_k^2\right] - \operatorname{tr}\!\left[(I - \bar{\lambda}_k\bar{P}_k)^{-1}\bar{P}_k\right],$$
  omitting the factor of $2$ inside $(I - 2\bar{\lambda}_k\bar{P}_k)^{-1}$ in the third term (and writing $2\lambda_k$ instead of $2\bar{\lambda}_k$ in the second term). Differentiating $\frac{1}{2}\operatorname{logdet}(I - 2\lambda_k \bar{P}_k)$ with respect to $\lambda_k$ yields $-\operatorname{tr}[(I - 2\bar{\lambda}_k\bar{P}_k)^{-1}\bar{P}_k]$, which cancels the first term identically.
- **Counterexample**: `erratum_mseStationarity_deriv_lam_counterexample` (`ErrataWitnesses.lean`) sets $n = 1$, $\bar{P}_k = I_1$, and $\bar{\lambda}_k = 1/4$: the true derivative `mseStationarityDerivLam Pbar lamBar` equals $2$, whereas the printed expression evaluates to $8/3 \neq 2$.
- **Formalization**: `mseStationarityDerivLam` and `hasDerivAt_mseStationarity_lam` (`Convexification.lean`) formalize the exact derivative $2\bar{\lambda}_k \operatorname{tr}[(I - 2\bar{\lambda}_k\bar{P}_k)^{-2}\bar{P}_k^2]$.

### 5. Initial-node stationarity $\psi_1 = 0$ at $\mathcal{R}_1^{\mathrm{ub}} = 0$ in Convex Subproblem #2 (`methods.tex`, Section 3.3.4, lines 636–645, `eqn:subproblem_form_2`, `arXiv:2607.16914v1`)

- **Note**: Convex Subproblem #2 (`eqn:subproblem_form_2`) enforces the linearized first-order optimality condition `eqn:const_5` ($\psi_k = 0$) for all $k = 1 : N$ alongside $\mathcal{R}_1^{\mathrm{ub}} = 0$. Whenever $n \ge 1$, $P_1 \succ 0$, and $\lambda_1 > 0$ satisfies $I - 2\lambda_1 P_1 \succ 0$, strict convexity of $x \mapsto -\ln(1 - 2\lambda_1 x)$ implies $\psi_1(P_1, 0, \lambda_1) = \lambda_1\operatorname{tr}[(I - 2\lambda_1 P_1)^{-1} P_1] + \frac{1}{2}\operatorname{logdet}(I - 2\lambda_1 P_1) > 0$. Consequently, no zero-slack fixed point with $\lambda_1 > 0$ can satisfy $\psi_1 = 0$ at the initial node $k = 1$ (`k = 0` in zero-based indexing).
- **Counterexample**: `erratum_subproblem2_initial_node_counterexample` (`ErrataWitnesses.lean`) and `subproblem2_initial_node_stationarity_pos` (`ConvexSubproblems.lean`) prove that `0 < mseStationarity (P 0) 0 (lam 0)` and `nu' 0 ≠ 0` hold at every fixed point of `IsFeasibleSubproblem2` with $n \ge 1$, $P_0 \succ 0$, $\lambda_0 > 0$, and $I - 2\lambda_0 P_0 \succ 0$.
- **Formalization**: At the zero-entropy initial node $k = 1$, the exact variational MSE bound is the limit $\lim_{\lambda_1 \to 0^+} \epsilon_1^{\mathrm{ub}} = \operatorname{tr}(P_1)$ (`gaussian_surrogate_mse_eq_trace` in `VariationalBounds.lean`), while `eqn:const_5` with $\lambda_k > 0$ and zero stationarity slack $\nu_k' = 0$ is enforced across all ambiguity-bearing nodes $k = 2 : N$ (`k.val ≠ 0`), as formalized in `subproblem2_fixedPoint_sound` (`ConvexSubproblems.lean`).

### 6. Strict vs. non-strict chance-constraint complement inequality (`methods.tex`, Section 3.1.1, lines 49–55, `arXiv:2607.16914v1`)

- **Note**: Lines 49–55 print the chance-constraint equivalence as
  $$\mathbb{P}_{\boldsymbol{x}_t \sim \pi_t}[\boldsymbol{x}_t \in \mathcal{S}_t] \geq 1 - \epsilon \quad \Longleftrightarrow \quad \mathbb{P}_{\boldsymbol{x}_t \sim \pi_t}[\boldsymbol{x}_t \notin \mathcal{S}_t] < \epsilon,$$
  writing strict inequality $<$ on the right-hand side instead of $\leq$. When $\mathbb{P}[\boldsymbol{x}_t \in \mathcal{S}_t] = 1 - \epsilon$, the left-hand side holds while the right-hand side fails.
- **Counterexample**: `erratum_chanceConstraint_strict_ineq_counterexample` (`ErrataWitnesses.lean`) takes $\pi = \mathcal{N}(0, 1)$ on $\mathbb{R}$, $\mathcal{S} = (-\infty, 0]$, and $\epsilon = 1/2$: $\pi(\mathcal{S}) = 1/2 \geq 1 - \epsilon$, yet $\pi(\mathcal{S}^c) = 1/2 \nless 1/2$.
- **Formalization**: `chanceConstraint_compl_le_iff` (`VariationalBounds.lean`) formalizes the exact equivalence $\mathbb{P}[\boldsymbol{x}_t \notin \mathcal{S}_t] \leq \epsilon \iff 1 - \epsilon \leq \mathbb{P}[\boldsymbol{x}_t \in \mathcal{S}_t]$.

## Source & Attribution

- **Title**: *Approximate Relative Entropy Constraints for Nonlinear Covariance Steering Under Distribution Ambiguity*
- **Author(s)**: Trevor N. Wolf, Jay W. McMahon
- **Copyright**: Copyright © 2026 Trevor N. Wolf, Jay W. McMahon (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2607.16914 (`arXiv:2607.16914v1`); arXiv cs.RO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Axioms**: Verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s.
- **Compiled TeX scope**: Formalizes the mathematical definitions, equations, analytical derivations, optimization subproblems, and dynamical models across all compiled sections (`main.tex`, `introduction.tex`, `problem_formulation.tex`, `methods.tex`, `results.tex`, `conclusions.tex`, stopping at `\end{document}`). Numerical trajectory plots and Monte Carlo scatter figures (`Figures/*.pdf`) are excluded, while the underlying CRTBP equations of motion, Earth–Moon NRHO transfer parameters (Tables 1–2), discrete FOH interpolation, and empirical Monte Carlo MSE estimator are formalized directly.
- **Statement discrepancies & adjusted formulations**: Six typographical or boundary discrepancies in `methods.tex` (Sections 3.1.1, 3.2, 3.3.1, 3.3.3, and 3.3.4) have compiling counterexamples on genuine carriers in [`ErrataWitnesses.lean`](Papers/arxiv_2607_16914/ErrataWitnesses.lean) and sharp amended formulations documented in `## Formalization Notes`.

## Section-to-Module Mapping

| Source Section | Module | Summary of Formalized Content |
|:--- |:--- |:--- |
| Umbrella export | [`Papers.arxiv_2607_16914`](Papers/arxiv_2607_16914/) | Re-exports all seven formalization modules |
| Section 2 (`problem_formulation.tex`, Eqs. 2–3) | [`CRTBPAndTestCases.lean`](Papers/arxiv_2607_16914/CRTBPAndTestCases.lean) | Affine linearized reference drift `affineLinearizedDrift`, offset `affineLinearizedOffset`, zero/first-order matching, and Gaussian invariance under affine pushforwards |
| Section 3.1 (`methods.tex`, lines 6–193) | [`VariationalBounds.lean`](Papers/arxiv_2607_16914/VariationalBounds.lean) | Donsker–Varadhan variational formula (`eqn:DV_formula`), general risk-sensitive bound (`eqn:general_upper_bound`), chance-constraint and Gaussian half-space upper bounds (`eqn:upper_bound_risk`), unique minimizer and zero-entropy limit (`eqn:gaussian_risk`), variational MSE upper bound (`eqn:MSE_general_ub`, `eqn:MSE_upper_bound`), unique minimizer and zero-entropy trace limit, and closed-form multivariate Gaussian KL divergence |
| Section 3.2 (`methods.tex`, lines 198–372) | [`EntropyRate.lean`](Papers/arxiv_2607_16914/EntropyRate.lean) | Euclidean integration by parts on `EuclideanSpace ℝ (Fin n)`, Fokker–Planck relative entropy dissipation identity, Young's inequality rate bound (`eqn:entropy_rate_ub`), monotone cumulative bound, Magnus (1978) fourth-moment formula, and closed-form second-order Gaussian rate bound (`eqn:final_upper_bound`) |
| Section 3.3.1 (`methods.tex`, lines 379–486) | [`CovarianceSteering.lean`](Papers/arxiv_2607_16914/CovarianceSteering.lean) | First-Order Hold (FOH) discretization matrices `(A_k, B_k^-, B_k^+, D_k)`, variation-of-constants integration, discrete covariance evolution (`eqn:const_1`), Schur complement LMI (`eqn:const_2`), and standard covariance steering SDP |
| Sections 3.3.2–3.3.3 (`methods.tex`, lines 487–603) | [`Convexification.lean`](Papers/arxiv_2607_16914/Convexification.lean) | Fréchet derivative, convexity, and Euler linearization of the Gaussian entropy rate bound (`eqn:const_3`), partial derivatives and linearization of the variational MSE bound (`eqn:const_4`), strict convexity and first-order optimality condition `\psi_k = 0` (`eqn:FON_cond`), and exact linearization of `\psi_k` (`eqn:const_5`) |
| Section 3.3.4 (`methods.tex`, lines 604–658) | [`ConvexSubproblems.lean`](Papers/arxiv_2607_16914/ConvexSubproblems.lean) | Convex Subproblem #1 (`eqn:subproblem_form_1`) and Convex Subproblem #2 (`eqn:subproblem_form_2`), convexity of feasible sets and penalized objectives, zero-slack fixed-point soundness theorems, and a joint double-integrator witness |
| Section 4 (`results.tex`, lines 1–190) | [`CRTBPAndTestCases.lean`](Papers/arxiv_2607_16914/CRTBPAndTestCases.lean) | CRTBP equations of motion, Jacobi constant conservation, `C²` regularity and coordinate Hessian symmetry away from the primaries, Earth–Moon NRHO transfer parameters (Tables 1–2) with a 6-state, 3-input CRTBP covariance-steering instantiation, and empirical Monte Carlo MSE unbiasedness and Chebyshev concentration |
| Section 3 formalization notes | [`ErrataWitnesses.lean`](Papers/arxiv_2607_16914/ErrataWitnesses.lean) | Compiling counterexamples on genuine carriers for the six compiled-source discrepancies in `methods.tex` |

## Key Formalized Results

- **Variational relative-entropy bounds**: `donskerVaradhan_upper_bound`, `donskerVaradhan_eq_iSup`, `gaussian_halfspace_risk_upper_bound`, `existsUnique_riskUpperBound_minimizer`, `tendsto_riskUpperBound_minimizer`, `gaussian_mse_upper_bound`, `existsUnique_mseUpperBound_minimizer`, `tendsto_mseUpperBound_minimizer`, `gaussian_surrogate_mse_eq_trace`, `klDiv_multivariateGaussian`.
- **Fokker–Planck entropy rate & Magnus fourth moment**: `integral_divergence_eq_zero`, `fokkerPlanck_kl_dissipation_eq`, `fokkerPlanck_kl_rate_le`, `integral_quadForm_sq_multivariateGaussian_isHermitian`, `klRateSurrogate_secondOrder_eq`, `klRateGaussianClosedForm_nonneg`.
- **FOH covariance steering & SCvx subproblems**: `foh_variation_of_constants`, `foh_feedback_discrete_dynamics`, `foh_covariance_evolution_algebraic`, `foh_covariance_evolution_probabilistic`, `posSemidef_schurLMI_iff`, `convex_isFeasibleStandardCS`, `hasFDerivAt_klRateGaussianClosedForm`, `strictConvexOn_mseUpperBound`, `isMinOn_mseUpperBound_of_mseStationarity_eq_zero`, `subproblem1_fixedPoint_sound`, `subproblem2_node_sound`, `subproblem2_fixedPoint_sound`.
- **CRTBP NRHO dynamics & Monte Carlo MSE**: `hasDerivAt_crtbpJacobiConstant_eq_zero`, `contDiffAt_crtbpDrift`, `isHermitian_coordHessianMatrix_crtbpDrift`, `exists_crtbp_nrho_cs_instance`, `integral_empiricalMSE_eq`, `prob_abs_empiricalMSE_sub_ge_le`.
