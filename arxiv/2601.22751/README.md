# Discovering Scaling Exponents with Physics-Informed Müntz-Szász Networks (`arXiv:2601.22751v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical theory, PDE/wedge singularity analysis, and stability
guarantees of Gnankan Landry Regis N'guessan and Bum Jun Kim, *Discovering Scaling Exponents with
Physics-Informed Müntz-Szász Networks* (`arXiv:2601.22751v1`), verified under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

The notes below record mathematical statement discrepancies encountered while formalizing
Gnankan Landry Regis N'guessan and Bum Jun Kim,
*Discovering Scaling Exponents with Physics-Informed Müntz-Szász Networks* (`arXiv:2601.22751v1`).

### 1. Stochastic Noise Hypothesis and Multi-Exponent Curvature Order in Theorem 4.5 and Appendix D

- **Source location**: `msn_pinn_arxiv.tex`, Theorem 4.5 (lines 575–586), Remark 4.6
  (lines 589–592), and Appendix D (lines 880–931), in `arXiv:2601.22751v1`.
- **Note**:
  1. *Stochastic vs. deterministic bounded noise*: Theorem 4.5 writes the observation model solely
     as deterministic bounded perturbations $y_i = f(x_i) + \epsilon_i$ with $|\epsilon_i| \le \sigma$
     and claims the $N^{-1/2}$-decaying error rate
     $\min_\pi \max_k |\hat{\mu}_k - \alpha_{\pi(k)}| = \mathcal{O}\bigl(\frac{\sigma}{c_{\min} \Delta^2 \sqrt{N}}\bigr)$,
     whereas Remark 4.6 (line 591) and the proof in Appendix D (line 926) derive
     $\|g\| = \mathcal{O}(\sigma / \sqrt{N})$ via stochastic concentration of zero-mean independent
     noise. Under worst-case deterministic noise satisfying $|\epsilon_i| \le \sigma$, a small
     exponent shift $\tilde{\alpha}_1 = \alpha_1 + \delta$ ($\delta \asymp \sigma$) produces
     observations $y_i = u_{\tilde{\alpha}, c^*}(x_i)$ whose pointwise deviation from
     $u_{\alpha, c^*}(x_i)$ stays bounded by $\sigma$ uniformly in $N$, yielding zero empirical loss
     at $\tilde{\alpha}$ and a constant $\Omega(\sigma)$ recovery error that does not decay as
     $N \to \infty$.
  2. *Multi-exponent ($K^* \ge 3$) Gram curvature exponent*: In Appendix D (lines 909 and 926), the
     Gauss-Newton exponent Hessian $H_{\mu\mu} = 2 D \widetilde{G} D$ is stated to satisfy
     $\lambda_{\min}(H_{\mu\mu}) \ge C c_{\min}^2 \Delta^2$ (and $\|\widetilde{G}^{-1}\| \le (C \Delta^2)^{-1}$)
     for general $K^*$ in terms of pairwise separation $\Delta = \min_{j \neq k} |\alpha_j - \alpha_k|$.
     While $\lambda_{\min}(H_{\mu\mu}) \asymp c_{\min}^2 \Delta^2$ holds for $K^* = 2$
     (`two_exponent_logPowerGram_lower_bound`, `posDef_gaussNewtonExponentHessian_two`), for
     $K^* = 3$ equally spaced exponents $(\alpha_0 - \Delta, \alpha_0, \alpha_0 + \Delta)$ the
     second-difference test vector $v = (1, -2, 1)^\top$ annihilates both zeroth- and first-order
     Taylor terms of $x_i^{\alpha_k} \log x_i$, so $\sum_k v_k \phi_k(x_i) = \mathcal{O}(\Delta^2)$
     pointwise on any compact subinterval of $(0, 1]$ and therefore
     $v^\top H_{\mu\mu} v = \mathcal{O}(\Delta^4)$ rather than $\Omega(\Delta^2)$ as $\Delta \to 0^+$
     (and more generally $\mathcal{O}(\Delta^{2(K^* - 1)})$ by confluent Vandermonde conditioning).
  3. *Fixed-coefficient scoping vs. dropping $H_{\mu c}$ in joint $(\mu, c)$ minimization*:
     Theorem 4.5 states empirical minimization $\hat{\mathcal{L}}(\boldsymbol{\mu}, \mathbf{c})$ jointly over
     $(\boldsymbol{\mu}, \mathbf{c})$, and Appendix D (line 898) writes the block Hessian
     $H = \begin{pmatrix} H_{\mu\mu} & H_{\mu c} \\ H_{c\mu} & H_{cc} \end{pmatrix}$ before
     inverting only $H_{\mu\mu}$ at line 915 as if $\hat{\mathbf{c}} = \mathbf{c}^*$ were fixed. Two distinct
     obstructions prevent passing from $H_{\mu\mu}$ curvature to joint $(\hat{\mu}, \hat{c})$
     stability without strengthening both the sampling geometry and the $\Delta$-order:
     - Under two-interval well-spread sampling (`IsTwoIntervalWellSpread`), grids supported on two
       distinct nodes (such as $\{1/4, 3/4\}$) are well-spread with $\rho = 1/2$, yet solving for
       $\hat{\mathbf{c}}$ leaves two equations in four parameters $(\hat{\boldsymbol{\mu}}, \hat{\mathbf{c}})$: for every
       neighborhood radius $r_0 > 0$, perturbed exponents inside the $r_0$-ball admit exact
       coefficients $\hat{\mathbf{c}}$ achieving zero empirical loss even at zero noise ($\sigma = 0$).
     - Even on grids with $N \ge 4$ well-spread distinct nodes where $H$ and $H_{cc}$ are strictly
       nonsingular, eliminating $\delta c$ gives the Schur complement
       $S_{\mu\mu} = H_{\mu\mu} - H_{\mu c} H_{cc}^{-1} H_{c\mu}$. For $K^* = 2$ exponents
       $(1, 1 + \Delta)$ and $c^* = (1, 1)$, coupling $v = (1/2, 1/2)$ with
       $w = (1/\Delta, -1/\Delta)$ cancels both the zeroth- and first-order terms in $\Delta$,
       giving $(v, w)^\top H (v, w) = \mathcal{O}(\Delta^4)$ and therefore
       $v^\top S_{\mu\mu} v \le (v, w)^\top H (v, w) = \mathcal{O}(\Delta^4)$ rather than
       $\Omega(\Delta^2)$.
  4. *Local vs. global empirical-loss minimization*: Because the empirical MSE is nonconvex in
     $\mu$, M-estimation curvature bounds apply to estimators within the local quadratic basin around
     $(\alpha, c^*)$ (as noted in Section 4, line 519, and Appendix D, line 890).
- **Counterexamples in Lean**:
  `Papers.arxiv_2601_22751` in `Papers/arxiv_2601_22751/StabilitySharpness.lean` formalizes four
  genuine-carrier counterexamples under all standing hypotheses ($\Delta > 0$, $c_{\min} > 0$,
  well-spread positive nodes in $(0, 1]$):
  - Deterministic bounded noise $|\epsilon_i| \le \sigma$ on arbitrarily large two-interval
    well-spread grids in $[1/4, 3/4]$ with $K^* = 2$, $\Delta = 1$, $c_{\min} = 1$, where
    $(\tilde{\alpha}, c^*)$ is the unique global empirical-loss minimizer up to permutation and its
    permutation-invariant error equals a positive constant multiple of $\sigma$ independent of $N$.
  - Three equally spaced positive exponents ($K^* = 3$) with separation $\Delta \in (0, 1/2]$ and
    $c_{\min} = 1$ on arbitrary positive grids in $[a, b] \subset (0, 1)$, proving
    $v^\top H_{\mu\mu} v \le M \Delta^4$ for $v = (1, -2, 1)$ and giving a counterexample to any uniform
    $C c_{\min}^2 \Delta^2 \|v\|_2^2$ lower bound as $\Delta \to 0^+$.
  - Underdetermined joint $(\hat{\mu}, \hat{c})$ minimization on two-node two-interval well-spread
    grids (`twoNodeWellSpreadGrid = ![1/4, 3/4]`, $\sigma = 0$), showing that every $r_0$-ball
    around $\alpha$ contains a zero-loss minimizer $(\hat{\mu}, \hat{c})$ with positive
    `permMaxExponentError`.
  - $K^* = 2$ full block Hessian (`gaussNewtonJointHessian`) and Schur-complement
    (`gaussNewtonSchurComplement`) $\mathcal{O}(\Delta^4)$ scaling for $\alpha = (1, 1 + \Delta)$
    and $c^* = (1, 1)$, giving a counterexample to any uniform $\Omega(c_{\min}^2 \Delta^2)$ lower bound on
    $S_{\mu\mu}$ over `IsTwoIntervalWellSpread` grids.
- **Amended statements in Lean**:
  `Papers/arxiv_2601_22751/StabilityBounds.lean` and `Papers/arxiv_2601_22751/StabilityJoint.lean`
  prove:
  - High-probability $\mathcal{O}(\sigma / \sqrt{N})$ concentration of `empiricalExponentScore` and
    `empiricalCoeffScore` for independent zero-mean bounded random noise via sub-Gaussian MGF
    bounds;
  - General-$K$ linearized Gauss-Newton, fixed-$c^*$ deterministic and high-probability local
    nonlinear empirical-loss stability bounds (`nonlinear_empirical_stability_of_curv`,
    `stability_and_separation_of_curv`), and joint-$(\hat{\mu}, \hat{c})$ deterministic and
    high-probability local nonlinear stability bounds (`joint_nonlinear_empirical_stability_of_curv`,
    `joint_stability_and_separation_of_curv`) in terms of the actual Gram curvature constant; and
  - The specialized $K^* = 2$ fixed-$c^*$ high-probability nonlinear local-minimizer bound achieving
    the exact $\mathcal{O}\bigl(\frac{\sigma}{c_{\min} \Delta^2 \sqrt{N}}\bigr)$ rate with a uniform
    constant $C > 0$ on two-interval well-spread sampling grids.

### 2. Lower-Bound Floor in the Müntz-Szász Sequence Corollary of Theorem 4.1

- **Source location**: `msn_pinn_arxiv.tex`, Section 4.1, Theorem 4.1 and following Müntz-Szász
  remark (lines 524–531), in `arXiv:2601.22751v1`.
- **Note**:
  Theorem 4.1 itself is formalized verbatim by `universal_approximation_continuousMap` in
  `Papers/arxiv_2601_22751/Approximation.lean`. The prose sentence immediately following Theorem 4.1
  states the Müntz-Szász density criterion in terms of $\sum_{n=1}^\infty \lambda_n^{-1} = \infty$
  for a sequence of positive exponents that grows sufficiently slowly. For arbitrary non-monotone
  positive sequences without a uniform lower bound $\delta > 0$, divergence of
  $\sum \lambda_n^{-1}$ does not suffice for uniform completeness in $C([0, 1], \mathbb{R})$: for
  instance, $\lambda_n = 2^{-(n+1)}$ satisfies $\lambda_n > 0$ and $\sum \lambda_n^{-1} = \infty$
  yet $\sum \lambda_n / (\lambda_n^2 + 1) < \infty$, failing the Full Müntz condition (witnessed by
  `muntz_geometric_decay_summable_full_condition`). Accordingly,
  `universal_approximation_muntz_sequence` states the uniform floor `∃ δ > 0, ∀ n, δ ≤ lam n`,
  while `universal_approximation_muntz_sequence_of_strictMono` and
  `universal_approximation_muntz_sequence_of_tendsto_atTop` eliminate that floor automatically when
  $\lambda$ is strictly increasing or diverges to $+\infty$.

## Source & Attribution

- **Title**: *Discovering Scaling Exponents with Physics-Informed Müntz-Szász Networks*
- **Author(s)**: Gnankan Landry Regis N'guessan, Bum Jun Kim
- **Copyright**: Copyright © 2026 Gnankan Landry Regis N'guessan, Bum Jun Kim (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2601.22751 (`arXiv:2601.22751v1`); arXiv cs.LG (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All formalized definitions, propositions, lemmas, theorems, and counterexamples are proved strictly
inside `namespace Papers.arxiv_2601_22751` under **standard Lean axioms** (`propext`,
`Classical.choice`, `Quot.sound`), with zero custom axioms, megatheorems, or external conjecture
hypotheses. Numerical PyTorch training logs, timing benchmarks, and empirical summary tables in
Section 5 and Appendices H–J are empirical evaluations rather than mathematical theorems; all
underlying analytical ODE/PDE solutions, Kondratiev wedge modes, and quantization characterizations
referenced in those sections are formalized completely. Statement refinements (stochastic zero-mean
independent noise, local basin, fixed-$c^*$ and joint-$(\hat{\mu}, \hat{c})$ curvature-parameterized
scoping for Theorem 4.5 and Appendix D, and the positive lower floor / monotonicity condition for
the Müntz-Szász sequence corollary) and accompanying counterexamples are documented in
`## Formalization Notes`.

## Module Map

- `Papers/arxiv_2601_22751/Defs.lean`: Müntz-Szász Network (MSN) power-law ansatz (`msnAnsatz`,
  `msnContinuousMap` on `C(Set.Icc 0 1, ℝ)` via `ContinuousMap.muntzPower`), exact single-term
  representation (`exact_representation_rpow`), signed and parity-decomposed extensions
  (`signedMsnAnsatz`, `evenOddMsnAnsatz`), logistic box reparameterization via `Real.sigmoid`
  (`sigmoidReparam`), closed-form spatial derivatives (`deriv_msnAnsatz`, `deriv_deriv_msnAnsatz`),
  physics-informed residual/boundary/sparsity/empirical losses on `NeuralNetwork.physicsLoss`,
  `NeuralNetwork.boundaryLoss`, `NeuralNetwork.pinnLoss`, and `NeuralNetwork.dataLoss`, and
  two-timescale gradient updates (`twoTimescaleStep`).
- `Papers/arxiv_2601_22751/Approximation.lean`: Universal uniform approximation on
  $\{f \in C([0, 1], \mathbb{R}) : f(0) = 0\}$ via both Weierstrass polynomial approximation and
  general Müntz-Szász exponent sequences (`universal_approximation_continuousMap`,
  `universal_approximation_muntz_sequence`, `universal_approximation_muntz_sequence_of_strictMono`,
  `universal_approximation_muntz_sequence_of_tendsto_atTop`,
  `muntz_geometric_decay_summable_full_condition`), exact single-term $L^2([0, 1])$ quadratic loss
  and Hilbert-space projection equivalence (`powerLawL2Error`, `optimalPowerLawCoeff`,
  `reducedPowerLawLoss`, `reducedPowerLawLoss_eq_infDist_muntzPowerLp_sq`), and asymptotic rates
  $R(\mu) = \mathcal{O}((\mu - \alpha)^2)$ and $c^*(\mu) = 1 + \mathcal{O}(|\mu - \alpha|)$ together
  with the $\Omega(|\mu - \alpha|)$ uniform-norm contrast lower bound
  (`approximation_rate_power_law`, `uniform_powerLaw_error_lower_bound`).
- `Papers/arxiv_2601_22751/Identifiability.lean`: Extended $\mathbb{R}_{\ge 0}^\infty$-valued
  supremum norm on $(0, 1]$ (`supNormIoc`), $x \to 0^+$ dominant-exponent extraction and linear
  independence of real power laws (`tendsto_sum_rpow_div_min_nhdsGT_zero`,
  `eq_zero_of_sum_rpow_eq_zero_on_Ioc`), scaling exponent identifiability and uniqueness up to a
  unique permutation (`IsExponentIdentifiable`, `exponent_identifiability`), and exact
  non-representability of logarithmic corrections $x^\alpha \log x$
  (`not_exists_msnAnsatz_eq_rpow_mul_log`).
- `Papers/arxiv_2601_22751/Stability.lean`: Pairwise exponent separation, minimum coefficient
  magnitude, permutation-invariant error, power and log-power Gram matrices (`powerGramMatrix`,
  `logPowerGramMatrix`), Rayleigh-limit determinant degeneracy (`det_powerGramMatrix_two_tendsto_zero`),
  exact empirical-loss score and Gauss-Newton exponent Hessian derivatives
  (`empiricalExponentScore`, `gaussNewtonExponentHessian`, `hasDerivAt_msnEmpiricalLoss_mu_at_true`,
  `hasDerivAt_deriv_msnEmpiricalLoss_mu_noiseless`), and uniform $\Omega(\Delta^2)$ curvature on
  two-interval well-spread grids (`IsTwoIntervalWellSpread`,
  `two_exponent_logPowerGram_lower_bound`, `posDef_gaussNewtonExponentHessian_two`).
- `Papers/arxiv_2601_22751/StabilityBounds.lean`: Sub-Gaussian Hoeffding concentration for
  `empiricalExponentScore` and `empiricalCoeffScore` under independent zero-mean bounded noise,
  linearized Gauss-Newton M-estimation bounds, fixed-$c^*$ local nonlinear empirical-loss
  stability bounds (`stability_and_separation_of_curv`), and the uniform-$C$ $K^* = 2$
  high-probability $\mathcal{O}(\sigma / (c_{\min} \Delta^2 \sqrt{N}))$ recovery theorem on
  two-interval well-spread grids, together with a non-vacuity instantiation.
- `Papers/arxiv_2601_22751/StabilityJoint.lean`: Joint-$(\hat{\mu}, \hat{c})$ local nonlinear
  empirical-loss stability bounds (`jointLocalRadius`, `jointNoiseThreshold`,
  `joint_nonlinear_empirical_stability_of_curv`, `joint_stability_and_separation_of_curv`,
  `joint_stability_nonvacuous_witness`) under joint Gauss-Newton Gram curvature $\kappa_J > 0$.
- `Papers/arxiv_2601_22751/StabilitySharpness.lean`: Genuine-carrier counterexamples accompanying
  `## Formalization Notes` showing non-decaying $\Omega(\sigma)$ error under deterministic worst-case noise
  $|\epsilon_i| \le \sigma$, $\mathcal{O}(\Delta^4)$ curvature scaling for $K^* = 3$ equally spaced
  exponents, zero-loss joint-$(\hat{\mu}, \hat{c})$ underdetermination on 2-node
  `IsTwoIntervalWellSpread` grids at $\sigma = 0$, and $K^* = 2$ joint-Hessian / Schur-complement
  $\mathcal{O}(\Delta^4)$ scaling.
- `Papers/arxiv_2601_22751/PhysicsInformed.lean`: Singular Poisson PDE exponent induction and
  classical uniqueness (`singularPoissonSolution`, `pde_induced_exponent_constraints`,
  `singular_forcing_half_solution`), singular boundary-layer ODE exponent uniqueness
  (`singular_ode_sqrt_solution`), separable polar Laplacian harmonic degeneracy (`wedgeAnsatz`,
  `msnResidualLoss_wedgeAnsatz_eq_zero`, `polarHarmonicMode_centered_wedge`), DD/NN/DN/ND wedge
  boundary quantization (`wedge_dd_quantization_iff`, `wedge_nn_quantization_iff`,
  `wedge_dn_quantization_iff`, `wedge_nd_quantization_iff`), and Clarke/Fréchet critical-point
  quantization for the constraint-aware wedge loss (`constraint_aware_critical_points`,
  `wedgeAnsatz_constraint_aware_critical_points`, `kondratiev_reentrant_corner_critical_point`).
