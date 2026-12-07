# Residual-Based Time Discretization on Nonlinear Approximation Manifolds (`arXiv:2607.15086v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the paper:

> Eddy de Leon and Caroline Lasser, *Residual-Based Time Discretization on Nonlinear Approximation Manifolds: Analysis and Gaussian Applications*, `arXiv:2607.15086v1` (2026).

## Formalization Notes

The notes below record mathematical discrepancies identified during formalization of:

> Eddy de Leon and Caroline Lasser, *Residual-Based Time Discretization on Nonlinear Approximation Manifolds: Analysis and Gaussian Applications*, `arXiv:2607.15086v1` (2026).

All items refer specifically to `main.tex` (`arXiv:2607.15086v1`). Each item below is backed by a compiling counterexample on canonical carriers and a proved repair.

---

### 1. Component Wirtinger Gradient in Section 3.3

* **Source location**: `main.tex` (`arXiv:2607.15086v1`), Section 3.3 (`\label{sec:sum}`, lines 540--544).
* **Note**: For the unified basis-sum cost function
  $$F_k(\theta) = \sum_{l',l=1}^L \sum_{\alpha,\beta=1}^2 \langle Q_\alpha(\theta_k^{l'}, \theta^{l'}, \cdot) b_\alpha^{l'},\, Q_\beta(\theta_k^l, \theta^l, \cdot) b_\beta^l \rangle_{\mathcal{H}},$$
  the display for $\nabla_{\theta^r} F_k(\theta)$ keeps only the pairs with $\beta = 2$ (where $b_2^r = b(\theta^r, \cdot)$ appears), omitting the $\beta = 1$ terms
  $$\nabla_{\theta^r} \langle Q_\alpha(\theta_k^{l'}, \theta^{l'}, \cdot) b_\alpha^{l'},\, Q_1(\theta_k^r, \theta^r, \cdot) b(\theta_k^r, \cdot) \rangle_{\mathcal{H}} \qquad (\alpha \in \{1, 2\}).$$
  While $Q_1(\theta_k^r, \theta^r, \cdot) = -1 - h \zeta \phi(\theta_k^r, \cdot)$ is independent of $\theta^r$ in the discretize-then formulation, in the parametrize-then formulation $Q_1(\theta_k^r, \theta^r, \cdot) = \zeta [\vec{v}(x) \cdot (\theta^r - \theta_k^r) - h \phi(\theta_k^r, \cdot)]$ depends affinely on $\theta^r$ whenever $\zeta > 0$, so its right-slot derivative makes a nonzero contribution.
* **Counterexample**: In [Papers/arxiv_2607_15086/LpMultiplication.lean](Papers/arxiv_2607_15086/LpMultiplication.lean), `paramThen_basisSumCost_grad_mismatch_of_pos` and `exists_paramThen_basisSumCost_grad_mismatch` construct an explicit $L = 1$ Gaussian parametrization on `MeasureTheory.Lp ℂ 2 (volume : Measure ℝ)` with $f(t, u) = u$, $b(\vartheta) = e^{\vartheta_0} e^{-x^2}$, and $\theta_k = \theta = 0$ satisfying every hypothesis of Section 3.3 for which the true Wirtinger derivative equals $-\zeta \lVert e^{-x^2} \rVert_{L^2}^2 \ne 0$ while the truncated $\beta = 2$ expression vanishes identically for every $\zeta > 0$.
* **Formalization**: Include both $\beta = 1$ and $\beta = 2$ terms in general (`wirtingerDeriv_basisSumCost_component` and `wirtingerDeriv_basisSumCost_component_eq_inner` in [Papers/arxiv_2607_15086/BasisSumCost.lean](Papers/arxiv_2607_15086/BasisSumCost.lean)); the truncated formula holds under the explicit additional condition that $Q_1(\theta_k^r, \cdot)$ is independent of $\theta^r$ (`wirtingerDeriv_basisSumCost_component_of_const_Q₁`), which covers all discretize-then schemes as well as $\zeta = 0$.

---

### 2. Step-Size Condition in Theorem 4.1, Case `(Lip)`

* **Source location**: `main.tex` (`arXiv:2607.15086v1`), Section 4.1, Theorem 4.1 (`\label{prop:discr-opt}`, lines 612--613).
* **Note**: Theorem 4.1 states the step-size assumption as $\lambda \hat{\zeta} h < \frac{1}{C} < 1$ for $C > 1$, where $\hat{\zeta} = 1 - \zeta$. However, the discrete Grönwall argument in the proof requires $\frac{1}{1 - \lambda \hat{\zeta} h} \le C$ (strictly $< C$ in the proof), which is equivalent to $\lambda \hat{\zeta} h \le 1 - \frac{1}{C}$ (rather than $< \frac{1}{C}$). Whenever $1 < C < 2$, we have $1 - \frac{1}{C} < \frac{1}{C}$, leaving the open interval $(1 - \frac{1}{C}, \frac{1}{C})$ where the stated inequality holds but $(1 - \lambda \hat{\zeta} h)^{-1} > C$.
* **Counterexample**: In [Papers/arxiv_2607_15086/DiscretizeThenError.lean](Papers/arxiv_2607_15086/DiscretizeThenError.lean), `exists_discrOpt_lip_stepSize_counterexample` exhibits a concrete trajectory on `MeasureTheory.Lp ℂ 2 (volume : Measure ℝ)` with $C = 10/9$, $\lambda = 1$, $\zeta = 0$, $h = 7/8$, $T = 7/4$, and $k = 1$, where $\lambda \hat{\zeta} h = 7/8 < 9/10 = 1/C < 1$, exact residual $\rho = 0$, and $c_1 = 0$, yet $\lVert \psi(t_1) - u(\theta_1) \rVert = 8 \lVert e^{-x^2} \rVert > e^{35/18} \lVert e^{-x^2} \rVert = E_0$.
* **Formalization**: Strengthen the step-size hypothesis to $\lambda \hat{\zeta} h \le 1 - \frac{1}{C}$ (`norm_globalStepError_le_discrOpt_lip` and `norm_sub_le_discrOpt_lip`). Whenever $C \ge 2$, $\frac{1}{C} \le 1 - \frac{1}{C}$, so the original condition implies the repaired one (`norm_sub_le_discrOpt_lip_of_two_le`).

---

### 3. Step-Size Conditions and Parameter-Space Hypotheses in Theorem 4.2

* **Source location**: `main.tex` (`arXiv:2607.15086v1`), Section 4.2, Theorem 4.2 (`\label{prop:opt-discr}`, lines 767--787 and proof lines 823--837).
* **Note**:
  1. Like Theorem 4.1, Theorem 4.2 states $\lambda \hat{\zeta} h < \frac{1}{C} < 1$ instead of $\lambda \hat{\zeta} h \le 1 - \frac{1}{C}$ for $1 < C < 2$.
  2. To apply Lemma B.1 to the step-update nonlinear least squares problem and deduce $\lVert \dot{\theta}_k \rVert_p \le \frac{2m}{\sigma_0 - h \hat{\zeta} \lambda \gamma_1}$, the theorem must explicitly assume the strict denominator-positivity condition $h \hat{\zeta} \lambda \gamma_1 < \sigma_0$ (omitted in the theorem statement; without it, even when $C \ge 2$, $\lambda \hat{\zeta} h < 1/C$, and $\sigma_0 - h \hat{\zeta} \lambda \gamma_1 \ne 0$, the denominator can become negative and the bound fails).
  3. Additionally, the theorem as written quantifies $\theta, \eta \in \mathbb{C}^p$ globally while taking $\gamma_n = \frac{1}{n!} p^{n/2} \sup_{|\alpha| = n} \lVert \partial_\theta^\alpha u \rVert$ to be finite. Over all of $\mathbb{C}^p$, Liouville's theorem implies that any globally $C^2$ holomorphic parametrization with bounded first partials is affine (`\gamma_2 = 0`), whereas nonlinear Gaussian manifolds restrict $\theta$ to a proper convex parameter domain $\Theta \subset \mathbb{C}^p$ such as $\mathbb{H}^d \times \mathbb{C}^{d+1}$.
* **Counterexample**: In [Papers/arxiv_2607_15086/ParametrizeThenError.lean](Papers/arxiv_2607_15086/ParametrizeThenError.lean), `exists_optDiscr_stepSize_counterexample` constructs a genuine realization on `MeasureTheory.Lp ℂ 2 (volume : Measure ℝ)` satisfying $C = 2$, $\lambda \hat{\zeta} h = 1/4 < 1/C$, and $\sigma_0 - h \hat{\zeta} \lambda \gamma_1 \ne 0$, for which $h \hat{\zeta} \lambda \gamma_1 > \sigma_0$ makes the right-hand side strictly less than the true error $\lVert \psi(t_k) - u(\theta_k) \rVert$. In addition, `iteratedFDeriv_two_eq_zero_of_contDiff_complex_bddAbove` and `paramMixedDerivConst_two_univ_eq_zero` prove Liouville rigidity on $\mathbb{C}^p$.
* **Formalization**: Strengthen the step-size conditions to $\lambda \hat{\zeta} h \le 1 - \frac{1}{C}$ and $h \hat{\zeta} \lambda \gamma_1 < \sigma_0$ over any convex domain $\Theta \subseteq \mathbb{k}^p$ (`norm_sub_le_optDiscr` and `norm_sub_le_optDiscr_univ`, together with the $C \ge 2$ lemma `norm_sub_le_optDiscr_of_two_le` and a nonlinear convex-$\Theta$ Gaussian realization `exists_lp_gaussian_optDiscr_error_bound` in [Papers/arxiv_2607_15086/ParametrizeThenError.lean](Papers/arxiv_2607_15086/ParametrizeThenError.lean)).

---

### 4. Sign of the Peano Remainder Integral in Appendix A

* **Source location**: `main.tex` (`arXiv:2607.15086v1`), Appendix A, proof of Lemma A.1 (`\label{lem:local_error}`, line 1714).
* **Note**: In the proof of Lemma A.1, the trapezoidal error $I_1 = \int_{t_k}^{t_{k+1}} (\psi'(t) - \ell(t))\, \mathrm{d}t$ is written as $+\int_{t_k}^{t_{k+1}} (t - m_k) \psi''(t)\, \mathrm{d}t$ where $m_k = \frac{1}{2}(t_k + t_{k+1})$. Integration by parts actually gives a minus sign:
  $$\int_{t_k}^{t_{k+1}} (\psi'(t) - \ell(t))\, \mathrm{d}t = -\int_{t_k}^{t_{k+1}} (t - m_k) \psi''(t)\, \mathrm{d}t.$$
  (For example, for $\psi''(t) \equiv 2$ on $[0, 1]$, $\psi'(t) = 2t$ is already linear so $I_1 = 0$, whereas for convex $\psi'(t) = t^2$, $\psi'(t) < \ell(t)$ on $(0, 1)$ gives $I_1 = \frac{1}{3} - \frac{1}{2} = -\frac{1}{6} = -\int_0^1 (t - \frac{1}{2})(2t)\, \mathrm{d}t < 0$.) The norm bound $\lVert I_1 \rVert \le \frac{h^2}{4} \max_{[0,T]} \lVert \psi'' \rVert$ and the statement of Lemma A.1 itself are unaffected.
* **Counterexamples**: In [Papers/arxiv_2607_15086/LocalError.lean](Papers/arxiv_2607_15086/LocalError.lean), `exists_trapezoidal_peano_sign_counterexample` (over any nontrivial real Banach space `E`) and `exists_lp_trapezoidal_peano_sign_counterexample` (explicitly on `MeasureTheory.Lp ℂ 2 (volume : Measure ℝ)` with $\psi(t) = \frac{t^3}{3} e^{-x^2}$ on $[0, 1]$) verify that $I_1 = \int_0^1 (\psi'(t) - \ell(t))\,\mathrm{d}t = -\int_0^1 (t - \frac{1}{2}) \psi''(t)\,\mathrm{d}t$ strictly differs from $+\int_0^1 (t - \frac{1}{2}) \psi''(t)\,\mathrm{d}t$.
* **Formalization**: The exact sign-corrected Peano identity is proved in `zetaLocalError_eq_integral` in [Papers/arxiv_2607_15086/LocalError.lean](Papers/arxiv_2607_15086/LocalError.lean):
  `(-∫ s in t..(t + h), (s - (t + (t + h)) / 2) • iteratedDerivWithin 2 ψ (Set.Icc 0 T) s) - (h * (1 / 2 - ζ)) • ∫ s in t..(t + h), iteratedDerivWithin 2 ψ (Set.Icc 0 T) s`
  (equivalently, $-\int_{t_k}^{t_k+h} \bigl((s - m_k) + h(\frac{1}{2} - \zeta)\bigr) \psi''(s)\,\mathrm{d}s$).

---

### 5. Strictness of the Step-Size Inequality in Appendix B

* **Source location**: `main.tex` (`arXiv:2607.15086v1`), Appendix B, Lemma B.1 (`\label{lem:least}`, line 1730).
* **Note**: The statement of Lemma B.1 assumes the non-strict inequality $h \le \sigma_0 / \lambda$, whereas the proof immediately writes "Since $h < \sigma_0 / \lambda$, we have $G(h, \eta) \to \infty$ for $\lVert \eta \rVert \to \infty$" and divides by $\sigma_0 - \lambda h$ in the norm bound $\lVert \theta(h) \rVert \le \frac{2 \lVert b(0) \rVert}{\sigma_0 - \lambda h}$. At the equality endpoint $h = \sigma_0 / \lambda$, coercivity fails: minimizers may fail to exist or, when they exist, may have arbitrarily large norm.
* **Counterexamples**: In [Papers/arxiv_2607_15086/NonlinearLeastSquares.lean](Papers/arxiv_2607_15086/NonlinearLeastSquares.lean), `exists_no_minimizer_nonlinearLeastSquares_at_boundary`, `exists_no_minimizer_nonlinearLeastSquares_at_boundary_euclidean`, and `exists_large_minimizer_nonlinearLeastSquares_at_boundary` exhibit continuous $A, b$ satisfying all hypotheses of Lemma B.1 with $h = \sigma_0 / \lambda$ where either no global minimizer exists or global minimizers exist with $\lVert \theta \rVert$ exceeding any prescribed bound $R$.
* **Formalization**: Require the strict inequality $h < \sigma_0 / \lambda$ (equivalently $\lambda h < \sigma_0$) in `exists_isMinOn_nonlinearLeastSquares` and `norm_le_of_isMinOn_nonlinearLeastSquares` in [Papers/arxiv_2607_15086/NonlinearLeastSquares.lean](Papers/arxiv_2607_15086/NonlinearLeastSquares.lean).

---

### 6. Initial-Condition Normalization of $\tilde{\gamma}(t)$ in Appendix D

* **Source location**: `main.tex` (`arXiv:2607.15086v1`), Appendix D (`\label{sec:FP_eq}`, line 1864).
* **Note**: For the ODE $\tilde{\gamma}'(t) = -A - \frac{2D(t)}{S(t)}$ with initial value $\tilde{\gamma}(0) = \tilde{\gamma}_0$ and $S'(t) = 4 D(t) + 2 A S(t)$ ($S(0) = S_0 > 0$), line 1864 writes
  $$\tilde{\gamma}(t) = \tilde{\gamma}_0 - \frac{1}{2} \ln S(t) \qquad (A \ge 0).$$
  Because $\frac{\mathrm{d}}{\mathrm{d}t}\!\left(-\frac{1}{2} \ln S(t)\right) = -\frac{S'(t)}{2 S(t)} = -A - \frac{2 D(t)}{S(t)}$, this expression satisfies the ODE, but at $t = 0$ it evaluates to $\tilde{\gamma}_0 - \frac{1}{2} \ln S_0 \ne \tilde{\gamma}_0$ whenever $S_0 \ne 1$. (Notice that in the numerical experiment on line 1809, $\psi_0(x) = \mathcal{N}_0 e^{-(x+1)^2}$ corresponds to $S_0 = 1$, where $\ln S_0 = 0$; for general $S_0 > 0$, the additive normalization $-\frac{1}{2}\ln S_0$ is missing.)
* **Counterexample**: In [Papers/arxiv_2607_15086/FokkerPlanck.lean](Papers/arxiv_2607_15086/FokkerPlanck.lean), `exists_fokkerPlanck_tildeGamma_mismatch` witnesses $(A, S_0, \tilde{\gamma}_0, D) = (0, 2, 0, 0)$ where the source expression gives $-\frac{1}{2} \ln 2 \ne 0$ at $t = 0$.
* **Formalization**: Normalize by $S_0$:
  $$\tilde{\gamma}(t) = \tilde{\gamma}_0 - \frac{1}{2} \ln\!\left(\frac{S(t)}{S_0}\right),$$
  formalized as `fpSolGammaTilde` in [Papers/arxiv_2607_15086/FokkerPlanck.lean](Papers/arxiv_2607_15086/FokkerPlanck.lean), which satisfies both `fpSolGammaTilde_zero` ($\tilde{\gamma}(0) = \tilde{\gamma}_0$) and `hasDerivAt_fpSolGammaTilde` ($\tilde{\gamma}'(t) = -A - 2D(t)/S(t)$).

## Source & Attribution

- **Title**: *Residual-Based Time Discretization on Nonlinear Approximation Manifolds: Analysis and Gaussian Applications*
- **Author(s)**: Eddy de Leon, Caroline Lasser
- **Copyright**: Copyright © 2026 Eddy de Leon, Caroline Lasser (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2607.15086 (`arXiv:2607.15086v1`); arXiv math.NA (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, constructions, lemmas, propositions, theorems, formulas, benchmark identities, and counterexamples across the modules below are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero external axiomatized theorems or open-conjecture hypotheses.

## Module Inventory

All paper-specific declarations live inside `namespace Papers.arxiv_2607_15086` and are exported through [Papers/arxiv_2607_15086.lean](Papers/arxiv_2607_15086/):

- `Papers/arxiv_2607_15086/Defs.lean`: Section 2 and Sections 3.1--3.2 — uniform time grid `timeGrid`, step count `numSteps`, `residualCost`, `maxResidualNorm`, step minimization predicate `IsResidualMinStep`, discretize-then and parametrize-then $\zeta$-method residuals (`discrOptResidual`, `optDiscrResidual`), continuous-time Dirac--Frenkel residual limit, Wirtinger calculus of Hilbert-space inner products, and initialization cost `initCost` with its Wirtinger gradient.
- `Papers/arxiv_2607_15086/BasisSumCost.lean`: Section 3.3 — additive basis-sum ansatz `basisSumAnsatz`, discretize-then and parametrize-then summand multipliers (`discrOptSumFactor₁`, `discrOptSumFactor₂`, `optDiscrSumFactor₁`, `optDiscrSumFactor₂`), unified quadratic cost expansion `basisSumCost_eq`, general component Wirtinger derivative `wirtingerDeriv_basisSumCost_component`, and the constant-`Q₁` component formula `wirtingerDeriv_basisSumCost_component_of_const_Q₁`.
- `Papers/arxiv_2607_15086/LpMultiplication.lean`: Section 3.3 realization on `MeasureTheory.Lp ℂ 2 (volume : Measure ℝ)` — pointwise multiplication operator `lpMulOp` and domain `lpMulDomain`, non-vacuous Gaussian mixture witness `nonVacuous_lp_residuals`, and the counterexample `paramThen_basisSumCost_grad_mismatch_of_pos` / `exists_paramThen_basisSumCost_grad_mismatch` showing why right-slot `Q₁` gradient terms cannot be omitted when `ζ > 0`.
- `Papers/arxiv_2607_15086/LocalError.lean`: Equation (4.3) and Appendix A — single-step local truncation error `zetaLocalError`, time-regularity constants `firstOrderTimeConst` and `midpointThirdOrderConst`, Peano kernel interval-integral representations, and the `O(h^2)` and midpoint `O(h^3)` error bounds in arbitrary real Banach spaces.
- `Papers/arxiv_2607_15086/NonlinearLeastSquares.lean`: Appendix B — infinite-dimensional singular-value coercivity bridge `le_singularValue_last_iff`, existence and norm bound under the sharp strict inequality `h < σ₀ / λ` (`exists_isMinOn_nonlinearLeastSquares`, `norm_le_of_isMinOn_nonlinearLeastSquares`), and boundary counterexamples at `h = σ₀ / λ`.
- `Papers/arxiv_2607_15086/DiscretizeThenError.lean`: Section 4.1 — exact global error recursion `globalStepError_succ_discrOpt`, Theorem 4.1 in scenarios `(Lip)`, `(os-Lip)`, and `(diss)` (`norm_sub_le_discrOpt_lip`, `norm_sub_le_discrOpt_osLip`, `norm_sub_le_discrOpt_diss`), the `(Lip)` step-size counterexample `exists_discrOpt_lip_stepSize_counterexample` for `1 < C < 2`, and the `C ≥ 2` verification `norm_sub_le_discrOpt_lip_of_two_le`.
- `Papers/arxiv_2607_15086/ParametrizeThenError.lean`: Section 4.2 — mixed partial derivative constants `paramMixedDerivConst`, Taylor/Peano parametrization remainder `optDiscrParamError`, step-update bound via nonlinear least squares, Theorem 4.2 on convex `Θ` and `Set.univ` (`norm_sub_le_optDiscr`, `norm_sub_le_optDiscr_univ`), the `(Lip)` `C ≥ 2` verification, the missing step-size restriction counterexample `exists_optDiscr_stepSize_counterexample`, Liouville affine rigidity over `ℂ^p` (`iteratedFDeriv_two_eq_zero_of_contDiff_complex_bddAbove`), and a nonlinear Gaussian wave-packet realization on `Lp ℂ 2 volume`.
- `Papers/arxiv_2607_15086/NormEnergyError.lean`: Section 4.3 — Stone unitary group Schrödinger evolution (`existsUnique_schrodingerUnitaryGroup`), exact norm and energy conservation laws, quantitative norm and energy error bounds (`norm_and_energy_error_le`, `norm_and_energy_error_le_of_unitaryGroup`), and an infinite-dimensional harmonic oscillator realization on `Lp ℂ 2 volume`.
- `Papers/arxiv_2607_15086/GaussianIntegrals.lean`: Section 3.3 Gaussian remark, Sections 5.1--5.2, and Appendix C.1 — Siegel width matrices `IsSiegelWidthMatrix`, multivariate Schrödinger action `mvParamGaussian_schrodinger_action`, univariate holomorphic gradient in `L²(ℝ, ℂ)`, closed-form monomial Gaussian moments (`gaussianMoment_formula`) and parameter derivatives, and polynomial-Gaussian pairing coefficients and Wirtinger gradients.
- `Papers/arxiv_2607_15086/GaussianInitialization.lean`: Section 5.2 quadrature, Appendix C.2, and Section 5.3 — complex shifted/scaled Gauss--Hermite quadrature `gaussHermiteShiftedEvalC`, polynomial exactness and classical `C^{2n}` remainder formulas, center-amplitude parametrization `centerGaussian`, mixture collocation `IsCenterCollocation`, Hermite root refinement centers `refinedHermiteCenter`, and Gaussian-envelope polynomial recursion `gaussianEnvPolyIter`.
- `Papers/arxiv_2607_15086/SchrodingerBenchmarks.lean`: Sections 6 and 7 — harmonic oscillator Hermite eigenfunctions, ground-state energy `1 / 2`, invariant Gaussian Riccati/Hagedorn dynamics, explicit shifted Gaussian breather (`a(0) = 1`, `κ(0) = 4`, energy `21 / 8`), shifted Hermite wave-packet PDE verification, quartic double-well critical points, hyperbolic cosine Taylor comparison, quantitative validation metrics, and 10-point Gauss--Hermite exactness up to degree `19`.
- `Papers/arxiv_2607_15086/FokkerPlanck.lean`: Appendix D — 1D Fokker--Planck operator action on Gaussians, single-Gaussian center-variance PDE-to-ODE reduction, repaired integral formulas (`fpSolS`, `fpSolNu`, `fpSolGammaTilde`), initial-condition mismatch witness, and explicit constant-diffusion / sinusoidal-drift solutions.

### Supporting Paper-Independent Modules (`PaperLib/`)

- `PaperLib/Analysis/SpecialFunctions/ComplexGaussian.lean`: complex-scaled physicists' Hermite polynomials `Polynomial.complexScaledHermite`, parametric complex Gaussians `Complex.paramGaussian` and `Complex.paramGaussianLp` on `Lp ℂ 2 volume`, monomial moments `Complex.gaussianMoment`, and Wirtinger calculus for polynomial-weighted Gaussian pairings.
- `PaperLib/NumericalAnalysis/Quadrature/PhysicistsGaussHermite.lean`: $n$-point physicists'-weight Gauss--Hermite quadrature against `exp (-x ^ 2)`, closed-form Christoffel weights, double-node Hermite interpolation, Cauchy--Rolle and `C^{2n}` integral remainder bounds, and shifted/scaled quadratic-envelope quadrature.

### Numerical Experiments Boundary

Figures and tables in Sections 6--7 and Appendix D reporting empirical numerical ODE integration runs (plots of residual trajectories, runtime comparisons, and round-off error curves for discretize-then and parametrize-then solvers) are empirical computations rather than mathematical theorem statements; the formalization verifies all analytical equations, error bounds, initialization constructions, and validation metric definitions underlying those benchmarks.
