# Weak-form Extended Dynamic Mode Decomposition (`arXiv:2607.25950v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the analytical theory, stochastic filtering analysis, algorithm equations,
and nonlinear dynamical benchmark models in Christopher W. Curtis and David M. Bortz, *"Weak-form
Extended Dynamic Mode Decomposition"*, `arXiv:2607.25950v1` (`https://arxiv.org/abs/2607.25950`).

## Formalization Notes

The notes below record mathematical statement discrepancies and typographical notes encountered while
formalizing the compiled LaTeX source `main.tex` of Christopher W.
Curtis and David M. Bortz, *"Weak-form Extended Dynamic Mode Decomposition"* (`arXiv:2607.25950v1`),
along with the corresponding Lean counterexamples and amended theorems in
`namespace Papers.arxiv_2607_25950`.

1. **Midpoint overlap center spacing (`main.tex` Section 2.1, p. 4, lines 157–162, `arXiv:2607.25950v1`)**:
   - **Note**: For $\psi_k(t) = \tilde{\psi}\bigl(2(t - c_k)/r\bigr)$ with
     $\tilde{\psi}(\tau) = (1 - \tau^2)^p$ on $[-1, 1]$, solving the midpoint overlap equation
     $\psi_k(t_*) = \psi_{k+1}(t_*) = s$ ($0 < s < 1$, $p > 0$, $r > 0$) at
     $t_* = (c_k + c_{k+1})/2$ gives the center-to-midpoint half-spacing
     $t_* - c_k = \frac{r}{2}\sqrt{1 - s^{1/p}}$ and therefore the center-to-center spacing
     $c_{k+1} - c_k = r\sqrt{1 - s^{1/p}}$, rather than
     $c_{k+1} - c_k = \frac{r}{2}\sqrt{1 - s^{1/p}}$ as displayed on line 161. When
     $c_{k+1} - c_k = \frac{r}{2}\sqrt{1 - s^{1/p}}$, the common midpoint value equals
     $\bigl((3 + s^{1/p})/4\bigr)^p > s$.
   - **Lean counterexample**: `wedmdOverlapSpacing_midpoint_ne_counterexample` (and general strict
     inequality `lt_wedmdTestFunc_midpoint_of_sub_eq_wedmdOverlapSpacing`) in [`Bump.lean`](Papers/arxiv_2607_25950/Bump.lean)
     verifies on $p = 2 > 1$, $r = 2 > 0$, $s = 9/16 \in (0, 1)$, $c_1 = 1$, $c_2 = 3/2$ that
     $c_2 - c_1 = \frac{r}{2}\sqrt{1 - s^{1/p}} = 1/2$ gives midpoint value $225/256 \ne 9/16$.
   - **Formalization repair**: [`Bump.lean`](Papers/arxiv_2607_25950/Bump.lean) proves the exact characterizations
     `sub_eq_two_mul_wedmdOverlapSpacing_iff` ($c_2 - c_1 = r\sqrt{1 - s^{1/p}}$) and
     `midpoint_sub_eq_wedmdOverlapSpacing_iff` ($t_* - c_1 = \frac{r}{2}\sqrt{1 - s^{1/p}}$), as
     well as `Icc_subset_biUnion_wedmdTestCount` and `uniformCenters_cover_and_overlap` showing that
     the paper's covering count $K = \lceil 2(t_f - r) / (r\sqrt{1 - s^{1/p}})\rceil$ on line 169
     conservatively halves the spacing so uniform centers cover $[0, t_f]$ with midpoint overlap at
     least $s$.

2. **Intermediate $L^1$ inequalities in the frame bound (`main.tex` Section 2.1, p. 5, line 199, `arXiv:2607.25950v1`)**:
   - **Note**: Line 199 writes the two-step chain
     $\sum_{k=0}^K |\langle f, \psi_k \rangle|^2 \le \|f\|_1^2 \le C_K \|f\|_2^2$ with
     $C_K = \sum_{k=0}^K \int_0^{t_f} \psi_k(t)^2\,dt = \frac{r}{2}(K+1)\int_{-1}^1 (1 - t^2)^{2p}\,dt$.
     Applying Cauchy–Schwarz directly to the Minkowski integral bound on line 195 proves the outer
     frame inequality $\sum_{k=0}^K |\langle f, \psi_k \rangle|^2 \le C_K \|f\|_2^2$, whereas neither
     intermediate inequality involving $\|f\|_1^2$ holds in general on admissible Section 2.1 bump
     grids (since $\sum_{k=0}^K \psi_k(t)^2$ can exceed $1$ where bumps overlap, while $C_K$ is a
     bump mass rather than the interval length $t_f$).
   - **Lean counterexamples**: `wedmd_l1_sq_not_le_frameConst_counterexample` and
     `wedmd_frameSum_not_le_l1_sq_counterexample` in [`FrameApproximation.lean`](Papers/arxiv_2607_25950/FrameApproximation.lean)
     establish on the admissible covering grid $t_f = 2$, $r = 1$, $p = 3 > 1$, $s = 27/64$, $K = 4$
     that $f = 1$ violates $\|f\|_1^2 \le C_4 \|f\|_2^2$ ($4 > 10240/3003$) and the smooth bump
     signal $f = \psi_{2, 1/8, 1}$ violates $\sum_{k=0}^4 |\langle f, \psi_k \rangle|^2 \le \|f\|_1^2$.
   - **Formalization repair**: [`FrameApproximation.lean`](Papers/arxiv_2607_25950/FrameApproximation.lean) proves the
     continuous Minkowski inequality `sqrt_sum_norm_integral_smul_sq_le` and the exact outer frame
     and Rayleigh bounds `re_inner_frameOp_self_le`, `inner_frameOp_wedmdBumpLp_le`,
     `csSup_inner_frameOp_wedmdBumpLp_sphere_le`, and `inner_frameOp_rescaled_le` on the canonical
     frame operator `FiniteFrame.frameOp`.

3. **Infinite-zeros uniqueness of the smoothed correlation $\bar{\psi}$ (`main.tex` Section 2.1, p. 5, lines 232, 240, and 242, `arXiv:2607.25950v1`)**:
   - **Note**: On lines 232 and 240, the Fourier series lower limit is printed
     typographically as $\sum_{m-\infty}^{\infty}$ for $\sum_{m=-\infty}^{\infty}$. On line 242, for
     $g \in L^2([0, t_f])$ and $p \ge 1$, the prose states that having $\bar{\psi}(t)$ possess
     infinitely many zeros on $[0, t_f]$ is only possible if $\hat{g}_m C_m = 0$ for all
     $m \in \mathbb{Z}$. Because $\bar{\psi}(c) = \int_0^{t_f} g(t)\,\psi_{p,r,c}(t)\,dt$ for
     $c \in [r/2, t_f - r/2]$ and $\psi_{p,r,c}$ has compact support $[c - r/2, c + r/2]$ rather
     than being real-analytic on $\mathbb{R}$, a nonzero smooth function $g \in L^2([0, t_f])$
     supported in a proper subinterval of $(0, t_f)$ causes $\bar{\psi}$ to vanish identically on an
     entire subinterval (hence infinitely many points) while $\hat{g}_0 C_0 \ne 0$.
   - **Lean counterexample**: `wedmdFourierSmoothed_infinite_zeros_counterexample` in
     [`FourierKernel.lean`](Papers/arxiv_2607_25950/FourierKernel.lean) shows for $t_f = 4$, $r = 1$, $p = 2 > 1$, and
     $g = \psi_{2, 1/2, 1/2} \in C^1(\mathbb{R}) \cap L^2([0, 4])$ that $\bar{\psi}(c) = 0$ for all
     $c \in [3/2, 7/2] \subseteq [0, 4]$ (infinitely many zeros) while $\hat{g}_0 C_0 \ne 0$.
   - **Formalization repair**: [`FourierKernel.lean`](Papers/arxiv_2607_25950/FourierKernel.lean) proves both natural
     rigidity regimes: `wedmdFourierCoeff_mul_cosineMoment_eq_zero_of_dense` (when the zero set of
     $\bar{\psi}$ is dense across $[0, t_f]$, e.g. for periodic center placements on $[0, t_f]$ or
     in the joint $s \to 1^-, r \to 0^+$ limit — whereas for fixed $r > 0$, uniform centers in
     $[r/2, t_f - r/2]$ accumulate only on the proper subinterval $[r/2, t_f - r/2] \subsetneq
     [0, t_f]$) and `finiteBand_wedmdFourierSmoothed_infinite_zeros` (when $g$ has finitely many
     nonzero Fourier modes so $\bar{\psi}$ is real-analytic and isolated-zero rigidity applies on
     any infinite set of centers).

4. **Moore–Penrose pseudoinverse prose slip (`main.tex` Section 2.1, p. 6, line 258, `arXiv:2607.25950v1`)**:
   - **Note**: After displaying $\mathbf{G}^{-P}\mathbf{D}\mathbf{w} = -\lambda\mathbf{w}$
     under full column rank of $\mathbf{G}$ ($\ker \mathbf{G} = \{0\}$), line 258 states "where
     $\mathbf{G}^{-P}$ is the Moore-Penrose pseudoinverse of $\mathbf{D}$", misidentifying the
     pseudoinverse of $\mathbf{G}$ as the pseudoinverse of $\mathbf{D}$ (left-multiplying
     $\lambda\mathbf{G}\mathbf{w} = -\mathbf{D}\mathbf{w}$ by $\mathbf{D}^+$ does not yield
     $-\lambda\mathbf{w}$ since $(\mathbf{D}^+\mathbf{D})\mathbf{w}$ is an orthogonal projection).
   - **Lean counterexample**: `wedmdGramMatrix_pinv_deriv_typo_counterexample` in
     [`LinearSystems.lean`](Papers/arxiv_2607_25950/LinearSystems.lean) verifies on the full-column-rank $2 \times 2$
     deterministic linear system $\mathbf{A} = \mathrm{diag}(-1, -2)$, $\mathbf{x} = (1, 1)$ with
     test pair `planarBumpTest`, eigenvector $\mathbf{w} = (0, 1)$, and eigenvalue $\lambda = -2$
     that `Function.Injective G.mulVec`, $\lambda(\mathbf{G}\mathbf{w}) = -\mathbf{D}\mathbf{w}$,
     and $(\mathbf{G}^+\mathbf{D})\mathbf{w} = -\lambda\mathbf{w}$, whereas
     $(\mathbf{D}^+\mathbf{D})\mathbf{w} \ne -\lambda\mathbf{w}$.
   - **Formalization repair**: [`WeakKoopman.lean`](Papers/arxiv_2607_25950/WeakKoopman.lean) proves the exact full-column-rank
     reduction using `G.pinv` in `pinv_mul_mulVec_eq_neg_smul_of_pencil` and
     `wedmdGramMatrix_pinv_mul_derivMatrix_mulVec_eq`.

5. **Rescaled $[-1, 1]$ closure residual Jacobian/sign and $r \to 0^+$ limit (`main.tex` Section 2.2, p. 6, lines 280 and 286–289, `arXiv:2607.25950v1`)**:
   - **Note**: Substituting $t = c_k + \frac{r}{2}\tau$ ($dt = \frac{r}{2}\,d\tau$) and
     $\dot{\psi}_k(t) = \frac{2}{r}\dot{\tilde{\psi}}(\tau)$ into the weak residual integral
     $\int_0^{t_f} \mathbf{R}(t, \mathbf{x})\bigl(\boldsymbol{\Lambda}\psi_k(t) + \dot{\psi}_k(t)\bigr)\,dt$
     multiplies the $\boldsymbol{\Lambda}\tilde{\psi}(\tau)$ term by $r/2$ and keeps a $+$ sign on
     $\dot{\tilde{\psi}}(\tau)$ since $(r/2)(2/r) = 1$, yielding
     $\int_{-1}^1 \bigl(\frac{r}{2}\tilde{\psi}(\tau)\,\mathbf{R}(c_k + \frac{r}{2}\tau, \mathbf{x})\boldsymbol{\Lambda} + \dot{\tilde{\psi}}(\tau)\,\mathbf{R}(c_k + \frac{r}{2}\tau, \mathbf{x})\bigr)\,d\tau$
     rather than $\int_{-1}^1 \mathbf{R}(c_k + \frac{r}{2}\tau, \mathbf{x})(\boldsymbol{\Lambda}\tilde{\psi} - \dot{\tilde{\psi}})\,d\tau$ (line 280). Moreover, for a $C^1$ residual trajectory $\mathbf{R}(\cdot, \mathbf{x})$, the unscaled weak residual integral converges to $0$ as $r \to 0^+$ (since $\int_{-1}^1 \dot{\tilde{\psi}}(\tau)\,d\tau = 0$), while dividing by $r$ yields $\bigl(\int_0^1 \tilde{\psi}(\tau)\,d\tau\bigr)\bigl(\mathbf{R}(c_k, \mathbf{x})\boldsymbol{\Lambda} - \partial_t \mathbf{R}(c_k, \mathbf{x})\bigr)$ rather than $\mathbf{R}(c_k, \mathbf{x})\boldsymbol{\Lambda}\int_0^1 \tilde{\psi}(\tau)\,d\tau$ alone (lines 286–289).
   - **Lean counterexample**: `wedmd_rescaled_residual_sign_and_limit_counterexample` in
     [`FrameApproximation.lean`](Papers/arxiv_2607_25950/FrameApproximation.lean) verifies on the scalar trajectory
     $y(t) = 1 + t^2$, $x = 1$, $\theta(z) = z$, $W = \Lambda = 1$, $t_f = 2$, $c = 1$, $p = 2$
     that the true weak residual integral at $r = 1$ is strictly positive while the displayed
     line-280 expression is nonpositive, and as $r \to 0^+$ the unscaled integral tends to $0$ while
     $R(1, 1)\Lambda \int_0^1 \tilde{\psi}_2(\tau)\,d\tau \ne 0$.
   - **Formalization repair**: [`FrameApproximation.lean`](Papers/arxiv_2607_25950/FrameApproximation.lean) proves the exact
     rescaled identity `wedmd_rescaled_residual_integral_eq`, rescaled Galerkin orthogonality
     `wedmd_galerkin_orthogonality_rescaled_iff`, vanishing of the unscaled integral
     `tendsto_wedmd_residual_integral_zero`, and the $1/r$-rescaled pointwise generator-residual
     limit `tendsto_inv_r_smul_wedmd_residual_integral`.

6. **Index slips in diagonalized derivative matrix $\tilde{\mathbf{D}}_{kn}$ (`main.tex` Section 2.3, p. 7, lines 348–349, `arXiv:2607.25950v1`)**:
   - **Note**: In the entrywise derivation of $\tilde{\mathbf{D}}_{kn}$, line 348 writes
     $\tilde{x}_j$ instead of $\tilde{x}_n$, and line 349 writes $e^{\lambda_j c_k}$ instead of
     $e^{\lambda_n c_k}$ (before stating the intended relation
     $\tilde{\mathbf{D}}_{kn} = -\lambda_n \tilde{\mathbf{G}}_{kn}$ on line 353).
   - **Lean counterexample**: `wedmdDiagDeriv_index_typo_counterexample` in
     [`LinearSystems.lean`](Papers/arxiv_2607_25950/LinearSystems.lean) verifies on $\lambda = (-1, -2)$,
     $\tilde{\mathbf{x}} = (1, 0)$, $p = 2$, $r = 1$, $t_f = 2$, $c = (1/2, 3/2)$ at $(k, n) = (1, 0)$
     with $j = 1$ that both printed expressions differ from $\tilde{\mathbf{D}}_{1,0} > 0$.
   - **Formalization repair**: [`LinearSystems.lean`](Papers/arxiv_2607_25950/LinearSystems.lean) proves the exact rescaled
     entry formula `wedmdDiagDeriv_testFunc_eq` and `wedmdDiagDeriv_eq_neg_lam_mul_diagGram`.

7. **Entry vs. row-trace and rescaling factors in SDE matrix variances (`main.tex` Section 2.3, p. 7, lines 367 and 375, `arXiv:2607.25950v1`)**:
   - **Note**: For the linear SDE $d\mathbf{y} = \mathbf{A}\mathbf{y}\,dt + \mathbf{C}\,d\mathbf{W}_t$ with canonical coordinate observables $f_n(\mathbf{x}) = x_n$, the $(k, n)$ entry of the zero-mean fluctuation integral in $\mathbf{G}$ is $\int_0^{t_f} \psi_k(t)\,\tilde{y}_n(t)\,dt$. Under $t_i = c_k + \frac{r}{2}\tau_i$ ($dt_1\,dt_2 = \frac{r^2}{4}\,d\tau_1\,d\tau_2$), the single-entry variance is
     $\mathrm{Var}(\mathbf{G}_{kn}) = \frac{r^2}{4}\int_{-1}^1\int_{-1}^1 \tilde{\psi}(\tau_1)\tilde{\psi}(\tau_2)\,\mathbb{E}[\tilde{y}_n(c_k + \frac{r}{2}\tau_1)\tilde{y}_n(c_k + \frac{r}{2}\tau_2)]\,d\tau_2\,d\tau_1$,
     whereas line 367 writes prefactor $r^2$, domain $[0, 1]^2$, centers $(c_k, c_n)$ in the two arguments, and the inner-product trace $\mathbb{E}[\tilde{\mathbf{y}}^T \tilde{\mathbf{y}}]$ (which sums over all $d$ coordinates, corresponding to $\sum_{n=1}^d \mathrm{Var}(\mathbf{G}_{kn})$). Similarly, for $\mathbf{D}_{kn} = \int_0^{t_f} \dot{\psi}_k(t)\,\tilde{y}_n(t)\,dt$, the $(r/2)^2$ Jacobian cancels $(2/r)^2$ to prefactor $1$ on $[-1, 1]^2$, and the single-entry variance uses center $(c_k, c_k)$ and coordinate covariance $\mathbb{E}[\tilde{y}_n \tilde{y}_n]$, whereas line 375 writes centers $(c_k, c_n)$ and $\mathbb{E}[\tilde{\mathbf{y}}^T \tilde{\mathbf{y}}]$ (corresponding to the row sum $\sum_{n=1}^d \mathrm{Var}(\mathbf{D}_{kn})$ at center $c_k$).
   - **Lean counterexample**: `sdeLinear_variance_paper_formulas_counterexample` in
     [`StochasticNoiseAnalysis.lean`](Papers/arxiv_2607_25950/StochasticNoiseAnalysis.lean) constructs a 3D standard
     Brownian motion (`IsStandardBrownianVec`) with $\mathbf{A} = 0$, invertible square
     $\mathbf{C} = \mathbf{I}_3$, $p = 2$, $r = 1$, $t_f = 1$, and $c_k = 1/2$, proving that both
     printed expressions on lines 367 and 375 differ strictly from $\mathrm{Var}(\mathbf{G}_{00})$
     and $\mathrm{Var}(\mathbf{D}_{00})$.
   - **Formalization repair**: [`StochasticVariances.lean`](Papers/arxiv_2607_25950/StochasticVariances.lean) proves both
     the exact single-entry variances (`variance_wedmdGramMatrix_testFunc_sdeLinearFlow`,
     `variance_wedmdDerivMatrix_testFunc_sdeLinearFlow`), the general $(k_1, n_1), (k_2, n_2)$
     cross-covariances (`covariance_wedmdGramMatrix_sdeLinearFlow`,
     `covariance_wedmdDerivMatrix_sdeLinearFlow`), and the exact row-summed trace identities
     (`sum_variance_wedmdGramMatrix_testFunc_sdeLinearFlow`,
     `sum_variance_wedmdDerivMatrix_testFunc_sdeLinearFlow`) matching the trace covariance of line
     371 (`integral_sdeLinearFluct_dotProduct_eq_trace`).

8. **Terminology note on spectral deviation $d_S$ (`main.tex` Section 3.1, p. 11, lines 492–494, `arXiv:2607.25950v1`)**:
   - **Note**: Line 492 informally calls
     $d_S(\sigma_{\mathrm{ns}}, \sigma_{\mathrm{cl}}) = \max_{1 \le l \le N_d} \min_{1 \le n \le N_d} |\lambda_{l,\mathrm{ns}} - \lambda_{n,\mathrm{cl}}|$
     a "distance metric". Mathematically, $d_S$ is the directed (one-sided) Hausdorff semidistance
     from the noisy spectrum to the clean spectrum: [`NonlinearExamples.lean`](Papers/arxiv_2607_25950/NonlinearExamples.lean)
     identifies `spectralDirectedDist` with `Metric.directedHausdorffDist`
     (`spectralDirectedDist_eq_directedHausdorffDist`) and proves nonnegativity, reflexivity,
     $d_S(\sigma_{\mathrm{ns}}, \sigma_{\mathrm{cl}}) = 0 \iff \mathrm{range}(\sigma_{\mathrm{ns}}) \subseteq \mathrm{range}(\sigma_{\mathrm{cl}})$
     (`spectralDirectedDist_eq_zero_iff`), the directed triangle inequality
     (`spectralDirectedDist_triangle`), and eigenvalue perturbation Lipschitz bounds, together with
     the `Fin 2` asymmetry witness `spectralDirectedDist_fin_two_asymmetric`.

## Source & Attribution

- **Title**: *Weak-form Extended Dynamic Mode Decomposition*
- **Author(s)**: Christopher W. Curtis, David M. Bortz
- **Copyright**: Copyright © 2026 Christopher W. Curtis, David M. Bortz (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2607.25950 (`arXiv:2607.25950v1`); arXiv math.DS (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All analytical definitions, derivations, identities, inequalities, asymptotic limits, stochastic
moment/covariance/variance formulas, algorithm equations, and nonlinear benchmark properties in
`main.tex` (`arXiv:2607.25950v1`) are formalized in
`namespace Papers.arxiv_2607_25950` ([`Papers/arxiv_2607_25950/`](Papers/arxiv_2607_25950/)):

- **Canonical shared foundations**: Semigroup Koopman operators and generators reuse
  `PaperLib.Dynamics.Semigroup.Koopman`; composite Trapezoid Rule quadrature and $O(\delta t^2)$
  error bounds reuse `PaperLib.NumericalAnalysis.Approximation.Trapezoidal`; finite-rank frame
  operators reuse `PaperLib.Analysis.InnerProductSpace.FiniteFrame` (`FiniteFrame.frameOp`);
  Moore–Penrose pseudoinverses and Frobenius norms reuse
  `PaperLib.LinearAlgebra.Matrix.GeneralizedInverse` and `TauCeti.Analysis.Matrix.Frobenius`;
  spatial Hessian matrices and directed Hausdorff semidistances reuse
  `PaperLib.Analysis.NonlinearParabolicRegularity.SmoothDomain` (`TauCeti.PDE.hessianMatrix`) and
  `PaperLib.Topology.MetricSpace.HausdorffLp` (`Metric.directedHausdorffDist`); and
  multidimensional Brownian motion, pathwise additive-noise SDE flows, $L^2$ Wiener integrals, and
  Kolmogorov backward generators reuse `PaperLib.Probability.Diffusion.OrnsteinUhlenbeckCovariance`,
  `PaperLib.Probability.StochasticDifferentialEquation.AdditiveNoise.{PathwiseFlow,GaussianMoments,KolmogorovGenerator}`,
  and `PaperLib.Probability.StochasticIntegration.WienerIntegral.{Basic,IntegrationByParts}`.
- **Empirical figures and numerical simulation scope**: Figures 1–10 (Runge–Kutta trajectory sweeps,
  ten-realization spectral plots, and forecasting error curves in Section 3) and the external WSINDy
  changepoint-detection initialization heuristic referenced in Line 1 of Algorithm 1 (WEDMD Algorithm)
  are empirical/computational components rather than mathematical theorems; every mathematical
  formula, ODE/SDE model, dictionary construction, regression criterion, and error metric appearing
  in Sections 2–3 and Algorithm 1 is formalized.

## Module Overview

| Module | Paper Section(s) | Summary of Formalized Content |
|:--- |:--- |:--- |
| [`WeakKoopman.lean`](Papers/arxiv_2607_25950/WeakKoopman.lean) | Section 2 (ll. 60–123), Section 2.1 (ll. 250–258), Section 2.2 (ll. 265–278), Section 2.4 | Directional-derivative Koopman generator `vecFieldKoopmanGen`, exponential eigenfunction evolution along ODE trajectories and semiflows (`koopmanOp`), weak-form integration by parts, continuous-time WEDMD matrices `wedmdGramMatrix` and `wedmdDerivMatrix`, full-column-rank `Matrix.pinv` reduction, closure residual `wedmdClosureResidual`, Galerkin orthogonality, mode relative error $\mathcal{E}_c^2(r)$ (`wedmdMaxModeRelErrorSq`), and a 2D joint witness. |
| [`TrapezoidDiscretization.lean`](Papers/arxiv_2607_25950/TrapezoidDiscretization.lean) | Section 2 (ll. 114–143) | Composite Trapezoid Rule weights `trapezoidWeight` (totalized to $0$ at $N = 0$), discrete matrices `wedmdDiscretePsi`, `wedmdDiscretePsiDeriv`, `wedmdDataTheta`, `wedmdDiscreteGram`, and `wedmdDiscreteDeriv`, matrix-product factorizations, exact bridges to `intervalIntegral.compositeTrapezoidal` with $O(\delta t^2)$ quadrature error bounds, and interior-sum reductions. |
| [`Bump.lean`](Papers/arxiv_2607_25950/Bump.lean) | Section 2.1 (ll. 147–172, 202–205), Section 2.5, Algorithm 1 | Reference polynomial bump `wedmdRefBump` ($\tilde{\psi}_p(t) = (1 - t^2)^p \mathbf{1}_{[-1,1]}(t)$), rescaled test functions `wedmdTestFunc`, $C^1(\mathbb{R})$ smoothness for $p > 1$, affine $[-1, 1]$ integral identities, midpoint overlap spacing `wedmdOverlapSpacing`, covering count `wedmdTestCount` ($K(s) \to \infty$ as $s \to 1^-$), interior grid-node existence, and edge-step exponent `wedmdEdgeExponent`. |
| [`FrameApproximation.lean`](Papers/arxiv_2607_25950/FrameApproximation.lean) | Section 2.1 (ll. 173–225), Section 2.2 (ll. 278–291) | Frame subspace `wedmdFrameSubspace` ($T(s)$) and orthogonal decompositions on $L^2([0, t_f])$ built on `FiniteFrame.frameOp` ($\mathbf{F}_s$), continuous Minkowski inequality, frame constant `wedmdBumpFrameConst` ($C_K$), Rayleigh supremum bound, $1/\sqrt{K+1}$ uniform rescaling, rescaled $[-1, 1]$ residual identity, and $r \to 0^+$ generator-residual limit. |
| [`FourierKernel.lean`](Papers/arxiv_2607_25950/FourierKernel.lean) | Section 2.1 (ll. 226–254) | Cosine moments `wedmdCosineMoment` ($C_m$), $p = 1$ zero characterization $\tan(\pi m r / t_f) = \pi m r / t_f$, low-frequency strict positivity for $r/t_f = 1/M$ and $|m| < M/2$, $O(1/m^2)$ decay and Parseval $\ell^2(\mathbb{Z})$ expansion (`wedmdFourierCoeff`), continuous $t_f$-periodic smoothed correlation `wedmdFourierSmoothed` ($\bar{\psi}$), dense and finite-band zero rigidity, and Gram nullspace characterization. |
| [`LinearSystems.lean`](Papers/arxiv_2607_25950/LinearSystems.lean) | Section 2.1 (l. 258), Section 2.3 (ll. 319–356) | Linear ODE semiflow `linearSystemFlow` ($e^{t\mathbf{A}}\mathbf{x}$), canonical coordinate dictionary `canonicalCoordDict`, exact $\mathbf{D} = -\mathbf{G}\mathbf{A}^T$ and $e^{t\mathbf{A}}$ recovery via `G.pinv`, diagonalizable eigenbasis matrices `wedmdDiagGram` ($\tilde{\mathbf{G}}$) and `wedmdDiagDeriv` ($\tilde{\mathbf{D}}$), rescaled $[-1, 1]$ integrals, $\tilde{\mathbf{D}}_{kn} = -\lambda_n \tilde{\mathbf{G}}_{kn}$, $2 \times 2$ full-rank witness, and `D.pinv` vs. `G.pinv` counterexample. |
| [`StochasticLinearSystems.lean`](Papers/arxiv_2607_25950/StochasticLinearSystems.lean) | Section 2.3 (ll. 357–372) | Pathwise additive-noise linear SDE flow `sdeLinearFlow` and zero-mean fluctuation `sdeLinearFluct` ($\tilde{\mathbf{y}}(t) = \mathbf{y}(t) - e^{t\mathbf{A}}\mathbf{x}$) on `IsStandardBrownianVec`, Duhamel IBP formula, joint measurability, coordinatewise `wienerIntegralL2` representation, and exact entrywise and trace covariance formulas. |
| [`StochasticVariances.lean`](Papers/arxiv_2607_25950/StochasticVariances.lean) | Section 2.3 (ll. 363–376) | Additive signal-plus-noise decomposition of $\mathbf{G}(\omega)$ and $\mathbf{D}(\omega)$, unbiasedness $\mathbb{E}[\mathbf{G}] = \mathbf{G}^{\mathrm{det}}$ and $\mathbb{E}[\mathbf{D}] = \mathbf{D}^{\mathrm{det}}$, Fubini cross-covariances, exact rescaled $[-1, 1]^2$ bump variances, and row-summed trace variance identities. |
| [`StochasticNoiseAnalysis.lean`](Papers/arxiv_2607_25950/StochasticNoiseAnalysis.lean) | Section 2.3 (ll. 367, 375), Section 3.1 (ll. 481–484) | Full-rank 3D Wiener-space counterexamples for the printed variance expressions in Section 2.3; under discrete additive Gaussian measurement noise $\mathbf{y}_j = \mathbf{y}_j^{(\mathrm{tr})} + \sigma\boldsymbol{\epsilon}_j$, unbiasedness and exact Trapezoid-Rule variances on linear coordinate observables (`canonicalCoordDict ℝ`) contrasted with the $+\sigma^2 \sum_j \delta t\, w_j\, \psi_k(j\,\delta t)$ expectation bias on quadratic monomials (`bivarMonomial 2 0`) in Section 3.1's `bivarMonomialDict` (and zero-sum cancellation in `wedmdDiscreteDeriv`). |
| [`NonlinearExamples.lean`](Papers/arxiv_2607_25950/NonlinearExamples.lean) | Section 2.3 (ll. 384–401), Section 3, Section 3.1, Section 3.2 | Kolmogorov backward generator `itoKolmogorovGen` (`TauCeti.PDE.hessianMatrix`), vanishing of the Itô drift correction on linear/affine observables vs. nonzero $\sigma^2$ shift on quadratic monomials, bivariate monomial dictionary `bivarMonomialDict`, damped Duffing (`dampedDuffingVecField`, energy dissipation, equilibrium spectrum, non-invariance of finite monomial spans), Van der Pol (`vanDerPolVecField`, equilibrium instability, non-invariance), Frobenius-optimal reduced-order forecasting (`wedmdReducedOrderForecast`), and directed Hausdorff spectral semidistance `spectralDirectedDist` ($d_S$, bridged to `Metric.directedHausdorffDist`). |
