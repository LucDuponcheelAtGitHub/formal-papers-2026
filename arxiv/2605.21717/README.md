# Formalization of `arXiv:2605.21717v1`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Arne Bouillon and Oliver R. A. Dunbar,
*Likelihood-informed dimension reduction across tempered Bayesian posteriors* (`arXiv:2605.21717v1`).

## Source & Attribution

- **Title**: *Likelihood-informed dimension reduction across tempered Bayesian posteriors*
- **Author(s)**: Arne Bouillon, Oliver R. A. Dunbar
- **Copyright**: Copyright © 2026 Arne Bouillon, Oliver R. A. Dunbar (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2605.21717 (`arXiv:2605.21717v1`); arXiv stat.CO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Coverage**: All compiled mathematical definitions, assumptions, corollaries, remarks,
  derivations, optimization formulations, test-problem models, and closed-form identities from
  Sections 1–4 and Appendices A–B of `arXiv:2605.21717v1` are formalized faithfully on canonical
  `Mathlib`, `TauCeti`, and `PaperLib` carriers (including `ProbabilityTheory.multivariateGaussian`,
  `InformationTheory.klDiv`, `InformationTheory.hellingerAffinity`, `TauCeti.wassersteinEDist`,
  `Matrix.stiefelCanonicalGrad`, `Matrix.PosDef`, `Dynamics.lorenz96Advection`, and
  `MeasureTheory.Measure.SubspaceLogSobolevInequality`). Empirical simulation plots and
  software-package benchmarks (`Manopt.jl`, `CalibrateEmulateSample.jl`) in Sections 3.2–3.3 and
  4.1 are non-theorem experimental illustrations; every underlying mathematical object, diagnostic
  operator, PDE discretization, and error metric used in those experiments is formally proved.
- **Errata**: Seven localized discrepancies in `arXiv:2605.21717v1` are formally disproved via
  explicit counterexamples under standard Lean axioms and proved in sharp repaired form so that all
  downstream theorems hold unconditionally; see [Formalization Notes](#formalization-notes).

## Shared Library Modules (`PaperLib/`)

- `PaperLib/Probability/LogSobolev/Subspace.lean` — Definition and general API for
  `MeasureTheory.Measure.SubspaceLogSobolevInequality` (subspace LSI for orthogonal coordinate
  splittings and conditional distributions, including marginalization of `(X, Y)` to `X | Y_s`).
- `PaperLib/Probability/LogSobolev/SubspaceGaussian.lean` — Proof that every multivariate
  Gaussian `multivariateGaussian m Σ` (with `Σ.PosSemidef`) satisfies the subspace logarithmic
  Sobolev inequality with constant `‖Σ‖` (and standard Gaussian with constant `1`).

## Paper Modules (`Papers/arxiv-2605.21717/`)

All paper declarations live inside `namespace Papers.arxiv_2605_21717` and are re-exported by
`Papers/arxiv-2605.21717.lean`.

1. **`Defs.lean`** — Core definitions and `@[simp]`/`_def` API: outer products, symmetrization,
   `IsHalfOrthogonal`, `IsOrthogonalSplit`, `splitEquiv`, `bayesianPosterior`, `temperedPosterior`,
   `bayesianJointMeasure`, `evidenceMeasure`, `PriorSubspaceLSI`, `JointSubspaceLSI`,
   `reducedMarginalLikelihood`, `reducedPosterior`, `pAlphaMeasure`, EKI (`ekiNextEnsemble`),
   statistical linearization (`statLinJacobian`), `jacobianMatrix`, `temperedKernelMatrix`,
   `gammaOrthProj`, `alphaInputDiagnostic`, `whitenedAlphaInputDiagnostic`, DF-/DB-LIS diagnostic
   matrices, `outputObjectiveJ`, `alphaOutputIntegrandW`, and accumulated operators.
2. **`InformationBounds.lean`** — Regular conditional Bayesian posterior, coordinate-splitting
   disintegration of `reducedMarginalLikelihood`, repaired normalization of `reducedPosterior` and
   counterexample `approxPost_denominator_counterexample`, 1-sample Monte Carlo equivalence
   (Remark 1), whitening transformation and kernel/column-space duality (Remark 2), `cor:joint`
   (`cor_joint_condDistrib_lsi`), `ass:joint → ass:prior`, linear-Gaussian subspace LSI, and
   Appendix A PMI chain rule, Gibbs nonnegativity, and `ENNReal` mutual-information decomposition.
3. **`AlphaLISGaussian.lean`** — Gaussian tempering power law, product of Gaussian densities,
   quadratic expectation identities over `multivariateGaussian` and `dirac`, evidence density,
   `pAlphaMeasure` partition function, and the tempering change-of-measure identity reducing
   `pAlphaMeasure`-averaged posterior expectations to `temperedPosterior` expectations.
4. **`AlphaLISBounds.lean`** — First-term LSI bound (`firstTerm_le_half_mul_trace_alphaInputDiagnostic`,
   `firstTerm_le_half_mul_trace_alphaInputDiagnostic_one`), orthogonal-splitting trace identity,
   Ky Fan optimality (`kyFan_alphaInputDiagnostic_optimal`), Moore–Penrose and exact
   complementary-subspace formulas for `gammaOrthProj`, second-term LSI bound for $\alpha \in [0, 1)$
   (`secondTerm_le_half_mul_outputObjectiveJ`) and at the $\alpha = 1$ DB-LIS endpoint
   (`secondTerm_le_half_mul_outputObjectiveJ_one`, `ae_secondTerm_le_half_mul_outputObjectiveJ_one`),
   and Remark 3 specializations (`α = 0, 1`) together with errata witnesses
   `outputObjectiveJ_zero_one_ne_half_C_bar_erratum` and `gammaOrthProj_ne_unwhitened_perp_formula`.
5. **`AlphaLISKLTheorem.lean`** — Measure-level `InformationTheory.klDiv` log-ratio representation
   and unconditional finiteness, pointwise two-term KL upper bound
   (`klDiv_bayesianPosterior_reducedPosterior_le_first_add_second`), end-to-end expected $\alpha$-LIS
   KL bound for $\alpha \in [0, 1)$ (`kl_expected_alpha_le_alphaLIS`) and at $\alpha = 1$
   (`kl_expected_alpha_le_alphaLIS_one`, `ae_kl_expected_alpha_le_alphaLIS_one`), and accumulated
   posterior information symmetry, positive semidefiniteness, interval additivity, expected KL bound
   over $[\alpha_0, \alpha_1] \subseteq [0, 1]$ (`kl_accumulated_le_alphaLIS`), and Ky Fan optimality
   (`kyFan_accumulatedInputDiagnostic_optimal`).
6. **`OutputOpt.lean`** — Appendix B Fréchet derivative `hasFDerivAt_gammaOrthProj`, trace duality
   `trace_mul_dGammaOrthProj`, Euclidean and Grassmann gradients (`hasFDerivAt_outputObjectiveJ`,
   coinciding with `Matrix.stiefelCanonicalGrad`), incremental chain rule
   (`hasFDerivAt_outputObjectiveJ_incr`), NEPv equivalences and diagonalizability,
   `outputDiagA0 + outputDiagABar` decomposition (with erratum witness
   `not_outputDiagA_incr_mulVec_without_vec`), `outputDiagABarVec_mulVec_eq_outputDiagBBar_mulVec`,
   incremental SCF rewrite `incr_nepv_step3_eq`, and adaptive SCF damping invariants.
7. **`LinearGaussianModel.lean`** — Closed-form full linear-Gaussian posterior
   (`bayesianPosterior_linearGaussian`), explicit 1D proof that $H^{[0,1]} \neq H^{0.5}$
   (`accumulatedInputDiagnostic_ne_half`), Schur-complement conditional prior split
   (`condDistrib_linearGaussian_split`), Gaussian-convolution reduced likelihood and posterior
   (`reducedPosterior_linearGaussian`), squared Bures–Wasserstein identity
   (`wasserstein_linearGaussian_sq_eq`) with unsquared-$W_2$ erratum witness
   (`wasserstein_linearGaussian_unsquared_erratum`), and joint non-vacuity witness
   (`exists_jointSubspaceLSI_linearGaussian_witness`) simultaneously inhabiting `PriorSubspaceLSI`
   and `JointSubspaceLSI` on a correlated 2D linear-Gaussian inverse problem.
8. **`EnsembleAndCES.lean`** — EKI covariance positive semidefiniteness, preconditioner positive
   definiteness (`posDef_ekiPrecond`), exact linear-Gaussian Kalman gain/mean/covariance identity
   (`eki_linearGaussian_kalman_identity`), linear ensemble mean update, and pseudo-time indexing
   erratum (`eki_pseudoTime_indexing_erratum`); statistical linearization exactness on affine maps
   and ridge-regression optimality (`statLinJacobian_ridge_minimizer`); additive Gaussian
   evaluation-noise shift (`noisyKernelExpectation_eq`); and CES emulator posterior properties
   (`cesReducedPosterior_deterministic_eq`, `isProbabilityMeasure_cesReducedPosterior`).
9. **`NumericalModels.lean`** — Linear and linear-exponential test models (including exact Jacobian
   `jacobianMatrix_linExpForwardMap`), squared Hellinger discrepancy and SNIS identity
   (`snis_hellingerAffinity_eq`), Darcy flow truncated Karhunen–Loève `L²([0,1]²)` orthonormality
   (`darcyKLBasis_orthonormal`) and central 5-point finite-difference SPD well-posedness
   (`posDef_darcyFDOperator`, `darcyFD_unique_solution`), and spatially forced Lorenz '96 energy
   balance (`hasDerivAt_lorenz96SpatialEnergy`, `lorenz96SpatialEnergyRate_le`), informative
   exponential-Toeplitz covariance SPD proof (`posDef_lorenz96InformativeCov`), and empirical
   standard-deviation radicand erratum (`lorenz96EmpiricalStd_erratum_witness`).

## Formalization Notes

This document records localized mathematical discrepancies identified in the compiled source of
Arne Bouillon and Oliver R. A. Dunbar, *Likelihood-informed dimension reduction across tempered
Bayesian posteriors* (`main.tex`, `arXiv:2605.21717v1`). Every item
below is a local, repairable discrepancy: we provide a formal counterexample under standard Lean
axioms together with the sharp repaired statement, and all downstream results in the paper hold
unconditionally under the repairs.

1. **Off-by-one pseudo-time indexing in Example 1 (`ex:eki`, `main.tex:161, 165`, `arXiv:2605.21717v1`)**
   - *Source text*: The ensemble updates run for $n = 0, \dots, N-1$ (`main.tex:149`), the step
     sizes satisfy $\sum_{n=0}^N \Delta t_n = 1$ with $\Delta t_n > 0$ (`main.tex:161`), and the
     tempering schedule is written $\alpha_k \coloneqq \sum_{n=1}^k \Delta t_n$ (`main.tex:165`),
     followed by the claim $\alpha_N = 1$ (`main.tex:167`).
   - *Discrepancy*: Under $\Delta t_n > 0$ and $\sum_{n=0}^N \Delta t_n = 1$, omitting the $n = 0$
     term yields $\alpha_N = 1 - \Delta t_0 < 1$.
   - *Formal disproof*: `Papers.arxiv_2605_21717.eki_pseudoTime_indexing_erratum` in
     `Papers/arxiv-2605.21717/EnsembleAndCES.lean`.
   - *Repair*: Summing the $N$ update increments $\Delta t_0, \dots, \Delta t_{N-1}$ with
     $\sum_{n=0}^{N-1} \Delta t_n = 1$ and $\alpha_k \coloneqq \sum_{n=0}^{k-1} \Delta t_n$ yields
     $\alpha_0 = 0$, $\alpha_N = 1$, and $0 \le \alpha_k \le \alpha_{k+1} \le 1$, proved in
     `Papers.arxiv_2605_21717.eki_pseudoTime_repaired`.

2. **Normalizing integral variable in `eq:bip:approx-post` (`main.tex:190`, `arXiv:2605.21717v1`)**
   - *Source text*: Equation `eq:bip:approx-post` writes
     $$\pi^*_{X\mid Y}(x\mid y) \coloneqq \frac{\pi^*_{Y\mid X}(y\mid x)\pi_X(x)}{\int \pi^*_{Y\mid X}(y'\mid x)\pi_X(x)\,\mathrm{d}y'} = \frac{\pi^*_{Y\mid X}(y\mid x)\pi_X(x)}{\pi_{Y_s}(y_s)}.$$
   - *Discrepancy*: Integrating over $y'$ at fixed $x$ evaluates to $\pi_X(x)$ (since
     $\int \pi^*_{Y\mid X}(y'\mid x)\,\mathrm{d}y' = 1$ for normalized likelihoods), which in
     general differs from $\pi_{Y_s}(y_s)$. On a 1D standard Gaussian model
     ($G = \mathrm{id}$, $\Gamma = 1$, $\pi_X = \mathcal{N}(0, 1)$, $x = y = 0$), the $y'$-integral
     gives $(2\pi)^{-1/2}$ whereas $\pi_Y(0) = (4\pi)^{-1/2}$.
   - *Formal disproof*: `Papers.arxiv_2605_21717.approxPost_denominator_counterexample` in
     `Papers/arxiv-2605.21717/InformationBounds.lean`.
   - *Repair*: Integrating over the parameter variable $x'$,
     $\int \pi^*_{Y\mid X}(y\mid x')\pi_X(x')\,\mathrm{d}x' = \pi_{Y_s}(y_s)$, gives the exact
     normalizing constant and a valid probability measure, proved in
     `Papers.arxiv_2605_21717.reducedPosterior_normalizing_partition` and
     `Papers.arxiv_2605_21717.isProbabilityMeasure_reducedPosterior`.

3. **Missing outer $\Gamma^{-1}$ factors in unwhitened complementary projection (Remark 3, `rem:tempered:out-α=0-diagnostic`, `main.tex:349`, `arXiv:2605.21717v1`)**
   - *Source text*: Remark 3 states "First note that
     $P_s = V_\perp (V_\perp^\top \Gamma V_\perp)^{-1} V_\perp^\top$ and so, this becomes
     $P_s = V_\perp V_\perp^\top$" when $\Gamma = I$.
   - *Discrepancy*: For a general non-diagonal $\Gamma \succ 0$,
     $P_s = \Gamma^{-1} - V_s (V_s^\top \Gamma V_s)^{-1} V_s^\top$ is not equal to
     $V_\perp (V_\perp^\top \Gamma V_\perp)^{-1} V_\perp^\top$; for
     $\Gamma = \bigl(\begin{smallmatrix} 2 & 1 \\ 1 & 2 \end{smallmatrix}\bigr)$ and the standard
     coordinate splitting $V_s = e_0$, $V_\perp = e_1$, the $(0, 1)$ entry of $P_s$ is $-1/3 \neq 0$.
   - *Formal disproof*: `Papers.arxiv_2605_21717.gammaOrthProj_ne_unwhitened_perp_formula` in
     `Papers/arxiv-2605.21717/AlphaLISBounds.lean`.
   - *Repair*: The exact general identity is
     $P_s = \Gamma^{-1} V_\perp (V_\perp^\top \Gamma^{-1} V_\perp)^{-1} V_\perp^\top \Gamma^{-1}$,
     proved in `Papers.arxiv_2605_21717.gammaOrthProj_eq_perp_proj`, which still simplifies to
     $P_s = V_\perp V_\perp^\top$ when $\Gamma = I$ (`Papers.arxiv_2605_21717.gammaOrthProj_one_eq_perp`).

4. **Stray $\bar{C}/2$ prefactor in Remark 3 (`rem:tempered:out-α=0-diagnostic`, `main.tex:351`, `arXiv:2605.21717v1`)**
   - *Source text*: Following Definition 3 (`eq:tempered:J`, `main.tex:340`), which defines
     $J(V_s)$ without a $\bar{C}/2$ prefactor, Remark 3 (`main.tex:351`) writes that for
     $\alpha = 0$ and $\Gamma = I$, "$J(V_s)$ becomes
     $\frac{\bar{C}}{2}\mathrm{Tr}[\int \nabla G(x)^\top P_s P_s \nabla G(x)\pi(x)\,\mathrm{d}x] =
     \frac{\bar{C}}{2}\mathrm{Tr}[V_\perp^\top H_{\bar{Y}} V_\perp]$."
   - *Discrepancy*: The factor $\bar{C}/2$ belongs to the KL upper bound $\frac{\bar{C}}{2} J(V_s)$
     rather than $J(V_s)$ itself. On `Fin 1` with $\pi_0 = \mathcal{N}(0, 1)$ ($\bar{C} = 1$),
     $G = \mathrm{id}$, $\Gamma = 1$, $V_s = 0$, $V_\perp = 1$, one has $J_0(V_s) = 1$ while
     $\frac{\bar{C}}{2}\mathrm{Tr}(V_\perp^\top H_{\bar{Y}} V_\perp) = 1/2$.
   - *Formal disproof*: `Papers.arxiv_2605_21717.outputObjectiveJ_zero_one_ne_half_C_bar_erratum`
     in `Papers/arxiv-2605.21717/AlphaLISBounds.lean`.
   - *Repair*: Removing the stray prefactor gives
     $J_0(V_s) = \mathrm{Tr}(V_\perp^\top H_{\bar{Y}} V_\perp)$, proved in
     `Papers.arxiv_2605_21717.outputObjectiveJ_zero_one`.

5. **Missing square on $W_2(\pi, \pi^*)$ in Section 3.1 (`sec:results`, `main.tex:438`, `arXiv:2605.21717v1`)**
   - *Source text*: The closed-form Gaussian Wasserstein formula (`main.tex:438`) is written
     $$W_2(\pi, \pi^*) = \|\mu - \mu^*\|^2 + \mathrm{Tr}\bigl[\Sigma + \Sigma^* - 2\sqrt{\sqrt{\Sigma}\,\Sigma^*\,\sqrt{\Sigma}}\,\bigr].$$
   - *Discrepancy*: The right-hand side is the *squared* 2-Wasserstein (Bures–Wasserstein)
     distance $W_2(\pi, \pi^*)^2$, not $W_2(\pi, \pi^*)$. On the 2D linear-Gaussian problem
     $\Gamma_0 = \Gamma = A = I_2$, $r = s = 1$, $y^\dagger = (0, 4)$, the right-hand side is at
     least $4 > 1$, so $W_2(\pi, \pi^*) \neq W_2(\pi, \pi^*)^2$.
   - *Formal disproof*: `Papers.arxiv_2605_21717.wasserstein_linearGaussian_unsquared_erratum` in
     `Papers/arxiv-2605.21717/LinearGaussianModel.lean`.
   - *Repair*: Squaring the left-hand side yields the exact Bures–Wasserstein identity
     $W_2(\pi, \pi^*)^2 = \|\mu - \mu^*\|^2 + \mathrm{Tr}[\Sigma + \Sigma^* -
     2\sqrt{\sqrt{\Sigma}\Sigma^*\sqrt{\Sigma}}]$, proved in
     `Papers.arxiv_2605_21717.wasserstein_linearGaussian_sq_eq`.

6. **Reversed subtraction inside empirical standard deviation in Section 4.1 (`sec:ces:lorenz`, `main.tex:1003`, `arXiv:2605.21717v1`)**
   - *Source text*: Equation `main.tex:1003` defines
     $$\mathrm{std}(u; F, u^{(0)}, T) \coloneqq \left(\mathrm{mean}(u; f, u^{(0)}, T)^2 - \frac{1}{T}\int_0^T u(t; F, u^{(0)})^2\,\mathrm{d}t\right)^{1/2}.$$
   - *Discrepancy*: By Jensen's inequality (or expanding
     $\frac{1}{T}\int_0^T (u(t) - \bar{u})^2\,\mathrm{d}t \ge 0$), the expression inside the square
     root is always non-positive and strictly negative for any non-constant trajectory (for
     instance, the unforced Lorenz '96 solution $u_i(t) = e^{-t}$ on $[0, 1]$).
   - *Formal disproof*: `Papers.arxiv_2605_21717.lorenz96EmpiricalStd_erratum_witness` in
     `Papers/arxiv-2605.21717/NumericalModels.lean`.
   - *Repair*: Reversing the difference gives the non-negative empirical variance
     $\frac{1}{T}\int_0^T u(t)^2\,\mathrm{d}t - \mathrm{mean}(u)^2 =
     \frac{1}{T}\int_0^T (u(t) - \mathrm{mean}(u))^2\,\mathrm{d}t \ge 0$, proved in
     `Papers.arxiv_2605_21717.lorenz96EmpiricalVar_eq_sub_sq`.

7. **Omitted vector factor $\widetilde{v}_s$ on $\bar{A}_0$ in Appendix B.3 (`sec:opt:nepv`, `main.tex:1403`, `arXiv:2605.21717v1`)**
   - *Source text*: Equation `main.tex:1403` writes
     $$A([\widetilde{V}_{s-1}\; \widetilde{v}_s])\widetilde{v}_s = \bar{A}_0 + \bar{A}(\widetilde{V}_{s-1})\widetilde{v}_s + \bar{A}(\widetilde{v}_s)\widetilde{v}_s.$$
   - *Discrepancy*: $\bar{A}_0$ is a matrix whereas the other terms are vectors; even in dimension
     $1$ (identifying $1\times 1$ matrices with scalars), taking $\pi_0 = \delta_0$, $G = 0$,
     $J = 1$, $\alpha = 0$, $V_{\mathrm{prev}}$ empty, and $v_s = -1$ gives left-hand side $0$
     versus right-hand side $1 + 0 + 1 = 2 \neq 0$.
   - *Formal disproof*: `Papers.arxiv_2605_21717.not_outputDiagA_incr_mulVec_without_vec` in
     `Papers/arxiv-2605.21717/OutputOpt.lean`.
   - *Repair*: Restoring the factor $\widetilde{v}_s$ gives
     $A([\widetilde{V}_{s-1}\; \widetilde{v}_s])\widetilde{v}_s = \bar{A}_0\widetilde{v}_s +
     \bar{A}(\widetilde{V}_{s-1})\widetilde{v}_s + \bar{A}(\widetilde{v}_s)\widetilde{v}_s$, proved
     in `Papers.arxiv_2605_21717.outputDiagA_incr_mulVec` and feeding directly into
     `Papers.arxiv_2605_21717.incr_nepv_step3_eq`.
