# Diagnostic Certificates of Data Quality and Regression Identifiability for Koopman Identification (`arXiv:2605.09545v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical definitions, theoretical guarantees, structural counterexamples, and submodular experimental-design results of `arXiv:2605.09545v1` in `namespace Papers.arxiv_2605_09545`.

## Formalization Notes

The notes below record statement discrepancies and formalization notes encountered when translating `main.tex` (`arXiv:2605.09545v1`) into Lean 4 under standard Lean axioms.

---

### 1. Section 5.1, Equations (16)–(17) (`main.tex`, lines 260–272): Noisy vs. Noiseless Empirical Projection Target

- **Source statement (`arXiv:2605.09545v1`, Section 5.1, lines 260–272)**:
  Section 5.1 defines the empirical projection target on the observed response matrix $\bar{Y}$ via
  $$K_N^\star = \arg\min_K \|\bar{Y} - \bar{\Phi} K\|_F^2$$
  and simultaneously writes the decomposition
  $$\bar{Y} = \bar{\Phi} K_N^\star + R_N + E, \qquad \bar{\Phi}^\top R_N = 0,$$
  before bounding $\|\widehat{K}_\lambda - K_N^\star\|_F$ in terms of $\|\bar{\Phi}^\top E\|_F$ and $\mathbb{E}[\|\widehat{K}_0 - K_N^\star\|_F^2 \mid \bar{\Phi}]$ for the least-squares estimator $\widehat{K}_0 = (\bar{\Phi}^\top \bar{\Phi})^{-1}\bar{\Phi}^\top \bar{Y}$.
- **Note**:
  First-order optimality for $K_N^\star = \arg\min_K \|\bar{Y} - \bar{\Phi} K\|_F^2$ requires $\bar{\Phi}^\top (\bar{Y} - \bar{\Phi} K_N^\star) = 0$. Substituting $\bar{Y} - \bar{\Phi} K_N^\star = R_N + E$ together with $\bar{\Phi}^\top R_N = 0$ forces $\bar{\Phi}^\top E = 0$ (moreover, when $\bar{\Phi}^\top \bar{\Phi} \succ 0$, minimizing over noisy $\bar{Y}$ makes $K_N^\star$ equal to $\widehat{K}_0$ itself rather than the noise-free target). Whenever the noise matrix $E$ has a nonzero component in the column space of $\bar{\Phi}$, no pair $(K_N^\star, R_N)$ can satisfy both equations simultaneously.
- **Lean disproof & amended formulation (`Papers/arxiv_2605_09545/ProjectionTarget.lean`, `RegressionStability.lean`)**:
  - `Papers.arxiv_2605_09545.projection_noisy_target_incompatibility` proves that minimizing $\|\bar{Y} - \bar{\Phi} K\|_F^2$ alongside $\bar{Y} = \bar{\Phi} K_N^\star + R_N + E$ and $\bar{\Phi}^\top R_N = 0$ implies $\bar{\Phi}^\top E = 0$.
  - `Papers.arxiv_2605_09545.projection_noisy_target_counterexample` exhibits a concrete $N = 2$ active standardized design (`spectralIsotropy counterexampleDesign 0 = 1`) and noise vector with $\bar{\Phi}^\top E \ne 0$ for which no such $(K_N^\star, R_N)$ exists.
  - `Papers.arxiv_2605_09545.olsTarget` and `Papers.arxiv_2605_09545.projResidual` define $K_N^\star = (\bar{\Phi}^\top \bar{\Phi})^{-1} \bar{\Phi}^\top \bar{Y}_0$ and $R_N = \bar{Y}_0 - \bar{\Phi} K_N^\star$ on the noiseless component $\bar{Y}_0$, satisfying $\bar{\Phi}^\top R_N = 0$ (`transpose_mul_projResidual_eq_zero`), unique global optimality for $\|\bar{Y}_0 - \bar{\Phi} K\|_F^2$ (`olsTarget_isMin_edmdcObjective`, `olsTarget_unique_min_edmdcObjective`), and $\bar{Y} = \bar{Y}_0 + E = \bar{\Phi} K_N^\star + R_N + E$ (`noisy_eq_phi_mul_olsTarget_add_projResidual_add_noise`), under which all ridge and OLS perturbation bounds in Section 5.1 hold as stated.

---

### 2. Section 5.2, Equations (25)–(28) (`main.tex`, lines 335–354): Matrix Bernstein vs. Matrix Chernoff Sample-Complexity Scaling

- **Source statement (`arXiv:2605.09545v1`, Section 5.2, lines 335–354)**:
  Section 5.2 considers independent standardized regressor samples satisfying $\lambda_{\min}(G_\rho) \ge \mu > 0$ and $\|\bar{\xi}_{\rho, k}\|_2 \le R$, introduces the two-sided operator-norm deviation event
  $$\left\| \frac{1}{N} \sum_{k=1}^N \bar{\xi}_{\rho, k} \bar{\xi}_{\rho, k}^\top - G_\rho \right\|_2 \le \frac{\mu}{2}$$
  to deduce $C_{\mathrm{reg}}^\rho(\mathcal{D}_N) \ge \mu / 2$, and states that a matrix Bernstein-type inequality yields sample complexity
  $$N \gtrsim \frac{R^2}{\mu} \log \frac{p}{\delta}$$
  to control the above deviation event with probability at least $1 - \delta$.
- **Note**:
  For centered summands $Z_k = \frac{1}{N}(\bar{\xi}_{\rho, k} \bar{\xi}_{\rho, k}^\top - G_\rho)$, the matrix variance proxy is bounded by $\frac{R^2}{N} G_\rho$, whose operator norm scales with $\|G_\rho\|_2$ rather than $\mu = \lambda_{\min}(G_\rho)$. On population-standardized coordinates, every diagonal entry of $G_\rho$ equals $1$, so $\|G_\rho\|_2 \ge 1$ even when $\mu \ll 1$. Consequently, controlling the two-sided operator-norm deviation event $\|\widehat{G}_N - G_\rho\|_2 \le \mu / 2$ requires $\Omega((R^2 \|G_\rho\|_2 / \mu^2) \log(p / \delta))$ samples rather than $O((R^2 / \mu) \log(p / \delta))$. By contrast, the one-sided lower spectral conclusion $C_{\mathrm{reg}}^\rho(\mathcal{D}_N) \ge \mu / 2$ *does* hold at the $O((R^2 / \mu) \log(p / \delta))$ sample complexity when proved directly via the lower-tail Matrix Chernoff inequality for positive-semidefinite summands.
- **Lean disproof & amended formulations (`Papers/arxiv_2605_09545/SamplingConcentration.lean`, `BernsteinRateCounterexample.lean`)**:
  - `Papers.arxiv_2605_09545.matrixBernstein_rate_discrepancy_counterexample` proves that for every constant $C > 0$, there exist $\mu_0 \in (0, 1/4)$, $N \ge 1$, and an i.i.d. standardized distribution on $\mathbb{R}^2$ ($p = 2$, $R = 2$, $\lambda_{\min}(G_\rho) = 2\mu_0$, $\delta = 1/20$) satisfying $N \ge C (R^2 / \lambda_{\min}(G_\rho)) \log(p / \delta)$ while $\mathbb{P}(\|\widehat{G}_N - G_\rho\|_2 \le \lambda_{\min}(G_\rho) / 2) \le 11/12 < 1 - \delta$.
  - `Papers.arxiv_2605_09545.matrixBernstein_sampleComplexity` proves the two-sided deviation event $\|\widehat{G}_N - G_\rho\|_2 \le \mu_0 / 2$ (and hence $C_{\mathrm{reg}}^\rho(\mathcal{D}_N) \ge \mu_0 / 2$) with probability at least $1 - \delta$ under the repaired sample-size bound $N \ge \frac{8 R^2 (\|G_\rho\|_2 + \mu_0 / 6)}{\mu_0^2} \log \frac{4p}{\delta}$.
  - `Papers.arxiv_2605_09545.matrixChernoff_sampleComplexity` proves the target spectral lower bound $C_{\mathrm{reg}}^\rho(\mathcal{D}_N) \ge \mu_0 / 2$ directly with probability at least $1 - \delta$ under $N \ge \frac{8 R^2}{\mu_0} \log \frac{p}{\delta}$.

---

### 3. Section 4.2, Equation (15), Section 5.1, Equation (23) & Section 5.3, Equation (31): Parameter Disambiguations

- **Radial coverage $C_{\mathrm{rad}}$ (`main.tex`, Section 4.2, line 247)**:
  Equation (15) defines the composite diagnostic profile $C_{\mathrm{GPE}} = \min\{C_{\mathrm{dir}}, C_{\mathrm{fr}}, C_{\mathrm{rad}}, C_{\mathrm{state}}/\tau_{\mathrm{state}}, C_{\mathrm{lift}}/\tau_{\mathrm{lift}}, C_{\mathrm{reg}}/\tau_{\mathrm{reg}}\}$, whereas Section 4.1 provides explicit formulas for $C_{\mathrm{dir}}$, $C_{\mathrm{fr}}$, and $C_{\mathrm{state}}$ without giving an inline formula for $C_{\mathrm{rad}}$. Accordingly, `Papers.arxiv_2605_09545.compositeGPE` takes `cRad : ℝ` alongside the other five certificate values.
- **Deterministic active-column subset $S$ in conditional OLS MSE (`main.tex`, Section 5.1, lines 305–316)**:
  Equation (23) states $\mathbb{E}[\|\widehat{K}_0 - K_N^\star\|_F^2 \mid \bar{\Phi}] \le \sigma^2 q p / (N C_{\mathrm{reg}}(\mathcal{D}_N))$ under a fixed active regressor dimension $p$. In `Papers/arxiv_2605_09545/RegressionStability.lean`, `condExp_olsEstimator_activeStdMatrix_edmdc_mse_le` formalizes the random-matrix EDMDc specialization on a deterministic active column finset `S` (`hS_eq : ∀ ω, activeCols (edmdcDesignMatrix ψ (X ω) (U ω)) θ = S`) via `stdSubmatrix` so the parameter matrix `Kstar` has a fixed column subtype, alongside the general matrix-level conditional-expectation theorems `condExp_olsEstimator_mse_le_of_condMoments`, `condExp_olsEstimator_mse_le`, and `condExp_olsEstimator_mse_le_comap` and fixed-design `integral_olsEstimator_activeStdMatrix_edmdc_mse_le`.
- **Standardized Schur-complement coupling constant $\gamma_\rho$ (`main.tex`, Section 5.3, line 378)**:
  Section 5.3 states $\lambda_{\min}(G_\rho) \ge \min\{\alpha, \beta\} / (1 + \gamma_\rho)^2$ from the unstandardized Loewner bounds $A_\rho \succeq \alpha I$ and $S_{U \mid \Psi, \rho} \succeq \beta I$ without writing out the formula for $\gamma_\rho$ across the diagonal standardization $G_\rho = D_\rho^{-1} \Sigma_\rho D_\rho^{-1}$. In `Papers/arxiv_2605_09545/SchurIdentifiability.lean`, we prove both the unstandardized bound $\lambda_{\min}(\Sigma_\rho) \ge \min\{\alpha, \beta\} / (1 + \|A_\rho^{-1} B_\rho\|_2)^2$ (`lambdaMin_popCenteredRegGram_ge`) and the standardized bound $\lambda_{\min}(G_\rho) \ge \min\{\alpha, \beta\} / (1 + \gamma_\rho)^2$ (`lambdaMin_popStdRegGram_ge`) with explicit `popStdCoupling` $\gamma_\rho = \max(1, \|\sigma_\rho\|_\infty)(1 + \|A_\rho^{-1} B_\rho\|_2) - 1$, which simplifies to $\|A_\rho^{-1} B_\rho\|_2$ whenever all coordinate standard deviations satisfy $\sigma_{\rho, j} \le 1$ (`popStdCoupling_eq_norm_of_stdDev_le_one`).

## Source & Attribution

- **Title**: *Diagnostic Certificates of Data Quality and Regression Identifiability for Koopman Identification*
- **Author(s)**: Yue Wu
- **Copyright**: Copyright © 2026 Yue Wu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2605.09545 (`arXiv:2605.09545v1`); arXiv math.OC (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All declarations in `Papers/arxiv_2605_09545/*.lean` are proved **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with **zero** external megatheorem axioms and **zero** unproven conjecture hypotheses.

- **Formalized scope (Sections 3, 4, 5, 6, and Appendix Figure A1)**:
  - **Section 3 (`EDMDc.lean`, `ActiveCoordinates.lean`)**: discrete-time controlled trajectories $x_{k+1} = f(x_k, u_k)$, stacked lifted and augmented EDMDc design matrices $\Psi$, $\Phi = [\Psi, U]$, $Y$, Frobenius objective $\|Y - \Phi K\|_F^2$, empirical column centering and variance screening, active standardized matrix $\bar{\Phi}$, exact scale factorization $\Phi = \mathbf{1}\mu_\Phi^\top + \bar{\Phi} D_\Phi$, rank characterizations, and unscreened Gram singularity under zero-variance columns.
  - **Section 4 (`DirectionalCoverage.lean`, `FrostmanCertificates.lean`, `Certificates.lean`)**: normalized trajectory displacements (filtering zero displacements before greedy angular separation), greedy and maximum $\delta$-separated direction counts, directional coverage $C_{\mathrm{dir}}$, Frostman-type empirical density and non-clustering certificate $C_{\mathrm{fr}}$, spectral isotropy certificates $C_{\mathrm{state}}, C_{\mathrm{lift}}, C_{\mathrm{reg}}$, principal-submatrix inequalities, a `Fin 4` non-interchangeability witness, and the bottleneck composite certificate $C_{\mathrm{GPE}}$ (with $C_{\mathrm{rad}}$ passed explicitly as a scalar argument because Equation (15) omits an inline formula for $C_{\mathrm{rad}}$; see `## Formalization Notes`).
  - **Section 5.1 & Appendix Figure A1 (`ProjectionTarget.lean`, `FisherInformation.lean`, `RegressionStability.lean`)**: active singular-value identity $\sigma_{\min}(\bar{\Phi}) = \sqrt{N C_{\mathrm{reg}}(\mathcal{D}_N)}$, algebraic incompatibility and repaired noiseless formulation of the empirical projection target $K_N^\star$ (`## Formalization Notes` Note 1), conditional Gaussian regression log-likelihood score mean/variance identities and Fisher-information spectral lower bound $\lambda_{\min}(\mathcal{I}_N) \ge N C_{\mathrm{reg}}(\mathcal{D}_N) / \lambda_{\max}(\Sigma_e)$, ridge estimator Frobenius perturbation bound, fixed-design and conditional-expectation least-squares MSE bounds $\mathbb{E}[\|\widehat{K}_0 - K_N^\star\|_F^2 \mid \bar{\Phi}] \le \sigma^2 q p / (N C_{\mathrm{reg}}(\mathcal{D}_N))$, and one-step stability boundary witnesses.
  - **Section 5.2 (`PopulationStandardization.lean`, `SamplingConcentration.lean`, `BernsteinRateCounterexample.lean`)**: population standardization $\bar{\xi}_\rho = D_\rho^{-1}(\xi - \mu_\rho)$, population second-moment matrix $G_\rho$, Weyl eigenvalue perturbation $C_{\mathrm{reg}}^\rho(\mathcal{D}_N) \ge \mu / 2$, Matrix Bernstein concentration with repaired variance-dependent sample complexity for the two-sided operator-norm deviation event, direct lower-tail Matrix Chernoff sample complexity $N \ge (8 R^2 / \mu) \log(p / \delta)$ for $C_{\mathrm{reg}}^\rho(\mathcal{D}_N) \ge \mu / 2$, and a compiling counterexample documenting the rate discrepancy between the two events (`## Formalization Notes` Note 2).
  - **Section 5.3 (`CompactIdentifiability.lean`, `SchurIdentifiability.lean`)**: compact $L^2(\Omega)$ identifiability bridge $A_\rho \succeq \alpha I$ under a positive density lower bound and linear independence modulo constants (both almost everywhere and on general compact sets $\Omega \subseteq \overline{\mathrm{int}(\Omega)}$), block Schur-complement congruence and spectral lower bound $\lambda_{\min}(G_\rho) \ge \min\{\alpha, \beta\} / (1 + \gamma_\rho)^2$ under conditional input residual excitation $S_{U \mid \Psi, \rho} \succeq \beta I$, end-to-end composition to finite-sample regression isotropy (`identifiability_to_sample_isotropy_of_ae`, `identifiability_to_sample_isotropy_of_isCompact`, `identifiability_to_sample_isotropy`), and a continuous probability-space non-vacuity witness on $[-1, 1]$.
  - **Section 5.4 (`LayerSeparation.lean`)**: four-point two-dimensional cross sample set $\mathcal{X} = \{(1, 0), (-1, 0), (0, 1), (0, -1)\}$ with quadratic dictionary $\psi(x) = [x_1, x_2, x_1^2, x_1 x_2, x_2^2]^\top$, proving $\Sigma_x = \frac{1}{2} I_2$ and $C_{\mathrm{state}} = 1$ while both unscreened and active-screened lifted and regression Gram spectra vanish for every control matrix $U$.
  - **Section 5.5 & Section 6 (`DOptimalSubmodular.lean`)**: positive definiteness, Loewner monotonicity, monotonicity, submodularity, polymatroid rank structure, and $(1 - 1/e)$ greedy maximization guarantee for $F(S) = \log\det(\epsilon I + \sum_{i \in S} \Phi_i^\top \Phi_i)$, contrasted with a concrete counterexample showing that minimum-eigenvalue Gram objectives ($\lambda_{\min}(\epsilon I + \sum_{i \in S} \Phi_i^\top \Phi_i)$) appearing in mixed IGPE-DOPT scoring are not submodular.
- **Unformalized empirical material (Section 7 & Appendix A–B)**: numerical ODE simulation tables, bootstrap confidence intervals, and runtime benchmarks on Duffing, Van der Pol, and Lorenz trajectories (except Appendix Figure A1's definitional singular-value identity, proved in `ProjectionTarget.lean`).

## Module Map

| Module | Contents |
|:--- |:--- |
| `Papers/arxiv_2605_09545/EDMDc.lean` | Controlled trajectories, lifted/EDMDc design matrices, Frobenius regression objective |
| `Papers/arxiv_2605_09545/ActiveCoordinates.lean` | Centering, variance screening, active standardization, scale factorization, unscreened singularity |
| `Papers/arxiv_2605_09545/DirectionalCoverage.lean` | Unit displacements, greedy/maximum separated counts, angular/chord separation, $C_{\mathrm{dir}}$ |
| `Papers/arxiv_2605_09545/FrostmanCertificates.lean` | Closed-ball empirical mass, Frostman density, multi-scale $C_{\mathrm{fr}}$, clustering witness |
| `Papers/arxiv_2605_09545/Certificates.lean` | $C_{\mathrm{state}}, C_{\mathrm{lift}}, C_{\mathrm{reg}}$, principal-submatrix bounds, `Fin 4` witness, $C_{\mathrm{GPE}}$ |
| `Papers/arxiv_2605_09545/ProjectionTarget.lean` | $\sigma_{\min}(\bar{\Phi}) = \sqrt{N C_{\mathrm{reg}}}$, noisy-target incompatibility, repaired `olsTarget` |
| `Papers/arxiv_2605_09545/FisherInformation.lean` | Conditional Gaussian regression model, score variance identity, Fisher Kronecker spectral bound |
| `Papers/arxiv_2605_09545/RegressionStability.lean` | Ridge Frobenius error bound, fixed-design & conditional OLS MSE bounds, boundary & non-vacuity witnesses |
| `Papers/arxiv_2605_09545/PopulationStandardization.lean` | Population mean/scale standardization, $G_\rho$, empirical Gram sample, Weyl perturbation |
| `Papers/arxiv_2605_09545/SamplingConcentration.lean` | Matrix Bernstein deviation & repaired sample complexity; direct Matrix Chernoff sample complexity |
| `Papers/arxiv_2605_09545/BernsteinRateCounterexample.lean` | Counterexample to $O((R^2/\mu)\log(p/\delta))$ sample complexity for two-sided norm deviation |
| `Papers/arxiv_2605_09545/CompactIdentifiability.lean` | Linear independence modulo constants and compact $L^2(\Omega)$ Loewner lower bound $A_\rho \succeq \alpha I$ |
| `Papers/arxiv_2605_09545/SchurIdentifiability.lean` | Block Schur complement, $S_{U \mid \Psi, \rho}$, standardized coupling $\gamma_\rho$, end-to-end sample bound |
| `Papers/arxiv_2605_09545/LayerSeparation.lean` | Four-point cross counterexample separating state coverage from lifted and regression spectra |
| `Papers/arxiv_2605_09545/DOptimalSubmodular.lean` | Submodular log-det D-optimal greedy $(1 - 1/e)$ bound and non-submodularity of $\lambda_{\min}$ Gram objectives |
