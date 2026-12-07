# Globally Solving Unbalanced Optimal Transport and Density Control for Gaussian Distributions

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Haruto Nakashima, Siddhartha Ganguly, and Kenji Kashima**, *"Globally Solving Unbalanced Optimal Transport and Density Control for Gaussian Distributions"* (`arXiv:2605.04246`).

## Formalization Notes

The notes below record algebraic and sign discrepancies encountered while formalizing the compiled TeX source of Haruto Nakashima, Siddhartha Ganguly, and Kenji Kashima, *"Globally Solving Unbalanced Optimal Transport and Density Control for Gaussian Distributions"* (`arXiv:2605.04246`), together with their repaired Lean formulations and compiling counterexamples under the paper's standing assumptions.

---

### 1. Dimension Constant in Finite-Dimensional EUOT (Section 3.2.1, Eq. (3.11))

- **Compiled source statement**: In the finite-dimensional reduction Eq. (3.11) of Problem 3 (Section 3.2.1), the mass-dependent scalar term is defined as
  $$\bar{\psi}(c) := c(\sigma + 2\gamma)\left(\log c - 1 - \frac{d}{2}\right) + \frac{c(\sigma + \gamma)}{2}\bigl(\log\det\Sigma_\alpha + \log\det\Sigma_\beta - 2\log(c_\alpha c_\beta)\bigr) + \sigma c_\alpha c_\beta + \gamma(c_\alpha + c_\beta),$$
  whose linear-in-$d$ contribution is $-c(\frac{\sigma}{2} + \gamma)d$.
- **Note**: Expanding the joint Gaussian relative entropy $\sigma D_{\mathrm{KL}}(\pi^{\mathrm{G}} \Vert \alpha \otimes \beta)$ on $\mathbb{R}^{2d}$ contributes $-c \cdot \frac{\sigma}{2} \cdot (2d) = -c\sigma d$, while the two marginal Gaussian relative entropies $\gamma D_{\mathrm{KL}}(\pi_1^{\mathrm{G}} \Vert \alpha) + \gamma D_{\mathrm{KL}}(\pi_2^{\mathrm{G}} \Vert \beta)$ on $\mathbb{R}^d$ contribute $2 \cdot \left(-c \cdot \frac{\gamma}{2} \cdot d\right) = -c\gamma d$, giving $-c(\sigma + \gamma)d$ rather than $-c(\frac{\sigma}{2} + \gamma)d$ (a difference of $\frac{c\sigma d}{2}$ whenever $c > 0$, $\sigma > 0$, and $d \ge 1$).
- **Lean repair and counterexample (`Papers/arxiv_2605_04246/EUOT.lean`)**:
  - Repaired scalar function and exact evaluation: `Papers.arxiv_2605_04246.euotPsi` and `Papers.arxiv_2605_04246.toReal_euotObjective_jointGaussian`.
  - Exact algebraic offset against the printed formula `euotPsiPaper`: `Papers.arxiv_2605_04246.euotPsiPaper_eq_euotPsi_add` (`euotPsiPaper ref σ γ c = euotPsi ref σ γ c + c * σ * (d : ℝ) / 2`).
  - Compiling counterexample under all standing assumptions ($d = 1$, $\alpha = \beta = \mathcal{N}(0, 1)$, $\sigma = \gamma = c = 1$, $\pi = \mathcal{N}(0, I_2)$): `Papers.arxiv_2605_04246.euotPsiPaper_discrepancy_counterexample` (`euotObjective = 2`, whereas the printed formula evaluates to $5/2 \neq 2$).

---

### 2. Outer Penalty Factor on $\psi(c)$ in Reduced Gaussian UDC (Section 4.1, Eq. (4.7a))

- **Compiled source statement**: In the finite-dimensional Gaussian UDC reduction Eq. (4.7a) (Section 4.1), the outer mass-dependent term is written as $+ \gamma \psi(c)$, while the subsequent text states that $\psi(c)$ is defined as in the UOT case (Section 3.2).
- **Note**: Because $\psi(c)$ in Section 3.2 already carries an overall factor of $\gamma$ from $\gamma D_{\mathrm{KL}}(\pi_1 \Vert \alpha) + \gamma D_{\mathrm{KL}}(\pi_T \Vert \beta)$, writing $+ \gamma \psi(c)$ scales the mass term by $\gamma^2$ rather than $\gamma$ whenever $\gamma \neq 1$ and $\psi(c) \neq 0$. Consistently, the lifted total problem in Section 4.1 and the scalar reduction in Section 4.3 write $+ \psi(c)$ without the extra $\gamma$.
- **Lean repair and counterexample (`Papers/arxiv_2605_04246/UDCLifted.lean`)**:
  - Repaired objective and exact Gaussian feedback identity: `Papers.arxiv_2605_04246.udcFeedbackTotalCost` and `Papers.arxiv_2605_04246.toReal_udcObjective_feedbackTrajectory`.
  - Compiling counterexample under all standing assumptions ($d = d' = 1$, $T = 2$, $\alpha = \beta = \mathcal{N}(0, 1)$, $A = 1$, $B = 0$, $\gamma = 2$, $c = 1$, stationary unit-Gaussian trajectory): `Papers.arxiv_2605_04246.udcReducedPaperGammaPsi_discrepancy` (`udcObjective = 0`, whereas replacing $+ \psi(c)$ by $+ \gamma \psi(c)$ yields $-2 \neq 0$).

---

### 3. Intermediate KKT Stationarity Sign and Schur Factorization Display in Theorem 5 (Section 4.3)

- **Compiled source statement**: In the proof of Theorem 5 (Section 4.3), the stationarity conditions with respect to $S_t$ and $Y_t$ are stated as
  $$B^\top L_t A + M_t^{01} = 0, \qquad I - B^\top L_t B + M_t^{00} = 0,$$
  the subsequent LMI block factorization writes $\begin{bmatrix} I & S_t\Sigma_t^{-1} \\ O & I \end{bmatrix}\begin{bmatrix} Y_t - S_t\Sigma_t^{-1} & O \\ O & \Sigma_t \end{bmatrix}\begin{bmatrix} I & O \\ \Sigma_t^{-1} & I \end{bmatrix}$, and the concluding display writes $Y_t - S_t^\top \Sigma_t^{-1} S_t = O$.
- **Note**:
  1. In the stationarity conditions for $Y_t$ and $S_t$, any Lagrangian multiplier convention giving $+1$ as the relative sign between $B^\top L_t A$ and $M_t^{01}$ in $B^\top L_t A + M_t^{01} = 0$ also gives $+1$ as the relative sign between $-B^\top L_t B$ and $-M_t^{00}$, yielding $I - B^\top L_t B - M_t^{00} = 0$ (`- M_t^{00}` rather than `+ M_t^{00}`). Along an optimizer with non-stationary feedback gain ($S_t \neq 0$), no matrices $(L_t, M_t)$ under any multiplier sign convention can simultaneously satisfy complementary slackness, $B^\top L_t A + M_t^{01} = 0$, and $I - B^\top L_t B + M_t^{00} = 0$.
  2. In the LMI block factorization and concluding Schur-complement displays, $Y_t - S_t \Sigma_t^{-1}$, $\Sigma_t^{-1}$ (in the lower-left block of the right factor), and $Y_t - S_t^\top \Sigma_t^{-1} S_t$ omit or swap the transpose factor $S_t^\top$ required by $S_t \in \mathbb{R}^{d' \times d}$, $Y_t \in \mathbb{R}^{d' \times d'}$, $\Sigma_t \in \mathbb{R}^{d \times d}$ (as written elsewhere in the proof of Theorem 5).
  3. The statement of Theorem 5 itself ($\Sigma_t^u = Y_t - S_t \Sigma_t^{-1} S_t^\top = O$) holds unchanged because the complementary slackness relation annihilates the $M_t^{00}$ term regardless of its sign.
- **Lean repair and counterexample (`Papers/arxiv_2605_04246/UDCDeterministic.lean`)**:
  - Repaired Schur factorization, KKT conditions, and Theorem 5: `Papers.arxiv_2605_04246.lmi_block_schur_factorization`, `Papers.arxiv_2605_04246.udc_kkt_conditions_of_posDef_cov`, and `Papers.arxiv_2605_04246.udc_deterministic_policy_of_posDef_cov`.
  - Compiling counterexample under all standing assumptions ($d = d' = 1$, $T = 2$, $A = B = 1$, $\gamma = 8$, $\Sigma_\alpha = 4/5$, $\Sigma_\beta = 8$, global minimizer $\Sigma_1 = 1, \Sigma_2 = 4, S_1 = Y_1 = 1$): `Papers.arxiv_2605_04246.udcStationaryCond_sign_discrepancy`.

---

### 4. Entropy Normalization Constant, Outer $\gamma\psi(c)$ Factor, and $\frac{1}{2}$ Log-Determinant Coefficient in MaxEnt UDC (Section 5.2, Eqs. (5.2), (5.3), and (5.5))

- **Compiled source statement**: Following Theorem 6, Eq. (5.2) writes the Gaussian MaxEnt UDC objective with entropy term $-\frac{\varepsilon}{2}\log\det(\Sigma_t^u)$ inside $c[\cdots]$ and outer term $+ \gamma \psi(c)$, while the lifted reformulation Eq. (5.3) and its Schur-complement relaxation Eq. (5.5) write $-\varepsilon \log\det\Sigma_t^u$ (without the factor $\frac{1}{2}$) and $+ \gamma \psi(c)$.
- **Note**:
  1. For a nondegenerate affine-Gaussian control kernel $U_t(\cdot \mid x_t) = \mathcal{N}(K_t(x_t - m_t) + v_t, \Sigma_t^u)$ on $\mathbb{R}^{d'}$, the differential entropy defined inline in Section 2.1 is $H(U_t(\cdot \mid x_t)) = \frac{d'}{2}(1 + \log(2\pi)) + \frac{1}{2}\log\det\Sigma_t^u$. Integrating against $\pi_t$ of total mass $c$ contributes $-c(T - 1)\frac{\varepsilon d'}{2}(1 + \log(2\pi)) - c\sum_{t=1}^{T-1}\frac{\varepsilon}{2}\log\det\Sigma_t^u$. Because total mass $c$ is an optimization variable in Problem 4, omitting $-c(T - 1)\frac{\varepsilon d'}{2}(1 + \log(2\pi))$ alters the $c$-dependence of the objective (in addition to the outer $+ \gamma \psi(c)$ vs. $+ \psi(c)$ discrepancy from Item 2).
  2. Passing from Eq. (5.2) to Eqs. (5.3) and (5.5) drops the factor $\frac{1}{2}$ on $-\frac{\varepsilon}{2}\log\det\Sigma_t^u$, changing the value whenever $\det\Sigma_t^u \neq 1$.
- **Lean repair and counterexamples (`Papers/arxiv_2605_04246/MaxEntUDC.lean`, `Papers/arxiv_2605_04246/MaxEntUDCExistence.lean`)**:
  - Exact finite-dimensional MaxEnt UDC objective and evaluation: `Papers.arxiv_2605_04246.maxEntFeedbackTotalCost` and `Papers.arxiv_2605_04246.maxEntUDCObjective_feedbackTrajectory`.
  - Exact algebraic difference identities and compiling counterexamples under all standing assumptions ($d = d' = 1$, $T = 2$, $\varepsilon > 0$, $\gamma > 0$): `Papers.arxiv_2605_04246.maxEntFeedbackTotalCost_sub_paper`, `Papers.arxiv_2605_04246.maxEntGaussPaperTotalCost_sub_reformPaper`, `Papers.arxiv_2605_04246.maxEntGaussPaper_discrepancy_counterexample`, and `Papers.arxiv_2605_04246.maxEntReformPaper_half_factor_counterexample`.
  - Both the exact variational relaxation (`Papers.arxiv_2605_04246.exists_minimizer_maxEntRelaxed`, `Papers.arxiv_2605_04246.maxEnt_relaxation_tight`, `Papers.arxiv_2605_04246.exists_minimizer_maxEntUDC`) and the literal printed relaxation Eq. (5.5) (`Papers.arxiv_2605_04246.exists_minimizer_maxEntRelaxedPaper`, `Papers.arxiv_2605_04246.maxEnt_relaxation_tight_paper`) are proved via unified positive-entropy-weight theorems (`maxEntRelaxedParamExtendedCost`).

## Source & Attribution

- **Title**: *Globally Solving Unbalanced Optimal Transport and Density Control for Gaussian Distributions*
- **Author(s)**: Haruto Nakashima, Siddhartha Ganguly, Kenji Kashima
- **Copyright**: Copyright © 2026 Haruto Nakashima, Siddhartha Ganguly, Kenji Kashima (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2605.04246 (`arXiv:2605.04246v1`); arXiv math.OC (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Namespace**: All paper-specific types, definitions, lemmas, and theorems reside in `namespace Papers.arxiv_2605_04246` and are exported via `Papers/arxiv_2605_04246.lean`.
- **Canonical Upstream Foundations**: Euclidean state and control spaces (`EuclideanSpace ℝ (Fin d)`), positive-definite and positive-semidefinite matrices (`Matrix.PosDef`, `Matrix.PosSemidef`, `CFC.sqrt`, `Matrix.hermitianPseudoInverse`), multivariate Gaussian measures and densities (`TauCeti.Probability.multivariateGaussian`, `TauCeti.Probability.multivariateGaussianPDFReal`), Kullback–Leibler divergence and chain rule (`InformationTheory.klDiv`, `TauCeti.klDiv_compProd_eq_add_lintegral`), differential entropy (`InformationTheory.diffEntropy`), and Bures–Wasserstein couplings (`TauCeti.gaussianWassersteinSq`, `MeasureTheory.gelbrich_le_integral_norm_sub_sq`).
- **Numerical Section Scope**: All mathematical problem instances in Section 6 (`uotCase1Ref`, `uotCase2Ref`, `udcSimRef`, `udcSimSys`, `maxEntSimSys`, `maxEntSimRef`) are formalized and verified non-vacuous; empirical floating-point solver outputs and plotted trajectories generated via Python/`cvxpy` in Table 1 and Figures 1–4 are computational illustrations outside theorem scope.
- **Statement Discrepancies**: Four algebraic/sign discrepancies in displayed finite-dimensional reduction and proof formulas (Section 3.2.1 Eq. (3.11), Section 4.1 Eq. (4.7a), the KKT proof displays of Theorem 5 in Section 4.3, and Section 5.2 Eqs. (5.2), (5.3), and (5.5)) are repaired with exact algebraic identities and compiling counterexamples documented in `## Formalization Notes`.

## Module Map

| Module | Contents |
|:--- |:--- |
| `Papers/arxiv_2605_04246/Measures.lean` | Finite second-moment positive Radon measures (`HasFiniteSecondMoment`), `totalMass`, `normalizeMeasure`, `unbalancedGaussian`, automatic covariance positive-definiteness under Lebesgue absolute continuity, and unbalanced Gaussian relative-entropy formulas and projection inequalities. |
| `Papers/arxiv_2605_04246/Setup.lean` | Problem data and variational formulations (§2, §3.2.1 & §5): `ReferenceGaussianPair`, scalar mass objective `uotPsi` and closed-form minimizer `optimalMassFormula`, Euclidean differential entropy `diffEntropyEuclidean` and conditional negative entropy `expectedNegDiffEntropy`, `uotObjective` (Problem 1), `udcObjective` (Problem 2), `euotObjective` (Problem 3), `LinearControlSystem`, `ControlPolicy`, `stateTrajectory`, `IsAdmissibleUDC`, and `maxEntUDCObjective` (Problem 4). |
| `Papers/arxiv_2605_04246/UOT.lean` | Static UOT Gaussian reduction (§3.1): Bures–Wasserstein affine transport lower bound (Proposition 2), Gaussian relative-entropy minimization (Proposition 3), and affine-Gaussian coupling optimality and uniqueness characterization (Theorem 1). |
| `Papers/arxiv_2605_04246/UOTAlgorithm.lean` | Finite-dimensional UOT decomposition, inner convex subproblem solvability (§3.2), closed-form optimal mass (Corollary 1), global optimality of Algorithm 1 (Theorem 2), and global UOT minimizer existence (§3, Proposition 1). |
| `Papers/arxiv_2605_04246/EUOT.lean` | Entropic UOT (§3.2.1 & §6.1/§6.3): joint Gaussian reduction (Theorem 3), finite-dimensional EUOT objective (`euotMeanCost`, `euotCovCost`, `euotPsi`), exact vs. printed $\bar{\psi}(c)$ comparison (`euotPsiPaper_discrepancy_counterexample`), global EUOT minimizer existence (`exists_euot_minimizer`), and Section 6.1/6.3 test cases (`uotCase1Ref`, `uotCase2Ref`). |
| `Papers/arxiv_2605_04246/UDCKernel.lean` | Measurable affine-Gaussian Markov kernels (`affineGaussianKernel`), joint Gaussian kernel-measure composition (`compProd_affineGaussianKernel`), linear-step state pushforward, and exact quadratic control cost integration. |
| `Papers/arxiv_2605_04246/UDC.lean` | Dynamical UDC Gaussian restriction (§4.1): empirical moments (`udcStateMean`, `udcStateCov`, `udcControlMean`, `udcControlCov`, `udcCrossCov`), pseudoinverse feedback synthesis (`udcGaussianInit`, `udcGaussianPolicy`), trajectory moment matching (Lemma 1), and UDC Gaussian optimality (Theorem 4). |
| `Papers/arxiv_2605_04246/UDCLifted.lean` | Finite-dimensional Gaussian feedback formulation and covariance-steering SDP lifting (§4.1): `UDCFeedbackTrajectory`, `UDCLiftedTrajectory`, `IsFeasibleUDCLifted`, `IsPosDefEndpointUDCLifted`, lossless Schur-complement reparametrization (`toLifted`, `toFeedback`), and Section 4.1 Eq. (4.7a) outer $\gamma\psi(c)$ comparison (`udcReducedPaperGammaPsi_discrepancy`). |
| `Papers/arxiv_2605_04246/UDCExistence.lean` | Lifted UDC SDP coercivity, sublevel compactness, and minimizer existence (§4.2–4.3): Proposition 4 (`exists_minimizer_udcLifted`, `exists_minimizer_udcTotal`), Corollary 2 (`exists_minimizer_udc`), and Corollary 3 / Algorithm 2 global optimality (`udcAlgorithm_optimal`, `totalMass_eq_optimalMassFormula_of_isOptimalUDC`). |
| `Papers/arxiv_2605_04246/UDCDeterministic.lean` | KKT adjoint trajectory and block LMI multipliers (§4.3), Schur block factorization, deterministic affine policy optimality under positive-definite state covariances (Theorem 5, `udc_deterministic_policy_of_posDef_cov`), unconditional `T = 2` determinism (`udc_deterministic_policy_horizon_two`), stationarity sign note (`udcStationaryCond_sign_discrepancy`), and Section 6.2 benchmark (`udcSimRef`, `udcSimSys`, `udcSim_exists_deterministic_optimal`). |
| `Papers/arxiv_2605_04246/MaxEntUDC.lean` | Maximum-entropy UDC (§5.1–5.2): variational Gaussian reduction (Theorem 6, `maxEntUDCObjective_udcGaussian_le`), exact Gaussian feedback evaluation (`maxEntUDCObjective_feedbackTrajectory`), rank-constrained and Schur-relaxed lifted formulations (`MaxEntUDCLiftedTrajectory`, `maxEntFeedbackReformEquiv`), automatic horizon-wide state-covariance positive-definiteness (`posDef_cov_of_isPosDefMaxEntRelaxed`), and printed-formula discrepancy counterexamples. |
| `Papers/arxiv_2605_04246/MaxEntUDCExistence.lean` | Strict determinant monotonicity (§5.3, Lemma 2, `det_lt_det_add_of_posDef_posSemidef`), relaxed MaxEnt UDC minimizer existence (Proposition 5, `exists_minimizer_maxEntRelaxed`, `exists_minimizer_maxEntRelaxedPaper`), lossless relaxation tightness (Theorem 7, `maxEnt_relaxation_tight`, `maxEnt_relaxation_tight_paper`), global MaxEnt UDC minimizer existence (Corollary 4, `exists_minimizer_maxEntUDC`), and Section 6.4 2D `T = 50` benchmark (`maxEntSimSys`, `maxEntSimRef`, `maxEntSim_nonvacuity`). |

## Source-to-Lean Correspondence

| Source Item (`arXiv:2605.04246`) | Lean Declaration(s) (`Papers.arxiv_2605_04246`) |
|:--- |:--- |
| Problem 1 (§2.1) | `uotObjective` |
| Problem 2 (§2.2) | `LinearControlSystem`, `ControlPolicy`, `stateTrajectory`, `IsAdmissibleUDC`, `admissibleUDC_nonempty`, `udcObjective` |
| Proposition 1 (§3) | `uotObjective_zero_lt_top`, `tendsto_uotEntropyRecession_atTop`, `exists_uot_minimizer` |
| Proposition 2 (§3.1) | `uotTransportMatrix`, `uotAffineMap`, `affineGaussianCoupling`, `isLeast_transport_cost_uotMomentCouplingSet`, `sInf_transport_cost_uotMomentCouplingSet` |
| Proposition 3 (§3.1) | `klDiv_unbalancedGaussian_eq_sub_diffEntropyEuclidean`, `gaussian_minimizes_kl` |
| Theorem 1 (§3.1) | `momentMatchedAffineGaussianPlan`, `uotObjective_momentMatchedAffineGaussianPlan_le`, `uotObjective_eq_momentMatchedAffineGaussianPlan_iff` |
| Corollary 1 (§3.2) | `optimalMassFormula`, `strict_min_mass_objective`, `totalMass_eq_optimalMassFormula_of_isUOTMinimizer` |
| Algorithm 1 & Theorem 2 (§3.2) | `exists_uotSubproblem_minimizer`, `uotSubproblemOptVal`, `uotAlgorithmPlan`, `uotObjective_uotAlgorithmPlan_le` |
| Problem 3, Theorem 3, & Eq. (3.11) (§3.2.1) | `euotObjective`, `momentMatchedJointGaussianPlan`, `euotObjective_momentMatchedJointGaussianPlan_le`, `toReal_euotObjective_jointGaussian`, `exists_euot_minimizer` |
| Lemma 1 (§4.1) | `udcGaussianInit`, `udcGaussianPolicy`, `isAdmissibleUDC_udcGaussian`, `udc_moment_match` |
| Theorem 4 (§4.1) | `udcObjective_udcGaussian_le` |
| Lifted UDC SDP, Eq. (4.7a) & total problem (§4.1) | `toReal_udcObjective_feedbackTrajectory`, `IsFeasibleUDCLifted`, `UDCFeedbackTrajectory.toLifted`, `UDCLiftedTrajectory.toFeedback`, `IsFeasibleUDCLifted.toLifted_toFeedback` |
| Proposition 4 (§4.2) | `isClosed_feasibleUDCLifted`, `lowerSemicontinuous_udcLiftedExtendedCost`, `isCompact_sublevel_udcLifted`, `exists_minimizer_udcLifted`, `exists_minimizer_udcTotal` |
| Corollary 2 (§4.2) | `exists_minimizer_udc` |
| Corollary 3 & Algorithm 2 (§4.3) | `udcAlgorithmMass`, `udcAlgorithmInit`, `udcAlgorithmPolicy`, `udcAlgorithm_optimal`, `totalMass_eq_optimalMassFormula_of_isOptimalUDC` |
| Theorem 5 (§4.3) | `udc_kkt_conditions_of_posDef_cov`, `udc_deterministic_policy_of_posDef_cov`, `udc_deterministic_policy_of_isMin_extendedCost`, `udcAlgorithmPolicy_eq_dirac_of_posDef_cov` |
| Problem 4 (§5) | `maxEntUDCObjective`, `maxEntUDCObjective_eq_udcObjective_add` |
| Theorem 6 (§5.1) | `expectedNegDiffEntropy_udcGaussian_le`, `maxEntUDCObjective_udcGaussian_le` |
| MaxEnt Reformulations, Eqs. (5.2), (5.3), & (5.5) (§5.2) | `maxEntUDCObjective_feedbackTrajectory`, `MaxEntUDCLiftedTrajectory`, `IsFeasibleMaxEntReform`, `IsFeasibleMaxEntRelaxed`, `maxEntFeedbackReformEquiv` |
| Proposition 5 (§5.3) | `exists_minimizer_maxEntRelaxed`, `exists_minimizer_maxEntRelaxedPaper` |
| Lemma 2 (§5.3) | `det_lt_det_add_of_posDef_posSemidef` |
| Theorem 7 (§5.3) | `maxEnt_relaxation_tight`, `maxEnt_relaxation_tight_paper` |
| Corollary 4 (§5.3) | `exists_minimizer_maxEntUDC` |
| Numerical Problem Setups (§6.1, §6.2, §6.3, §6.4) | `uotCase1Ref`, `uotCase2Ref`, `uotCase1Ref_algorithm_nonvacuity`, `udcSimRef`, `udcSimSys`, `udcSim_exists_deterministic_optimal`, `maxEntSimSys`, `maxEntSimRef`, `maxEntSim_nonvacuity` |
