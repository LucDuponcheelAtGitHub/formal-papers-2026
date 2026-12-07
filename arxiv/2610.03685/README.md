# Boundary Inference for the Makeham Term in Mortality Models

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Silvio C. Patricio, *"Boundary inference for the Makeham term in mortality models"*, `arXiv:2610.03685v2` (`main.tex`).

All definitions, assumptions, lemmas, propositions, theorems, and concrete non-vacuity witnesses are formalized strictly **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with no external axiom extensions (`0` megatheorems, `0` conditional conjecture axioms).

## Source & Attribution

- **Title**: *Boundary inference for the Makeham term in mortality models*
- **Author(s)**: Silvio C. Patricio
- **Copyright**: Copyright © 2026 Silvio C. Patricio (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2610.03685 (`arXiv:2610.03685v2`); arXiv stat.ME (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

The formalization covers the entire mathematical theory in Sections 1–2 and Appendices A–D of `main.tex` under proportional exposure growth $e_{i,n} = n \bar{e}_i$ with independent Poisson death counts:

- **Core model, regularity conditions, and Fisher information (Section 2, Appendix A)**:
  Makeham population hazard $\bar{\mu}(x_i; \kappa, \theta) = \kappa + h(x_i, \theta)$, Poisson log-likelihood $\ell_n$, likelihood-ratio statistic $T$, regularity conditions `(A1)`–`(A4)` (`AssumptionsA1toA4`), normalized Fisher information matrix $\mathbf{I}$, Schur-complement efficient information $j_{\mathrm{eff}}$ and its weighted least-squares projection characterization (`wlsProjectionObj_eq_efficientInfo_add`, `efficientInfo_pos_iff_not_mem_span`), and the half-chi-squared reference mixture $\frac{1}{2}\delta_0 + \frac{1}{2}\chi^2_1$ (`halfChiSqOneMeasure`).
- **General boundary likelihood-ratio test and calibration (Theorem 2.1, Section 2.1–2.2, Appendix B.1–B.2)**:
  Score CLT (`normScore_tendstoInDistribution`, `efficientScore_tendstoInDistribution`), KL limit uniqueness (`limitLogLik_lt_zero_of_ne`), uniform LLN and estimator consistency (`theta0_hat_consistent`, `full_hat_consistent`), uniform $C^3$ local Taylor bounds and LAN expansion, $\sqrt{n}$-tightness (`theta0_hat_rate_sqrt_n`, `full_hat_rate_sqrt_n`), weak convergence $T \xrightarrow{d} \frac{1}{2}\delta_0 + \frac{1}{2}\chi^2_1$ (`lrtStat_tendstoInDistribution`), quantile rejection calibration `lrtStat_rejection_prob_tendsto`, and right-tailed $p$-value calibration (`makehamPValue_rejection_prob_tendsto`).
- **Profile score, observed profile information, and profile quadratic expansion (Section 2.1, Appendix B.4)**:
  Concrete score functions (`kappaScore`, `thetaScore`, `profileScore`), observed Hessian identity (`obsInfoMatrix_eq_neg_hessian_logLik`), first- and second-order profile envelope theorems (`hasDerivAt_profile_eq_profileScore`, `hasDerivAt_profile_firstDeriv_eq_neg_obsProfileInfo`), asymptotic linear expansion of $\widehat{\theta}_{0,n}$, observed profile information convergence $J_n / n \xrightarrow{\mathsf{P}} j_{\mathrm{eff}}$ (`obsProfileInfo_div_nat_tendstoInMeasure`), studentized profile score normality $Z_n = U_n / \sqrt{J_n} \xrightarrow{d} \mathcal{N}(0, 1)$ (`profileZScore_tendstoInDistribution`), $T - [Z_n]_+^2 \xrightarrow{\mathsf{P}} 0$ (`lrtStat_sub_pos_profileZScore_sq_tendstoInMeasure`), and uniform quadratic profile log-likelihood expansion over $u \in [0, B]$ (`profileLogLik_sub_quadratic_uniform_tendstoInMeasure`).
- **Parametric mortality laws and narrow-window bound (Propositions 2.2–2.3, Sections 2.3–2.4, Appendix C)**:
  Gompertz--Makeham 3-age Rolle rank verification (`gmMakehamModel_fisherInfoMatrix_posDef`, `gmMakehamModel_lrtStat_tendstoInDistribution`), narrow age-window upper bound $j_{\mathrm{eff}} \le 4\beta^4 w^4 \sum_i \bar{e}_i / h_i$ (`gmMakehamModel_efficientInfo_le_window`), Gamma-Gompertz--Makeham derivative formulas, exact $4 \times 4$ basis transformation $\det \mathbf{C} = -(1 - \gamma\lambda/\beta)^3/\beta$ (`det_ggmCoeffMatrix`), and 4-age Rolle rank verification (`ggmMakehamModel_fisherInfoMatrix_posDef`, `ggmMakehamModel_lrtStat_tendstoInDistribution`).
- **Local power, detection threshold, and conventional cutoff comparison (Section 2.6, Appendix B.3)**:
  LAN formulation (`poissonExperiment_hasLAN`), mutual contiguity under $\kappa_n = u / \sqrt{n}$, Le Cam's third lemma for $W_n$ and $T$ (`lrtStat_tendstoInDistribution_local`), local power $\Phi(u\sqrt{j_{\mathrm{eff}}} - z_{1-\alpha})$ (`lrtStat_local_power_tendsto`), target-power detection threshold $\kappa_{\min}$ (`lrtStat_detectionThreshold_power_tendsto`), and conservative null size $\alpha/2$ and strict power loss under the conventional $\chi^2_{1, 1-\alpha}$ cutoff (`lrtStat_conventional_null_size_tendsto`, `conventional_local_power_lt_boundary`).
- **Joint boundary at zero frailty variance (Section 2.5, Appendix D)**:
  Block-partitioned joint LAN reduction at $(\kappa_0, \gamma_0) = (0, 0)$, explicit quadrant maximizer (`quadrantArgmax`, `quadrantQuad_quadrantArgmax`), weak convergence $T \xrightarrow{d} T_0(\mathbf{W})$ (`lrtStat_zeroFrailty_tendstoInDistribution`), quantile testing rule (`lrtStat_zeroFrailty_quantile_rejection_prob_tendsto`), uncorrelated recovery when $k_{12} = 0$, Sheppard's orthant probability $\frac{1}{2} + \frac{\arcsin \rho}{2\pi} < \frac{1}{2}$ at zero, strict upper-tail dominance and asymptotic Type I error inflation when $k_{12} < 0$ (`lrtStat_zeroFrailty_naive_rejection_prob_tendsto_gt`), and contiguous near-zero frailty sequences $\gamma_n = \tau / \sqrt{n}$ (`lrtStat_nearZero_tendstoInDistribution`).
- **Concrete intended-domain witnesses**:
  Gompertz--Makeham witness (`exists_gmMakehamModel_assumptionsA1toA4_witness`), positive-frailty GGM witness on ages $\{0, 1, 2, 3\}$ (`exists_ggmMakehamModel_assumptionsA1toA4_witness`), and joint zero-frailty GGM witness with $k_{12} = -(20/13)/\log 2 < 0$ (`exists_ggm_jointBoundary_negCov_witness`).

Section 3 (`sec:simulations`, empirical Monte Carlo plots and tables) and the qualitative future-work remarks in Section 4 (`Conclusion`, on higher-order Bartlett adjustments and overdispersed count models) contain no theorems or proofs to formalize. Formalization notes: see `## Formalization Notes` below (`None.`).

## Module Map

Root module: [`Papers/arxiv_2610_03685.lean`](Papers/arxiv_2610_03685/) (`Papers.arxiv_2610_03685`), exporting:

| Module | Contents | Source Reference |
| :--- | :--- | :--- |
| [`Defs.lean`](Papers/arxiv_2610_03685/Defs.lean) | Model, Poisson experiment, log-likelihood, LRT, `(A1)`–`(A4)`, `fisherInfoMatrix`, `efficientInfo`, `halfChiSqOneMeasure`, `makehamPValue` | Sec. 2, App. A |
| [`FisherInfo.lean`](Papers/arxiv_2610_03685/FisherInfo.lean) | Schur-complement / WLS projection identity, `j_eff > 0` characterization, mixture measure and $p$-value rules | Sec. 2.1–2.2, App. A |
| [`ConsistencyAndLAN.lean`](Papers/arxiv_2610_03685/ConsistencyAndLAN.lean) | Score CLT, efficient score CLT, KL limit log-likelihood and unique maximizer | App. B.1 |
| [`Consistency.lean`](Papers/arxiv_2610_03685/Consistency.lean) | Uniform law of large numbers and consistency of `θ0_hat` and `(kappa_hat, theta_hat)` | App. B.1 |
| [`LocalTaylorBounds.lean`](Papers/arxiv_2610_03685/LocalTaylorBounds.lean) | `lanQuad`, uniform $C^3$ local Taylor bounds, local curvature lower bound | App. B.1 |
| [`LANAndRadonNikodym.lean`](Papers/arxiv_2610_03685/LANAndRadonNikodym.lean) | Uniform LAN expansion (`eq:lan`) and Poisson Radon--Nikodym derivative identity | App. B.1 |
| [`QuadraticRate.lean`](Papers/arxiv_2610_03685/QuadraticRate.lean) | $\sqrt{n}$-rate tightness of approximate MLEs and LAN evaluation at tight sequences | App. B.1 |
| [`MortalityModels.lean`](Papers/arxiv_2610_03685/MortalityModels.lean) | GM & GGM hazards, Rolle rank proofs (`prop:gm`, `prop:ggm`), $\det \mathbf{C}$, narrow-window bound | Sec. 2.3–2.4, App. C |
| [`MainTheorem.lean`](Papers/arxiv_2610_03685/MainTheorem.lean) | Profile quadratic optimization, **Theorem 2.1**, testing & $p$-value rules, Props. 2.2–2.3, GM witness | Sec. 2.1–2.4, App. B.2 |
| [`LocalPower.lean`](Papers/arxiv_2610_03685/LocalPower.lean) | LAN embedding, mutual contiguity, Le Cam third lemma, local power, `κ_min`, conventional cutoff loss | Sec. 1, 2.6, App. B.3 |
| [`ProfileScore.lean`](Papers/arxiv_2610_03685/ProfileScore.lean) | Concrete scores, observed Hessian `obsInfoMatrix`, `obsProfileInfo`, profile envelope theorems | Sec. 2.1, App. B.4 |
| [`ProfileAsymptotics.lean`](Papers/arxiv_2610_03685/ProfileAsymptotics.lean) | Linear expansion of `θ0_hat`, `V_n/n → I`, `J_n/n → j_eff`, `Z_n →_d N(0,1)`, `T - [Z_n]_+^2 →_P 0` | Sec. 2.1, App. B.4 |
| [`ProfileQuadratic.lean`](Papers/arxiv_2610_03685/ProfileQuadratic.lean) | Uniform quadratic profile log-likelihood expansion over bounded $u \in [0, B]$ | Sec. 2.1, App. B.4 |
| [`ZeroFrailtyGeometry.lean`](Papers/arxiv_2610_03685/ZeroFrailtyGeometry.lean) | Joint $(\kappa, \gamma) = (0,0)$ block LAN reduction, $T_0(\mathbf{W})$, `k_12 = 0` recovery, `k_12 < 0` Sheppard mass & tail dominance | Sec. 2.5, App. D.1–D.3 |
| [`ZeroFrailtyAsymptotics.lean`](Papers/arxiv_2610_03685/ZeroFrailtyAsymptotics.lean) | Coordinate bridge, `JointBoundaryAssumptions`, `quadrantArgmax`, and `T →_d T_0(W)` | Sec. 2.5, App. D.1–D.2 |
| [`ZeroFrailtyTesting.lean`](Papers/arxiv_2610_03685/ZeroFrailtyTesting.lean) | Joint quantile rule, anti-conservatism under `k_12 < 0`, uncorrelated calibration, near-zero `γ_n = τ/√n` | Sec. 2.5, App. D.3–D.4 |
| [`GGMWitnesses.lean`](Papers/arxiv_2610_03685/GGMWitnesses.lean) | 4-age GGM identifiability and concrete active witnesses for $\gamma_0 = 1/10$ and $\gamma_0 = 0$ (`k_12 < 0`) | Sec. 2.4–2.5, App. D.1, D.3 |

Shared probability theory extension in `PaperLib`:
- `PaperLib.Probability.Distributions.BivariateGaussianOrthant`: Sheppard's bivariate Gaussian orthant formula $\frac{1}{4} + \frac{\arcsin \rho}{2\pi}$ and orthogonal conditioning independence under $\mathcal{N}_2(0, K)$.

## Formalization Notes

None.
