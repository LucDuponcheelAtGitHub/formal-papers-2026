# OptMuon: Closed-Loop Orthogonalized Momentum Methods for Stochastic Optimization with Zero-Noise Optimality (`arXiv:2606.08783` v1)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Ganzhao Yuan's paper *OptMuon: Closed-Loop Orthogonalized Momentum Methods for Stochastic Optimization with Zero-Noise Optimality* (`arXiv:2606.08783`, v1, `math.OC`, 2026-06-26).

All standing assumptions, the measurable polar-factor orthogonalization operator `(P1)`–`(P3)`, the closed-loop adaptive trajectories (`OptMuon-A` and `OptMuon-I`, Algorithm 1), all 20 lemmas (Sections 4–5 and Appendix A.2), both main convergence theorems (Theorem 14 and Theorem 23), and a joint non-convex $3 \times 2$ stochastic optimization instantiation are formalized and proved with zero `sorry`s under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with no external axioms or megatheorems.

## Source & Attribution

- **Title**: *OptMuon: Closed-Loop Orthogonalized Momentum Methods for Stochastic Optimization with Zero-Noise Optimality*
- **Author(s)**: Ganzhao Yuan
- **Copyright**: Copyright © 2026 Ganzhao Yuan (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2606.08783 (`arXiv:2606.08783v2`); arXiv math.OC (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

* **Formalized content**: Every compiled assumption (Assumptions 1–4), polar-factor specification and construction `(P1)`–`(P3)`, adaptive schedule rule (Eq. (3), Lemma 6), Algorithm 1 (both Option A with $q = 1 / 2$ and Option I with $q = 2 / 3$), all convergence lemmas and proofs in Section 5 (Lemmas 7–13 and Theorem 14; Lemmas 16–22 and Theorem 23), and all supporting lemmas in Appendix A.2 (Lemmas 25–29).
* **Expository sections**: Sections 1–2 (motivation/related work), Section 6 (narrative conclusion), and remarks summarizing the rates in $\tilde{\mathcal{O}}(\cdot)$ notation contain no further theorem statements; the source paper contains no figures or numerical experiment tables.
* **Canonical upstream carriers**: Objectives and gradients live on `Matrix (Fin m) (Fin n) ℝ` under Frobenius norm/inner product (`Matrix.Norms.Frobenius`), `Matrix.instL2OpNormedAddCommGroup` for spectral norm, `Matrix.nuclearNorm` / `Matrix.frobeniusBilin`, `TauCeti.HasLipschitzGrad`, `MeasureTheory.Filtration` / `condExp` / `ProbabilityTheory.Indep`, and `TauCeti.Probability.condExp_comp_prodMk_ae_eq_integral_of_indep`.
* **Joint intended-domain non-vacuity (`Instantiation.lean`)**: Constructs the concrete non-convex objective $f(X) = \sin X_{0,0} + \cos X_{1,1}$ on $\mathbb{R}^{3 \times 2}$ with $\nabla f(X_1) \neq 0$, fair Bernoulli oracle `exampleLaw` parameterized by $\sigma \ge 0$, product probability measure `exampleProb T` carrying `(exampleXi, exampleR)`, and explicit `polarOrth`, jointly instantiating `optMuonA_convergence`, `optMuonA_convergence_uniform_output`, `optMuonI_convergence`, `optMuonI_convergence_uniform_output`, zero-noise $\tilde{\mathcal{O}}(T^{-1/2})$ recovery (`σ = 0`), and a concrete noisy regime (`σ = 1`).
* **Axioms**: Strictly **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`).

## Module Map

All modules reside in `namespace Papers.arxiv_2606_08783` and are re-exported by `Papers/arxiv_2606_08783.lean`:

| Module | Mathematical Role |
| :--- | :--- |
| `ScalarBounds.lean` | Adaptive summation, summation-by-parts, and logarithmic bounds (Appendix A.2, Lemmas 25–28) |
| `ParamSchedule.lean` | Running-maximum corrected $\rho_t$ schedule and variation bounds (Section 4, Lemma 6) |
| `PolarOrth.lean` | Polar-factor specification `IsPolarOrth` and Borel-measurable `polarOrth` (Section 3.1) |
| `SelfNormalizedNoise.lean` | Weighted self-normalized noise-to-gradient comparison (Lemma 29) |
| `Defs.lean` | Standing assumptions, `sampleFiltration`, freezing identities, uniform iterate identity |
| `Trajectories.lean` | Closed-loop OptMuon-A and OptMuon-I recurrences and filtration adaptedness (Algorithm 1) |
| `OptMuonADescent.lean` | OptMuon-A trajectory bounds, energy comparison, tracking recursion, descent (Lemmas 7–10) |
| `OptMuonAConstants.lean` | OptMuon-A explicit constants $C_b, C_c, C_d, C_e, C_u$, energy $U_t$, adaptedness helpers |
| `OptMuonALogBounds.lean` | Sharp logarithmic product bound $\ln(e + a b) \le \ln(e + a) \ln(e + b)$ for Term 4 |
| `OptMuonACumulative.lean` | Cumulative tracking-error and residual expectation bounds (Lemma 11) |
| `OptMuonABounds.lean` | Second-moment tracking-error bound $\mathbb{E}[U_T^2] \le C_u \ln^2(e + T)$ (Lemma 12) |
| `OptMuonAConvergence.lean` | Weighted momentum bridge (Lemma 13) and OptMuon-A convergence theorem (Theorem 14) |
| `OptMuonIDescent.lean` | OptMuon-I trajectory bounds, STORM tracking recursion, descent (Lemmas 16–19) |
| `OptMuonIConstants.lean` | OptMuon-I explicit constants, measurability from `HasLipschitzGrad`, martingale helpers |
| `OptMuonILogBounds.lean` | Self-normalized cumulative noise process $Y_t$ and pathwise logarithmic momentum sums |
| `OptMuonINoiseBounds.lean` | Residual decomposition $B_t/\sqrt{\alpha_t} = I_t + J_t + K_t$ and term expectation bounds |
| `OptMuonIMartingale.lean` | Martingale second-moment orthogonality $\mathbb{E}[K_N^2] = \sum \mathbb{E}[K_t^2]$ and cross terms |
| `OptMuonICumulative.lean` | Cumulative weighted residual and tracking-error bounds (Lemma 20) |
| `OptMuonIBounds.lean` | Second-moment tracking-error bound (Lemma 21) |
| `OptMuonIConvergence.lean` | Weighted momentum bridge (Lemma 22) and OptMuon-I theorem (Theorem 23) |
| `Instantiation.lean` | Concrete $3 \times 2$ non-convex stochastic optimization instantiation (noisy and $\sigma = 0$) |

## Source Correspondence

| Source Item (`main.tex`) | Lean 4 Declaration(s) | Module |
| :--- | :--- | :--- |
| `(P1)`–`(P3)` (`main.tex:393-406`) | `IsPolarOrth`, `polarOrth`, `isPolarOrth_polarOrth`, `IsPolarOrth.frobenius_le_inner` | `PolarOrth.lean` |
| Assumption 1 (`main.tex:409-412`) | `IsLowerBounded` | `Defs.lean` |
| Assumption 2 (`main.tex:414-422`) | `IsUnbiasedBoundedVar` | `Defs.lean` |
| Assumption 3(a)–(b) (`main.tex:424-443`) | `TauCeti.HasLipschitzGrad`, `IsIndividualSmooth`, `IsIndividualSmooth.hasLipschitzGrad` | `Defs.lean` |
| Assumption 4 (`main.tex:445-454`) | `IsBoundedStochGrad`, `norm_gradf_le_of_boundedStochGrad` | `Defs.lean` |
| Eq. (3) (`main.tex:487-492`) | `runningMaxSq`, `runningSumSq`, `rho` | `ParamSchedule.lean` |
| Lemma 6 (`main.tex:497-511`) | `inv_rho_sub_inv_rho_le`, `rho_prev_div_rho_le`, `one_sub_rho_mul_sqrt_ratio_le`, `rho_div_rho_le`, `sum_posPart_rho_sub_le`, `sum_abs_rho_ratio_sub_one_le` | `ParamSchedule.lean` |
| Algorithm 1 (`main.tex:566-598`) | `optMuonAX`, `optMuonAM`, `optMuonAG`, `optMuonAAlpha`, `optMuonAGamma`, `optMuonIX`, `optMuonIM`, `optMuonIG`, `optMuonIGPrev`, `optMuonIAlpha`, `optMuonIGamma` | `Trajectories.lean` |
| Lemma 7 (`main.tex:621-623`) | `optMuonA_prelim_bounds_pathwise`, `optMuonA_prelim_bounds`, `optMuonAAlpha_prev_div_le` | `OptMuonADescent.lean` |
| Lemma 8 (`main.tex:626-628`) | `optMuonA_sum_norm_V_sq_le_pathwise`, `optMuonA_sum_norm_V_sq_le` | `OptMuonADescent.lean` |
| Lemma 9 (`main.tex:631-641`) | `optMuonAB`, `optMuonA_tracking_recursion_pathwise`, `optMuonA_tracking_recursion` | `OptMuonADescent.lean` |
| Lemma 10 (`main.tex:644-652`) | `optMuonA_one_step_descent_pointwise`, `optMuonA_one_step_descent` | `OptMuonADescent.lean` |
| Lemma 11 (`main.tex:657-670`) | `optMuonA_sum_B_expect_le`, `optMuonA_sum_gammaBar_S_sq_expect_le`, `optMuonA_sum_gammaBar_sq_V_sq_le_pathwise`, `optMuonA_sum_gammaBar_sq_V_sq_le` | `OptMuonACumulative.lean` |
| Lemma 12 (`main.tex:676-678`) | `optMuonA_U_sq_expect_le` | `OptMuonABounds.lean` |
| Lemma 13 (`main.tex:681-683`) | `optMuonA_alpha_sum_V_sq_expect_le` | `OptMuonAConvergence.lean` |
| Theorem 14 (`main.tex:690-702`) | `optMuonA_convergence`, `optMuonA_convergence_uniform_output` | `OptMuonAConvergence.lean` |
| Lemma 16 (`main.tex:722-725`) | `optMuonI_prelim_bounds_pathwise`, `optMuonI_prelim_bounds`, `optMuonIAlpha_prev_div_le_five_thirds`, `optMuonIAlpha_prev_div_le_two`, `optMuonIAlpha_one_sub_mul_sqrt_ratio_le` | `OptMuonIDescent.lean` |
| Lemma 17 (`main.tex:727-728`) | `optMuonIKappa`, `optMuonI_sum_norm_M_sq_le_pathwise`, `optMuonI_sum_norm_M_sq_le` | `OptMuonIDescent.lean` |
| Lemma 18 (`main.tex:732-739`) | `optMuonIB`, `optMuonI_tracking_recursion_pointwise`, `optMuonI_tracking_recursion` | `OptMuonIDescent.lean` |
| Lemma 19 (`main.tex:742-748`) | `optMuonI_one_step_descent_pointwise`, `optMuonI_one_step_descent` | `OptMuonIDescent.lean` |
| Lemma 20 (`main.tex:752-766`) | `optMuonI_sum_B_div_sqrt_alpha_expect_le`, `optMuonI_sum_gamma_S_sq_expect_le`, `optMuonI_sum_gamma_sq_M_sq_le_pathwise`, `optMuonI_sum_gamma_sq_M_sq_le` | `OptMuonICumulative.lean` |
| Lemma 21 (`main.tex:769-771`) | `optMuonI_U_sq_expect_le` | `OptMuonIBounds.lean` |
| Lemma 22 (`main.tex:773-776`) | `optMuonI_sqrt_alpha_sum_M_sq_expect_le` | `OptMuonIConvergence.lean` |
| Theorem 23 (`main.tex:780-789`) | `optMuonI_convergence`, `optMuonI_convergence_uniform_output` | `OptMuonIConvergence.lean` |
| Lemma 25 (`main.tex:883-895`) | `sum_Icc_div_one_add_le_log`, `sum_Icc_div_one_add_rpow_le` | `ScalarBounds.lean` |
| Lemma 26 (`main.tex:898-908`) | `sum_Icc_mul_sub_sq_eq` | `ScalarBounds.lean` |
| Lemma 27 (`main.tex:911-925`) | `sum_Icc_mul_sub_le_mul_of_bdd`, `sum_Icc_mul_sub_le_mul_sup` | `ScalarBounds.lean` |
| Lemma 28 (`main.tex:933-946`) | `le_two_mul_log_exp_add_of_le_log` | `ScalarBounds.lean` |
| Lemma 29 (`main.tex:962-1044`) | `weighted_self_normalized_noise_bound` | `SelfNormalizedNoise.lean` |
| Intended-domain instantiation | `instantiated_optMuonA_convergence`, `instantiated_optMuonA_uniform_output`, `instantiated_optMuonI_convergence`, `instantiated_optMuonI_uniform_output`, `instantiated_zero_noise_rate`, `instantiated_noisy_regime` | `Instantiation.lean` |

## Verification

```bash
lake build
lake exe runLinter --no-build
lake exe module-system Papers.arxiv_2606_08783
lake exe axioms --module Papers.arxiv_2606_08783
```

## Formalization Notes

All compiled definitions, assumptions, algorithmic recurrences, 20 lemmas, and 2 main convergence theorems in Ganzhao Yuan, *OptMuon: Closed-Loop Orthogonalized Momentum Methods for Stochastic Optimization with Zero-Noise Optimality* (`arXiv:2606.08783`, v1) hold faithfully as stated with the exact displayed constants under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

### Minor Routine Clarifications (Not Errata)

The following routine mathematical conventions in the source text (`main.tex`, `arXiv:2606.08783` v1) are stated explicitly in the Lean 4 formalization and do not constitute source discrepancies:

* **Initial index convention in Lemma 6 (`main.tex:497-511`, `ParamSchedule.lean`)**: The paper defines $\rho_{-1} = \rho_0 = 1$ and sums $|\rho_{t-1}/\rho_t - 1|$ from $t = 0$ to $T$; using natural-number indexing in Lean (`ParamSchedule.lean`), `sum_abs_rho_ratio_sub_one_le` sums over `Icc 0 T` with `ℕ` truncated subtraction `0 - 1 = 0` (matching $\rho_{-1} = \rho_0 = 1$, so the $t = 0$ summand $|\rho_0/\rho_0 - 1| = 0$ vanishes cleanly), and `OptMuonA`/`OptMuonI` apply it for $\alpha_t = \rho_{t-1}$ with $\alpha_0 = \alpha_1 = 1$.
* **Polar-factor orthogonalization domain (`main.tex:393-406`, `PolarOrth.lean`)**: Section 3.1 defines thin-SVD polar orthogonalization $\mathrm{Orth}(M) = U W^\top$ for matrices $M \in \mathbb{R}^{m \times n}$ with $m \ge n$ (and $n \ge 1$ so $\|\mathrm{Orth}(M)\|_2 = 1$). `IsPolarOrth` packages `(P1)`–`(P3)` together with Borel measurability, and `isPolarOrth_polarOrth` constructs an explicit Borel-measurable realization `polarOrth` satisfying `IsPolarOrth` whenever $1 \le n \le m$.
* **Measurability and random output model (`main.tex:409-454, 690-702, 780-789`, `Defs.lean`)**: Conditional expectations and joint product expectations use explicit Borel measurability of the stochastic gradient oracle $\nabla f(\cdot; \cdot)$, the natural sample filtration $\mathcal{F}_t = \sigma(\xi_1, \dots, \xi_t)$ with $\mathcal{F}_0 = \bot$, and an independent uniform iterate index $R \sim \mathrm{Unif}\{1, \dots, T\}$; all hypotheses are shown to be jointly satisfiable in `Papers/arxiv_2606_08783/Instantiation.lean`.
