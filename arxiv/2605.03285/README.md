# Causal Small Area Estimation with Survey-only Covariates (`arXiv:2605.03285`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Causal Small Area Estimation with Survey-only Covariates*
- **Author(s)**: Tsubasa Ito, Shonosuke Sugasawa
- **Copyright**: Copyright © 2026 Tsubasa Ito, Shonosuke Sugasawa (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2605.03285 (`arXiv:2605.03285v1`); arXiv math.ST
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and the companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

---

## Verification Scope

This formalization covers all theoretical definitions, identification results, semiparametric efficiency derivations, cross-fitted estimators, asymptotic normality theorems, variance-consistency results, and simulation DGP model specifications in `main.tex` under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero custom axioms. All paper declarations reside inside `namespace Papers.arxiv_2605_03285`, built atop shared `Mathlib`, `TauCeti`, and `PaperLib` carriers (including `PaperLib.Statistics.Causal.PotentialOutcome` and `PaperLib.Probability.CentralLimitTheorem.PolyaSlutsky`).

### Scope Disclosures and Source Repairs

- **Statement discrepancies and repairs ([Formalization Notes](#formalization-notes))**: Five theoretical statements in `main.tex` have verified gaps or missing hypotheses, each demonstrated by an explicit standard-Lean-axioms finite-model counterexample in [`ErrataCounterexamples.lean`](Papers/arxiv_2605_03285/ErrataCounterexamples.lean) and repaired in the main theory modules:
  1. Direct within-area IPW (Section 2.3, Equation (2)) requires area ignorability `(A4)` or explicit within-area unconfoundedness (`directIPW_fails_without_areaIgnorable`).
  2. Theorem 2 (Section 2.4) writes $\phi_{ij} - \tau_j$ rather than the centered Appendix S3 score $\varphi_{\mathrm{S3}} = \phi_{ij} - \tau_j(w_{ij1} + w_{ij2})$ (`seb_verbatim_score_variance_ne_eifScoreS3_variance`).
  3. Theorem 2 (Section 2.4) omits the factor $\mathbb{P}(S = 1 \mid X, Z) / \pi_S(X, j)$ when $\pi_S(x, a)$ varies across areas $a$ (`sebPaperRHS_ne_variance_eifScoreS3_of_areaVarying_piS`; exact general formulas proved unconditionally under `(A1)`–`(A4)` in `Efficiency.lean`, specializing to `sebPaperRHS` when $\pi_S$ is area-independent).
  4. Theorem 2 / Appendix S3 treats the covariate-sampling score space unconstrained by known $\pi_S(X, A)$, whereas subtracting observed-data augmentation (`obsAugScore`) strictly reduces variance when $\pi_S < 1$ (`obsAugScore_strictly_reduces_variance`, `variance_eifScoreS3_sub_obsAugScore_le`).
  5. Theorem 3 / Appendix S4 (Section 3.4) omits the first-order $\pi_A$-sensitivity bias in the standard Hájek denominator under $o_p(n^{-1/4})$ nuisance rates (`hajek_piA_perturbation_diverges_under_quarter_rate`). Both the repaired standard Hájek theorem (with explicit vanishing-bias hypothesis `hπA_bias` in `AsymptoticsHajek.lean`) and an unconditional orthogonalized Hájek estimator normalizing by $w_{ij1} + w_{ij2}$ (`orthoHajekAreaATE` in `AsymptoticsOrthoHajek.lean`) are formalized.
- **Working-model regularity & parameterization (`Theorem 1`, `(SA1)`, `(SA2)`)**:
  - In [`AsymptoticsDefs.lean`](Papers/arxiv_2605_03285/AsymptoticsDefs.lean), `(SA1)` (`HasSecondMoments`) formalizes $\mathbb{E}[Y^2] < \infty$ directly (`MemLp (realizedOutcome T Y) 2 P`); `DoublyRobustCore.lean` derives survey-$L^2$ regularity of $Y(0), Y(1)$ from `(SA1)` under `(A1)`–`(A3)`.
  - In [`DoublyRobust.lean`](Papers/arxiv_2605_03285/DoublyRobust.lean), Theorem 1 (`dr_identification`) assumes only `Integrable drScore P` together with measurability of `(m, e, πA)`, without imposing working-model overlap or boundedness hypotheses.
  - In `AsymptoticsDefs.lean` and downstream asymptotic modules, `(SA2)` (`HasQuarterRateConvergence`) imposes no uniform bound on $\widehat{m}_t - m_{t,0}$ (requiring only $L^2(P_{S=1})$ integrability/measurability of $\widehat{m}_t$, working overlap $\widehat{e} \in [\delta, 1 - \delta]$, boundedness $|\widehat{\pi}_A| \le C_\pi$, and $n^{1/4}$ $L^2(P_{S=1})$ convergence in probability), alongside measurable evaluation maps `(θHat, mEval, eEval, πAEval)` (`hm_eq`, `he_eq`, `hπA_eq`) for joint fold-data measurability.
- **Simulation and empirical sections**: Section 4.1 (Table 1) data-generating processes and Section 3.1 parametric working models are formalized in [`SimulationDGP.lean`](Papers/arxiv_2605_03285/SimulationDGP.lean). Empirical Monte Carlo outputs (Section 4.2, Appendix S5.1) and the 2024 ANES / ACS empirical data analysis (Section 5, Appendix S5.2) are observational/computational tables outside formal scope.

---

## Module Architecture

- [`Defs.lean`](Papers/arxiv_2605_03285/Defs.lean) — Indicators, sub-$\sigma$-algebras (`sigmaXZ`, `sigmaXA`, `sigmaX`), survey/area probability laws, `(A1)`–`(A4)` predicates (`IsSamplingIgnorable`, `IsSampleUnconfounded`, `HasAreaCausalOverlap`, `IsAreaIgnorable`), IPW/DR scores (`directIPWScore`, `crossAreaIPWScore`, `drScore`, `drWeight₁`, `drWeight₂`, `drScore₁`, `drScore₂`), and `CondIndepFun`/overlap lemmas.
- [`Identification.lean`](Papers/arxiv_2605_03285/Identification.lean) — Conditional-expectation bridges, direct within-area IPW (Equation (2)), cross-area IPW identification (Proposition 1), and within-area / partial-pooling decomposition (Corollary 1).
- [`SamplingBayes.lean`](Papers/arxiv_2605_03285/SamplingBayes.lean) — Auxiliary Bayes identities for $\mathbb{P}(S = 1 \mid X, Z)\pi_A(j \mid X, Z)$ (Section 2.4 / Appendix S3) and Section 3.2 sampling probability factorization.
- [`DoublyRobustCore.lean`](Papers/arxiv_2605_03285/DoublyRobustCore.lean) — Survey-$L^2$ regularity helpers, potential-outcome second-moment derivations from `(SA1)` under `(A1)`–`(A3)`, `drScore` integrability, and conditional-expectation pullout identities.
- [`DoublyRobust.lean`](Papers/arxiv_2605_03285/DoublyRobust.lean) — Exact bilinear bias expansion of $\mathbb{E}[\phi_{ij}(W, \widetilde{\eta})] - \tau_j$, Cauchy–Schwarz product-rate bound, outcome-only reduction (Section 2.4), and Theorem 1 (`dr_identification`).
- [`EfficiencyScores.lean`](Papers/arxiv_2605_03285/EfficiencyScores.lean) — Appendix S3 influence components (`varphiY`, `varphiT`, `varphiA`, `eifScoreS3`), verbatim `sebPaperRHS`, observed-data augmentation score `obsAugScore`, and $L^2(P)$ regularity.
- [`EfficiencyOrtho.lean`](Papers/arxiv_2605_03285/EfficiencyOrtho.lean) — First moments of `drWeight₁`/`drWeight₂` ($\mathbb{E}[w_{ij1}] = 1$, $\mathbb{E}[w_{ij2}] = 0$), zero-mean properties, and pairwise $L^2(P)$-orthogonality of `varphiY`, `varphiT`, and `varphiA`.
- [`Efficiency.lean`](Papers/arxiv_2605_03285/Efficiency.lean) — Exact second moments, semiparametric efficiency variance formulas (Theorem 2: `variance_eifScoreS3_eq`, `variance_eifScoreS3_eq_condProbA`), specialization to `sebPaperRHS` for area-independent $\pi_S$, variance expansion of `drScore`, and orthogonal observed-data variance reduction (`variance_eifScoreS3_sub_obsAugScore_le`).
- [`SimulationDGP.lean`](Papers/arxiv_2605_03285/SimulationDGP.lean) — Section 3.1 parametric working models and Section 4.1 (Table 1) DGP 1–8 doubly robust specification equivalence (`dgp_dr_condition_iff`).
- [`FiniteModelHelpers.lean`](Papers/arxiv_2605_03285/FiniteModelHelpers.lean) — Uniform `Fin N` probability-space lemmas and decidable fiber-wise verification bridges for `(A1)`–`(A4)` and nuisance predicates.
- [`IntendedDomainWitness.lean`](Papers/arxiv_2605_03285/IntendedDomainWitness.lean) — Non-degenerate 32-point, two-area witness `exists_intended_domain_causal_sae_witness` jointly satisfying `(A1)`–`(A4)`, overlap, $L^2$ integrability, varying $\pi_S, e_0, \pi_{A,0}$, and heterogeneous nonzero area ATEs.
- [`ErrataCounterexamples.lean`](Papers/arxiv_2605_03285/ErrataCounterexamples.lean) — Standard-Lean-axioms counterexamples proving the five discrepancies in [Formalization Notes](#formalization-notes).
- [`AsymptoticsDefs.lean`](Papers/arxiv_2605_03285/AsymptoticsDefs.lean) — Cross-fitted nuisances (Equation (4)), estimators (`htAreaATE`, `hajekAreaATE`, `orthoHajekAreaATE`, `algorithmOneEstimate`), variance estimators (Equation (7)), algebraic remainder decompositions, and Appendix S4 `(SA1)`–`(SA3)` definitions.
- [`AsymptoticsConvergence.lean`](Papers/arxiv_2605_03285/AsymptoticsConvergence.lean) — Convergence-in-measure algebra, Markov tail inequalities, $L^2(P_{S=1})$ bounds, SLLN sample-mean/second-moment convergence, and Slutsky helpers.
- [`AsymptoticsRates.lean`](Papers/arxiv_2605_03285/AsymptoticsRates.lean) — Out-of-fold product-measure factorization, conditional empirical-process variance bounds under `(SA3)`, $L^2(P_{S=1})$ Lipschitz bounds for `drWeight₁` and `drScore`, and second-order Neyman-orthogonality remainder bound.
- [`AsymptoticsCrossFitBounds.lean`](Papers/arxiv_2605_03285/AsymptoticsCrossFitBounds.lean) — Joint/cross-fitted estimator measurability, $K$-fold empirical-process convergence in probability, and linear-representation CLT bridge.
- [`AsymptoticsNuisanceL2.lean`](Papers/arxiv_2605_03285/AsymptoticsNuisanceL2.lean) — Out-of-fold $L^2$ convergence in expectation for `drWeight₁` and `drScore` under `(SA1)`–`(SA2)` and joint fold-$L^2$ integrability.
- [`AsymptoticsHT.lean`](Papers/arxiv_2605_03285/AsymptoticsHT.lean) — Remainder convergence $\sqrt{n}\,R_{n1} \xrightarrow{p} 0$ and $\sqrt{n}\,R_{n2} \xrightarrow{p} 0$, linear representation, and asymptotic normality of $\widehat{\tau}_j^{\mathrm{HT}}$ (Theorem 3).
- [`AsymptoticsOrthoHajek.lean`](Papers/arxiv_2605_03285/AsymptoticsOrthoHajek.lean) — Unconditional linear representation and asymptotic normality (Theorem 3) of the repaired orthogonalized Hájek estimator `orthoHajekAreaATE` under `(SA1)`–`(SA3)` alone.
- [`AsymptoticsHajek.lean`](Papers/arxiv_2605_03285/AsymptoticsHajek.lean) — Consistency of $\overline{w}_{j1} \xrightarrow{p} 1$, linear representation, and asymptotic normality of $\widehat{\tau}_j^{\mathrm{Hajek}}$ (Theorem 3) under `(SA1)`–`(SA3)` and `hπA_bias`.
- [`AsymptoticsVariance.lean`](Papers/arxiv_2605_03285/AsymptoticsVariance.lean) — Consistency of $\widehat{\tau}_j^{\mathrm{HT}}$ and variance estimator consistency $n\widehat{V}_j^{\mathrm{HT}}$ and $n\widehat{V}_j^{\mathrm{Hajek}}$ (Equation (7)).

---

## Source-to-Lean Correspondence

| Paper Reference (`main.tex`) | Lean Declaration(s) | Module |
| :--- | :--- | :--- |
| Section 2.1, Equation (1) | `areaATE` (with `ProbabilityTheory.realizedOutcome`) | `Defs.lean`, `PaperLib` |
| Section 2.2–2.3, `(A1)`–`(A4)` | `IsSamplingIgnorable`, `IsSampleUnconfounded`, `HasAreaCausalOverlap`, `IsAreaIgnorable` | `Defs.lean` |
| Section 2.3, Equation (2) | `directIPWScore_expectation_eq_of_areaUnconfounded`, `directIPWScore_expectation_eq` | `Identification.lean` |
| Section 2.3, Proposition 1 | `crossAreaIPWScore_expectation_eq` | `Identification.lean` |
| Section 2.3, Corollary 1 | `crossAreaIPWScore_direct_add_pooled_expectation_eq` | `Identification.lean` |
| Section 2.4, Theorem 1, Equation (3), App. S2 | `drScore_expectation_sub_areaATE_eq`, `drScore_outcome_reduction_eq`, `dr_identification` | `DoublyRobustCore.lean`, `DoublyRobust.lean` |
| Section 3.2 auxiliary Bayes | `condProb_S_mul_piA_ae_eq_piS_mul_condProb_A`, `samplingProb_ae_eq_bayes` | `SamplingBayes.lean` |
| Section 2.4, Theorem 2, App. S3 | `eifScoreS3`, `variance_eifScoreS3_eq`, `variance_eifScoreS3_eq_sebPaperRHS_of_piS_indep`, `variance_drScore_eq`, `variance_eifScoreS3_sub_obsAugScore_le` | `EfficiencyScores.lean`, `EfficiencyOrtho.lean`, `Efficiency.lean` |
| Section 3.1, Equation (4) | `crossFittedOutcomeReg`, `crossFittedPropensity`, `crossFittedAreaProb` | `AsymptoticsDefs.lean` |
| Section 3.3, Equations (5)–(6), Algorithm 1 | `htAreaATE`, `hajekAreaATE`, `orthoHajekAreaATE`, `algorithmOneEstimate` | `AsymptoticsDefs.lean` |
| Section 3.4, Theorem 3, App. S4 (HT) | `sqrt_mul_htAreaATE_sub_linear_repr`, `tendstoInDistribution_sqrt_mul_htAreaATE_sub` | `AsymptoticsHT.lean` |
| Section 3.4, Theorem 3, App. S4 (Ortho-Hájek) | `sqrt_mul_orthoHajekAreaATE_sub_linear_repr`, `tendstoInDistribution_sqrt_mul_orthoHajekAreaATE_sub` | `AsymptoticsOrthoHajek.lean` |
| Section 3.4, Theorem 3, App. S4 (Hájek) | `tendstoInMeasure_hajekWeightMean_sub_one`, `sqrt_mul_hajekAreaATE_sub_linear_repr`, `tendstoInDistribution_sqrt_mul_hajekAreaATE_sub` | `AsymptoticsHajek.lean` |
| Section 3.4, Equation (7) | `tendstoInMeasure_nha_htAreaVarEst`, `tendstoInMeasure_nha_hajekAreaVarEst` | `AsymptoticsVariance.lean` |
| Section 4.1, Table 1 | `dgpCovarModes`, `workingLinearModel`, `dgp_dr_condition_iff` | `SimulationDGP.lean` |
| Intended-domain witness & Formalization Notes CE 1–5 | `exists_intended_domain_causal_sae_witness`, `directIPW_fails_without_areaIgnorable`, `seb_verbatim_score_variance_ne_eifScoreS3_variance`, `sebPaperRHS_ne_variance_eifScoreS3_of_areaVarying_piS`, `obsAugScore_strictly_reduces_variance`, `hajek_piA_perturbation_diverges_under_quarter_rate` | `IntendedDomainWitness.lean`, `ErrataCounterexamples.lean` |

## Formalization Notes

**Source**: Tsubasa Ito and Shonosuke Sugasawa, *Causal Small Area Estimation with Survey-only Covariates* (`arXiv:2605.03285v1`, `main.tex`).

Every formalizable theoretical statement in the compiled source is formalized in `Papers/arxiv_2605_03285/` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). For the five statement discrepancies documented below, explicit finite-probability-space counterexamples are proved under standard Lean axioms in [`Papers/arxiv_2605_03285/ErrataCounterexamples.lean`](Papers/arxiv_2605_03285/ErrataCounterexamples.lean), alongside exact repaired theorems in [`Identification.lean`](Papers/arxiv_2605_03285/Identification.lean), [`Efficiency.lean`](Papers/arxiv_2605_03285/Efficiency.lean), [`AsymptoticsDefs.lean`](Papers/arxiv_2605_03285/AsymptoticsDefs.lean), [`AsymptoticsHajek.lean`](Papers/arxiv_2605_03285/AsymptoticsHajek.lean), and [`AsymptoticsOrthoHajek.lean`](Papers/arxiv_2605_03285/AsymptoticsOrthoHajek.lean).

---

### 1. Direct Within-Area IPW Identification Requires Within-Area Unconfoundedness or `(A4)`

- **Source location**: Section 2.3, Equation (2).
- **Source statement**: Display Equation (2) asserts direct within-area inverse probability weighting identification of $\tau_j$ under Assumptions `(A1)`–`(A3)` alone, using $e_j(X_i, Z_i) = \mathbb{P}(T_i = 1 \mid X_i, Z_i, A_i = j, S_i = 1)$.
- **Discrepancy**: Sample unconfoundedness `(A2)` conditions only on $(X_i, Z_i, S_i = 1)$ without conditioning on $A_i = j$. Unless area ignorability `(A4)` or explicit within-area unconfoundedness $(Y_i(1), Y_i(0)) \perp T_i \mid (X_i, Z_i, A_i = j, S_i = 1)$ holds, $e_j(X_i, Z_i)$ need not balance potential outcomes within area $j$.
- **Counterexample (`ErrataCounterexamples.lean`)**: `Papers.arxiv_2605_03285.directIPW_fails_without_areaIgnorable` constructs a 32-point uniform probability model satisfying `(A1)`, `(A2)`, `(A3)` ($\varepsilon = 1/4$), and all nuisance specifications with $\tau_{\mathrm{true}} = 0$, where the direct IPW integrand of Equation (2) has expectation $4 \neq 0$.
- **Formalized repair (`Identification.lean`)**:
  - `Papers.arxiv_2605_03285.directIPWScore_expectation_eq_of_areaUnconfounded` proves Equation (2) under `(A1)`, `(A3)`, and explicit within-area unconfoundedness.
  - `Papers.arxiv_2605_03285.areaUnconfounded_of_sampleUnconfounded_of_areaIgnorable` and `Papers.arxiv_2605_03285.directIPWScore_expectation_eq` derive within-area unconfoundedness and Equation (2) under `(A1)`–`(A4)`.

---

### 2. Centering of the Influence Score in Theorem 2

- **Source location**: Section 2.4, Theorem 2 vs. Appendix S3.
- **Source statement**: Theorem 2 defines the efficient influence score as $\varphi_{ij}(W_i, \eta_0) = \phi_{ij}(W_i, \eta_0) - \tau_j$, whereas the Appendix S3 derivation constructs $\varphi_{\mathrm{S3}}(W, \eta_0) = \varphi_Y + \varphi_T + \varphi_A = \phi_{ij}(W, \eta_0) - \tau_j (w_{ij1}(W, \eta_0) + w_{ij2}(W, \eta_0))$.
- **Discrepancy**: Whenever $\tau_j \neq 0$, the scalar-centered score $\phi_{ij}(W, \eta_0) - \tau_j$ differs from $\varphi_{\mathrm{S3}}(W, \eta_0)$ by $\tau_j (w_{ij1}(W, \eta_0) + w_{ij2}(W, \eta_0) - 1)$, and its variance $\mathrm{Var}[\phi_{ij}(W, \eta_0) - \tau_j] = \mathrm{Var}[\phi_{ij}(W, \eta_0)]$ does not equal $\mathrm{Var}[\varphi_{\mathrm{S3}}(W, \eta_0)]$ (or the displayed variance expression `sebPaperRHS`).
- **Counterexample (`ErrataCounterexamples.lean`)**: `Papers.arxiv_2605_03285.seb_verbatim_score_variance_ne_eifScoreS3_variance` exhibits a 32-point model satisfying `(A1)`–`(A4)` with $\tau_j = 2 \neq 0$ where $\mathrm{Var}[\varphi_{\mathrm{S3}}] = 0$ (matching `sebPaperRHS = 0`), while the uncentered doubly robust score satisfies $\mathrm{Var}[\phi_{ij}] = 12 \neq 0$.
- **Formalized repair (`EfficiencyScores.lean`, `Efficiency.lean`)**:
  - `Papers.arxiv_2605_03285.eifScoreS3_eq_drScore_sub_weights` isolates the exact identity $\varphi_{\mathrm{S3}} = \phi_{ij} - \tau_j (w_{ij1} + w_{ij2})$.
  - `Papers.arxiv_2605_03285.variance_eifScoreS3_eq` gives the exact variance of $\varphi_{\mathrm{S3}}$, while `Papers.arxiv_2605_03285.variance_drScore_eq` and `variance_drScore_eq_variance_eifScoreS3_of_areaATE_eq_zero` give the exact variance of $\phi_{ij}$ (coinciding with `variance_eifScoreS3_eq` when $\tau_j = 0$).

---

### 3. Area-Varying Sampling Probabilities in the Efficiency Variance Formula (Theorem 2)

- **Source location**: Section 2.4, Theorem 2 vs. Appendix S3.
- **Source statement**: The displayed variance bound in Theorem 2 writes $\pi_S(X_i, A_i = j)$ to the first power in the denominator of both integrals, omitting the factor $\mathbb{P}(S_i = 1 \mid X_i, Z_i) / \pi_S(X_i, A_i = j)$.
- **Discrepancy**: Under general `(A1)`–`(A4)` with known $\pi_S(x, a)$ varying across areas $a$, the conditional inclusion probability $\mathbb{P}(S = 1 \mid X, Z)$ depends on $\pi_S(X, a)$ across all areas $a$ and need not equal $\pi_S(X, j)$. Consequently, $\mathrm{Var}[\varphi_{\mathrm{S3}}]$ contains $\mathbb{P}(S = 1 \mid X, Z) / \pi_S(X, j)^2$ (equivalently $\mathbb{P}(A = j \mid X, Z) / (\pi_S(X, j) \pi_{A,0}(j \mid X, Z))$ via the Bayes factorization `condProb_S_mul_piA_ae_eq_piS_mul_condProb_A`). The displayed formula `sebPaperRHS` holds when $\pi_S(x, a) = \pi_S(x, j)$ is independent of $a$ (as in the Section 4 simulation design).
- **Counterexample (`ErrataCounterexamples.lean`)**: `Papers.arxiv_2605_03285.sebPaperRHS_ne_variance_eifScoreS3_of_areaVarying_piS` constructs a 32-point model satisfying `(A1)`–`(A4)` with $\pi_S(\cdot, \mathrm{false}) = 3/4$ and $\pi_S(\cdot, \mathrm{true}) = 1/4$ where $\mathrm{Var}[\varphi_{\mathrm{S3}}] = 32$, whereas `sebPaperRHS` evaluates to $16 \neq 32$.
- **Formalized repair (`Efficiency.lean`)**:
  - `Papers.arxiv_2605_03285.variance_eifScoreS3_eq` and `variance_eifScoreS3_eq_condProbA` prove the exact unconditional variance formulas for $\varphi_{\mathrm{S3}}$ under `(A1)`–`(A4)`.
  - `Papers.arxiv_2605_03285.variance_eifScoreS3_eq_sebPaperRHS_of_piS_indep` proves equality with `sebPaperRHS` under the area-independent sampling condition $\forall x\, a,\ \pi_S(x, a) = \pi_S(x, j)$.

---

### 4. Efficiency Bound Relative to Observed-Data Augmentation (Theorem 2)

- **Source location**: Section 2.4, Theorem 2 and Appendix S3.
- **Source statement**: Theorem 2 and Appendix S3 claim that $\varphi_{\mathrm{S3}}$ achieves the nonparametric semiparametric efficiency bound for $\tau_j$ among all regular estimators when `(A1)`–`(A4)` hold and $\pi_S, p(j)$ are known.
- **Discrepancy**: In the paper's Section 2.2 setup, $(X_i, A_i)$ is observed for all population units (not only when $S_i = 1$), and Appendix S3 constrains $\mathcal{T}_q$ only by $\mathbb{E}[s_q] = 0$ rather than preserving the known $(X, A)$-conditional sampling law $\mathbb{P}(S = 1 \mid X, A) = \pi_S(X, A)$. Any mean-zero augmentation term `obsAugScore` of the form $\frac{\mathbf{1}\{a = j\}}{p(j)}\bigl(\frac{\mathbf{1}\{s = 1\}}{\pi_S(x, j)} - 1\bigr) g(x)$ is orthogonal to the model's tangent restrictions on $(Y, T, Z)$ and can strictly reduce variance whenever $\pi_S < 1$ and $\mathbb{E}[m_{1,0}(X, Z) - m_{0,0}(X, Z) - \tau_j \mid X, A = j, S = 1] \neq 0$.
- **Counterexample (`ErrataCounterexamples.lean`)**: `Papers.arxiv_2605_03285.obsAugScore_strictly_reduces_variance` constructs a 16-point model satisfying `(A1)`–`(A4)` with $\pi_S = 1/2 < 1$ and $\tau_j = 2$, where subtracting `obsAugScore` strictly reduces the variance from $16$ to $8$.
- **Formalized characterization (`Efficiency.lean`)**:
  - `Papers.arxiv_2605_03285.integral_eifScoreS3_sub_obsAugScore_sq_eq` and `variance_eifScoreS3_sub_obsAugScore_le` quantify the exact variance reduction from `obsAugScore` and identify the optimal $g(X)$ projection.

---

### 5. Hájek Denominator Sensitivity Bias Under `(SA2)` (Theorem 3)

- **Source location**: Section 3.4, Theorem 3 and Appendix S4.
- **Source statement**: Appendix S4 asserts that under `(A1)`–`(A4)` and `(SA1)`–`(SA3)` (where nuisance rates are $o_p(n^{-1/4})$), the Hájek denominator satisfies $\mathbb{P}_n w_{j1}(W; \widehat{\eta}) = \mathbb{P} w_{j1}(W; \eta_0) + (\mathbb{P}_n - \mathbb{P}) w_{j1}(W; \eta_0) + o_p(n^{-1/2})$.
- **Discrepancy**: Because $w_{ij1}(W; \eta) = \frac{\mathbf{1}\{S_i = 1\}}{p(j)} \frac{\pi_A(j \mid X_i, Z_i)}{\pi_S(X_i, j)}$ is linear (not Neyman-orthogonal) in $\pi_A$, its population bias $\mathbb{P}[w_{ij1}(W; \widehat{\eta}) - w_{ij1}(W; \eta_0)]$ is first-order in $\widehat{\pi}_A - \pi_{A,0}$. Under $\|\widehat{\pi}_A - \pi_{A,0}\| = o_p(n^{-1/4})$ alone, $\sqrt{n}\,\tau_j\,\mathbb{P}[w_{ij1}(W; \widehat{\eta}) - w_{ij1}(W; \eta_0)]$ need not converge to $0$ when $\tau_j \neq 0$.
- **Counterexample (`ErrataCounterexamples.lean`)**: `Papers.arxiv_2605_03285.hajek_piA_perturbation_diverges_under_quarter_rate` constructs a 32-point model satisfying `(A1)`–`(A4)` with $\tau_j = 2$ and deterministic probability-preserving $O(n^{-1/3}) = o(n^{-1/4})$ perturbation $\widehat{\pi}_{A,n}$ (taking values in $[1/4, 3/4]$ and summing to $1$ across areas), proving $\sqrt{n}\,|\mathbb{E}[w_{ij1}(W; \widehat{\eta}_n)] - 1| \to \infty$ as $n \to \infty$, while the combined weight satisfies $\mathbb{E}[w_{ij1} + w_{ij2}] = 1$ identically for all $n$.
- **Formalized repairs (`AsymptoticsDefs.lean`, `AsymptoticsHajek.lean`, `AsymptoticsOrthoHajek.lean`)**:
  - **Repaired standard Hájek theorem**: `Papers.arxiv_2605_03285.sqrt_mul_hajekAreaATE_sub_linear_repr` and `tendstoInDistribution_sqrt_mul_hajekAreaATE_sub` prove the asymptotic linear representation and asymptotic normality of `hajekAreaATE` under `(SA1)`–`(SA3)` together with the explicit hypothesis `hπA_bias` that the $\pi_A$-sensitivity bias vanishes at $o_p(n^{-1/2})$ (for example, when $\widehat{\pi}_A$ is $o_p(n^{-1/2})$-unbiased or $\tau_j = 0$).
  - **Orthogonalized Hájek estimator**: `Papers.arxiv_2605_03285.orthoHajekAreaATE` normalizes by $w_{ij1} + w_{ij2}$ (which cancels $\widehat{\pi}_A$ identically via `orthoHajekAreaATE_eq`), and `sqrt_mul_orthoHajekAreaATE_sub_linear_repr` and `tendstoInDistribution_sqrt_mul_orthoHajekAreaATE_sub` prove Theorem 3 unconditionally under `(SA1)`–`(SA3)` alone.
