# Formalization of `arXiv:2603.26460`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization (under standard Lean axioms `propext`, `Classical.choice`, `Quot.sound`, with
zero `sorry`s and zero extra axioms) of Valentinian Lungu, Anish Dhir, Mark van der Wilk, and
Ioannis Kontoyiannis, *The relative value of interventional and observational samples in Bayesian
Causal Linear Gaussian Models* (`arXiv:2603.26460`).

## Formalization Notes

Formalization notes for Valentinian Lungu, Anish Dhir, Mark van der Wilk, and Ioannis Kontoyiannis,
*The relative value of interventional and observational samples in Bayesian Causal Linear Gaussian
Models* (`arXiv:2603.26460v1`). Every item below records a mathematical discrepancy in the source
preprint (`arXiv:2603.26460v1`), together with the compiling formal counterexample and amended
statement in `Papers/arxiv_2603_26460/`.

### Summary of Statement Discrepancies

#### 1. Structure Labels $S^1$ and $S^2$ in Section 3 and Interventional Sum Bound in Lemma A.4

- **Source text (`arXiv:2603.26460`, Section 3 & Lemma A.4)**: Section 3 writes
  $S^1$ with $(1, 2)$-entry $1$ (representing $X(1) \to X(2)$ in the adjacency convention) and
  $S^2$ with $(2, 1)$-entry $1$, and Section 3.1 likewise writes $S^1$ ($X(1) \to X(2)$) and $S^2$
  ($X(2) \to X(1)$). By contrast, Eq. (2), Section 4 (Eqs. (5)–(6)),
  and every covariance matrix, density, likelihood, MLE, interventional law, and BGe integral
  throughout Appendices A–G use $S^1$ for $X(2) \to X(1)$ ($X(1) = w X(2) + \epsilon_1$) and $S^2$
  for $X(1) \to X(2)$ ($X(2) = w X(1) + \epsilon_2$). Separately, Lemma A.4
  (Eq. (26)) writes $S_1^Y := \sum_{i=1}^n Y_i(1)^2$ with upper limit
  $n$ instead of the interventional sample count $m$.
- **Formalization**: `Papers/arxiv_2603_26460/Model.lean` follows the paper's covariance,
  likelihood, and interventional convention (`CausalStructure.S1` is $X(2) \to X(1)$,
  `CausalStructure.S2` is $X(1) \to X(2)$) and defines `suffS1Y` as
  $\sum_{j=0}^{m-1} Y_j(1)^2$.

#### 2. Unpushed Prior Evaluation in Theorem 3.1 and Remark 1

- **Source text (`arXiv:2603.26460`, Theorem 3.1 & Remark 1)**:
  The first display of Theorem 3.1 writes
  $$\pi(S^{1*} \mid \mathcal{D}_{\mathrm{obs}}) \xrightarrow{\mathrm{a.s.}}
    \left(1 + \frac{\tau_2^{*2}}{w^{*2}\tau_2^{*2} + \tau_1^{*2}}
    \frac{\pi(\theta^* \mid S^2)}{\pi(\theta^* \mid S^{1*})}\right)^{-1}$$
  (evaluating $\pi(\cdot \mid S^2)$ at $\theta^*$ instead of $\gamma(\theta^*)$ as derived in
  the proof of Theorem 3.1 in Appendix B). Likewise, Remark 1 displays the inverse Jacobian factor
  $\frac{w^{*2}\tau_2^{*2} + \tau_1^{*2}}{\tau_2^{*2}}$ and evaluates $\pi(\cdot \mid S^1)$ at
  $\theta^*$ instead of $\gamma^{-1}(\theta^*)$ with factor
  $\frac{\tau_1^{*2}}{w^{*2}\tau_1^{*2} + \tau_2^{*2}}$.
- **Counterexamples**: Under score-equivalent BGe priors ($\alpha = 3, \beta = 1/2, \lambda = 1$) at
  $\theta^* = (1, 1, 1)$, the true posterior satisfies
  $\pi(S^{1*} \mid \mathcal{D}_{\mathrm{obs}}) \xrightarrow{\mathrm{a.s.}} 1/2$, while the literal
  Theorem 3.1 formula evaluates to $2/3 \neq 1/2$ and the literal Remark 1 formula evaluates to
  $1/3 \neq 1/2$:
  - [`not_ae_tendsto_obsPosterior_S1_unpushed_formula`](Papers/arxiv_2603_26460/ConnectedConcentration.lean)
  - [`not_ae_tendsto_obsPosterior_S2_remark31_literal`](Papers/arxiv_2603_26460/ConnectedConcentration.lean)
- **Amended theorems**: [`ae_tendsto_obsPosterior_S1`](Papers/arxiv_2603_26460/ConnectedConcentration.lean)
  and [`ae_tendsto_obsPosterior_S2_under_S2`](Papers/arxiv_2603_26460/ConnectedConcentration.lean).

#### 3. Factor of 2, Jacobian Determinant Term, and Sign in Remark 4

- **Source text (`arXiv:2603.26460`, Remark 4, Eq. (4))**:
  The displayed statistic writes
  $$2 \log\left(\sqrt{n}\frac{\pi(S^i \mid \mathcal{D}_{\mathrm{obs}})}{\pi(S^{3*} \mid
    \mathcal{D}_{\mathrm{obs}})}\right) + \log \frac{\pi(\theta^* \mid S^i)}{\pi(\theta^* \mid
    S^{3*})} \xrightarrow{d} \chi_1^2.$$
  By Laplace approximation of the marginal likelihood ratio, the constant offset omits the factor
  $2$ on the log-prior ratio, omits $\log(2\pi) + \log(\tau_1^{*2}/\tau_2^{*2})$ (or
  $\log(\tau_2^{*2}/\tau_1^{*2})$ for $S^2$), and reverses the sign on the constant term.
- **Counterexample**: For score-equivalent BGe priors ($\alpha = 3, \beta = 1/2, \lambda = 1$) at
  $\theta^* = (0, 1, 1)$, the exact constant shift vanishes whereas the literal Remark 4 term
  shifts the limiting mean from $1$ to $1 - \frac{1}{2}\log(2\pi)$:
  - [`not_tendstoInDistribution_remark34_literal_bge`](Papers/arxiv_2603_26460/MixedIndependenceConcentration.lean)
- **Amended theorems**:
  [`tendstoInDistribution_log_obsPosterior_odds_S1_S3`](Papers/arxiv_2603_26460/IndependenceConcentration.lean)
  and
  [`tendstoInDistribution_log_obsPosterior_odds_S2_S3`](Papers/arxiv_2603_26460/IndependenceConcentration.lean).

#### 4. Formula for $D_{21}(\eta)$ in Theorem 4.1 and Theorem E.1, and Appendix Proof Signs

- **Source text (`arXiv:2603.26460`, Theorem 4.1 Eq. (9) & Theorem E.1 in Appendix E)**:
  The rate $D_{21}(\eta)$ is displayed in Eq. (9) of Theorem 4.1 and in Theorem E.1 with
  $\left(\sigma_{2,Y}^2 / \tau_2^{*2}\right)^{\eta/2}$ multiplying the logarithm instead of adding
  $\frac{\eta}{2}\log\left(\sigma_{2,Y}^2 / \tau_2^{*2}\right)$ as derived in the proof of Theorem
  E.1 in Appendix E. Two minor proof-display slips also occur in the Appendix: the proof of Lemma
  4.2 in Appendix A writes $> 0$ for the second derivative of $u_{21}(\eta)$ (which vanishes when
  $y = 0$, though $D_{21}$ remains strictly concave because $u_{21}$ is strictly convex when
  $y \neq 0$ and identically $0$ when $y = 0$), and the proof of Theorem D.1 in Appendix D prints
  $-\frac{1-\eta}{2}$ instead of $-\frac{\eta}{2}$ in an intermediate step for $D_{12} - D_{13}$
  (the subsequent final identity is exact).
- **Counterexample**: Under $S^2$ with $\theta^* = (1, 1, 1)$, $y = 0$, and $\eta = 1/2$, the
  normalized log-posterior odds converge almost surely to $-D_{21}(1/2) < 0$, whereas the
  negated literal multiplicative formula evaluates to
  $-\frac{1}{2}\log(3/4)\cdot 2^{1/4} > 0$ (strictly positive, hence $\neq -D_{21}(1/2) < 0$):
  - [`not_ae_tendsto_log_odds_mixPosterior_S2_multiplicative`](Papers/arxiv_2603_26460/ConnectedConcentration.lean)
- **Formalization**: `D21_def` and `strictConcaveOn_D21` in
  [`InterventionalRates.lean`](Papers/arxiv_2603_26460/InterventionalRates.lean), and
  [`ae_tendsto_log_odds_mixPosterior_S2`](Papers/arxiv_2603_26460/ConnectedConcentration.lean).
  The standing non-degeneracy hypothesis $w \neq 0$ (`uai2026-template.tex:275, 604`) is stated
  explicitly in Theorem 4.1 (`ae_tendsto_log_odds_mixPosterior_S1`,
  `ae_tendsto_log_odds_mixPosterior_S2`) and Lemmas 4.1–4.2 (`D12_pos`, `D21_pos`, etc., with the
  $D_{12}$ rate results proved for all $y \in \mathbb{R}$, slightly generalizing Lemma 4.1's
  $y^2 > 0$). Prior regularity in Theorems 3.1, 3.2, 4.1, and 4.2 is stated via standard
  Kass–Tierney–Kadane conditions ($C^4$, integrable, and strictly positive on the parameter domain;
  unconditionally discharged for all BGe priors).

#### 5. Section 5.2.1 Score-Equivalence Condition (Remark 7) and Theorems G.1 and G.2

- **Source text (`arXiv:2603.26460`, Section 5.2.1 Remark 7 & Appendix G)**:
  1. Remark 7 (`uai2026-template.tex:375–382`) states the score-equivalence condition as
     $2\beta = \lambda$ rather than $2\beta\lambda = 1$ (needed for $S_i^{X\lambda} =
     S_i^X + 1/\lambda = S_i^X + 2\beta = S_i^{X\beta}$), implicitly requires $\alpha > 1/2$,
     $\alpha_5 = \alpha - 1/2$, $\alpha_6 = \alpha$ for positivity of the Gamma/Inverse-Gamma
     hyperparameters and matching of the $S^3$ marginal factors, and omits a factor of
     $\sqrt{\lambda}$ on the third component of Eq. (12) (which equals $1$ when
     $\lambda = 1, \beta = 1/2$).
  2. Theorem G.1 (Appendix G, `uai2026-template.tex:1119–1135`) omits the normalizing constant
     $1/c$ from the posterior vector and prints $\sqrt{\eta}$ in place of $\sqrt{\lambda}$ in the
     denominators of the first two components (whereas the proof in Appendix G uses
     $\sqrt{\lambda}$).
  3. Theorem G.2 (Appendix G, `uai2026-template.tex:1162–1173`) prints $\sqrt{\eta}$ in place of
     $\sqrt{\lambda}$ and $\pi^{n + (m+1)/2}$ in place of $\pi^{n + m/2}$ in all three denominators.
- **Counterexamples**:
  - [`bge_scoreEquiv_ne_two_beta_eq_lam`](Papers/arxiv_2603_26460/MixedIndependenceConcentration.lean)
    (at $\alpha = 1, \beta = 1, \lambda = 2$, where $2\beta = \lambda$, $\pi(S^1 \mid x) \neq
    \pi(S^2 \mid x)$)
  - [`bge_obsPosterior_scoreEquiv_ne_missing_sqrt_lam`](Papers/arxiv_2603_26460/MixedIndependenceConcentration.lean)
    (at $\alpha = 1, \beta = 1/8, \lambda = 4$, where $2\beta\lambda = 1$, omitting $\sqrt{\lambda}$
    from Eq. (12) gives $1/5 \neq 1/3$)
  - [`bge_obsMarginalLik_S1_ne_sqrt_eta_formula`](Papers/arxiv_2603_26460/MixedIndependenceConcentration.lean)
  - [`bge_mixMarginalLik_S1_ne_appendix_formula`](Papers/arxiv_2603_26460/MixedIndependenceConcentration.lean)
- **Amended theorems**: [`suffS1Xlam_eq_suffS1Xbeta`](Papers/arxiv_2603_26460/BGePosteriors.lean),
  [`bge_obsPosterior_scoreEquiv`](Papers/arxiv_2603_26460/BGePosteriors.lean),
  [`bge_obsMarginalLik_S1`](Papers/arxiv_2603_26460/BGePosteriors.lean),
  [`bge_obsPosterior`](Papers/arxiv_2603_26460/BGePosteriors.lean),
  [`bge_mixMarginalLik_S1`](Papers/arxiv_2603_26460/BGePosteriors.lean), and
  [`bge_mixPosterior`](Papers/arxiv_2603_26460/BGePosteriors.lean).

#### 6. Appendices A–F: Laplace Neighborhood Quantifier, Fisher Diagonal Ordering, Convergence Mode, Determinant Limit, and Mixed Likelihood-Ratio Identities

- **Source text (`arXiv:2603.26460`, Appendices A, B, C, F)**:
  1. **Appendix A (Lemma A.3 (iii))**: quantifies over every
     $\epsilon > 0$ on $B_\epsilon(\theta_0)$, whereas the Hessian determinant vanishes at
     $\tau_i^2 = 2\hat{\tau}_i^2$ and becomes positive for $\tau_1^2 > 2\hat{\tau}_1^2$. Thus the
     condition holds for sufficiently small $\epsilon > 0$ ($\exists \epsilon > 0$), and in 2D
     (`S3`) a negative-definite $2\times 2$ Hessian has strictly positive determinant. Witness:
     [`exists_det_obsHessian1_pos`](Papers/arxiv_2603_26460/LaplaceRegularity.lean).
  2. **Appendix B & Appendix F**: the displayed diagonal Fisher matrices
     $I_2^X, I_2^Y$ swap the $\tau_1^2$ and $\tau_2^2$ entries relative to the parameterization
     $\theta = (w, \tau_1^2, \tau_2^2)$ needed for the pullback identity
     $J_\gamma(\theta)^\top I_2(\gamma(\theta)) J_\gamma(\theta) = I_1(\theta)$.
  3. **Appendix C**: writes $\sqrt{n}\,r_n \xrightarrow{p} N(0,1)$ where convergence in
     distribution $\xrightarrow{d}$ holds.
  4. **Appendix F (determinant of the mixed Fisher information for $S^3$)**: prints
     $(1 - \eta) / (4 \tau_2^{*4} \tau_1^{*4})$ for $\det(\eta I_3^X(\theta^*) + (1 - \eta)
     I_3^Y(\theta^*))$; because $(I_3^Y)_{22} = 0$, the exact determinant is
     $\eta / (4 \tau_2^{*4} \tau_1^{*4})$. Counterexample:
     [`det_fisherMix3_ne_one_sub_eta_formula`](Papers/arxiv_2603_26460/FisherInformation.lean).
  5. **Appendix F (mixed maximized log-likelihood differences and Bayes-factor rate)**:
     the display for $\ell_{n,m}(\hat{\theta}^3 \mid S^3) - \ell_{n,m}(\hat{\theta}^1 \mid S^1)$
     adds a spurious term $\frac{n_N}{2}\log(1 - (S_{12}^X)^2 / (S_1^X S_2^X))$ that cancels
     algebraically; the display for $\ell_{n,m}(\hat{\theta}^3 \mid S^3) - \ell_{n,m}(\hat{\theta}^2
     \mid S^2)$ prints coefficient $n_N/2$ instead of $n_N$ (so $2(\ell_{n,m}
     (\hat{\theta}^3 \mid S^3) - \ell_{n,m}(\hat{\theta}^2 \mid S^2)) \xrightarrow{d} -\chi_1^2$
     rather than $-\frac{1}{2}\chi_1^2$); and the concluding display of Appendix F states that
     $\sqrt{N}\log(f(\mathcal{D}_{\mathrm{mix}} \mid S^3) / f(\mathcal{D}_{\mathrm{mix}} \mid S^1))$
     is $O_p(1)$, whereas the $\frac{1}{2}\log N$ Occam factor causes $\sqrt{N}\log(\cdot)$ to
     diverge while the Bayes factor itself satisfies
     $\sqrt{N} f(\mathcal{D}_{\mathrm{mix}} \mid S^i) / f(\mathcal{D}_{\mathrm{mix}} \mid S^3) =
     O_p(1)$.
- **Counterexamples**:
  - [`mixLogLik_S3_sub_S1_at_MLE_ne_appendix_eq`](Papers/arxiv_2603_26460/MixedIndependenceConcentration.lean)
  - [`two_mul_mixLogLik_S3_sub_S2_at_MLE_ne_appendix_eq`](Papers/arxiv_2603_26460/MixedIndependenceConcentration.lean)
  - [`not_boundedInProbability_sqrt_mul_log_mixMarginalLik_S3_div_S1`](Papers/arxiv_2603_26460/MixedIndependenceConcentration.lean)
- **Amended theorems**:
  [`ae_eventually_exists_ball_negDef_obsHessian_S1`](Papers/arxiv_2603_26460/LaplaceRegularity.lean),
  [`fisherObs1_eq_pullback_fisherObs2`](Papers/arxiv_2603_26460/FisherInformation.lean),
  [`tendstoInDistribution_sqrt_mul_obsCorr_S3`](Papers/arxiv_2603_26460/ChiSquaredAsymptotics.lean),
  [`det_fisherMix3`](Papers/arxiv_2603_26460/FisherInformation.lean),
  [`mixLogLik_S1_sub_S3_at_MLE`](Papers/arxiv_2603_26460/MLEAndConsistency.lean),
  [`tendstoInDistribution_two_mul_mixLogLik_S2_sub_S3_S3`](Papers/arxiv_2603_26460/ChiSquaredAsymptotics.lean),
  and
  [`boundedInProbability_sqrt_mul_mixMarginalLik_S1_div_S3`](Papers/arxiv_2603_26460/MixedIndependenceConcentration.lean).

## Source & Attribution

- **Title**: *The relative value of interventional and observational samples in Bayesian Causal Linear Gaussian Models*
- **Author(s)**: Valentinian Lungu, Anish Dhir, Mark van der Wilk, Ioannis Kontoyiannis
- **Copyright**: Copyright © 2026 Valentinian Lungu, Anish Dhir, Mark van der Wilk, Ioannis Kontoyiannis (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2603.26460 (`arXiv:2603.26460v1`); arXiv math.ST (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

This formalization covers all mathematical definitions, lemmas, theorems, remarks, and Appendix
calculations in `arXiv:2603.26460v1`,
excluding only empirical/simulation plots (Section 5 simulation curves in Figures 1–7). Every
declaration in `Papers/arxiv_2603_26460/` is proved under standard Lean axioms.

Because the moving-phase multivariate Laplace asymptotic machinery needed in Sections 3–4 is
paper-independent, it is placed in the reusable leaf module
[`PaperLib.Analysis.Asymptotics.MultivariateLaplace`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Analysis/Asymptotics/MultivariateLaplace.lean)
(and invoked without extra axioms).

## Module Map

| Module | Contents |
|:--- |:--- |
| [`Model`](Papers/arxiv_2603_26460/Model.lean) | 2-node SEM (`CausalStructure`), Gaussian laws/densities (`obsLaw`, `intervLaw`), diffeomorphism `gamma` & Jacobian `gammaJacDet`, sufficient statistics, log-likelihoods, marginal likelihoods, and posteriors. |
| [`InterventionalRates`](Papers/arxiv_2603_26460/InterventionalRates.lean) | Rate functions `D12`, `D13`, `D21`, `D23`, Gaussian KL formulas, strict concavity, interior maximizers, decreasing regimes, and parameter-regime witnesses. |
| [`BGePosteriors`](Papers/arxiv_2603_26460/BGePosteriors.lean) | Hierarchical conjugate BGe-type priors (`bgePrior12`, `bgePrior3`), exact closed-form observational & mixed marginal likelihoods/posteriors, and Markov score equivalence (`2βλ = 1`). |
| [`MLEAndConsistency`](Papers/arxiv_2603_26460/MLEAndConsistency.lean) | KL kernel `phi`, closed-form observational/mixed MLEs, global optimality, exact MLE log-likelihood differences, product probability measures, moments, SLLNs, and a.s. MLE consistency. |
| [`FisherInformation`](Papers/arxiv_2603_26460/FisherInformation.lean) | Observational, interventional, and mixed Fisher information matrices, positive definiteness, exact determinants, and `gamma`-pullback identity. |
| [`LaplaceRegularity`](Papers/arxiv_2603_26460/LaplaceRegularity.lean) | Kass–Tierney–Kadane Laplace regularity conditions (i)–(iii), second Fréchet derivative Hessians, and a.s. mixed Hessian convergence under `S3`. |
| [`MarginalAsymptotics`](Papers/arxiv_2603_26460/MarginalAsymptotics.lean) | Uniform Laplace tail separation (condition (iv)), master moving-phase Laplace theorems, and a.s. Laplace expansions for observational and mixed marginal likelihoods. |
| [`ChiSquaredAsymptotics`](Papers/arxiv_2603_26460/ChiSquaredAsymptotics.lean) | `BoundedInProbability` (`O_p(1)`), observational and mixed cross-product CLTs, and `χ₁²` convergence in distribution of maximized log-likelihood ratios. |
| [`ConnectedConcentration`](Papers/arxiv_2603_26460/ConnectedConcentration.lean) | Theorem 3.1, Remarks 1 & 3, Theorem 4.1 (`S1` and `S2` concentration), pushforward invariance of BGe priors, unconditional BGe specializations, and formalization notes counterexamples. |
| [`IndependenceConcentration`](Papers/arxiv_2603_26460/IndependenceConcentration.lean) | Measurability of marginal likelihoods and posteriors, Theorem 3.2 (`O_p(n⁻¹/²)` under `S3`), and repaired Remark 4 (`χ₁²` shifted log-posterior odds). |
| [`MixedIndependenceConcentration`](Papers/arxiv_2603_26460/MixedIndependenceConcentration.lean) | Theorem 4.2 (mixed `O_p(N⁻¹/²)` under `S3`), mixed `χ₁²` log-posterior odds, unconditional BGe specializations for `S3`, and formalization notes counterexamples. |

## Paper-to-Lean Result Mapping

| Paper result (`arXiv:2603.26460`) | Primary Lean declaration(s) |
|:--- |:--- |
| Lemma 3.1 & Eq. (2) | [`obsLaw_S2_gamma`](Papers/arxiv_2603_26460/Model.lean), [`obsDensity_S2_gamma`](Papers/arxiv_2603_26460/Model.lean), [`gamma_bijOn_paramDomain3Prod`](Papers/arxiv_2603_26460/Model.lean) |
| Theorem 3.1 (repaired) & Remark 1 | [`ae_tendsto_obsPosterior_S1`](Papers/arxiv_2603_26460/ConnectedConcentration.lean), [`ae_tendsto_obsPosterior_S2_under_S2`](Papers/arxiv_2603_26460/ConnectedConcentration.lean), [`ae_tendsto_obsPosterior_MEC_sum_S1`](Papers/arxiv_2603_26460/ConnectedConcentration.lean), [`ae_tendsto_obsPosterior_MEC_sum_S2`](Papers/arxiv_2603_26460/ConnectedConcentration.lean) |
| Remark 3 (pushforward odds & BGe score equivalence) | [`ae_tendsto_obsPosterior_odds_S1_div_S2`](Papers/arxiv_2603_26460/ConnectedConcentration.lean), [`obsPosterior_odds_limit_eq_one_iff`](Papers/arxiv_2603_26460/ConnectedConcentration.lean), [`bgePrior_pushforward_eq`](Papers/arxiv_2603_26460/ConnectedConcentration.lean) |
| Theorem 3.2 | [`boundedInProbability_sqrt_mul_one_sub_obsPosterior_S3`](Papers/arxiv_2603_26460/IndependenceConcentration.lean), [`tendstoInDistribution_sqrt_mul_one_sub_obsPosterior_S3`](Papers/arxiv_2603_26460/IndependenceConcentration.lean) |
| Remark 4 (Eq. (4), repaired) | [`tendstoInDistribution_log_obsPosterior_odds_S1_S3`](Papers/arxiv_2603_26460/IndependenceConcentration.lean), [`tendstoInDistribution_log_obsPosterior_odds_S2_S3`](Papers/arxiv_2603_26460/IndependenceConcentration.lean) |
| Theorem 4.1 (Eqs. (8)–(9), repaired $D_{21}$), Theorem D.1 & Theorem E.1 | [`ae_tendsto_log_odds_mixPosterior_S1`](Papers/arxiv_2603_26460/ConnectedConcentration.lean), [`ae_tendsto_mixPosterior_S1_one`](Papers/arxiv_2603_26460/ConnectedConcentration.lean), [`ae_tendsto_log_odds_mixPosterior_S2`](Papers/arxiv_2603_26460/ConnectedConcentration.lean), [`ae_tendsto_mixPosterior_S2_one`](Papers/arxiv_2603_26460/ConnectedConcentration.lean) |
| Lemma 4.1 (Eq. (10)) | [`D12_pos`](Papers/arxiv_2603_26460/InterventionalRates.lean), [`strictConcaveOn_D12`](Papers/arxiv_2603_26460/InterventionalRates.lean), [`D12_existsUnique_maximizer`](Papers/arxiv_2603_26460/InterventionalRates.lean), [`D12_strictAntiOn`](Papers/arxiv_2603_26460/InterventionalRates.lean) |
| Lemma 4.2 | [`D21_pos`](Papers/arxiv_2603_26460/InterventionalRates.lean), [`strictConcaveOn_D21`](Papers/arxiv_2603_26460/InterventionalRates.lean), [`D21_existsUnique_maximizer`](Papers/arxiv_2603_26460/InterventionalRates.lean) |
| Theorem 4.2 | [`boundedInProbability_sqrt_mul_one_sub_mixPosterior_S3`](Papers/arxiv_2603_26460/MixedIndependenceConcentration.lean), [`tendstoInDistribution_log_mixPosterior_odds_S1_S3`](Papers/arxiv_2603_26460/MixedIndependenceConcentration.lean), [`tendstoInDistribution_log_mixPosterior_odds_S2_S3`](Papers/arxiv_2603_26460/MixedIndependenceConcentration.lean) |
| Section 5.2.1 (Remark 7, Eq. (12)) & Appendix G (Theorems G.1 and G.2, repaired) | [`bge_obsMarginalLik_S1`](Papers/arxiv_2603_26460/BGePosteriors.lean), [`bge_obsPosterior`](Papers/arxiv_2603_26460/BGePosteriors.lean), [`bge_obsPosterior_scoreEquiv`](Papers/arxiv_2603_26460/BGePosteriors.lean), [`bge_mixMarginalLik_S1`](Papers/arxiv_2603_26460/BGePosteriors.lean), [`bge_mixPosterior`](Papers/arxiv_2603_26460/BGePosteriors.lean), plus unconditional specializations in [`ConnectedConcentration`](Papers/arxiv_2603_26460/ConnectedConcentration.lean) and [`MixedIndependenceConcentration`](Papers/arxiv_2603_26460/MixedIndependenceConcentration.lean) |
| Appendix A (Lemmas A.1, A.2, A.3, and A.4) | [`obsMLE1`](Papers/arxiv_2603_26460/MLEAndConsistency.lean), [`obsMLE2_eq_gamma_obsMLE1`](Papers/arxiv_2603_26460/MLEAndConsistency.lean), [`ae_tendsto_obsMLE1`](Papers/arxiv_2603_26460/MLEAndConsistency.lean), [`ae_tendsto_mixMLE1`](Papers/arxiv_2603_26460/MLEAndConsistency.lean), [`contDiffOn_obsLogLik_S1`](Papers/arxiv_2603_26460/LaplaceRegularity.lean), [`ae_eventually_bound_iteratedFDeriv_obsLogLik_S1`](Papers/arxiv_2603_26460/LaplaceRegularity.lean), [`ae_eventually_exists_ball_negDef_obsHessian_S1`](Papers/arxiv_2603_26460/LaplaceRegularity.lean), [`eventually_tail_phase3`](Papers/arxiv_2603_26460/MarginalAsymptotics.lean) |
| Appendices B–F (Fisher pullback, Laplace approximations, `χ₁²` limits) | [`fisherObs1_eq_pullback_fisherObs2`](Papers/arxiv_2603_26460/FisherInformation.lean), [`ae_tendsto_obsMarginalLik_laplace_S1`](Papers/arxiv_2603_26460/MarginalAsymptotics.lean), [`ae_tendsto_mixMarginalLik_laplace_S1`](Papers/arxiv_2603_26460/MarginalAsymptotics.lean), [`tendstoInDistribution_two_mul_obsLogLik_S1_sub_S3_S3`](Papers/arxiv_2603_26460/ChiSquaredAsymptotics.lean), [`tendstoInDistribution_two_mul_mixLogLik_S1_sub_S3_S3`](Papers/arxiv_2603_26460/ChiSquaredAsymptotics.lean) |

For statement discrepancies identified in the source preprint alongside compiling counterexamples
and exact repairs, see `## Formalization Notes`.
