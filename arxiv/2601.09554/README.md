# On Linear Estimators for some Stable Vectors

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *On Linear Estimators for some Stable Vectors* by Rayan Chouity,
Charbel Hannoun, Jihad Fahs, and Ibrahim Abou-Faycal (`arXiv:2601.09554v1`).

## Source & Attribution

- **Title**: *On Linear Estimators for some Stable Vectors*
- **Author(s)**: Rayan Chouity, Charbel Hannoun, Jihad Fahs, and Ibrahim Abou-Faycal
  (Department of Electrical and Computer Engineering, American University of Beirut, Beirut,
  Lebanon)
- **Copyright**: Copyright © 2026 Rayan Chouity, Charbel Hannoun, Jihad Fahs, and Ibrahim
  Abou-Faycal, retained under the Creative Commons Attribution 4.0 International license.
- **Source**: https://arxiv.org/abs/2601.09554 (`arXiv:2601.09554v1`,
  `Heavy-Tailed-Estimation.tex`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`),
  canonical URL https://creativecommons.org/licenses/by/4.0/, legal code
  https://creativecommons.org/licenses/by/4.0/legalcode
- **Disclaimer of Warranties**: The original work is licensed without warranties or conditions of
  any kind, as set forth in Section 5 of the Creative Commons Attribution 4.0 International Public
  License (https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: The Lean 4 modules (`Papers/arxiv_2601_09554.lean` and
  `Papers/arxiv_2601_09554/*.lean`) and companion documentation (`Papers/arxiv_2601_09554/README.md`)
  are an AI-generated formalization adapted from `arXiv:2601.09554v1` by translating and
  formalizing the paper's mathematical definitions, lemmas, corollaries, theorems, and proofs in
  Lean 4. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Notes

All nine compiled mathematical claims and model specifications in Sections II–IV of
`arXiv:2601.09554v1` (`Heavy-Tailed-Estimation.tex`) hold and are
proved in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). During
formalization, four minor intermediate proof discrepancies in `Heavy-Tailed-Estimation.tex` were
identified, repaired in our definitions/proofs, and accompanied by formal counterexample theorems:

1. **Subordinator Laplace transform, error characteristic function, and error dispersion in
   Section IV-B (`Heavy-Tailed-Estimation.tex:1050–1062`)**:
   - In the proof of Theorem 3 (`Heavy-Tailed-Estimation.tex:1052`), for
     $A \sim \mathcal{S}\left(\frac{\alpha}{2}, 1, \gamma_A, 0\right)$ with
     $\gamma_A = \cos^{\frac{2}{\alpha}}\left(\frac{\pi \alpha}{4}\right)$, the Laplace transform is
     written as $\mathbb{E}[e^{-u A}] = \exp(-|\gamma_A u|^{\alpha/2})$, and consequently
     (`Heavy-Tailed-Estimation.tex:1057`) the error characteristic function is written as
     $\phi_E(t) = \exp\left(-\left(\frac{1}{2}\sigma_G^2(b)\gamma_A\right)^{\alpha/2}|t|^\alpha\right)$.
     In fact, because the Laplace transform of $\mathcal{S}(\alpha/2, 1, s, 0)$ is
     $\exp(-(s u)^{\alpha/2} / \cos(\pi\alpha/4))$, the scale choice
     $s = \cos^{\frac{2}{\alpha}}\left(\frac{\pi \alpha}{4}\right)$ cancels the cosine factor and
     yields $\mathbb{E}[e^{-u A}] = \exp(-u^{\alpha/2})$ and
     $\phi_E(t) = \exp\left(-\left(\frac{1}{2}\sigma_G^2(b)\right)^{\alpha/2}|t|^\alpha\right)$
     (formalized in `Papers.arxiv_2601_09554.integral_exp_neg_mul_subordinatorMeasure_cosScale`
     and `Papers.arxiv_2601_09554.hasLaw_subGaussianEstError_cosScale`, and refuted as written
     in `Papers.arxiv_2601_09554.subordinator_cosScale_laplace_ne_paper_formula` and
     `Papers.arxiv_2601_09554.subGaussianEstError_charFun_ne_paper_formula`).
   - Furthermore, at `Heavy-Tailed-Estimation.tex:1061`, the dispersion of $E$ is written with outer
     exponent $\alpha / 2$ as $\gamma(b) = \left(\frac{1}{2}\sigma_G^2(b)\gamma_A\right)^{\alpha/2}$
     rather than outer exponent $1 / 2$ (which gives $\gamma_E(b)^\alpha$ instead of the
     $\mathrm{S}\alpha\mathrm{S}$ dispersion $\gamma_E(b) = \sqrt{\frac{1}{2}\sigma_G^2(b)}$;
     refuted in `Papers.arxiv_2601_09554.subGaussianEstError_dispersion_ne_paper_formula` and
     `Papers.arxiv_2601_09554.subGaussianEstError_dispersion_ne_rpow_half_alpha`). Since
     $x \mapsto x^{1/2}$ is strictly increasing on $[0, \infty)$, minimizing $\gamma_E(b)$ still
     reduces to minimizing $\sigma_G^2(b)$, so Theorem 3's optimality conclusion
     $\hat{b} = \rho \frac{\sigma_{G_1}}{\sigma_{G_2}}$ holds verbatim
     (`Papers.arxiv_2601_09554.optimal_subGaussian_dispersion_estimator_cosScale`).
2. **Conditional likelihood variance index in Lemma 2 (`Heavy-Tailed-Estimation.tex:972`)**:
   In the proof of Lemma 2, the posterior density of $A$ given $Y = y$ is written as
   $p_{A \mid Y = y}(a) \propto a^{-1/2} \exp\left(-\frac{y^2}{2 a \sigma_{G_1}^2}\right) p_A(a)$
   with $\sigma_{G_1}^2$ in place of $\sigma_{G_2}^2$ (since $Y = \sqrt{A} G_2$ has conditional
   variance $a \sigma_{G_2}^2$ given $A = a$). Our formalization uses the exact conditional
   variance $a \sigma_{G_2}^2$ in `Papers.arxiv_2601_09554.subordinatorCondPDFReal` and
   documents the distinction in
   `Papers.arxiv_2601_09554.subGaussian_bayes_subordinator_likelihood_ne_sigma1`.
3. **Cauchy tie-case minimizer set in the proof of Theorem 2 (`Heavy-Tailed-Estimation.tex:785`)**:
   While Theorem 2 (`Heavy-Tailed-Estimation.tex:653, 659`)
   notes that either endpoint achieves optimality when $\alpha \le 1$ and
   $|a_{21}\gamma_{Z_1}| = |a_{22}\gamma_{Z_2}|$, the proof branch for $\alpha = 1$
   (`Heavy-Tailed-Estimation.tex:785`) lists only the two-point set
   $\{a_{11}/a_{21}, a_{12}/a_{22}\}$. In fact, at $\alpha = 1$, the derivative vanishes across
   the entire closed interval between $a_{11}/a_{21}$ and $a_{12}/a_{22}$, so every point in that
   interval achieves the global minimum
   (`Papers.arxiv_2601_09554.isMinOn_linearMixErrorDispersion_one_iff_of_eq`,
   `Papers.arxiv_2601_09554.exists_interior_min_linearMixErrorDispersion_one_of_eq`), whereas
   for $0 < \alpha < 1$ the global minimizer set is strictly the two-point set
   $\{a_{11}/a_{21}, a_{12}/a_{22}\}$
   (`Papers.arxiv_2601_09554.isMinOn_linearMixErrorDispersion_iff_of_lt_one_of_eq`).
4. **Posterior subordinator weighting in the proof of Theorem 4
   (`Heavy-Tailed-Estimation.tex:1113`)**:
   In the marginalization integral
   $p_{X \mid Y}(x \mid y) = \int_0^\infty p_{X \mid (Y, A)}(x \mid (y, a)) \, p(a) \, da$, the
   factor $p(a)$ denotes the posterior density $p_{A \mid Y = y}(a)$ (formalized via
   `Papers.arxiv_2601_09554.subordinatorCondPDFReal` in
   `Papers.arxiv_2601_09554.subGaussianPosteriorPDFReal` and
   `Papers.arxiv_2601_09554.condDistrib_subGaussianX_ae_eq_withDensity_posteriorPDF`).

## Mathematical Scope

This formalization covers all compiled definitions, lemmas, corollaries, and theorems in Sections
II, III, and IV of `arXiv:2601.09554v1` (`Heavy-Tailed-Estimation.tex`
up to `\end{document}`), strictly inside `namespace Papers.arxiv_2601_09554`. Every result is
proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero
`sorry`s, zero imported megatheorems, and zero open-conjecture or conditional hypotheses.

The paper analyzes Bayesian and linear estimation of a random variable $X$ from an observation $Y$
when $(X, Y)^{\top}$ is a symmetric $\alpha$-stable ($\mathrm{S}\alpha\mathrm{S}$) vector with
stability index $0 < \alpha < 2$ under two distinct dependency models:

1. **Linear-Mix Model** (Eq. (1), Eq. (2)):
   $(X, Y)^{\top} = A (Z_1, Z_2)^{\top}$ where $Z_1 \sim \mathcal{S}(\alpha, \gamma_{Z_1})$ and
   $Z_2 \sim \mathcal{S}(\alpha, \gamma_{Z_2})$ are independent $\mathrm{S}\alpha\mathrm{S}$ random
   variables, $a_{21} \neq 0$, $a_{22} \neq 0$, and $A$ is full-rank.
   - **Conditional Expectation Estimator (Section III-A, Theorem 1)**:
     The conditional expectation $\mathbb{E}[X \mid Y = y]$ is linear in $y$ with slope
     $$\frac{(|a_{21}|\gamma_{Z_1})^\alpha (a_{11}/a_{21}) + (|a_{22}|\gamma_{Z_2})^\alpha (a_{12}/a_{22})}{(|a_{21}|\gamma_{Z_1})^\alpha + (|a_{22}|\gamma_{Z_2})^\alpha},$$
     specializing in the additive-noise case $a_{11} = 1, a_{12} = 0$ (Eq. (12)) to
     $\frac{\gamma_X^\alpha |a_{21}|^\alpha}{\gamma_X^\alpha |a_{21}|^\alpha + \gamma_{Z_2}^\alpha |a_{22}|^\alpha} \frac{y}{a_{21}}$.
     We formalize:
     * the Fourier-domain Leibniz derivative and integration-by-parts identity for all
       $0 < \alpha \le 2$ (`linearMix_fourier_condExp_eq`),
     * the joint Lebesgue density of $(X, Y)$, regular conditional distribution `condDistrib X Y P`
       identification with `linearMixCondKernel`, conditional characteristic function
       $\phi_{X \mid Y}(t, y) = \frac{1}{2\pi p_Y(y)} I(t, y)$, and first-moment integrability and
       linearity $\int x \, \partial(\mathrm{condDistrib}\ X\ Y\ P\ y)(x) = \mathbb{E}[X \mid Y = y]$
       for all $0 < \alpha \le 2$ (`integral_condDistrib_linearMix_ae_eq`,
       `integral_condDistrib_linearMix_additive_ae_eq`), and
     * the global Bochner conditional expectation $\mathbb{E}[X \mid \sigma(Y)]$ for $1 < \alpha \le 2$
       (`condExp_linearMix_ae_eq`, `condExp_linearMix_additive_ae_eq`).
   - **Dispersion-Optimal Linear Estimator (Section III-B, Theorem 2)**:
     For a linear estimator $\hat{X}(Y) = a Y$, the estimation error $a Y - X$ is
     $\mathrm{S}\alpha\mathrm{S}$ with dispersion
     $\gamma_e(a) = (|a_{21} a - a_{11}|^\alpha \gamma_{Z_1}^\alpha + |a_{22} a - a_{12}|^\alpha \gamma_{Z_2}^\alpha)^{1/\alpha}$.
     For $\alpha > 1$, the unique global minimizer is
     $$\hat{a} = \frac{(|a_{21}|\gamma_{Z_1})^{\frac{\alpha}{\alpha-1}} (a_{11}/a_{21}) + (|a_{22}|\gamma_{Z_2})^{\frac{\alpha}{\alpha-1}} (a_{12}/a_{22})}{(|a_{21}|\gamma_{Z_1})^{\frac{\alpha}{\alpha-1}} + (|a_{22}|\gamma_{Z_2})^{\frac{\alpha}{\alpha-1}}},$$
     which differs strictly from the conditional expectation slope whenever $1 < \alpha < 2$ and
     $|a_{21}\gamma_{Z_1}| \neq |a_{22}\gamma_{Z_2}|$ (`linearMixOptCoeffGtOne_ne_condExpCoeff`,
     `linearMixOptCoeffGtOne_additive_ne_condExpCoeff`). For $0 < \alpha \le 1$, the unique global
     minimizer is $a_{11}/a_{21}$ when $|a_{21}\gamma_{Z_1}| > |a_{22}\gamma_{Z_2}|$ and
     $a_{12}/a_{22}$ when $|a_{21}\gamma_{Z_1}| < |a_{22}\gamma_{Z_2}|$; in the tie case
     $|a_{21}\gamma_{Z_1}| = |a_{22}\gamma_{Z_2}|$, both endpoints achieve the global minimum (with
     exact minimizer set $\{a_{11}/a_{21}, a_{12}/a_{22}\}$ for $0 < \alpha < 1$ and the closed
     interval between them for $\alpha = 1$).

2. **Sub-Gaussian $\mathrm{S}\alpha\mathrm{S}$ Model** (Eq. (3)):
   $(X, Y) = \sqrt{A}\,(G_1, G_2)$ where $(G_1, G_2) \sim \mathcal{N}(\mathbf{0}, \Sigma)$ has
   variances $\sigma_{G_1}^2, \sigma_{G_2}^2$ and correlation $\rho$, independent of a positive
   $(\alpha/2)$-stable random variable
   $A \sim \mathcal{S}(\alpha/2, 1, \cos^{2/\alpha}(\pi\alpha/4), 0)$.
   - **Conditional Representation, Integrability, and Linear Conditional Mean (Section IV-A,
     Lemma 1, Lemma 2, Corollary 1)**:
     Conditionally on $Y$, $X$ admits the representation
     $X \mid Y \overset{d}{=} \rho \frac{\sigma_{G_1}}{\sigma_{G_2}} Y + \sqrt{A_Y}\,Z$ with
     $Z \sim \mathcal{N}(0, \sigma_{G_1}^2(1-\rho^2))$ conditionally independent of $A_Y = A \mid Y$.
     The residual $\sqrt{A_Y}\,Z$ is integrable conditional on $Y = y$ for all $0 < \alpha < 2$,
     yielding the linear conditional mean
     $\mathbb{E}[X \mid Y = y] = \rho \frac{\sigma_{G_1}}{\sigma_{G_2}} y$ across all
     $0 < \alpha < 2$ (`integral_condDistrib_subGaussian_ae_eq`,
     `integral_condDistrib_subGaussian_cosScale_ae_eq`) as well as Bochner conditional expectation
     for $1 < \alpha < 2$ (`condExp_subGaussian_ae_eq`, `condExp_subGaussian_cosScale_ae_eq`).
   - **Dispersion-Optimal Linear Estimator (Section IV-B, Theorem 3)**:
     For $\hat{X}(Y) = b Y$, the estimation error $E = \sqrt{A}(b G_2 - G_1)$ is
     $\mathrm{S}\alpha\mathrm{S}$ with dispersion $\sqrt{\frac{1}{2}\sigma_G^2(b)}$ (and
     $\sqrt{\frac{1}{2}\sigma_G^2(b)\gamma_A}$ under general subordinator scale
     $s = \gamma_A \cos^{2/\alpha}(\pi\alpha/4)$), where
     $\sigma_G^2(b) = b^2 \sigma_{G_2}^2 + \sigma_{G_1}^2 - 2 b \rho \sigma_{G_1}\sigma_{G_2}$.
     The unique global minimizer of the error dispersion is
     $\hat{b} = \rho \frac{\sigma_{G_1}}{\sigma_{G_2}}$, coinciding with the conditional mean
     estimator (`optimal_subGaussian_dispersion_estimator`,
     `optimal_subGaussian_dispersion_estimator_cosScale`).
   - **Maximum A Posteriori Estimator (Section IV-C, Theorem 4)**:
     Marginalizing the conditional Gaussian density $p_{X \mid (Y, A)}(x \mid y, a)$ over the
     posterior law $p_{A \mid Y=y}(a)$, the regular conditional distribution `condDistrib X Y P y`
     has Lebesgue density $p_{X \mid Y}(x \mid y)$, which is finite and uniquely globally maximized
     at $x^*(y) = \rho \frac{\sigma_{G_1}}{\sigma_{G_2}} y$ for every $y \in \mathbb{R}$
     (`optimal_subGaussian_map_estimator`, `optimal_subGaussian_map_estimator_cosScale`).

## Section-to-Module Mapping

| Paper Section | Lean Module | Main Results |
| :--- | :--- | :--- |
| Section II (Eq. (1), Eq. (2), Eq. (4), Eq. (5)) | `Papers.arxiv_2601_09554.LinearMixDefs` | Linear-mix coordinates and scales (`linearMixX`, `linearMixY`, `linearMixScale`), marginal `SαS` laws (`hasLaw_linearMixX`, `hasLaw_linearMixY`), joint characteristic function (`integral_exp_linearMixXY`, `linearMixJointCharFun_eq_factored`), joint/conditional densities and kernel (`linearMixJointPDFReal`, `linearMixCondPDFReal`, `linearMixCondMeasure`, `linearMixCondKernel`) |
| Section III-A (Eq. (7), Eq. (8), Eq. (9), Eq. (10)) | `Papers.arxiv_2601_09554.LinearMixFourier` | Fourier integrand and integral (`linearMixFourierG`, `linearMixFourierI`, `linearMixFourierH`), pointwise derivative and `L¹(ℝ)` bound (`hasDerivAt_linearMixFourierG`, `integrable_linearMixFourierHG_zero`), Leibniz differentiation (`hasDerivAt_linearMixFourierI_zero`), half-line Fourier integration by parts (`integral_Ioi_exp_neg_rpow_mul_cos`, `integral_Ioi_rpow_exp_neg_rpow_mul_sin`, `integral_linearMixFourierHG_zero_eq`), Fourier conditional expectation (`linearMix_fourier_condExp_eq`) |
| Section III-A (Theorem 1) | `Papers.arxiv_2601_09554.LinearMixCond` | Joint density of `(X, Y)` (`hasLaw_linearMix_pair_withDensity`), marginalization (`integral_linearMixJointPDFReal_fst_eq`), `condDistrib X Y P` identification (`condDistrib_linearMixX_ae_eq`), conditional characteristic function (`charFun_linearMixCondMeasure`), conditional mean integrability and linearity for all `0 < α ≤ 2` (`integrable_id_linearMixCondMeasure`, `integral_linearMixCondMeasure`, `integral_condDistrib_linearMix_ae_eq`) |
| Section III-A (Eq. (11), Eq. (12)) | `Papers.arxiv_2601_09554.LinearMixCondExp` | First-moment Fourier identity (`integral_mul_exp_stableMeasure`), Bochner conditional expectation for `1 < α ≤ 2` (`condExp_linearMix_ae_eq`), additive-noise specializations (`linearMixCondExp_additive_eq`, `linearMixCondExp_additive_eq_gammaX`, `integral_condDistrib_linearMix_additive_ae_eq`, `condExp_linearMix_additive_ae_eq`), dual `α = 1` / `α = 3/2` witnesses (`linearMixCondExp_intendedDomain_witness`) |
| Section III-B (Eq. (13), Eq. (14), Eq. (15), Eq. (16), Theorem 2 `α > 1`) | `Papers.arxiv_2601_09554.DispersionOptimalGtOne` | Error `SαS` law (`linearMixEstError`, `linearMixErrorDispersion`, `hasLaw_linearMixEstError`), first and second derivatives (`hasDerivAt_linearMixErrorObj`, `hasDerivAt_deriv_linearMixErrorObj`), optimal coefficient and strict global optimality for `1 < α` (`linearMixOptCoeffGtOne`, `isMinOn_linearMixErrorDispersion_of_one_lt`, `linearMixErrorDispersion_gt_of_ne_of_one_lt`) |
| Section III-B (Theorem 2) | `Papers.arxiv_2601_09554.DispersionOptimal` | `0 < α ≤ 1` optimality and exact tie-case sets (`isMinOn_linearMixErrorDispersion_of_le_one_of_gt`, `isMinOn_linearMixErrorDispersion_of_le_one_of_lt`, `isMinOn_linearMixErrorDispersion_iff_of_lt_one_of_eq`, `isMinOn_linearMixErrorDispersion_one_iff_of_eq`, `exists_interior_min_linearMixErrorDispersion_one_of_eq`), unified Theorem 2 (`optimal_linearMix_dispersion_estimator`), conditional-mean comparison (`linearMixOptCoeffGtOne_ne_condExpCoeff`, `linearMixOptCoeffGtOne_additive_ne_condExpCoeff`, `linearMixOptCoeffGtOne_two_eq`) |
| Section II (Eq. (3)) | `Papers.arxiv_2601_09554.SubGaussianDefs` | Positive `(α/2)`-stable subordinator and Laplace transform (`subordinatorCosScale`, `subordinatorMeasure`, `integral_exp_neg_mul_subordinatorMeasure`, `integral_exp_neg_mul_subordinatorMeasure_cosScale`), canonical covariance matrix (`subGaussianCovMatrix`), orthogonal Gaussian decomposition (`subGaussianOrthogResidual`, `hasLaw_subGaussian_G2_orthogResidual_prod`, `indepFun_subGaussian_AG2_orthogResidual`) |
| Section IV-A (Lemma 1, Lemma 2) | `Papers.arxiv_2601_09554.SubGaussianCond` | Observation density and subordinator posterior kernel (`subGaussianObsPDFReal`, `subordinatorCondKernel`, `condDistrib_subGaussianA_ae_eq`, `subGaussian_bayes_subordinator_likelihood_ne_sigma1`), conditional representation (`subGaussianCondRep`, `map_subGaussianCondYA_stdNormal`, `charFun_subGaussianCondRep`, `condDistrib_subGaussianX_ae_eq`, `condDistrib_subGaussianX_ae_eq_condRep`, `condDistrib_subGaussianX_ae_eq_condRep_cosScale`), residual integrability (`integrable_sqrt_subordinatorCondMeasure`, `integral_abs_subGaussian_Z`, `integrable_subGaussian_residual_condDistrib`, `integral_abs_subGaussian_residual_condDistrib`) |
| Sections IV-A, IV-B, IV-C (Corollary 1, Theorem 3, Theorem 4) | `Papers.arxiv_2601_09554.SubGaussian` | Marginal & joint `SαS` laws (`hasLaw_subGaussianX_cosScale`, `hasLaw_subGaussianY_cosScale`, `hasLaw_subGaussian_linearComb_cosScale`), Corollary 1 (`integral_condDistrib_subGaussian_ae_eq`, `integral_condDistrib_subGaussian_cosScale_ae_eq`, `condExp_subGaussian_ae_eq`, `condExp_subGaussian_cosScale_ae_eq`), Theorem 3 (`hasLaw_subGaussianEstError_cosScale`, `optimal_subGaussian_dispersion_estimator`, `optimal_subGaussian_dispersion_estimator_cosScale`) + Section IV-B counterexamples (`subordinator_cosScale_laplace_ne_paper_formula`, `subGaussianEstError_charFun_ne_paper_formula`, `subGaussianEstError_dispersion_ne_paper_formula`, `subGaussianEstError_dispersion_ne_rpow_half_alpha`), Theorem 4 (`condDistrib_subGaussianX_ae_eq_withDensity_posteriorPDF`, `integral_subGaussianPosteriorPDFReal_eq_one`, `optimal_subGaussian_map_estimator`, `optimal_subGaussian_map_estimator_cosScale`), intended-domain witnesses (`subGaussian_intendedDomain_witness`) |
| Umbrella | `Papers.arxiv_2601_09554` | Re-exports all paper modules |
