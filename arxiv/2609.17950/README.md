# Taylor Diagram and Wasserstein Distance for Model Evaluation

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of:

- **Authors**: Dongwei Chen, Emily J. King, and Hungjui Yu
- **Title**: *Taylor Diagram and Wasserstein Distance for Model Evaluation*
- **Source version**: `arXiv:2609.17950v1` (<https://arxiv.org/abs/2609.17950>)

## Scope and Overview

This formalization covers the mathematical definitions, equations, lemmas, propositions,
corollaries, and theorems from Sections 1, 2, 3, and 4.3 of `arXiv:2609.17950v1`, proved under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Classical Taylor Diagram (Section 1)**:
   - Product-moment correlation coefficient $\rho(X, Y)$ as the $\ell^2(N)$ cosine similarity of
     centered sequences $X'$ and $Y'$, and azimuthal angle $\theta = \arccos(\rho(X, Y))$ bridged to
     Mathlib `InnerProductGeometry.angle` (Equation (1.1)).
   - Classical Taylor diagram law of cosines
     $E(X', Y')^2 = \sigma_X^2 + \sigma_Y^2 - 2 \sigma_X \sigma_Y \rho(X, Y)$ relating centered
     root-mean-square error, sample standard deviations, and product-moment correlation
     (Equation (1.2)).
2. **Wasserstein Distance, Centered Quantiles, and Quantile Correlation (Section 2)**:
   - Centered probability measures $\widetilde{\mu} = (\tau_\mu)_\# \mu$ under the translation
     $\tau_\mu(x) = x - m_\mu$ and `centeredWasserstein` on `TauCeti.WassersteinSpace 2 ℝ`,
     centered quantile functions $\widetilde{F}^{-1}(t) = F^{-1}(t) - m_\mu$ on $(0, 1)$,
     inverse-transform sampling expectation (`integral_eq_integral_quantile`), and $L^2(0, 1)$
     quantile identities for the mean $m_\mu$, variance $\sigma_\mu^2$, and $2$-Wasserstein
     distance $W_2(\mu, \nu)$ on $\mathcal{P}_2(\mathbb{R})$.
   - Quantile correlation coefficient
     $\rho_q(\mu, \nu) = \frac{\langle \widetilde{F}^{-1}, \widetilde{G}^{-1} \rangle_{L^2(0, 1)}}{\sigma_\mu \sigma_\nu} = \cos(\theta)$
     bridged to `ProbabilityTheory.pearsonCorr` on `ProbabilityTheory.unitUniformMeasure` and
     `InnerProductGeometry.angle` in $L^2(0, 1)$ (Equation (2.1)).
   - Irpino--Romano location-size-shape decomposition
     $W_2^2(\mu, \nu) = (m_\mu - m_\nu)^2 + (\sigma_\mu - \sigma_\nu)^2 + 2 \sigma_\mu \sigma_\nu (1 - \rho_q(\mu, \nu)) = (m_\mu - m_\nu)^2 + W_2^2(\widetilde{\mu}, \widetilde{\nu})$
     (Equation (2.2)).
3. **Wasserstein-Taylor Diagram and Empirical Statistical Properties (Section 3)**:
   - **Lemma 3.1 (`\label{WTaylorDiagram}`, Equation `\label{eqn:WTaylorDiagram}`)**:
     $W_2^2(\widetilde{\mu}, \widetilde{\nu}) = \sigma_\mu^2 + \sigma_\nu^2 - 2 \sigma_\mu \sigma_\nu \cos(\theta) = \sigma_\mu^2 + \sigma_\nu^2 - 2 \sigma_\mu \sigma_\nu \rho_q(\mu, \nu)$
     for all $\mu, \nu \in \mathcal{P}_2(\mathbb{R})$ (also on `TauCeti.WassersteinSpace 2 ℝ`).
   - **Proposition 3.2 (`\label{prop:sort}`, Equation `\label{eqn:disccorr1}`)**: for finite
     samples $X, Y : \mathrm{Fin}\,N \to \mathbb{R}$ with sorted rearrangements $X_\circ, Y_\circ$
     and empirical measures $\mu_X = \frac{1}{N} \sum_{i=1}^N \delta_{x_i}$ and
     $\nu_Y = \frac{1}{N} \sum_{i=1}^N \delta_{y_i}$ (bridged to
     `MeasureTheory.empiricalMeasureToWassersteinSpace`),
     $\rho(X, Y) \le \rho(X_\circ, Y_\circ) = \rho_q(\mu_X, \nu_Y)$ with equality (for
     $\sigma_X, \sigma_Y > 0$) if and only if $(x_i - x_j)(y_i - y_j) \ge 0$ for all $i, j$
     (`IsComonotone x y`), attaining the maximum over all support permutations
     (`isGreatest_empiricalCorrelation_perm` / `sSup_empiricalCorrelation_perm`), and
     $W_2(\widetilde{\mu}_X, \widetilde{\nu}_Y) = E(X'_\circ, Y'_\circ)$.
   - **Corollary 3.3**: when $X$ and $Y$ are comonotone (and in
     particular when $X$ and $Y$ are nondecreasing cumulative climate time series), the
     Wasserstein-Taylor diagram coincides with the classical Taylor diagram:
     $\rho_q(\mu_X, \nu_Y) = \rho(X, Y)$,
     $W_2(\widetilde{\mu}_X, \widetilde{\nu}_Y) = E(X', Y')$, $\sigma_{\mu_X} = \sigma_X$,
     $\sigma_{\nu_Y} = \sigma_Y$, and $\theta_q = \theta$.
   - **Theorem 3.4**: for i.i.d. samples $X = (X_i)_{i=1}^N$ and
     $Y = (Y_i)_{i=1}^N$ from $\mu, \nu \in \mathcal{P}_2(\mathbb{R})$ with
     $\sigma_\mu, \sigma_\nu > 0$ and empirical quantile correlation
     $\hat{\rho}_{q, N} := \rho(X_\circ, Y_\circ) = \rho_q(\mu_N, \nu_N)$,
     $|\hat{\rho}_{q, N} - \rho_q(\mu, \nu)| \le \frac{2 W_2(\mu_N, \mu)}{\sigma_\mu} + \frac{2 W_2(\nu_N, \nu)}{\sigma_\nu}$
     whenever $\sigma_{\mu_N} \sigma_{\nu_N} > 0$ (also via `TauCeti.WassersteinSpace 2 ℝ`), and
     $\hat{\rho}_{q, N} \to \rho_q(\mu, \nu)$ almost surely as $N \to \infty$, accompanied by both
     discrete and continuous atomless intended-domain non-vacuity witnesses.
4. **Normalized Taylor and Wasserstein-Taylor Diagrams (Section 4.3)**:
   - Equation (4.1) and Equation (4.2), normalizing the
     classical Taylor diagram by $\sigma_X$ and the Wasserstein-Taylor diagram by $\sigma_\mu$.
   - Sections 4.1 and 4.2 contain numerical tables and plots from convective cloud fraction
     evaluations and synthetic Gaussian simulations illustrating the theoretical results above.

## Section-to-Module Mapping

| Paper Section / Result | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Section 1, Eq. (1.1) & Eq. (1.2) | `Papers/arxiv_2609_17950/TaylorDiagram.lean` | `centeredRMSE`, `taylorAngle`, `taylorAngle_eq_angle`, `cos_taylorAngle`, `empiricalCorrelation_eq_inner_div_norm`, `taylor_diagram_law_of_cosines`, `taylor_diagram_law_of_cosines_cos` |
| Section 2, Eq. (2.1) & Eq. (2.2) | `Papers/arxiv_2609_17950/TaylorDiagram.lean` | `measureMean`, `centerTranslation`, `centeredMeasure`, `centeredWasserstein`, `measureVariance`, `measureStdDev`, `centeredQuantile`, `wassersteinDist2`, `integral_eq_integral_quantile`, `toLp_quantile_eq_quantileLp`, `wassersteinDist2_eq_dist`, `quantileCovariance`, `quantileCorr`, `quantileCorr_eq_pearsonCorr`, `quantileAngle`, `quantileAngle_eq_angle`, `cos_quantileAngle`, `wassersteinDist2_sq_eq_location_add_centered`, `wassersteinDist2_sq_irpino_romano`, `wassersteinSpace_irpino_romano` |
| Section 3, Lemma 3.1 | `Papers/arxiv_2609_17950/TaylorDiagram.lean` | `wasserstein_taylor_law_of_cosines`, `wasserstein_taylor_law_of_cosines_cos`, `wassersteinSpace_taylor_law_of_cosines` |
| Section 3, Proposition 3.2 | `Papers/arxiv_2609_17950/EmpiricalSorting.lean` | `sortPerm`, `sortedVec`, `IsComonotone`, `sampleEmpiricalMeasure`, `sampleEmpiricalMeasure_eq_coe_empiricalMeasureToWassersteinSpace`, `quantile_sampleEmpiricalMeasure_of_mem_Ioc`, `centeredQuantile_sampleEmpiricalMeasure_of_mem_Ioc`, `quantileCovariance_sampleEmpiricalMeasure`, `quantileCorr_sampleEmpiricalMeasure`, `empiricalCorrelation_le_quantileCorr_sampleEmpiricalMeasure`, `empiricalCorrelation_eq_quantileCorr_sampleEmpiricalMeasure_iff_isComonotone`, `isGreatest_empiricalCorrelation_perm`, `sSup_empiricalCorrelation_perm`, `wassersteinDist2_centeredMeasure_sampleEmpiricalMeasure`, `dist_centeredWasserstein_empiricalMeasure_eq` |
| Section 3, Corollary 3.3 | `Papers/arxiv_2609_17950/EmpiricalSorting.lean` | `wasserstein_taylor_recovers_taylor_of_isComonotone`, `quantileAngle_sampleEmpiricalMeasure_eq_taylorAngle_of_isComonotone`, `wasserstein_taylor_recovers_taylor_iff_isComonotone`, `wasserstein_taylor_recovers_taylor_of_monotone`, `quantileAngle_sampleEmpiricalMeasure_eq_taylorAngle_of_monotone` |
| Section 3, Theorem 3.4 | `Papers/arxiv_2609_17950/EmpiricalConvergence.lean` | `norm_inv_norm_smul_sub_inv_norm_smul_le`, `wassersteinDist2_centeredMeasure_le`, `abs_quantileCorr_sub_quantileCorr_le`, `abs_quantileCorr_sub_quantileCorr_le_wassersteinSpace`, `empiricalQuantileCorr`, `abs_empiricalQuantileCorr_sub_quantileCorr_le`, `abs_empiricalQuantileCorr_sub_quantileCorr_le_wassersteinSpace`, `ae_abs_empiricalQuantileCorr_sub_quantileCorr_le`, `tendsto_wassersteinDist2_sampleEmpiricalMeasure_ae`, `eventually_sampleEmpiricalMeasure_stdDev_mul_pos_ae`, `tendsto_empiricalQuantileCorr_ae`, `theorem_3_4_empiricalQuantileCorr_bound_and_tendsto_ae`, `theorem_3_4_iid_nonvacuity_witness`, `theorem_3_4_atomless_fixed_N_nonvacuity_witness` |
| Section 4.3, Eq. (4.1) & Eq. (4.2) | `Papers/arxiv_2609_17950/TaylorDiagram.lean` | `normalized_taylor_diagram_law_of_cosines`, `normalized_taylor_diagram_law_of_cosines_cos`, `normalized_wasserstein_taylor_law_of_cosines`, `normalized_wasserstein_taylor_law_of_cosines_cos`, `normalized_wassersteinSpace_taylor_law_of_cosines` |

## Source & Attribution

- **Title**: *Taylor Diagram and Wasserstein Distance for Model Evaluation*
- **Authors / Creators**: Dongwei Chen, Emily J. King, and Hungjui Yu
- **Source**: `arXiv:2609.17950v1` (<https://arxiv.org/abs/2609.17950>)
- **Copyright**: Copyright © 2026 Dongwei Chen, Emily J. King, and Hungjui Yu. Retained under the
  Creative Commons Attribution 4.0 International license.
- **License**: Creative Commons Attribution 4.0 International (CC BY 4.0) —
  <https://creativecommons.org/licenses/by/4.0/> (full legal code:
  <https://creativecommons.org/licenses/by/4.0/legalcode>).
- **Disclaimer of Warranties**: Pursuant to Section 5 of the CC BY 4.0 license
  (<https://creativecommons.org/licenses/by/4.0/legalcode>), the original work is provided "as-is"
  and "as-available" without representations or warranties of any kind.
- **Adaptation / Modification Notice**: These Lean 4 modules (`Papers/arxiv_2609_17950.lean` and
  `Papers/arxiv_2609_17950/*.lean`) and companion documentation (`README.md`) are an
  AI-generated formalization adapted from `arXiv:2609.17950v1` by translating the paper's
  mathematical definitions, lemmas, propositions, corollaries, and theorems into machine-checked
  Lean 4 code.
- **Non-Endorsement**: Nothing in this formalization constitutes or implies permission to assert or
  imply that the original authors endorse this adaptation or any downstream use.
