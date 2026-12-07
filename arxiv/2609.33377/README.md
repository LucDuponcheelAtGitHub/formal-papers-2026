# Optimal Transport Dropout for Structured Predictive Uncertainty (`arXiv:2609.33377v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical model, theoretical results, and diagnostic definitions in
Giacomo Lorenzon and Francesco Regazzoni, *"Optimal Transport Dropout for Structured Predictive
Uncertainty"* (`arXiv:2609.33377v1`).

## Source & Attribution

- **Title**: *Optimal Transport Dropout for Structured Predictive Uncertainty*
- **Author(s)**: Giacomo Lorenzon, Francesco Regazzoni
- **Copyright**: Copyright © 2026 Giacomo Lorenzon, Francesco Regazzoni (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.33377 (`arXiv:2609.33377v1`); arXiv cs.LG (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All results in this formalization are proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) with zero `sorry`s. All declarations for this paper live inside
`namespace Papers.arxiv_2609_33377`.

The formalization covers all mathematical definitions, propositions, identities, and proofs from:

- **Section 3.1–3.3 & Section 4.2**: Mask modulation, factorised and transported mask laws,
  pushforward predictive distributions, a concrete non-factorisation witness showing transported
  masks leave the product family, Energy Distance and Energy Score strict properness on
  finite-dimensional real inner product spaces (which are of strong negative type), the dynamic
  Lagrangian continuity equation and Benamou–Brenier kinetic-action lower bound
  $(1 / 2) W_2^2(\mu_0, \mu_1) \le \mathcal{A}(\psi)$, the regularised OTD training objective,
  population excess risk and deterministic-target collapse, and ensemble predictive dispersion.
- **Appendix A & Appendix C & Appendix F ($K_{\mathrm{ES}} = 1$)**: Sample predictive mean,
  RMSE, MAE ($\mathrm{MAE} \le \mathrm{RMSE}$), the U-statistic Monte Carlo Energy Score
  $\hat{S}_{\mathrm{ES}}^K$ (nonnegativity for $K \ge 2$, comparison with the V-statistic
  ensemble Energy Score, unbiasedness for i.i.d. samples, and the $K = 1$ reduction), empirical
  CDF and quantiles, central empirical predictive intervals, PICP, Sharpness, MACE
  ($\mathrm{MACE}^2 \le \mathrm{coverageCalibrationMse}$), Concrete mask relaxation (with exact
  $\mathcal{U}(0, 1)^d$ recovery at $p = 1/2, \tau = 1$), logit-space induced mask ODE velocity,
  Euler/Heun integration updates, Monte Carlo kinetic action and empirical training objective, and
  modulated hidden-layer maps.
- **Appendix B**: Restricted one-dimensional Energy Score / CRPS equivalence and unique Dirac
  minimizer; closed-form Gaussian Energy Score for $\mathcal{N}(\mu, s^2)$, strict monotonicity
  and unique minimization at $s = 0$ for $\mu = y$, unique positive minimizer
  $s_\ast = |\mu - y| / \sqrt{\log 2}$ with verified numerical bracket
  $1.2011 < (\sqrt{\log 2})^{-1} < 1.2012$ for $\mu \ne y$; general centred non-degenerate
  location–scale convexity, Lipschitz continuity, coercivity, and existence/positivity of global
  minimizers; residual scaling, symmetric-law sign-independence, and interior first-order
  optimality; symmetric two-point optimal dispersion $a_\ast = |e|$; and mean-constraint
  non-attainment ($\inf = 0$ unattained for $e \ne 0$), backed by concrete Gaussian, Rademacher,
  and centred exponential witnesses.
- **Appendix G**: Low-latent lifted predictor and conditional OT predictor generalizations.

Empirical experiments, training protocols, neural-network hyperparameter tables, numerical PDE
simulations (Ginzburg–Landau semi-implicit scheme in Appendix D.4), timing sweeps (Appendix F),
and benchmark plots/tables (Section 4 and Appendices D–G) are experimental evaluations rather than
formal mathematical theorems. (Two minor typographical differences in experimental prose—Appendix D.2
referencing `fig:bimodal` where `fig:rom` depicts the ROM plot, and Appendix D.4 prose writing
$\tau = 0.1$ where Table 7 lists $\tau = 1.0$—concern simulation settings only, do not affect any
mathematical claim, and therefore leave `## Formalization Notes` as `None.`.)

## Module Map

- [Papers/arxiv-2609.33377.lean](Papers/arxiv_2609_33377/): Top-level umbrella module exporting
  all four paper modules below.
- [Papers/arxiv-2609.33377/OTDModel.lean](Papers/arxiv_2609_33377/OTDModel.lean): Section 3.1–3.3, Section 4.2, Appendix C,
  and Appendix G (mask transport, Energy Score properness, continuity equation, Benamou–Brenier
  bound, population risk, dispersion, Concrete sampling, logit ODEs, discretization, generalized
  predictors).
- [Papers/arxiv-2609.33377/Diagnostics.lean](Papers/arxiv_2609_33377/Diagnostics.lean): Appendix A, Appendix C Monte Carlo
  Energy Score, and Appendix F single-sample baseline (predictive mean, RMSE, MAE, unbiased
  $\hat{S}_{\mathrm{ES}}^K$, empirical quantiles, predictive intervals, PICP, Sharpness, MACE).
- [Papers/arxiv-2609.33377/GaussianEnergyScore.lean](Papers/arxiv_2609_33377/GaussianEnergyScore.lean): Appendix B
  one-dimensional Energy Score / CRPS projection and closed-form Gaussian scale-family optimality.
- [Papers/arxiv-2609.33377/LocationScaleEnergyScore.lean](Papers/arxiv_2609_33377/LocationScaleEnergyScore.lean):
  Appendix B general centred location–scale theory, residual scaling and symmetry, first-order
  optimality, symmetric two-point optimality, mean-constraint non-attainment, and non-degenerate
  witnesses.
- `## Formalization Notes`: Formalization notes log (`None.`).

Reusable finite-dimensional energy-distance definiteness, isometry invariance, and Energy Score
strict properness theorems established alongside this formalization reside in
`PaperLib/Probability/Distributions/EnergyDistance/Properness.lean`.
