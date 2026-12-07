# Proper Bayes Minimax Multiple Shrinkage Estimation

> This formalization is of v4 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Proper Bayes minimax multiple shrinkage estimation* by Pankaj Bhagwat,
William E. Strawderman, and Edward I. George (`arXiv:2607.23717`).

## Source & Attribution

- **Title**: *Proper Bayes minimax multiple shrinkage estimation*
- **Author(s)**: Pankaj Bhagwat, William E. Strawderman, Edward I. George
- **Copyright**: Copyright © 2026 Pankaj Bhagwat, William E. Strawderman, Edward I. George (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2607.23717 (`arXiv:2607.23717v4`); arXiv math.ST (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All mathematical definitions, lemmas, propositions, theorems, corollaries, analytical examples,
and Section 6 analytical scaling, monotonicity, and Monte Carlo risk-difference unbiasedness
results in `arXiv:2607.23717` are proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`), with zero `sorry`s, zero external megatheorem axioms, and zero
unproved conjecture hypotheses.

- **Sections 1–5 (Complete)**: Every decision-theoretic foundation (minimax risk `d` of the
  isotropic Gaussian location model `N_d(θ, I_d)` under squared error loss, Brown's posterior mean
  identity, and proper Bayes optimality under any probability prior), Stein's unbiased risk
  difference identity (with both radial-cutoff Fatou dominance and bounded-score integrability),
  single-target spherical Baranchik shrinkage (Lemmas 1 and 2), multiple-target adaptive shrinkage
  (Lemma 3, Theorem 1, outer/inner covering Lemmas 4 and 5, and Theorem 2), marginal rescaling and
  pseudo-Bayes minimaxity (Theorem 3, Corollary 1, and Example 1), hierarchical normal variance
  mixture priors and integration-by-parts/monotone-likelihood-ratio regularity (Lemma 6 and
  Theorem 4), rescaled Strawderman priors (Example 2), and rescaled multivariate Student-$t$
  priors (Example 3) are formalized in full generality together with unconditional concrete
  witnesses in dimensions `d = 5` and `d = 6`.
- **Section 6 & Appendix**: All analytical formulas and properties in Section 6 — the lower
  incomplete gamma closed form of the Strawderman shrinkage function, parameter antitonicity of
  `r_α(t)` and monotonicity of the threshold `t_α` (Subsection 6.1), optimality of `ρ` and closed
  sufficient scaling bounds in both regimes `ρ_max(d, α) < 1` and `ρ_max(d, α) ≥ 1` (Subsections
  6.2–6.3), symmetric two-target `1_d`-axis geometry, and unbiasedness of the Monte Carlo empirical
  risk-difference estimator — are formalized analytically. The finite-grid Monte Carlo numerical
  simulation tables and empirical plots in Section 6 and the Appendix are numerical illustrations
  rather than formal theorems.
- **Formalization notes**: None (`## Formalization Notes`).

## Section-to-Module Mapping

| Paper Section | Module | Summary of Formalized Results |
|:--- |:--- |:--- |
| Sections 1–2 (Decision Theory, Brown's Identity & SURE) | `Papers/arxiv_2607_23717/SingleTargetShrinkage.lean` | Isotropic Gaussian location risk `quadraticRisk`, exact minimax risk `minimaxRisk = d`, `IsMinimaxEstimator`, `priorMarginalDensity`, `brownEstimator`, posterior disintegration `gaussianPosteriorKernel_ae_eq_posterior`, proper Bayes optimality `isBayesEstimator_brownEstimator`, Stein's unbiased risk difference `steinRiskDiffEstimate`, `4 Δ(√m) / √m` factorization, and minimaxity under `D_δ(x) ≤ 0`. |
| Section 2 (Spherical Marginals & Baranchik Shrinkage) | `Papers/arxiv_2607_23717/RadialShrinkage.lean` | Spherical marginals `radialMarginal`, shrinkage profile `radialShrinkageFun`, `baranchikEstimator` (including James–Stein specialization), radial Laplacian and SURE formulas, Lemma 1 (`laplacian_sqrt_radialMarginal_nonpos_and_steinRiskDiffEstimate_nonpos`), Lemma 2 (`laplacian_radialMarginal_nonpos_and_steinRiskDiffEstimate_nonpos`), and single-target minimaxity. |
| Sections 3–4 & Section 5 (Theorem 4) | `Papers/arxiv_2607_23717/MultipleShrinkage.lean` | Mixture marginals `multipleShrinkageMarginal`, adaptive weights `adaptiveShrinkageWeight`, `multipleShrinkageEstimator`, convex-combination representations, Lemma 3 (`laplacian_multipleShrinkageMarginal_nonpos`), Theorem 1, outer/inner covering regions `outerShrinkageRegion` and `innerShrinkageRegion`, Lemmas 4 and 5, Theorem 2 (`isMinimaxEstimator_multipleShrinkageEstimator`), `rescaledRadialProfile`, `shrinkageThreshold`, Theorem 3, Corollary 1, Example 1 (`pseudoBayesProfile` + `d = 5, b = 5` witness), and Section 5 Theorem 4 (`isMinimaxEstimator_varianceMixtureMultiplePrior`, `isBayesEstimator_and_isMinimaxEstimator_varianceMixtureMultiplePrior`). |
| Section 5 (Normal Variance Mixture Priors & Lemma 6) | `Papers/arxiv_2607_23717/VarianceMixtureMarginals.lean` | Hierarchical priors `mixingMeasure`, `varianceMixturePrior`, `varianceMixtureMultiplePrior`, properness (`IsProbabilityMeasure`) and covariance positive definiteness, exact Gaussian convolution marginalization `integral_multivariateGaussianPDFReal_varianceMixturePrior`, Lemma 6 (`varianceMixtureShrinkageFun_eq_sub_expectation`, `monotoneOn_varianceMixtureShrinkageFun`, `antitoneOn_varianceMixtureShrinkageFun_div`, `varianceMixtureShrinkageFun_bounds`), and threshold `varianceMixtureThreshold` existence, positivity, and attainment in `d ≥ 3`. |
| Section 5 (Example 2) & Section 6 | `Papers/arxiv_2607_23717/StrawdermanShrinkage.lean` | Rescaled Strawderman priors `strawdermanMixingDensity`, lower incomplete gamma closed form `varianceMixtureShrinkageFun_strawderman_eq_lowerIncompleteGamma`, exact asymptotic limit `d + 2 - 2 α`, threshold integral characterization `integral_strawdermanThreshold_eq`, proper Bayes minimaxity `isBayesEstimator_and_isMinimaxEstimator_strawdermanMultiplePrior`, `α`-antitonicity of `r_α` and monotonicity of `t_α`, sufficient scaling bounds in both `ρ_max < 1` and `ρ_max ≥ 1` regimes, symmetric `1_d`-axis two-target geometry, Monte Carlo risk-difference unbiasedness, and unconditional `d = 5, α = 3/4` witness. |
| Section 5 (Example 3) | `Papers/arxiv_2607_23717/StudentShrinkage.lean` | Student-$t$ mixing density `studentMixingDensity`, exact measure- and density-level marginal prior equivalence at `a = 1` with `TauCeti.Probability.multivariateTMeasure` and `multivariateTPDFReal`, logarithmic derivative `ℓ` and `ℓ'` formulas, regularity for `κ ≥ (m + 2) / m`, exact asymptotic limit `lim_{t → ∞} r(t) = d + m`, allowable degree-of-freedom characterizations (`0 < m < d - 4`, `d ≥ 6` for integer `m`), proper Bayes minimaxity `isBayesEstimator_and_isMinimaxEstimator_studentMultiplePrior`, and unconditional `d = 6, m = 1, κ = 3` witness. |
