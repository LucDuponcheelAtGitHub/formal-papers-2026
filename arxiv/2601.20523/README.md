# Formalization of *Necessary and Sufficient Conditions for Existence of a Unique Solution to Gamma Moment Closure for the Stochastic Ricker Equation* (`arXiv:2601.20523`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Necessary and Sufficient Conditions for Existence of a Unique Solution to Gamma Moment Closure for the Stochastic Ricker Equation*
- **Author(s)**: Haiyan Wang, Melinda Wang
- **Copyright**: Copyright © 2026 Haiyan Wang, Melinda Wang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2601.20523 (`arXiv:2601.20523v1`, submitted 2026-01-28); arXiv math.PR (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview and Formalization Scope

This formalization covers all analytical theorems, lemmas, remarks, derivations, auxiliary-function analysis, Schur-Cohn stability criterion, and stochastic distribution models in Haiyan Wang and Melinda Wang's preprint `arXiv:2601.20523` (`1-26-26-ricker.tex`), with zero `sorry`s and zero custom axioms.

- **Formalized analytical content**:
  - **Section 2.1**: Gamma exponential-power moment identities, the closed 2-dimensional mean--variance recurrence `(G₁, G₂)` for the stochastic Ricker equation $X_{n+1} = X_n \exp(r(1 - X_n)) \varepsilon_n$, trajectory step updates, and convergence of `(G₁, G₂)` to the deterministic Ricker map as variance $s \to 0^+$ and noise intensity $v \to 1$.
  - **Section 3 & Appendix**: The shifted logarithmic ratio lemma ($\Phi(z) = \ln(1+2z)/\ln(1+z)$ and $H(z) = (1+2z)^2 \Phi''(z)$, proved purely analytically without computer algebra), construction of the auxiliary function $F(z; r, v)$, exact reduction of feasible positive equilibria $(\mu, s)$ to positive roots of $F(\cdot; r, v)$, uniqueness of the positive root of $F$ for all $r > 0$ and $v > 1$, the sharp necessary and sufficient condition $v < (2 - e^{-r})^2$ for existence and uniqueness of a feasible positive equilibrium (including non-existence whenever $v \ge 4$), and threshold sign separation of $(\mu^*, s^*)$ across $v = (2 - e^{-r})^2$.
  - **Section 4.1 (analytical stability setup)**: Exact equivalence between the $2 \times 2$ Schur-Cohn inequalities ($1 - \mathrm{tr}\,J + \det J > 0$, $1 + \mathrm{tr}\,J + \det J > 0$, $1 - \det J > 0$), Schur stability (`Matrix.IsSchurStable`), and discrete-time spectral attraction; linearization to discrete-time local asymptotic stability of `closureMap`; and an explicit closed-form locally asymptotically stable equilibrium witness at $r_0 = 2\ln 2$, $v_0 = 27/16$.
  - **Section 4.2 (stochastic model setup)**: Construction of the unit-mean lognormal multiplicative noise distribution $\varepsilon = \exp(\sqrt{\ln v}\, Z - \frac{1}{2}\ln v)$ with second moment $v \ge 1$, joint `Gamma × LogNormal` product-measure witnesses satisfying the moment-closure assumptions (both one-step and stationary at equilibrium), and concrete feasible/unfeasible parameter-regime checks.
- **Notes on numerical experiments and open problem in the source paper**:
  - Sections 2.2, 4.1, 4.2, and the Appendix also contain Monte Carlo ensemble simulations, empirical histograms, hybrid grid-search / Brent root-finding plots, and computer-algebra curve-overlap plots, which are empirical/visual illustrations rather than mathematical theorems.
  - Sections 4.1 and 5 explicitly state as an open mathematical problem (not a claimed theorem) proving analytically across the full parameter region $v < (2 - e^{-r})^2$ that the unique positive equilibrium satisfies the Schur inequalities and is locally asymptotically stable.

## Section-to-Module Mapping

All paper-specific declarations live in `namespace Papers.arxiv_2601_20523`.

| Paper section / source label | Lean module | Main declarations |
|:--- |:--- |:--- |
| Top-level umbrella | `Papers.arxiv_2601_20523` (`Papers/arxiv_2601_20523.lean`) | Re-exports `Closure`, `Auxiliary`, `Equilibrium`, `SchurStability`, `Witnesses` |
| Section 2.1 | `Closure.lean` (`Papers.arxiv_2601_20523.Closure`) | `rickerStep`, `gammaShape`, `gammaScale`, `gamma_mean_eq`, `gamma_var_eq`, `gamma_expectation_pow_mul_exp`, `gamma_expectation_id_mul_exp`, `gamma_expectation_sq_mul_exp`, `gamma_satisfies_closure_exp1`, `gamma_satisfies_closure_exp2` |
| Section 2.1 | `Closure.lean` | `closureMean`, `closureVar`, `closureMap`, `closureMean_pos`, `closureVar_pos`, `contDiffAt_closureMap`, `gamma_moment_closure_equations`, `gamma_moment_closure_equations_of_mean_var`, `gamma_moment_closure_trajectory` |
| Section 2.1 | `Closure.lean` | `deterministicRicker`, `tendsto_closureMean_det_limit`, `tendsto_closureVar_det_limit`, `tendsto_closure_seq_det_limit` |
| Appendix | `PaperLib/Analysis/SpecialFunctions/LogRatio.lean`, `Auxiliary.lean` | `Real.logRatio`, `Real.logRatioWeight`, `Real.logRatioWeight_deriv_neg`, `Real.strictAntiOn_logRatioWeight`, `Real.tendsto_logRatio_nhdsGT_zero`, `Real.tendsto_deriv_logRatio_nhdsGT_zero`, `Real.tendsto_deriv_logRatio_atTop`, `Real.tendsto_logRatioWeight_nhdsGT_zero`, `Real.tendsto_logRatioWeight_atTop`, `lemma_Phi` |
| Section 3.1 | `Auxiliary.lean` | `auxFunc`, `eqMeanFromZ`, `eqVarFromZ`, `eqMeanFromZ_pos_iff`, `eqVarFromZ_pos_iff` |
| Section 3.2–3.4 | `Auxiliary.lean` | `noiseThreshold`, `zMin`, `strictMonoOn_noiseThreshold`, `tendsto_noiseThreshold_atTop`, `not_lt_noiseThreshold_of_four_le`, `auxFunc_zMin_pos_iff`, `exists_auxFunc_eq_zero_lt_zMin`, `existsUnique_auxFunc_eq_zero`, `deriv_auxFunc_zMin_pos`, `zMin_le_of_auxFunc_eq_zero_of_noiseThreshold_le`, `lt_zMin_of_auxFunc_eq_zero_of_lt_noiseThreshold`, `eqMeanFromZ_pos_of_auxFunc_eq_zero_of_lt_noiseThreshold`, `eqMeanFromZ_nonpos_of_auxFunc_eq_zero_of_noiseThreshold_le` |
| Section 3 | `Equilibrium.lean` (`Papers.arxiv_2601_20523.Equilibrium`) | `IsFeasibleEquilibrium`, `closureMean_eq_self_iff_eqMean_eqVar`, `closureVar_eq_self_iff`, `feasible_equilibrium_iff_auxFunc`, `isFeasibleEquilibrium_iff_exists_auxFunc`, `exists_feasible_equilibrium_of_lt_noiseThreshold`, `feasible_equilibrium_at_most_one`, `auxFunc_eq_zero_unique`, `exists_feasible_equilibrium_iff`, `existsUnique_feasible_equilibrium_iff`, `not_exists_feasible_equilibrium_of_four_le` |
| Section 4.1 (, Schur inequalities) | `SchurStability.lean` (`Papers.arxiv_2601_20523.SchurStability`) | `schurInequalities`, `mem_spectrum_ofReal_fin_two_iff`, `isSchurStable_iff_schurInequalities`, `isDiscreteAttracting_toLin'_iff_schurInequalities`, `isDiscreteLocallyAsymptoticallyStable_prod_of_schurInequalities`, `isDiscreteAttractingPt_prod_of_schurInequalities`, plus sharpness counterexamples |
| Sections 2.2, 3, 4.1, 4.2 (distribution models, regime checks, concrete stability) | `Witnesses.lean` (`Papers.arxiv_2601_20523.Witnesses`) | `logNormalNoiseMeasure`, `hasLaw_exp_mul_sub_of_gaussian_zero_one`, `rickerGammaLogNormalMeasure`, `ricker_gamma_logNormal_moment_closure_witness`, `exists_stationary_gamma_logNormal_witness`, concrete `(r, v)` witnesses (`(3/2, 2)`, `(3, 21/20)`, `(3/4, 2)`, `(1, 3)`, `(10, 4)`), `closureJacobian`, `isDiscreteLocallyAsymptoticallyStable_closureMap_two_log_two` |

### Reusable Foundations Developed Alongside

- `PaperLib/Probability/Distributions/GammaExponentialMoments.lean`: exact integrability criterion (`-a < q ∧ -r < τ`) and closed-form exponential-power moments $\mathbb{E}[X^q e^{-\tau X}]$ for `gammaMeasure` and `gammaScaleMeasure`, mean--variance specializations, $L^2$ integrability, strict positivity of $\mathrm{Var}(X e^{-\tau X})$, and exponential/sharpness witnesses.
- `PaperLib/Analysis/SpecialFunctions/LogRatio.lean`: smooth analytic theory of $\Phi(z) = \ln(1+2z)/\ln(1+z)$ and $H(z) = (1+2z)^2 \Phi''(z)$ on $(0, \infty)$, proving $H'(z) < 0$ directly from positive polynomial derivatives of $\ln(1+2z) - B(z)/A(z)$ without computer-algebra black boxes.
