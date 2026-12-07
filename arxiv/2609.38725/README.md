# Joint Source-Channel Coding of Gaussian Sources over Block Erasure Channels (`arXiv:2609.38725v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of every definition, nonasymptotic bound, channel-uniform normal
approximation, separate source--channel coding benchmark, and asymptotic rate result in
`main.tex` (`arXiv:2609.38725v2`), built on canonical carriers from
`Mathlib`, `TauCeti`, and `PaperLib` strictly under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) with zero external axioms and zero `sorry`s.

## Source & Attribution

- **Title**: *Joint Source-Channel Coding of Gaussian Sources over Block Erasure Channels: Nonasymptotic Bounds and Channel-Uniform Normal Approximations*
- **Author(s)**: Adeel Mahmood
- **Copyright**: Copyright © 2026 Adeel Mahmood (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.38725 (`arXiv:2609.38725v2`); arXiv cs.IT (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All declarations live in `namespace Papers.arxiv_2609_38725` and are verified under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **Formalized**: All channel, Gaussian-source, spherical-cap, and code definitions (Section II);
  Lemma 1, Corollary 1, Proposition 1, and Corollary 2 (Section II & Appendices A–B);
  Theorem 1, Proposition 2, Theorem 2, Propositions 3–4, and random-threshold / comparison
  identities (Section III & Appendices C–D); Theorem 3, Theorem 4, and the Kostina–Verdú
  list-code converse comparison (Section IV & Appendices E–F); Propositions 5–7, the product-bound
  comparison, and finite-`M` minimum attainment for symmetrized separate source--channel coding
  (Section V & Appendix G); operational blocklengths/rates, `BddAbove` guards, finite-blocklength
  orderings, monotonicity of $k_C(n)$ with rate non-monotonicity counterexample, stationary
  asymptotic limit $\lim_{n \to \infty} k^\star(n)/n = C/R(d)$, Figure 1 asymptotic rate check
  $((1 - 0.1) \log(2^{100})) / R(0.1) \in (54.185, 54.186)$, and joint intended-domain
  non-vacuity witnesses (Section VI).
- **Not formalized**: The plotted empirical curves of Figure 1 for $n = 1, \dots, 32$ and the
  paper's qualitative/numeric discussion comparing plotted values.
- **Formalization notes**: See `## Formalization Notes` (`None.`).

## Module Map

| Module | Source Section / Results | Key Declarations |
|:--- |:--- |:--- |
| `Defs.lean` | §II preliminaries (`BLEC(2^m, p)`, Gaussian source, $L_k$, $R(d)$, $\rho_{k,d}$, $\alpha_{k,d}$) | `blecBlockChannel`, `gaussianSourceMeasure`, `sphericalCapArea`, `sphericalReproductionMeasure`, `sphericalCapProb`, `maximalSourceCap` |
| `Codes.lean` | §II–V code definitions, erasure-count law, $A_n(k)$, $C_n(k)$, $A_{\mathrm{sep}}$ | `DeterministicJSCCCode`, `RandomizedJSCCCode`, `ExistsJSCCCode`, `nonasymptoticAchievabilityBound`, `nonasymptoticConverseBound`, `ssccAchievabilityBound` |
| `SphericalCap.lean` | §II & App. A: Lemma 1, Corollary 1, polar disintegration, Beta/Stirling bounds | `sphericalReproductionMeasure_distortionBall`, `sphericalReproductionMeasure_distortionBall_eq_sphericalCapProb`, `sphericalCapArea_eq_capPrefactor_mul`, `exists_abs_neg_log_capPrefactor_sub_le` |
| `LocalQuadraticCLT.lean` | §II & App. B.1: Proposition 1, Chernoff/Berry–Esseen for $\chi_k^2/k$, $C^2$ criterion | `HasLocalQuadraticExpansion`, `normal_approximation_of_local_quadratic_expansion`, `hasLocalQuadraticExpansion_of_contDiffOn` |
| `GaussianSmoothing.lean` | §II-A/B & App. D: channel info density, Gaussian-smoothed Poisson–binomial Berry–Esseen | `ae_jointInfoDensity_blec`, `auxInfoDensity_blecBlockKernel`, `gaussian_smoothed_berry_esseen_le`, `gaussian_smoothed_uniform_error_le` |
| `NonasymptoticAchievability.lean` | §III & App. C: Theorem 1, Proposition 2, $\overline{\Psi}_j$ comparison | `general_sources_ensemble_excessDistortionProb`, `gmsBlecEnsemble_excessDistortionProb_eq`, `exists_jscc_code_of_nonasymptoticAchievabilityBound`, `exists_jscc_code_stationary` |
| `NonasymptoticConverse.lean` | §IV & App. E: Theorem 3, maximal-cap & Gaussian bathtub converse | `iSup_sphericalReproductionMeasure_distortionBall_eq_maximalSourceCap`, `nonasymptotic_converse`, `nonasymptotic_converse_deterministic` |
| `ListCodeConverse.lean` | App. E.1: Kostina–Verdú hypothesis-testing list-code converse comparison | `hypothesisTestingBeta`, `list_converse_of_nonasymptoticConverseBound`, `hypothesisTestingBeta_le_of_listCode` |
| `SphericalCapCLT.lean` | §II & App. B.2: Corollary 2, local exponential decay and normal approx for $\rho_{k,d}$ | `sphericalCapProb_local_exp_decay`, `spherical_cap_normal_approximation` |
| `SemiAsymptoticAchievability.lean` | §III & App. D: Propositions 3–4, Theorem 2, logistic threshold | `achievabilityKernel_eq_logistic_tail`, `abs_nonasymptoticAchievabilityBound_sub_poisson_binomial_le`, `abs_nonasymptoticAchievabilityBound_sub_normal_le`, `semi_asymptotic_normal_bound`, `semi_asymptotic_achievability` |
| `SemiAsymptoticConverse.lean` | §IV & App. F: Theorem 4, maximal-cap CLT, exponential threshold | `maximalSourceCap_normal_approximation`, `max_one_sub_pow_mul_eq_expMeasure_tail`, `sphericalCapConverseBound_eq_exp_fubini`, `abs_sphericalCapConverseBound_sub_normal_le`, `semi_asymptotic_converse` |
| `SeparateComponents.lean` | §V-A/B & App. G: Propositions 5–6, noncentral $\chi^2$ identity | `integral_ssccSourceCode_excessDistortionProb_eq`, `singleBallCoverProb_eq_cdf_noncentralChiSquared`, `gaussianSourceMeasure_real_distortionBall_eq_singleBallCoverProb`, `integral_ssccChannelCode_errorProb_eq`, `ssccChannelSuccess_mem_Icc` |
| `SeparateCoding.lean` | §V-C, §VI & App. G: Proposition 7, product comparison, finite-`M` optimum | `symmetrizedChannel_prob_eq`, `integral_symmetrizedSSCCCode_excessDistortionProb_eq`, `ssccAchievabilityBound_le_product_bound`, `ssccOptAchievabilityBound`, `exists_min_ssccAchievabilityBound` |
| `Blocklengths.lean` | §VI operational blocklengths/rates, `BddAbove`, ordering, monotonicity | `achievableBlocklength`, `converseBlocklength`, `optBlocklength`, `optBlocklength_le_converseBlocklength`, `converseBlocklength_mono`, `converseRate_not_monotone` |
| `RateBenchmarks.lean` | §VI stationary rate limits, Figure 1 benchmark, intended-domain checks | `tendsto_optRate_stationary`, `tendsto_normalApproxRate_stationary`, `benchmark_asymptoticRate_mem_Ioo`, `exists_intended_domain_nonempty_blocklengths` |
