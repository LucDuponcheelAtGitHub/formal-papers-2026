# Formalization of Pillai (2026): *Microergodicity implies orthogonality of Matérn fields on bounded domains in $\mathbb{R}^4$* (`arXiv:2603.23959v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

None. All compiled mathematical definitions, lemmas, propositions, theorems, and corollaries in `arXiv:2603.23959v1` (`arXiv:2603.23959v1`, `Maternd4.tex`) formalize faithfully as stated under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Microergodicity implies orthogonality of Matérn fields on bounded domains in $\mathbb{R}^4$*
- **Author(s)**: Natesh S. Pillai
- **Copyright**: Copyright © 2026 Natesh S. Pillai (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2603.23959 (`arXiv:2603.23959v1`, `arXiv:2603.23959v1`, submitted 2026-03-25); arXiv math.ST (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This directory contains a complete, `sorry`-free Lean 4 formalization of all 14 mathematical theorems, propositions, lemmas, and corollaries in `arXiv:2603.23959v1` (`arXiv:2603.23959v1`, `Maternd4.tex`), proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero custom axioms, zero megatheorems, and zero assumed open conjectures.

Subsections 3.3–3.4 and Section 10 of `Maternd4.tex` report numerical Monte Carlo experiments (empirical distributions of $T_N$ and grid-search Whittle pseudo-likelihood profiles) and state no theorems, propositions, lemmas, or corollaries.

## Mathematical Summary & Module Map

All paper declarations reside inside `namespace Papers.arxiv_2603_23959` and are stated on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers (`EuclideanSpace ℝ (Fin 4)`, `MeasureTheory.Measure`, `C(closure D, ℝ)`, `ProbabilityTheory.IsGaussianProcess`, `ProbabilityTheory.HasGaussianLaw`, `Real.maternCorrelation`, `Real.maternSpectralDensity`):

1. **`Papers/arxiv_2603_23959/Model.lean` (Section 4)**:
   - Four-dimensional Matérn spectral density `maternSpectralDensity4`, covariance kernel `maternCov`, positive semidefiniteness `isCovarianceKernel_maternCov`, field predicate `IsCenteredStationaryMaternField`, and canonical Kolmogorov law `canonicalMaternLaw`.
   - Spectral increment bound `integral_sq_sub_le` and Kolmogorov–Chentsov continuous modifications `exists_continuous_modification` on $\mathbb{R}^4$ and `exists_continuous_modification_closure` on $\overline{D}$.
   - Canonical path law `maternPathLaw` on $C(\overline{D}, \mathbb{R})$, uniqueness `map_continuous_modification_eq_maternPathLaw`, Borel generation by countable dense evaluations `borel_continuousMap_closure_eq_comap_dense`, pushforward characterization `maternObsLaw_eq_map_maternPathLaw` and mutual-singularity transfer `mutuallySingular_maternObsLaw_of_pathLaw`, and the countable dense grid `dyadicGridInDomain` ($D_\infty$, dense on open domains via `dense_dyadicGridInDomain_of_isOpen`).
2. **`Papers/arxiv_2603_23959/LocalizedFourier.lean` (Section 5)**:
   - Smooth compactly supported cutoffs `IsSmoothCutoff` on $D$ (`exists_isSmoothCutoff`), angular Fourier transform `chiHat`, rapid Schwartz decay `norm_chiHat_rapid_decay`, and Plancherel energy `cutoffEnergy` (`plancherel_chiHat`).
   - Localized Fourier coefficients `localizedFourierCoeff` and continuous linear map `localizedFourierCLM`, together with covariance `maternSigma`, pseudo-covariance `maternPi`, diagonal variance `maternDiagVar`, positivity `maternDiagVar_pos`, and integral identities `cov_formulas_matern`.
3. **`Papers/arxiv_2603_23959/DiagonalAsymptotics.lean` (Section 6)**:
   - Spectral difference `hSpec`, relative variance mismatch `deltaCoeff`, high-frequency asymptotics `tendsto_maternDiagVar_div_spectralDensity`, `isEquivalent_maternDiagVar_cutoffEnergy`, `tendsto_maternDiagVar_sub_div_hSpec`, `isEquivalent_maternDiagVar_sub_cutoffEnergy`, and `deltaCoeff_asymptotic` / `deltaCoeff_isLittleO` / `isEquivalent_deltaCoeff`.
   - Frequency shells `shellIndexSet` ($\Lambda_N$), information scale `infoScale` ($L_N$), and logarithmic growth `log_growth_infoScale` / `exists_log_growth_infoScale` ($L_N \asymp \log N \to \infty$).
4. **`Papers/arxiv_2603_23959/DiagonalLikelihood.lean` (Section 3.2)**:
   - Circular complex Gaussian law `circularComplexGaussian`, diagonal product approximation `diagApproxLaw` ($\mathbf{P}_j^{\mathrm{diag}}$), diagonal score `diagScore` ($S_N$), normalized score `diagNormalizedScore`, remainder `diagError` ($R_N$), and full Radon-Nikodym likelihood expansion and score consistency `diagonal_likelihood_expansion`.
5. **`Papers/arxiv_2603_23959/OffDiagonalDecay.lean` (Section 7)**:
   - Weighted envelope `aWeight`, convolution kernels `convA` and `convB`, rapid decay `convA_add_convB_rapid_decay`, $\ell^1(\mathbb{Z}^4)$ summability `summable_convA_sq_zVec` and `summable_convB_sq_zVec`, and off-diagonal bounds `off_diagonal_maternSigma_maternPi_bounds`.
6. **`Papers/arxiv_2603_23959/FourierGaussianLaw.lean` (Section 5)**:
   - Gaussianity of continuous path integrals `hasGaussianLaw_integral_continuous`, joint complex Gaussian law `hasGaussianLaw_localizedFourierCoeff_pair` of `(X_k, X_ℓ)` under `maternPathLaw`, and specialization `cov_formulas_maternPathLaw`.
7. **`Papers/arxiv_2603_23959/SeparationStatistic.lean` (Sections 8, 9 & 2)**:
   - Normalized score statistic `scoreStatistic` ($T_N$), exact means `scoreStatistic_means` and `exists_scoreStatistic_means`, complex Gaussian norm-squared covariance `complex_wick_covariance_normSq` and `covariance_normSq_localizedFourierCoeff`, uniform variance bound and Borel-Cantelli almost-sure convergence `exists_variance_scoreStatistic_le` ($\mathrm{Var}_j(T_N) \le C / L_N$), mutual singularity of path laws `mutuallySingular_maternPathLaw`, main dense-observation singularity theorems `mutuallySingular_maternObsLaw` and `mutuallySingular_maternObsLaw_dyadicGrid`, and concrete unit-ball inhabitation witness `exists_mutuallySingular_canonicalMatern_unitBall`.
