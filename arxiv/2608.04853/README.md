# Minimal-Norm Extensions of Stationary Kernels on Subgroups of Locally Compact Abelian Groups and Gaussian Conditioning

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Daniel Winkle, *"Minimal-Norm Extensions of Stationary Kernels on Subgroups
of Locally Compact Abelian Groups and Gaussian Conditioning"* (`arXiv:2608.04853v1`, 2026-08-05).

## Source & Attribution

- **Title**: *Minimal-Norm Extensions of Stationary Kernels on Subgroups of Locally Compact Abelian Groups and Gaussian Conditioning*
- **Author(s)**: Daniel Winkle
- **Copyright**: Copyright © 2026 Daniel Winkle (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2608.04853 (`arXiv:2608.04853v1`, version `arXiv:2608.04853v1`); arXiv math.PR (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, lemmas, corollaries, theorems, and examples in the compiled LaTeX source of
`arXiv:2608.04853v1` (`intro.tex`, `prelim.tex`, `results.tex`, `examples.tex`, `appendix.tex`, and
`proofs.tex`) are formalized in `namespace Papers.arxiv_2608_04853`.

## Formalization Notes

All statements faithfully capture the compiled theorems, lemmas, corollaries, and examples of
`arXiv:2608.04853v1`, with the following benign topological/separability guards and analytic
regularity hypotheses documented explicitly:

- **$\sigma$-compactness on `main_result_lca` and `canonicalSubgroupFourierDuality`**
  (`Papers/arxiv_2608_04853/MainOperators.lean`, `Papers/arxiv_2608_04853/SubgroupFourierInstances.lean`):
  `[SigmaCompactSpace G]` and `[SigmaCompactSpace (PontryaginDual (Multiplicative G))]` are assumed
  so that regular Haar and Plancherel measures are $\sigma$-finite and admit compact exhaustions
  for Weil quotient integration (`weilQuotientMeasure`) and product-measure Fubini. These guards
  are satisfied by all second-countable locally compact abelian groups and align with the standing
  separability assumption on $L^2(G)$ and $L^2(H)$ in `prelim.tex:146,157`. The abstract
  formulation `main_result_minimal_norm_extension` works directly over an arbitrary
  `SubgroupFourierDuality G H`.
- **Second-countability on `main_compact_result`, `StationaryGaussianCompactProcess`, and
  `compactSubgroupFourierDuality`** (`Papers/arxiv_2608_04853/GaussianCompact.lean`,
  `Papers/arxiv_2608_04853/GaussianProcessCompact.lean`,
  `Papers/arxiv_2608_04853/ConcreteSubgroupDualities.lean`): `[SecondCountableTopology G]`
  matches the standing separability assumption on $L^2(G)$ and $L^2(H)$ in `prelim.tex:146,157`
  and ensures countability of $\hat{G}$, standard Borel measurability of $L^2(G)$ and $C(G, \mathbb{R})$,
  and sequential approximate-identity convolutions (`prelim.tex:155–164`).
- **Second-countability on `fourierInversion_ae`**
  (`Papers/arxiv_2608_04853/SubgroupFourierInstances.lean`, `prelim.tex:21–27`): the abstract
  `FourierDualityPair` almost-everywhere inversion theorem carries `[SecondCountableTopologyEither A Dual]`
  to justify product-measure Fubini without extra measure-theoretic structure on the pairing; this
  holds automatically for all second-countable LCA groups, compact metrizable groups, and countable
  discrete groups, while pointwise inversion `fourierInversion_continuous` requires no
  second-countability hypothesis.
- **Absolute Fourier summability on `torus_fourier_restriction`**
  (`Papers/arxiv_2608_04853/TorusSubgroup.lean`, §4.3 `examples.tex:108–111`): `torus_fourier_restriction`
  explicitly assumes `Summable (fun p : ℤ × ℤ ↦ ‖torus2FourierCoeff f p‖)` for $f \in C(\mathbb{T}^2, \mathbb{C})$,
  which is mathematically necessary since continuity on $\mathbb{T}^2$ alone does not ensure
  $\ell^1(\mathbb{Z}^2)$ summability or unconditional convergence of the Fourier series; the
  companion theorem `torus_fourier_restriction_rkhs` discharges this hypothesis unconditionally for
  every $f$ in any stationary RKHS on $\mathbb{T}^2$.

## Module Overview

| Module | Contents |
|:--- |:--- |
| `Papers/arxiv_2608_04853/StationaryKernelRKHS.lean` | `FourierDualityPair`, `SubgroupFourierDuality`, `IsStationaryKernel`, and spectral RKHS carrier `StationaryRKHS` |
| `Papers/arxiv_2608_04853/SpectralRKHSEmb.lean` | Spectral RKHS norm formula (`lem:Scalarproduct`) and continuous / `L²` embeddings (`lem:RKHSProperties`) |
| `Papers/arxiv_2608_04853/SubgroupFourierInstances.lean` | Canonical LCA Plancherel, Fourier inversion (`theorem:Fourierinversion`), compact-dual discreteness (`lemma:compactdiscrete`), and quotient-annihilator duality |
| `Papers/arxiv_2608_04853/MinimalNormExtension.lean` | Weil coset integration (`lem:Fubini`), restricted spectral density (`lem:INL2`), and RKHS minimal-norm extension (`lem:minimizationproblem`) |
| `Papers/arxiv_2608_04853/InterpolationSpaces.lean` | Spectral power interpolation spaces `InterpolationRKHS` ($\mathcal{N}(G)_\theta$) |
| `Papers/arxiv_2608_04853/OperatorInterpolation.lean` | Bounded operator interpolation (`cor:Interpolation`) between RKHS and $L^2$ |
| `Papers/arxiv_2608_04853/MainOperators.lean` | Main LCA extension operator $M : L^2(H) \to L^2(G)$, exact norm identity, two-sided bounds, and interpolation bound (`Theorem:MainResult`) |
| `Papers/arxiv_2608_04853/ConcreteSubgroupDualities.lean` | Normalized Haar probability duality on compact groups and weighted counting / interval duality on $h\mathbb{Z} \subseteq \mathbb{R}$ |
| `Papers/arxiv_2608_04853/GaussianProcessCompact.lean` | Separable Banach-space Gaussian preliminaries and stationary Gaussian processes with continuous paths on compact abelian groups (§2.3) |
| `Papers/arxiv_2608_04853/GaussianCompact.lean` | Contractive Gaussian conditioning operator on compact abelian groups and almost-sure conditional expectation $M Y = \mathbb{E}(X \mid Y)$ (`Theorem:MainCompactResult`) |
| `Papers/arxiv_2608_04853/PeriodicSeriesBounds.lean` | Two-sided periodic series bounds for Gaussian (`lem:Gaussianupperandlowerbound`) and Sobolev (`lem:Sobolevupperandlowerbound`) densities, plus 2D lattice Sobolev summability |
| `Papers/arxiv_2608_04853/LaGattaCounterexample.lean` | Analytic-continuation counterexample showing $\|M\|_{C([0, 1/2]) \to C([0, 2])} \ge 4 e^{-3/4} > 1$ (§4.1) |
| `Papers/arxiv_2608_04853/CardinalInterpolation.lean` | Cardinal interpolation on $h\mathbb{Z} \subseteq \mathbb{R}$, Poisson restriction, and Gaussian / Sobolev $L^2$ equivalence bounds (§4.2) |
| `Papers/arxiv_2608_04853/TorusSubgroup.lean` | Conditioning on winding subgroups $H_n \subseteq \mathbb{T}^2$, Sobolev multiplier series, and single-mode closed-form expansion (§4.3) |

## Source-to-Lean Correspondence

| Source Item | Location | Key Lean Declarations |
|:--- |:--- |:--- |
| Fourier inversion (`theorem:Fourierinversion`) | `prelim.tex:21-27` | `FourierDualityPair.fourier_inversion`, `canonicalFourierDualityPair` |
| Plancherel theorem (`theorem:Plancherel`) | `prelim.tex:30-32` | `FourierDualityPair.plancherel`, `FourierDualityPair.plancherelReal` |
| Compact group implies discrete dual (`lemma:compactdiscrete`) | `prelim.tex:35-37` | `discreteTopology_pontryaginDual_of_compact` |
| Weil coset integration (`lem:Fubini`) | `prelim.tex:54-70` | `SubgroupFourierDuality.weil_lintegral`, `SubgroupFourierDuality.weil_integral`, `canonicalSubgroupFourierDuality` |
| Kernel & stationary kernel definition | `prelim.tex:80-89` | `IsStationaryKernel`, `IsStationaryKernel.ofSpectralIntegral` |
| Operator interpolation (`cor:Interpolation`) | `prelim.tex:135-140` | `interpolatedOperator`, `interpolation_operator_bound`, `subgroup_interpolation_operator_bound` |
| Gaussian processes on compact LCA groups | `prelim.tex:143-179` | `hasGaussianLaw_real_iff_charFun`, `hasGaussianLaw_memLp_of_lt_top`, `StationaryGaussianCompactProcess` |
| Main LCA extension result (`Theorem:MainResult`) | `results.tex:25-56`, `proofs.tex:4-118` | `l2MinimalNormExtOp`, `opNorm_sq_l2MinimalNormExtOp`, `two_sided_norm_bounds_l2MinimalNormExtOp`, `norm_interpMinimalNormExtOp_le`, `main_result_minimal_norm_extension`, `main_result_lca` |
| Compact Gaussian conditioning (`Theorem:MainCompactResult`) | `results.tex:60-106`, `proofs.tex:120-157` | `compactMinimalNormExtOp`, `hasSum_compactMinimalNormExtOp`, `norm_sq_compactMinimalNormExtOp_le`, `opNorm_compactInterpMinimalNormExtOp_le_one`, `condExp_eq_compactMinimalNormExtOp`, `main_compact_result` |
| Counterexample to supremum contraction | `examples.tex:6-27` | `norm_lagattaSub_eq`, `norm_lagattaFull_eq`, `gaussianRKHSInterval_eq_zero_of_eq_zero_on_sub`, `lagatta_contraction_counterexample` |
| Cardinal interpolation on $h\mathbb{Z} \subseteq \mathbb{R}$ | `examples.tex:29-102` | `cardinal_l2_norm_sq`, `cardinal_subgroup_fourierTransform`, `cardinal_subgroup_fourierInversion_l2`, `cardinal_poisson_restriction`, `cardinal_memLp_top_and_contraction`, `cardinal_gaussian_norm_bounds`, `cardinal_sobolev_norm_bounds` |
| Conditioning on $H_n \subseteq \mathbb{T}^2$ | `examples.tex:103-138` | `torusSubgroup`, `mem_torusAnnihilator_iff`, `torus_fourier_restriction`, `torus_fourier_restriction_rkhs`, `torusConditioningOp_fourier_coset`, `torusConditioningOp_fourier_pair`, `hasSum_torusConditioningOp`, `torusConditioningOp_contraction_bounds`, `condExp_torusSobolevProcess`, `torus_single_mode_closed_form` |
| Spectral RKHS inner product (`lem:Scalarproduct`) | `appendix.tex:7-46` | `StationaryRKHS.norm_sq_eq_integral`, `StationaryRKHS.inner_def`, `StationaryRKHS.exists_eq_and_norm_eq_sInf_of_featureMap` |
| RKHS embedding properties (`lem:RKHSProperties`) | `appendix.tex:49-106` | `StationaryRKHS.continuous_coe`, `StationaryRKHS.norm_coe_le`, `StationaryRKHS.toLpCLM`, `StationaryRKHS.integrable_fHat`, `StationaryRKHS.evalBCFCLM` |
| Restricted spectral density (`lem:INL2`) | `appendix.tex:109-145` | `restrictedSpectralDensity`, `IsStationaryKernel.restrictSubgroup`, `memLp_top_restrictedSpectralDensity_of_count` |
| Gaussian periodic ratio bounds (`lem:Gaussianupperandlowerbound`) | `appendix.tex:147-173` | `gaussianSpectralRatio_bounds`, `exists_upper_bound_gaussianPeriodSum_Ico` |
| Sobolev periodic ratio bounds (`lem:Sobolevupperandlowerbound`) | `appendix.tex:175-201` | `sobolevSpectralRatio_bounds`, `exists_upper_bound_sobolevPeriodSum_Ico` |
| RKHS minimal-norm minimization (`lem:minimizationproblem`) | `appendix.tex:203-335` | `minimalNormExtOp`, `restrictOp_minimalNormExtOp`, `norm_minimalNormExtOp`, `minimalNormExtOp_unique_minimizer`, `minimalNormExtOp_fHat_ae` |
