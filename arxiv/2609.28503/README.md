# Uniform displacement bounds and Gibbs limits for periodic one-dimensional Riesz gases

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Uniform displacement bounds and Gibbs limits for periodic one-dimensional Riesz gases* (`arXiv:2609.28503v1`) by Yan Ru Pei.

## Source & Attribution

- **Title**: *Uniform displacement bounds and Gibbs limits for periodic one-dimensional Riesz gases*
- **Author(s)**: Yan Ru Pei
- **Copyright**: Copyright © 2026 Yan Ru Pei (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.28503 (`arXiv:2609.28503v1`); arXiv math-ph (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` (`## Formalization Notes`) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

This package formalizes all definitions, lemmas, propositions, theorems, and corollaries of `main.tex` (`arXiv:2609.28503v1`) inside `namespace Papers.arxiv_2609_28503`, building on reusable `PaperLib` foundations:

- `PaperLib.Probability.FunctionalLimit.SkorokhodRepresentation` — Skorokhod representation theorem on Polish Borel spaces.
- `PaperLib.Probability.RandomMeasure.CountingMeasure` — Polish/Borel space structure on locally finite counting measures `CountingMeasure X`, vague convergence, tightness criteria, and Laplace-functional characterization of laws.
- `PaperLib.Probability.PointProcess.StationaryPalm.Stationarity` — Stationary random measures and marked random measures.
- `PaperLib.Dynamics.Birkhoff.BochnerErgodic` — $L^2$ Birkhoff ergodic convergence for Bochner integrals.
- `PaperLib.Geometry.IsotropicConvex.HessianBrascampLieb` — Hessian Brascamp–Lieb infrastructure.
- `PaperLib.Combinatorics.ElectricalNetwork.Basic`, `PaperLib.Combinatorics.ElectricalNetwork.MatrixResistance` — Finite resistor networks, Laplacian matrices, Thomson's principle, and effective resistance.

## Main Results Mapping

| Paper Claim (`main.tex`) | Lean Declaration (`Papers.arxiv_2609_28503`) | Module |
|---|---|---|
| Theorem `thm:finite` (`eq:finite`, `eq:exp`) | `integral_extendGrounded_palmLaw`, `integral_sq_extendGrounded_sub_palmLaw_le`, `prob_abs_extendGrounded_sub_gt_le_palmLaw`, `integral_exp_abs_extendGrounded_sub_le_palmLaw` | `FiniteDisplacements.lean` |
| Theorem `thm:limit` (`eq:matching`, `eq:limit-moments`) | `isCompact_closure_range_periodicEnsembleProb`, `exists_weak_limit_periodicEnsembleProb`, `ordered_lattice_matching_of_weak_limit` | `UnrootedLimits.lean`, `StationaryMatching.lean` |
| Theorem `thm:DLR` (`eq:gibbs`, `eq:DLR-conditional`) | `canonical_gibbs_property_of_weak_limit`, `bind_canonicalGibbsKernel_eq_of_weak_limit`, `condExp_canonicalSigma_eq_canonicalGibbsKernel_of_weak_limit` | `CanonicalGibbs.lean` |
| Corollary `cor:number` (`eq:number-variance`, `eq:fourier-bound`) | `number_fluctuations_and_fourier_bound_of_weak_limit` | `WeakLimitFluctuations.lean` |
| Lemma `lem:convexity` (`eq:arc-moments`) | `strictConvexOn_palmEnergy_anchoredChamber`, `isLogConcaveMeasure_palmLaw_toLp`, `isLogConcaveMeasure_truncatedPalmLaw_toLp`, `integral_sq_cyclicArcSum_truncatedPalmLaw_le`, `integral_rpow_cyclicArcSum_truncatedPalmLaw_le` | `FiniteDisplacements.lean` |
| Lemma `lem:network` (`eq:resistance-bound`) | `expected_resistance_le_constB_mul`, `expected_resistance_le_constC`, `integral_effectiveResistance_palmConductance_le` | `NetworkResistance.lean`, `FiniteDisplacements.lean` |
| Lemma `lem:exptail` | `logConcave_exp_tail_and_mgf` | `LogConcaveMoments.lean` |
| Lemma `lem:current` (`eq:current-bound`) | `integrable_sq_crossingCurrent_and_bound` | `NumberFluctuations.lean` |
| Lemma `lem:kernel-bounds` (`eq:holder`, `eq:curvature-upper`, `eq:local-kernel`) | `exists_kernelBounds`, `periodicKernel_sub_le_circleDist_rpow`, `deriv2_periodicKernel_le_circleDist`, `periodicKernel_sub_zero_sub_lineKernel_le` | `KernelEstimates.lean` |
| Lemma `lem:lattice` (`eq:lattice-cancel`, `eq:line-lattice`) | `referenceLattice_periodic_sum`, `referenceLattice_line_tendstoLocallyUniformly`, `referenceLattice_line_limit` | `KernelEstimates.lean` |
| Lemma `lem:tail` (`eq:tail-line`) | `integral_lineCorrectionTail_le`, `integral_periodicCorrectionTail_le` | `CorrectionTail.lean` |
| Proposition `prop:full-potential` (`eq:full-line-potential`, `eq:label-pv`, `eq:full-periodic-potential`, `eq:full-field-convergence`) | `fullPeriodicPotential_eq`, `summable_integral_rectSupNorm_corrLine_and_integrable_tsum`, `tendsto_rectSupNorm_symmetric_label_sum_of_summable`, `tendsto_integral_rectSupNorm_fullPotential` | `FullPotentialLimit.lean` |
| Lemma `lem:spatial-pv` (`eq:spatial-pv`) | `ae_spatialPV_all_radii`, `spatialPV_countingMeasure_tendsto`, `spatialPV_countingMeasure_restrict_compl_tendsto` | `SpatialPrincipalValue.lean` |
| Section 5.2 measurable canonical kernels (`eq:properness`, reference/cutoff invariance, nested consistency) | `canonicalGibbsKernel`, `canonicalGibbsKernel_isProper`, `canonicalGibbsKernel_ref_invariance_of_isGoodPVConfig`, `canonicalGibbsInsideLaw_cutoff_invariance`, `canonicalGibbsKernel_comp_inner`, `canonicalGibbsKernel_comp_outer` | `CanonicalKernels.lean` |
| Section 6.1–6.3 circle-to-line passage (`eq:outside-convergence`, `eq:operator-convergence`, `eq:circle-invariance`) | `tendsto_inProb_rectSupNorm_deletedPotential`, `tendsto_l1_finiteCanonicalKernel_integral`, `integral_finiteCanonicalKernel_eq_periodicEnsembleLaw` | `CircleToLineDeletion.lean`, `CircleToLine.lean`, `CircleInvariance.lean` |
| Joint non-vacuity witness | `witness_main_theorems_nonvacuous` | `CanonicalGibbs.lean` |

## Module Structure

- `Papers/arxiv_2609_28503.lean` — Top-level package export.
- `Kernel.lean`, `KernelEstimates.lean` — Periodic and line Riesz kernels ($0 < a < 1$), image series, curvature and Hölder estimates, and reference-lattice cancellation.
- `NetworkResistance.lean` — Effective resistance, grounded Laplacian inverse, circulant eigenvalues, and random-conductance comparison.
- `LogConcaveMoments.lean`, `ConvexBrascampLieb.lean` — 1D log-concave survival/moment/exponential-tail bounds and Brascamp–Lieb inequality on compact convex domains.
- `PeriodicEnsemble.lean`, `PalmEnsemble.lean`, `FiniteDisplacements.lean` — Periodic Riesz gas ensemble, particle-Palm law on the anchored chamber, and uniform displacement bounds (`thm:finite`).
- `UnrootingCoupling.lean`, `UnrootedLimits.lean`, `StationaryMatching.lean` — Unrooting coupling, tightness, joint Skorokhod extraction, simplicity, stationarity, and ordered lattice matching (`thm:limit`).
- `NumberFluctuations.lean`, `WeakLimitFluctuations.lean` — Crossing currents (`lem:current`), interval number variance, and reciprocal-lattice Fourier averages (`cor:number`).
- `RelativePotential.lean`, `CorrectionTail.lean`, `FullPotentialLimit.lean` — Displacement correction tail bounds (`lem:tail`) and full relative-potential convergence (`prop:full-potential`).
- `SpatialPrincipalValue.lean`, `CanonicalKernels.lean` — Spatial principal values across all real cutoff radii (`lem:spatial-pv`), measurable canonical Gibbs kernels, properness, invariance, and nested consistency.
- `CircleToLineDeletion.lean`, `CircleToLineCountStability.lean`, `CircleToLine.lean`, `CircleInvariance.lean`, `CanonicalGibbs.lean` — Inside-particle deletion, count stability, $L^1$ operator convergence, finite-circle Gibbs invariance, canonical Gibbs property (`thm:DLR`), and unconditional joint non-vacuity witness.

## Formalization Notes

None.

## Related formalizations

- [https://github.com/PeaBrane/negative-riesz-lean](https://github.com/PeaBrane/negative-riesz-lean) — Independent Lean 4 formalization referencing arXiv:2609.28503.
