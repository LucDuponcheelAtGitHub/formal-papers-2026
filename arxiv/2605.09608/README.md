# Geometry Conflict: Explaining and Controlling Forgetting in LLM Continual Post-Training (`arXiv:2605.09608v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

In Lemma 1 and Theorem 1 (Appendix C), the pairwise weight normalization `w_{ij,t} = ω_{i,t} ω_{j,t} / Z_t` with `∑_{i<j} w_{ij,t} = 1` implicitly requires `Z_t = ∑_{i<j} ω_{i,t} ω_{j,t} > 0`; the Lean statements make this non-degeneracy hypothesis (`hZ : 0 < pairWeightNorm ω`) explicit. No substantive mathematical divergences from `arXiv:2605.09608v1` were required.

## Source & Attribution

- **Title**: *Geometry Conflict: Explaining and Controlling Forgetting in LLM Continual Post-Training*
- **Author(s)**: Yuanyi Wang, Yifan Yang, Su Lu, Yanggan Gu, Pengkai Wang, Wenjun Wang, Zhaoyi Yan, Congkai Xie, Jianmin Wu, Jialun Cao, Shing-Chi Cheung, Hongxia Yang
- **Copyright**: Copyright © 2026 Yuanyi Wang, Yifan Yang, Su Lu, Yanggan Gu, Pengkai Wang, Wenjun Wang, Zhaoyi Yan, Congkai Xie, Jianmin Wu, Jialun Cao, Shing-Chi Cheung, Hongxia Yang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2605.09608 (`arXiv:2605.09608v1`); arXiv cs.LG (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all definitions, lemmas, propositions, theorems, remarks, and algorithmic constructions in Sections 2.1–2.2, Sections 4.1–4.4, and Appendices B–E of `arXiv:2605.09608v1`. Sections 3, 5, Appendix A, and Appendices F–I contain empirical experiments, discussion prose, and plotting tables rather than mathematical theorems.

All declarations reside strictly inside `namespace Papers.arxiv_2605_09608` and are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and no additional axioms.

## Canonical Upstream Carriers

- **Bures–Wasserstein distance & Gaussian optimal transport**: `TauCeti.gaussianWassersteinSq` (`TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Gaussian.Basic`) and `PaperLib.MeasureTheory.OptimalTransport.GaussianBures` (nonnegativity, symmetry, identity of indiscernibles via `TauCeti.covMatrix`).
- **Gaussian Wasserstein barycenter**: `TauCeti.existsUnique_posDef_eq_sum_smul_sqrt_sqrt_mul_mul_sqrt` and `TauCeti.sum_mul_ofReal_gaussianWassersteinSq_le` (`TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Gaussian.FixedPoint`).
- **Frobenius inner product & Euclidean layer product space**: `Matrix.Norms.Frobenius` (`TauCeti.Analysis.Matrix.Frobenius`) and `EuclideanSpace ℝ (Σ l, dOut l × dIn l)` (`Mathlib.Analysis.InnerProductSpace.PiL2`).
- **Compact SVD & calculus**: `Matrix.CompactSVD` (`PaperLib.Analysis.Matrix.CompactSVD`), `Real.sigmoid` (`Mathlib.Analysis.SpecialFunctions.Sigmoid`), and integral-remainder Taylor expansion `map_add_eq_sum_add_integral_iteratedFDeriv` (`Mathlib.Analysis.Calculus.TaylorIntegral`).

## Module Map

| Source location | Paper item | Module | Key Lean declarations |
|:--- |:--- |:--- |:--- |
| Sec. 2.1–2.2, 4.1 | Task update, covariance, projected geometry, Bures–Wasserstein conflict, gate | [`TaskGeometry.lean`](Papers/arxiv_2605_09608/TaskGeometry.lean) | `taskUpdate`, `taskCovariance`, `projectedGeometry`, `svdProjectedGeometry`, `buresDistSq`, `geometryConflict`, `layerGeometryConflict`, `conflictGate` |
| App. E | Update norm, directed/symmetric SAR, gradient cosine similarity | [`TaskGeometry.lean`](Papers/arxiv_2605_09608/TaskGeometry.lean) | `updateNorm`, `subspaceAlignmentRatio`, `symSubspaceAlignmentRatio`, `gradCosineSimilarity`, `symSubspaceAlignmentRatio_mem_Icc`, `abs_gradCosineSimilarity_le_one` |
| Sec. 4.2–4.3, App. B–C | Gaussian Wasserstein barycenter, Fréchet optimality, full-space metric, whitening/recoloring, blended & incremental merge | [`WassersteinMetric.lean`](Papers/arxiv_2605_09608/WassersteinMetric.lean) | `buresFrechetFunctional`, `buresBarycenter`, `isMinOn_buresFrechetFunctional_buresBarycenter`, `sharedMeanMatrix`, `fullSpaceMetric`, `fullSpaceWhiten`, `fullSpaceRecolor`, `metricNormSq`, `metricNorm`, `blendedMerge`, `incrementalUpdate`, `continualUpdate_telescope` |
| App. C, Lemma 1 | Pairwise weight normalization and center-mismatch bound | [`WassersteinMetric.lean`](Papers/arxiv_2605_09608/WassersteinMetric.lean) | `pairWeightNorm`, `pairWeights`, `traceScaleConstant`, `centerMismatch_le_traceScale_mul_layerConflict_of_isMinOn`, `centerMismatch_buresBarycenter_le`, `centerMismatch_eq_zero_of_m_eq_one` |
| Sec. 4.4, App. C | Layer Euclidean space, Taylor identity, Assumptions 1–3, Theorem 1, Remark 1 | [`ConflictIntegration.lean`](Papers/arxiv_2605_09608/ConflictIntegration.lean) | `LayerMatrixSpace`, `layerMatrix`, `ofLayerMatrices`, `sub_eq_inner_gradient_add_integral`, `LocalSmoothnessOnSegment`, `ProjectedGeometryAdequacy`, `LayerMetricCurvatureBound`, `conflict_controlled_integration`, `conflict_controlled_integration_gcwm`, `gate_scaled_displacement_sq` |
| Sec. 4.4, App. D | Proposition 1 (Compatibility Regimes) | [`ConflictIntegration.lean`](Papers/arxiv_2605_09608/ConflictIntegration.lean) | `compatibility_regimes` |
| App. B–C, Algorithm 1, Non-vacuity | Algorithm 1 dense/SVD/threshold bridges & 2-layer `2 × 2` witness | [`ConflictIntegration.lean`](Papers/arxiv_2605_09608/ConflictIntegration.lean) | `fullSpaceMetric_one`, `fullSpaceWhiten_one`, `fullSpaceRecolor_one`, `projectedGeometry_taskCovariance_of_isCompactSVD`, `thresholdedMerge`, `exists_intendedDomain_witness_fin_two` |
| Umbrella root | Thin re-export module | [`Papers/arxiv_2605_09608.lean`](Papers/arxiv_2605_09608/) | Re-exports `TaskGeometry`, `WassersteinMetric`, `ConflictIntegration` |
