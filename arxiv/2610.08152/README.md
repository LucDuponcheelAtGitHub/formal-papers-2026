# Movement Stability of D-Optimal Sensor Placement Under Projector Perturbations (`arXiv:2610.08152v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Isabella Yin and Laura P. Schaposnik, *Movement Stability of D-Optimal Sensor Placement Under Projector Perturbations* (`arXiv:2610.08152v1`, staged source corresponding to release `arxiv-v1`), in `namespace Papers.arxiv_2610_08152` and exported via `Papers/arxiv-2610.08152.lean`.

## Scope

- **Formalized scope**: All mathematical definitions, lemmas, propositions, theorems, and corollaries in Sections 2–7 of `ArXivPaper1_Final.tex` (plus non-vacuity witnesses `exists_isLaplacianPerturbation_witness` and `nonvacuous_standing_hypotheses_witness`). Corollary 4 (`voronoi_lossless_of_compatible`) and Proposition 6 (`mem_strictVoronoiCell_of_separation`, `compatible_of_separation`) strictly generalize the paper statements by omitting hypotheses unused in the proof once compatibility or triangle inequality hypotheses are supplied.
- **Unformalized empirical/prose sections**: Section 1 (introductory prose), Algorithm 1 and Section 8 (`Fig1.png`, `Fig2.png` — Python/NumPy/SciPy double-precision numerical illustrations and synthetic graph sweeps; the exact mathematical content underlying Algorithm 1 is formalized in `distanceMargin_eq_sub_sup`, `distanceMargin_monotone`, and `bottleneckDist_le_iff_exists_bipartite_matching`), Section 9 (summary and open research directions), and Appendix A (notation summary tables) are prose or numerical illustrations.

## Source & Attribution

- **Title**: *Movement Stability of D-Optimal Sensor Placement Under Projector Perturbations*
- **Author(s)**: Isabella Yin, Laura P. Schaposnik
- **Copyright**: Copyright © 2026 Isabella Yin, Laura P. Schaposnik (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2610.08152 (`arXiv:2610.08152`, `arXiv:2610.08152v1`); arXiv math.OC
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Map

| Module | Contents |
| :--- | :--- |
| `Papers/arxiv-2610.08152.lean` | Root umbrella module re-exporting all 11 sub-modules |
| `Papers/arxiv-2610.08152/Defs.lean` | Rank-`K` orthogonal projectors, orthonormal bases, selectors, `compressedProj`, `infoMatrix`, `undersampledObj`, `oversampledObj`, `argmaxConfig`, nondegeneracy |
| `Papers/arxiv-2610.08152/MatchingMetric.lean` | Bottleneck matching distance, `MetricSpace` instance, distance margin, minimax representation, monotonicity, bipartite perfect-matching equivalence |
| `Papers/arxiv-2610.08152/MainStability.lean` | Compression contraction, log-det stability, `λ_min ≥ det`, main stability theorem, determinant corollary, second-best gap & probabilistic bound |
| `Papers/arxiv-2610.08152/LaplacianDefs.lean` | Auxiliary action/PSD lemmas for `SimpleGraph.weightedLapMatrix` and rank-`K` low-frequency spectral projector `IsLowFreqSpectralProj` |
| `Papers/arxiv-2610.08152/PathLaplacian.lean` | Path graph distance, weighted path Laplacian `pathLaplacian`, zero-skipping sign variations, simplicity of eigenvalues |
| `Papers/arxiv-2610.08152/SturmRoots.lean` | Jacobi Sturm polynomial sequence `sturmPoly`, strict root interlacing `sturmRoots`, eigenvector recurrence |
| `Papers/arxiv-2610.08152/DiscreteSturm.lean` | Identification of `sturmRoots` with `eigenvaluesInc` and discrete Sturm oscillation on weighted paths |
| `Papers/arxiv-2610.08152/DavisKahanLaplacian.lean` | Spectral eigengap, Assumption 4.1, Weyl gap preservation, Davis–Kahan drift, Laplacian movement bound, witness |
| `Papers/arxiv-2610.08152/SturmImpossibility.lean` | Explicit `n ≥ 4` path family with fixed eigengap `δ_n > 0`, sequence `ε_k → 0^+` moving distance `n - 1`, impossibility theorems |
| `Papers/arxiv-2610.08152/LocalVoronoiBridge.lean` | `P`-hop bridge, sharpness without separation, strict Voronoi cells and local family, compatibility & spacing corollaries, joint non-vacuity witness |
| `Papers/arxiv-2610.08152/Extensions.lean` | Oversampled D-optimality, Sylvester regularized identity and stability, learned dictionary Gram/projector identities & separating example |

## Paper-to-Lean Correspondence

| Paper Reference (`ArXivPaper1_Final.tex`) | Lean Declaration(s) |
| :--- | :--- |
| Section 2.2 (L242–260) | `IsRankKOrthProj`, `IsOrthonormalBasisFor`, `rowSelector`, `diagSelector`, `compressedProj`, `infoMatrix`, `undersampledObj`, `oversampledObj`, `undersampledObj_eq_oversampledObj_of_card_eq` |
| Definition 1 (L262–265) | `argmaxConfig`, `argmaxConfig_nonempty` |
| Lemma 1 (L266–271) | `nondegenerate_undersampled` |
| Definition 2 (L275–286) | `bottleneckDist`, `bottleneckDist_le_iff_exists_equiv`, `bottleneckDist_eq_perm` |
| Proposition 1 (L287–298) | `bottleneckDist_self`, `bottleneckDist_comm`, `eq_of_bottleneckDist_eq_zero`, `bottleneckDist_triangle`, `bottleneckMetricSpace` |
| Definition 3 (L299–307) | `distanceMargin` |
| Lemma 2 (L330–336) | `compression_opNorm_le` |
| Lemma 3 (L337–378) | `abs_log_one_add_le_two_mul_abs`, `logdet_stability` |
| Proposition 2 (L381–390) | `compressedProj_loewner_bounds`, `minEigenvalue_ge_det_of_orthProj` |
| Theorem 3.1 (L394–472) | `perturbationTermOne`, `perturbationTermTwo`, `perturbationBudget`, `distance_margin_stability` |
| Corollary 1 (L474–500) | `determinant_movement_bound` |
| Corollary 2 (L504–563) | `secondBestGap`, `second_best_gap_le_budget`, `prob_argmax_ne_le` |
| Section 4.1 Laplacians (L579–581) | `SimpleGraph.weightedLapMatrix`, `weightedLapMatrix_mulVec_apply`, `weightedLapMatrix_posSemidef`, `IsLowFreqSpectralProj`, `exists_isLowFreqSpectralProj` |
| Assumption 4.1 (L582–588) | `spectralEigengap`, `IsLaplacianPerturbation` |
| Lemma 4 (L589–618) | `laplacian_eigengap_next_pos`, `unique_lowFreqSpectralProj_of_eigengap_pos`, `davis_kahan_proj_drift` |
| Corollary 3 (L620–642) | `laplacian_movement_bound` |
| Lemma 5 (L647–658) | `pathLaplacian_eigenvaluesInc_strictMono`, `sturmRoots_eq_eigenvaluesInc`, `discrete_sturm_oscillation_path` |
| Theorem 4.2 (L660–741) | `impossibility_path_sequence`, `no_uniform_eigengap_movement_bound_selector`, `no_uniform_eigengap_movement_bound` |
| Proposition 3 (L762–779) | `distanceMargin_eq_sub_sup`, `distanceMargin_monotone` |
| Proposition 4 (L782–793) | `bottleneckDist_le_iff_exists_bipartite_matching` |
| Theorem 6.1 (L825–849) | `argmaxConstrained`, `pHopBall`, `pHopBridge` |
| Proposition 5 (L851–903) | `pHopBridge_sharp_no_separation` |
| Section 6.1 Voronoi definitions (L907–925) | `strictVoronoiCell`, `strictVoronoiCell_pairwise_disjoint`, `voronoiLocalFamily`, `voronoiLocalFamily_card_eq` |
| Corollary 4 (L930–949) | `voronoi_lossless_of_compatible` |
| Proposition 6 (L953–968) | `mem_strictVoronoiCell_of_separation`, `compatible_of_separation` |
| Corollary 5 (L969–975) | `voronoi_lossless_of_separation` |
| Section 7.1 conditioning (L983, L1012) | `infoMatrix_loewner_bounds`, `minEigenvalue_ge_det_of_infoMatrix`, `nondegenerate_oversampled` |
| Lemma 6 (L984–1003) | `oversampled_logdet_stability` |
| Theorem 7.1 (L1014–1074) | `oversampled_movement_bound`, `oversampled_laplacian_movement_bound` |
| Section 7.2 Sylvester identity (L1085–1099) | `regObj`, `infoMatrix_add_smul_one_posDef`, `det_compressedProj_add_smul_one_eq_zpow`, `regObj_sub_infoMatrix_const`, `argmaxConfig_regObj_eq` |
| Lemma 7 (L1103–1111) | `regularized_logdet_stability` |
| Theorem 7.2 (L1112–1133) | `regularized_objective_loss`, `regularized_movement_bound`, `regularized_laplacian_movement_bound` |
| Section 7.3 dictionaries (L1141–1177) | `Matrix.colGram`, `colGram_posDef_of_rank_eq`, `dictOrthonormal`, `Matrix.colProjMatrix`, `isOrthonormalBasisFor_dictOrthonormal`, `isRankKOrthProj_colProjMatrix`, `det_compressedProj_colProjMatrix_of_card_eq`, `det_compressedProj_colProjMatrix_eq_div_gram`, `argmaxConfig_undersampledObj_colProjMatrix_eq`, `det_infoMatrix_dictOrthonormal`, `argmaxConfig_oversampledObj_dictOrthonormal_eq`, `dict_raw_vs_proj_separating_example` |

## Formalization Notes

See [Formalization Notes](#formalization-notes) (`None.`).

Source: Isabella Yin and Laura P. Schaposnik, *Movement Stability of D-Optimal Sensor Placement Under Projector Perturbations* (`arXiv:2610.08152v1`, `ArXivPaper1_Final.tex`).
