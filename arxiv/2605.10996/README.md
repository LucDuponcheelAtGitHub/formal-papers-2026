# Towards Scalable Persistence-Based Topological Optimization (`arXiv:2605.10996v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Towards Scalable Persistence-Based Topological Optimization* by Abderrahim Bendahi, Alexandre Duplessis, and Arnaud Fickinger (`arXiv:2605.10996v1`).

## Formalization Notes

None.

All formalizable compiled mathematical statements in Abderrahim Bendahi, Alexandre Duplessis, and Arnaud Fickinger, *Towards Scalable Persistence-Based Topological Optimization* (`arXiv:2605.10996v1`), verified up to `\end{document}`, hold as stated under the paper's standing assumptions.

## Source & Attribution

- **Title**: *Towards Scalable Persistence-Based Topological Optimization*
- **Author(s)**: Abderrahim Bendahi, Alexandre Duplessis, Arnaud Fickinger
- **Copyright**: Copyright © 2026 Abderrahim Bendahi, Alexandre Duplessis, Arnaud Fickinger (retained under CC BY 4.0).
- **Source**: `https://arxiv.org/abs/2605.10996` (`arXiv:2605.10996v1`); arXiv `cs.CG` (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (`https://creativecommons.org/licenses/by/4.0/`, legal code: `https://creativecommons.org/licenses/by/4.0/legalcode`)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see `https://creativecommons.org/licenses/by/4.0/legalcode`).
- **Modifications / Adaptation Notice**: These Lean 4 modules (`Papers/arxiv_2605_10996.lean` and `Papers/arxiv_2605_10996/*.lean`) and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Structure & Source Correspondence

| Module | Paper Section(s) | Key Content |
|:--- |:--- |:--- |
| [`PersistentObjectives`](Papers/arxiv_2605_10996/PersistentObjectives.lean) | Sections 3.1–3.4, 5, Appendix D | Closed Vietoris–Rips filtration `vietorisRipsFiltration`, persistent homology diagram `vietorisRipsPHDiagram`, finite planar persistence diagrams `PersistenceDiagram`, simplification/augmentation/Wasserstein objectives (`simplificationLoss`, `augmentationLoss`, `diagramWassersteinDist`), box penalty `pointCloudBoxPenalty`, `bunnyLoss`, `maxpersLoss`, `collapserLoss`, anchor set `anchorIndexSet`, Gaussian RKHS kernel matrix `rkhsKernelMatrix`, and unique RKHS interpolant existence `existsUnique_isRKHSInterpolant_of_posDef`. |
| [`RandomSlicing`](Papers/arxiv_2605_10996/RandomSlicing.lean) | Section 4.1, Appendix A.1, Appendix B | Evenly spaced stratified ranks `stratifiedRank`, maximal rank-gap upper bound `max_stratifiedRank_gap_le` ($\max_k (r_{k+1} - r_k) \le \lceil (n-1)/(s-1) \rceil$), rank coverage `exists_stratifiedRank_coverage`, projection-sorted subsample `randomSlicingIndices` with exact cardinality $s$ and endpoint inclusion, almost-sure unit-norm normalization under standard Gaussian slice directions (`stdGaussianEuclidean`), and a concrete imbalanced two-cluster witness in $\mathbb{R}^2$. |
| [`NadarayaWatsonField`](Papers/arxiv_2605_10996/NadarayaWatsonField.lean) | Section 4.2, Appendix B | Unnormalized Gaussian affinities `gaussianAffinity`, normalized simplex weights `nwWeight`, NW convolution vector field `nwField`, strict convexity and unique local kernel-regression characterization (`strictConvexOn_nwRegressionObj`, `existsUnique_isMinOn_nwRegressionObj`), convex-hull and norm bounds (`nwField_mem_convexHull`, `norm_nwField_le`), $\ell^\infty$ stability under anchor-gradient perturbations (`iSup_norm_nwField_sub_le`), anchor error bound `norm_nwField_at_anchor_sub_le` ($2 M \rho_i(\sigma)/(1 + \rho_i(\sigma))$), $C^\infty$ smoothness `contDiff_nwField`, exact weight gradients `gradient_nwWeight` and `norm_gradient_nwWeight_le`, global derivative and Lipschitz bounds (`opNorm_fderiv_nwField_le`, `lipschitzWith_nwField`, `norm_nwField_sub_nwField_le`), and a two-cluster opposite-gradient witness in $\mathbb{R}^2$. |
| [`ScalablePipeline`](Papers/arxiv_2605_10996/ScalablePipeline.lean) | Section 5, Appendices A.2–A.3 | Positive exponential bandwidth parameterization `bandwidthOfParam` ($\sigma(\theta) = \sigma_0 \exp(\theta)$), active-anchor field `activeAnchorField`, one-step look-ahead point cloud `lookaheadPointCloud`, look-ahead bandwidth update `learnSigmaStep` preserving $\sigma > 0$, full random-slicing + NW-convolution trajectory `nwOptStep` / `nwOptTrajectory`, and a concrete multi-step optimization witness in $\mathbb{R}^2$. |

## Main Results

- **Maximal Rank Gap (Lemma `lem:rank_gap_short`)**: `Papers.arxiv_2605_10996.stratifiedRank_succ_sub_le_ceil`, `Papers.arxiv_2605_10996.stratifiedRank_succ_sub_le_natCeil`, `Papers.arxiv_2605_10996.max_stratifiedRank_gap_le`, and `Papers.arxiv_2605_10996.exists_randomSlicingIndices_rank_gap`
- **Gaussian Weights and NW Convolution Field (Definition `def:nw_field`)**: `Papers.arxiv_2605_10996.gaussianAffinity`, `Papers.arxiv_2605_10996.nwPartition`, `Papers.arxiv_2605_10996.nwWeight`, `Papers.arxiv_2605_10996.nwWeight_pos`, `Papers.arxiv_2605_10996.sum_nwWeight_eq_one`, and `Papers.arxiv_2605_10996.nwField`
- **Local Kernel-Regression Characterization (Lemma `lem:nw_variational`)**: `Papers.arxiv_2605_10996.nwRegressionObj_eq_add`, `Papers.arxiv_2605_10996.strictConvexOn_nwRegressionObj`, `Papers.arxiv_2605_10996.isMinOn_nwRegressionObj_iff`, and `Papers.arxiv_2605_10996.existsUnique_isMinOn_nwRegressionObj`
- **Stability w.r.t. Anchor Gradients (Lemma `lem:stable_gradients`)**: `Papers.arxiv_2605_10996.norm_nwField_sub_le` and `Papers.arxiv_2605_10996.iSup_norm_nwField_sub_le`
- **Anchor Error Bound (Theorem `thm:anchor_error`)**: `Papers.arxiv_2605_10996.anchorMixing` and `Papers.arxiv_2605_10996.norm_nwField_at_anchor_sub_le`
- **Gradient of Weights (Lemma `lem:grad_weights`)**: `Papers.arxiv_2605_10996.nwBarycenter`, `Papers.arxiv_2605_10996.hasGradientAt_nwWeight`, `Papers.arxiv_2605_10996.gradient_nwWeight`, and `Papers.arxiv_2605_10996.norm_gradient_nwWeight_le`
- **Global Lipschitz Constant of the NW Field (Theorem `thm:nw_lipschitz`)**: `Papers.arxiv_2605_10996.contDiff_nwField`, `Papers.arxiv_2605_10996.opNorm_fderiv_nwField_le`, `Papers.arxiv_2605_10996.lipschitzWith_nwField`, and `Papers.arxiv_2605_10996.norm_nwField_sub_nwField_le`
- **Random Slicing, Bandwidth Learning, and Optimization Pipeline (Algorithms `alg:random_slicing`, `alg:learn_sigma`, `alg:nw_random_slicing`)**: `Papers.arxiv_2605_10996.randomSlicingIndices`, `Papers.arxiv_2605_10996.card_randomSlicingIndices`, `Papers.arxiv_2605_10996.ae_ne_zero_stdGaussianEuclidean`, `Papers.arxiv_2605_10996.bandwidthOfParam`, `Papers.arxiv_2605_10996.lookaheadPointCloud`, `Papers.arxiv_2605_10996.learnSigmaStep`, `Papers.arxiv_2605_10996.bandwidthOfParam_learnSigmaStep_pos`, `Papers.arxiv_2605_10996.nwOptStep`, `Papers.arxiv_2605_10996.nwOptTrajectory`, and `Papers.arxiv_2605_10996.bandwidth_pos_nwOptTrajectory`
