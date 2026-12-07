# Spectral Graph Sparsification Preserves Representation Geometry in Graph Neural Networks

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

- **Title**: *Spectral Graph Sparsification Preserves Representation Geometry in Graph Neural Networks*
- **Author**: Sanjukta Krishnagopal
- **Version**: `arXiv:2605.01136v2`

None.

## Source & Attribution

- **Title**: *Spectral Graph Sparsification Preserves Representation Geometry in Graph Neural Networks*
- **Author(s)**: Sanjukta Krishnagopal
- **Copyright**: Copyright © 2026 Sanjukta Krishnagopal (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2605.01136 (`arXiv:2605.01136v2`); arXiv cs.LG (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Mathematical Scope

This directory contains a Lean 4 formalization of `arXiv:2605.01136v2`, proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). All theoretical results in Section 2 and Appendix A — together with the analytical definitions of the diagnostic and evaluation metrics from Section 3 and Appendix B — are formalized on finite real matrices equipped with Mathlib's Euclidean operator norm (`Matrix.instL2OpNormedAddCommGroup`), Frobenius norm (`Matrix.frobeniusNormedAddCommGroup`), Frobenius inner product (`Matrix.frobeniusInnerProductSpace`), and Loewner positive-semidefinite matrix order (`Matrix.PosSemidef`):

- **Matrix Norms & Smooth-Activation Helpers** (`Papers/arxiv-2605.01136/MatrixNorms.lean`):
  - Disambiguated Euclidean operator norm `opNorm` ($\|\cdot\|_2$), Frobenius norm `frobNorm` ($\|\cdot\|_F$), and Frobenius inner product `frobInner`, together with mixed submultiplicativity, Hadamard-product Frobenius bounds, entrywise Lipschitz activation bounds, and $C^1$ global Lipschitz helpers.
- **Operator and Polynomial Filter Stability** (`Papers/arxiv-2605.01136/OperatorStability.lean`):
  - $\varepsilon$-spectral sparsifiers $(1 - \varepsilon) L \preceq \widetilde{L} \preceq (1 + \varepsilon) L$ with $0 < \varepsilon < 1$ (`IsSpectralSparsifier`), scaled graph Laplacian $\bar{L} = L / \|L\|_2$ (`scaledLaplacian`, `opNorm_scaledLaplacian_eq_one`, `isSpectralSparsifier_scaled`), and empirical spectral distortion $\varepsilon_{\mathrm{emp}}$ linked to `IsSpectralSparsifier` via Rayleigh quotients on $x \perp \mathbf{1}$ (`empiricalSpectralDistortion`, `isSpectralSparsifier_of_rayleigh_bounds`).
  - Telescoping matrix-power identity (`matrix_pow_sub_pow`, Lemma 1) and spectral operator-difference bound $\|L - \widetilde{L}\|_2 \le \varepsilon B_L$ (`opNorm_sub_le_of_isSpectralSparsifier`, Lemma 2).
  - Polynomial graph filters $p(L)$ (`polyFilter`) and polynomial filter perturbation stability $\|p(L) - p(\widetilde{L})\|_2 \le C_p \varepsilon$ (`poly_filter_stability`, Theorem 1).
  - Multilayer polynomial-filter GNN propagation $H^{(k+1)} = \sigma_k(p_k(L) H^{(k)} W_k)$ (`gnnHidden`, `gnnFinal`).
  - The quadratic synthetic filter $p(x) = 1 - 0.6 x + 0.15 x^2$ (`syntheticFilterPoly`) and a concrete non-degenerate 3-node combinatorial graph Laplacian ($K_3$, proved equal to `(⊤ : SimpleGraph (Fin 3)).lapMatrix ℝ` in `witnessLaplacian_eq_lapMatrix_top`, $L \mathbf{1} = 0$) and weighted $(1/4)$-spectral sparsifier witness (`witness_isSpectralSparsifier`, `witness_poly_filter_stability`).
- **Multilayer Representation & Gram-Matrix Geometry Stability** (`Papers/arxiv-2605.01136/RepresentationGeometry.lean`):
  - Uniform forward Frobenius-norm bounds (`hiddenFrobBound`, `frobNorm_gnnHidden_le`) and layerwise perturbation recursion (`frobNorm_gnnHidden_succ_sub_le`, `frobNorm_gnnHidden_sub_le`).
  - Multilayer representation stability $\|Z - \widetilde{Z}\|_F \le C_{\mathrm{rep}} \varepsilon$ (`frobNorm_gnnFinal_sub_le`, `multilayer_representation_stability`, Theorem 2), together with the explicit sum-product formula $C_{\mathrm{rep}} = \sum_{j=0}^{K-1} \alpha_j \prod_{\ell=j+1}^{K-1} \beta_\ell$ (`repStabilitySeq_eq_sum_prod`, `frobNorm_gnnFinal_sub_le_sum_prod`) and the $O(\sqrt{n})$ normalized-Laplacian graph-size scaling bounds (`hiddenFrobBound_le_mul_sqrt`, `repStabilitySeq_le_mul_sqrt`, `frobNorm_gnnFinal_sub_le_mul_sqrt`).
  - Gram-matrix stability $\|Z Z^\top - \widetilde{Z} \widetilde{Z}^\top\|_2 \le C_{\mathrm{gram},2} \varepsilon$ and $\|Z Z^\top - \widetilde{Z} \widetilde{Z}^\top\|_F \le C_{\mathrm{gram},F} \varepsilon$ (`opNorm_and_frobNorm_gramMatrix_gnnFinal_sub_le`, `gram_matrix_stability`, Theorem 3).
  - Pairwise squared Euclidean distance preservation $\bigl|\|z_i - z_j\|_2^2 - \|\widetilde{z}_i - \widetilde{z}_j\|_2^2\bigr| \le 4 C_{\mathrm{gram},2} \varepsilon$ (`abs_norm_rowVec_sub_sq_sub_le`, `abs_norm_rowVec_sub_sq_sub_le_of_gram_bound`, `pairwise_distance_preservation`, `pairwise_distance_preservation_exists`, `gram_and_pairwise_distance_stability`, Corollary 1).
- **Class Statistics, Empirical Geometry Metrics & 2-Layer Witness** (`Papers/arxiv-2605.01136/ClassGeometry.lean`):
  - Class-mean and empirical class-covariance stability on nonempty classes (`hS : S.Nonempty`): $\|\mu_c - \widetilde{\mu}_c\|_2 \le \frac{1}{\sqrt{n_c}} \|Z - \widetilde{Z}\|_F$ and $\|\Sigma_c - \widetilde{\Sigma}_c\|_2 \le \frac{8 B_Z}{\sqrt{n_c}} \|Z - \widetilde{Z}\|_F$ (`norm_classMean_sub_le`, `opNorm_classCov_sub_le`, `class_mean_stability_gnnFinal`, `class_cov_stability_gnnFinal`, `class_stats_stability`, Corollary 2).
  - Analytical metric definitions from Appendix B.4 (`relativeGramDistortion`, `embeddingCosineSim`, `IsKNNSet`, `knnOverlap`, `knnOverlap_le_one`, and the zero-distortion baseline `knnOverlap_self_eq_one`) and concrete 2-layer nonlinear (`Real.sin`) GNN witnesses on `Fin 3` (`witness_gnn_geometry_stability`, `witness_gnnHidden_one_ne`).
- **One-Layer Training Dynamics** (`Papers/arxiv-2605.01136/OneLayerTraining.lean`):
  - One-layer forward map, objective, and exact Frobenius weight gradient using `deriv σ` (`oneLayerForward`, `oneLayerLoss`, `oneLayerGrad`, `oneLayerGrad_of_isHermitian`), together with full calculus derivations (`hasGradientAt_oneLayerLoss`, `gradient_oneLayerLoss`, `hasDerivAt_oneLayerLoss`).
  - Lipschitz continuity of the one-layer weight gradient with respect to weights (`frobNorm_oneLayerGrad_sub_left_le`, `oneLayerGrad_lipschitz_weights`, Lemma 3) and propagation operator (`frobNorm_oneLayerGrad_sub_right_le`, `oneLayerGrad_lipschitz_operator`, Lemma 4) under $C^1$ activations with bounded Lipschitz `deriv σ` (A6).
  - Finite-time one-layer gradient-descent trajectory stability (`frobNorm_oneLayerGDIter_succ_sub_le`, `frobNorm_oneLayerGDIter_sub_le_of_isSpectralSparsifier`, `one_layer_training_stability`, Theorem 4) and non-degenerate `Real.sin` witnesses including `T = 1` trajectory separation (`witness_one_layer_training_stability`, `witness_one_layer_training_stability_traj`).
- **Multilayer Training Dynamics** (`Papers/arxiv-2605.01136/MultilayerParams.lean`, `MultilayerLipschitz.lean`, `MultilayerGradient.lean`, `MultilayerTraining.lean`):
  - Multilayer parameter space equipped with the product Frobenius norm and inner product (`ParamTuple`, `ParamTupleFin`, `paramFrobNorm`, `paramFrobInner`, `relativeParamGap`), preactivations (`gnnPreactivation`), backpropagated state gradients (`gnnBackpropDelta`), multilayer loss (`multilayerLoss`), block weight gradients using `deriv (σ k)` (`multilayerGrad`), and multilayer gradient-descent iterates (`multilayerGDIter`).
  - Full backpropagation calculus derivations in the product Frobenius inner product (`hasGradientAt_multilayerLossFin`, `gradient_multilayerLossFin`, `hasDerivAt_multilayerLoss`).
  - Lipschitz continuity of the multilayer gradient with respect to parameters (`paramFrobNorm_multilayerGrad_sub_left_le`, `multilayerGrad_lipschitz_theta`, Lemma 5) and graph filters (`paramFrobNorm_multilayerGrad_sub_right_le`, `multilayerGrad_lipschitz_filters`, Lemma 6), deriving uniform hidden-state bounds automatically from (A4)–(A7') via `frobNorm_gnnHidden_le_uniform`.
  - Finite-time multilayer gradient-descent trajectory stability deriving uniform hidden-state bounds automatically from (A4)–(A7') (`paramFrobNorm_multilayerGDIter_succ_sub_le`, `paramFrobNorm_multilayerGDIter_sub_le_of_isSpectralSparsifier`, `multilayer_training_stability`, Proposition 1) and concrete 2-layer `Real.sin` witnesses including `T = 1` trajectory separation (`witness_multilayer_training_stability`, `witness_multilayer_training_stability_traj`).

Empirical dataset benchmark sweeps and plotting scripts (Section 3 tables and figures) are experimental evaluations of the proved theorems; their mathematical diagnostic quantities are formalized in `OperatorStability.lean`, `ClassGeometry.lean`, and `MultilayerParams.lean`.

## Module & Declaration Mapping

| Paper Section / Result | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| §2.1 Setup & Matrix Norms | `MatrixNorms.lean` | `opNorm`, `frobNorm`, `frobInner`, `opNorm_le_frobNorm`, `frobNorm_opNorm_mul_le`, `frobNorm_mul_opNorm_le` |
| §2.1 Eq. (1) (`eq:spectral_sparsifier`) | `OperatorStability.lean` | `IsSpectralSparsifier`, `isSpectralSparsifier_iff_matrixOrder` |
| §2.1 Eqs. (2)–(3) (`eq:gnn_forward`, `eq:sparse_gnn_forward`) | `OperatorStability.lean` | `gnnHidden`, `gnnFinal` |
| App. A.1 Lemma 1 (`lem:telescoping`) | `OperatorStability.lean` | `matrix_pow_sub_pow`, `opNorm_pow_sub_pow_le` |
| App. A.1 Lemma 2 (`lem:operator_diff`) | `OperatorStability.lean` | `opNorm_sub_le_of_posSemidef_sandwich`, `opNorm_sub_le_of_isSpectralSparsifier` |
| §2.2 Theorem 1 (`thm:poly_stability`) & App. A.2 | `OperatorStability.lean` | `polyFilter`, `polyStabilityConst`, `poly_filter_stability`, `poly_filter_stability_deg` |
| §2.3 Theorem 2 (`thm:multilayer_stability`) & App. A.3 | `RepresentationGeometry.lean` | `hiddenFrobBound`, `frobNorm_gnnHidden_le`, `repStabilitySeq_eq_sum_prod`, `repStabilitySeq_le_mul_sqrt`, `frobNorm_gnnFinal_sub_le`, `multilayer_representation_stability` |
| §2.4 Theorem 3 (`thm:gram_stability`) & App. A.4 | `RepresentationGeometry.lean` | `gramMatrix`, `opNorm_gramMatrix_sub_le`, `frobNorm_gramMatrix_sub_le`, `opNorm_and_frobNorm_gramMatrix_gnnFinal_sub_le`, `gram_matrix_stability` |
| §2.4 Corollary 1 (`cor:distance_preservation`) & App. A.5 | `RepresentationGeometry.lean` | `rowVec`, `abs_norm_rowVec_sub_sq_sub_le`, `pairwise_distance_preservation`, `pairwise_distance_preservation_exists`, `gram_and_pairwise_distance_stability` |
| §2.4 Eq. (7) & Corollary 2 (`cor:class_stats`) & App. A.5 | `ClassGeometry.lean` | `classMean`, `classCov`, `norm_classMean_sub_le`, `opNorm_classCov_sub_le`, `class_mean_stability_gnnFinal`, `class_cov_stability_gnnFinal`, `class_stats_stability` |
| App. A.6 Gradient & Lemma 3 (`lem:grad_lipschitz_W`) | `OneLayerTraining.lean` | `hasGradientAt_oneLayerLoss`, `gradient_oneLayerLoss`, `frobNorm_oneLayerGrad_sub_left_le`, `oneLayerGrad_lipschitz_weights` |
| App. A.6 Lemma 4 (`lem:grad_lipschitz_S`) | `OneLayerTraining.lean` | `frobNorm_oneLayerGrad_sub_right_le`, `oneLayerGrad_lipschitz_operator` |
| §2.5 Theorem 4 (`thm:training_stability`) & App. A.6 | `OneLayerTraining.lean` | `frobNorm_oneLayerGDIter_succ_sub_le`, `frobNorm_oneLayerGDIter_sub_le_of_isSpectralSparsifier`, `one_layer_training_stability`, `witness_one_layer_training_stability_traj` |
| App. A.7 Eqs. (14)–(17) Backpropagation Gradient | `MultilayerParams.lean`, `MultilayerGradient.lean` | `ParamTuple`, `paramFrobNorm`, `gnnBackpropDelta`, `multilayerGrad`, `hasGradientAt_multilayerLossFin`, `gradient_multilayerLossFin`, `hasDerivAt_multilayerLoss` |
| App. A.7 Lemma 5 (`lem:multilayer_grad_lipschitz_theta`) | `MultilayerLipschitz.lean` | `paramFrobNorm_multilayerGrad_sub_left_le`, `multilayerGrad_lipschitz_theta` |
| App. A.7 Lemma 6 (`lem:multilayer_grad_lipschitz_filters`) | `MultilayerLipschitz.lean` | `paramFrobNorm_multilayerGrad_sub_right_le`, `multilayerGrad_lipschitz_filters` |
| §2.5 Proposition 1 (`prop:multilayer_training_stability`) & App. A.7 | `MultilayerTraining.lean` | `paramFrobNorm_multilayerGDIter_succ_sub_le`, `paramFrobNorm_multilayerGDIter_sub_le_of_isSpectralSparsifier`, `multilayer_training_stability`, `witness_multilayer_training_stability_traj` |
| §3.2–3.3 & App. B.2–B.4 (`app:impl`, `app:sparsifier`, `app:metrics`) | `OperatorStability.lean`, `ClassGeometry.lean`, `MultilayerParams.lean` | `scaledLaplacian`, `syntheticFilterPoly`, `empiricalSpectralDistortion`, `isSpectralSparsifier_of_rayleigh_bounds`, `relativeParamGap`, `relativeGramDistortion`, `embeddingCosineSim`, `IsKNNSet`, `knnOverlap`, `knnOverlap_self_eq_one` |
