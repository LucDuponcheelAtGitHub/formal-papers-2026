# Ordinary Least Squares is a Special Case of Transformer (`arXiv:2604.13656v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical theory in **Xiaojun Tan and Yuchen Zhao**, *Ordinary Least Squares is a Special Case of Transformer* (`arXiv:2604.13656v1`).

## Source & Attribution

- **Title**: *Ordinary Least Squares is a Special Case of Transformer*
- **Author(s)**: Xiaojun Tan, Yuchen Zhao
- **Copyright**: Copyright © 2026 Xiaojun Tan, Yuchen Zhao (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2604.13656 (`arXiv:2604.13656v1`); arXiv cs.LG (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All theoretical definitions, algebraic constructions, and mathematical claims in Sections 2.1–2.3 and Section 3 of `arXiv:2604.13656v1` are formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). Positive sample-count hypotheses (`0 < n`, `0 < m`) are stated explicitly alongside the full-column-rank assumption (`X.rank = k`) where the paper divides by $n$ or $m$ and inverts $\mathbf{X}^{\top}\mathbf{X}$ or $\Sigma_x$. Section 2.3's empirical Adam training trajectory experiment (Figure 1) and Sections 4–5's qualitative architectural and Hopfield-network literature discussion are not formal theorem claims.

## Module Overview

- [`Papers/arxiv_2604_13656.lean`](Papers/arxiv_2604_13656/): Root export module importing all three formalization components.
- [`LinearTransformer.lean`](Papers/arxiv_2604_13656/LinearTransformer.lean): Defines the single-layer Linear Transformer architecture (`LinearTransformer`), scaled linear self-attention (`LinearTransformer.linearAttention`), forward pass (`LinearTransformer.forward`), empirical covariance (`empiricalCov`), and Ordinary Least Squares objective, estimator, and prediction (`olsObjective`, `olsEstimator`, `olsPrediction`), proving positive definiteness of $\mathbf{X}^{\top}\mathbf{X}$ and $\Sigma = \frac{1}{n}\mathbf{X}^{\top}\mathbf{X}$, the normal equations (`gram_mul_olsEstimator`), and unique global minimality (`olsEstimator_isMinOn`, `olsEstimator_unique_minimizer`).
- [`SpectralIsomorphism.lean`](Papers/arxiv_2604_13656/SpectralIsomorphism.lean): Constructs the orthogonal eigen-decomposition $\Sigma = \mathbf{V}\boldsymbol{\Lambda}\mathbf{V}^{\top}$ (`covEigenbasis`, `covEigenvalues`, `empiricalCov_spectral_decomp`), the slow-memory inverse square-root matrix $\mathbf{L} = \mathbf{V}\boldsymbol{\Lambda}^{-1/2}$ (`slowMemoryMatrix`), the inverse covariance factorizations $\mathbf{L}\mathbf{L}^{\top} = \Sigma^{-1}$ and $(\mathbf{X}^{\top}\mathbf{X})^{-1} = \frac{1}{n}\mathbf{L}\mathbf{L}^{\top}$ (`slowMemoryMatrix_mul_transpose`, `gram_inv_eq_slowMemory`), the coordinate head $\mathbf{P} = \frac{1}{n}\mathbf{L}^{\top}\mathbf{X}^{\top}\mathbf{Y}$ (`fastMemoryHead`, `olsEstimator_eq_slowMemory_mul_head`), the whitening identity $\frac{1}{n}\mathbf{L}^{\top}\mathbf{X}^{\top}\mathbf{X}\mathbf{L} = \mathbf{I}_k$ (`slowMemory_whitening`), the attention reduction (`olsTransformer_linearAttention_eq`), and the Main Theorem (`olsTransformer_forward_eq_olsPrediction`, `exists_linearTransformer_eq_olsPrediction`).
- [`MemoryDynamics.lean`](Papers/arxiv_2604_13656/MemoryDynamics.lean): Formalizes the Section 2.3 one-dimensional constrained parameterization (`scalarTransformer`, `scalarOptL`, `scalarOptL_pos`, `scalarTransformer_forward_eq`, `scalarTransformer_forward_eq_scaled_olsPrediction`, `scalarTransformer_forward_opt_eq_olsPrediction`, `scalarTransformerMSE`, `scalarTransformerRelDist`, `scalarTransformer_mse_opt_isMin`), the Section 3 in-context inference formula and its structural link to `LinearTransformer.forward` (`inContextLinearPrediction`, `inContextLinearPrediction_eq_slow_fast`, `olsTransformer_forward_context_eq_inContext`), static OLS invariance (`staticOlsEstimator_recovery`), the covariate-ratio prediction law $\hat{\mathbf{Y}}_z = \mathbf{Z}[\Sigma_x^{-1}\Sigma_z]\boldsymbol{\beta}$ (`inContextLinearPrediction_eq_cov_ratio`), exact recovery under matching covariance (`inContextLinearPrediction_eq_of_cov_eq`), explicit covariate-shift distortion (`inContextLinearPrediction_sub_groundTruth`), and non-degenerate $(n=3, k=2, m=3)$ verifications (`witness_target_ne_zero`, `witness_olsTransformer_exact`, `witness_noisy_ols_positive_residual`, `witness_same_cov_recovery`, `witness_covariate_shift_distortion`).
- `## Formalization Notes`: Formalization formalization notes (`None.`).
