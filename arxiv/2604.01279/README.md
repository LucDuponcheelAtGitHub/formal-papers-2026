# Sven: Singular Value Descent as a Computationally Efficient Natural Gradient Method

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical foundations of **Sven** (Singular Value Descent), developed by Samuel Bright-Thonney, Thomas R. Harvey, Andre Lukas, and Jesse Thaler in `arXiv:2604.01279v2` (`iclr2027_conference.tex`).

## Formalization Notes

1. **Section 2.2, Footnote 3 (`iclr2027_conference.tex`, `arXiv:2604.01279v2`) — $\kappa$-scaling invariance in the under-parametrized regime**:
   - **Compiled statement**: Footnote 3 states that in the under-parametrized limit ($|\aleph| \ge N$, full column rank Jacobian $M$), changing the hyperparameter $\kappa > 0$ in the effective residuals $\mathcal{R}_{\mathrm{eff}}^\alpha = (\ell^\alpha(\theta_0))^{\kappa/2}$ only rescales the parameter update $\delta\theta$ by an overall scalar prefactor that can be absorbed into the learning rate $\eta$.
   - **Note**: For signed residuals $R^\alpha(\theta_0) \neq 0$ with component losses $\ell^\alpha(\theta_0) = |R^\alpha(\theta_0)|^2$, the effective residual $|R^\alpha(\theta_0)|^\kappa$ has Jacobian
     $$M_{\mathrm{eff}} = D_\kappa M, \qquad (D_\kappa)_{\alpha\beta} = \delta_{\alpha\beta}\,\kappa\,|R^\alpha(\theta_0)|^{\kappa - 1}\,\mathrm{sgn}(R^\alpha(\theta_0)).$$
     Because the diagonal factor $D_\kappa$ multiplies the tall matrix $M$ on the left rather than the right, $(D_\kappa M)^+$ does not equal $M^+ D_\kappa^{-1}$ in general when $|\aleph| > N$ and the residual magnitudes $|R^\alpha(\theta_0)|$ are unequal; consequently, distinct choices of $\kappa$ can yield linearly independent update directions.
   - **Lean counterexample**: In [`UnderOverParam.lean`](Papers/arxiv_2604_01279/UnderOverParam.lean), `Papers.arxiv_2604_01279.underParam_kappa_step_witness` and `Papers.arxiv_2604_01279.exists_underParam_kappa_step_not_collinear` construct the strictly under-parametrized linear regression model $f(\theta) = (\theta_0, \theta_1, \theta_0 + \theta_1)$ with targets $g = (-1, -2, -1)$ at $\theta_0 = (0, 0)$ ($N = 2 < 3 = |\aleph|$, full column rank Jacobian, and strictly positive residuals $R(\theta_0) = (1, 2, 1)$). The un-truncated pseudoinverse update directions for $\kappa = 1$ and $\kappa = 2$ are $(1/3, 4/3)^\top$ and $(1/18, 8/9)^\top$, which are not scalar multiples of one another.
   - **Amended statements**: In [`UnderOverParam.lean`](Papers/arxiv_2604_01279/UnderOverParam.lean), exact scalar invariance $M_{\mathrm{eff}}^+ \mathcal{R}_{\mathrm{eff}} = \kappa^{-1} M^+ \mathcal{R}$ is established in the two exact regimes where $D_\kappa$ factors through the pseudoinverse:
     - **Critically determined square invertible case ($|\aleph| = N$)**: `Papers.arxiv_2604_01279.effJacobian_critically_determined_inv_mulVec` and `Papers.arxiv_2604_01279.effJacobian_critically_determined_pinv_mulVec`.
     - **Uniform residual magnitude case ($|R^\alpha(\theta_0)| = c > 0$ for all $\alpha \in \aleph$)**: `Papers.arxiv_2604_01279.effJacobian_uniform_magnitude_pinv_mulVec`.

## Source & Attribution

- **Title**: *Sven: Singular Value Descent as a Computationally Efficient Natural Gradient Method*
- **Author(s)**: Samuel Bright-Thonney, Thomas R. Harvey, Andre Lukas, Jesse Thaler
- **Copyright**: Copyright © 2026 Samuel Bright-Thonney, Thomas R. Harvey, Andre Lukas, Jesse Thaler (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2604.01279 (`arXiv:2604.01279v2`); arXiv cs.LG (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Formalized content**: All mathematical definitions, derivations, and theoretical claims in the compiled preprint (`arXiv:2604.01279v2`):
  - **Section 2 (Methodology) & Algorithm 1**: Rank-$k$ and relative-tolerance $\mathrm{rtol}$ truncated SVD pseudoinverse, decomposed loss functions, first- and second-order Taylor expansions, exact gradient identity $\nabla L(\theta_0) = 2 M^\top \mathcal{R}(\theta_0)$, minimum-norm linearized optimality, monotonic and strict first-order descent, generalized $\kappa$-effective residuals, under-parametrized natural gradient equivalence, over-parametrized metric singularity and pseudoinverse equivalence, and $\kappa$-scaling invariance / non-collinearity analysis.
  - **Appendix A (Natural Gradients and Functional Gradient Descent)**: Weighted $L^2(\mu)$ pullback metric $g_{ij}(\theta) = \int \partial_{\theta^i} f_\theta(x)\,\partial_{\theta^j} f_\theta(x)\,d\mu(x)$, reduction to the Euclidean metric for $L^2(\mu)$-orthonormal sensitivities, and exact exponential decay $e^{-4t}$ of the $L^2$ regression loss under natural gradient flow.
  - **Appendix B (Gradient Descent and Functional Analysis)**: Weighted inner products via `Measure.withDensity`, finite orthonormal mode projections and unique global $L^2$ best approximation, coordinate-change metric $G^{-1} = J g^{-1} J^\top$, unique Frobenius-norm minimization $\|J g^{-1} J^\top - I\|_F^2$ at $g = J^\top J$, exponential mode convergence $e^{-\eta t}$, importance-weighted empirical estimators $M^\top \mu \Delta$ and $M^\top \mu M$, and generalized composite loss gradients via the chain rule.
  - **Appendix C (Decreasing Memory Requirements)**: Disjoint batch and micro-batch partitions, exact recovery of vanilla Sven at micro-batch size $\mu B = 1$, collapse to Polyak-scaled SGD at $\mu B = |B|$, and parameter-batch column restriction reducing an over-parametrized network ($|B| < N$) to an invertible under-parametrized natural gradient step ($K \le |B|$).
- **Unformalized sections**: Sections 3–5 (related-work survey, experimental benchmarks on 1D regression, random degree-4 polynomials, and MNIST, and conclusion) and Appendices D–E (dataset/hyperparameter configurations and empirical cross-entropy dynamics) contain empirical experiments and expository commentary without mathematical theorems to prove.

## Module Structure

All declarations live in `namespace Papers.arxiv_2604_01279` and are re-exported by [`Papers/arxiv-2604.01279.lean`](Papers/arxiv_2604_01279/).

| Source Section | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Algorithm 1, Sec. 2.3 | [`TruncatedSVD.lean`](Papers/arxiv_2604_01279/TruncatedSVD.lean) | `svenTruncMatrix`, `svenTruncPinv`, `svenUpdate`, `singularValues_truncatedSVD`, `exists_compact_ordered_svd_svenTrunc`, `isMoorePenroseInverse_svenTruncMatrix_svenTruncPinv`, `isLeastSquaresSol_svenTruncPinv`, `l2_opNorm_svenTruncPinv_le`, `svenTruncPinv_eq_pinv_of_rank_le` |
| Sec. 2, Sec. 2.1 | [`SvenUpdate.lean`](Papers/arxiv_2604_01279/SvenUpdate.lean) | `totalLoss`, `regResidual`, `regLoss`, `lossJacobian`, `linearizedRegLoss`, `residual_taylor_isLittleO`, `regLoss_taylor_isBigO`, `regLoss_fderiv_eq`, `svenStepVec`, `linearized_leastSquares_of_full_trunc`, `exact_linear_annihilation_of_mem_range`, `directionalDeriv_svenStepVec_neg`, `effResidual`, `effResidual_rpow_inv`, `effJacobian` |
| Sec. 2.2 (Fn. 3), Sec. 2.3–2.4 | [`UnderOverParam.lean`](Papers/arxiv_2604_01279/UnderOverParam.lean) | `naturalMetric`, `pinv_eq_inv_transpose_mul`, `svenTruncPinv_eq_inv_transpose_mul`, `existsUnique_leastSquares_underParam`, `posDef_naturalMetric`, `svenStepVec_eq_naturalGradient`, `det_naturalMetric_eq_zero_of_card_lt`, `pinv_naturalMetric_eq`, `svenStepVec_eq_naturalGradient_pinv`, `exact_zero_loss_min_norm_overParam`, `effJacobian_critically_determined_inv_mulVec`, `effJacobian_uniform_magnitude_pinv_mulVec`, `underParam_kappa_step_witness` |
| Appendices A & B | [`FunctionalGradient.lean`](Papers/arxiv_2604_01279/FunctionalGradient.lean) | `weightedInner`, `weightedDistSq`, `weightedMeasure`, `pullbackMetric`, `pullbackMetric_eq_one_of_orthonormal`, `l2Loss`, `l2Loss_fderiv_eq_weightedInner`, `modeCoeff`, `modeApprox`, `existsUnique_min_norm_sub_modeApprox`, `inducedInvMetric`, `existsUnique_min_frobenius_norm_inducedInvMetric_sub_one`, `natGradFlow_sol`, `natGradFlow_loss_decay`, `hilbertFlow_sol`, `hilbertFlow_loss_decay`, `hilbertModeFlow_of_inducedInvMetric_eq_one`, `importanceMat`, `genLoss`, `genJacobian`, `genLoss_fderiv_eq` |
| Appendix C | [`MemoryMitigation.lean`](Papers/arxiv_2604_01279/MemoryMitigation.lean) | `batchLoss`, `totalLoss_eq_sum_batches`, `microBatchLoss`, `batchLoss_eq_sum_microBatches`, `microBatchJacobian_eq_sum`, `svenStepVec_microBatch_singleton`, `svenStepVec_singleMicroBatch_eq_polyakSGD`, `embedParamStep`, `paramBatchMap`, `subJacobian`, `lossJacobian_paramBatchMap`, `subJacobian_equiv_of_card_eq`, `paramBatch_underParam_closedForm` |

## Statement Notes

See `## Formalization Notes` for a statement discrepancy note regarding $\kappa$-scaling invariance in the strictly overdetermined under-parametrized regime (Section 2.2, Footnote 3 of `arXiv:2604.01279v2`).
