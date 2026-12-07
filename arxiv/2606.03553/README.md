# A Robust Optimization Approach to Sparse Principal Component Analysis (`arXiv:2606.03553v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *A Robust Optimization Approach to Sparse Principal Component Analysis* (`arXiv:2606.03553v1`), inside `namespace Papers.arxiv_2606_03553`.

## Formalization Notes

All line numbers and labels refer to `main_preprint.tex` (`arXiv:2606.03553v1`).

### 1. Missing Primal Feasibility in KKT Sufficiency (Appendix B.4 Lemma 1, L1020–1026)

- **Compiled claim**: Appendix B.4 Lemma 1 (L1025) states that for full row rank $X \in \mathbb{R}^{n \times d}$, $\widehat{\beta}$ and $\hat{\nu}$ are primal and dual optimal for $\min_{X\alpha = X\beta} \|\beta\|_1$ if and only if $X^\top \hat{\nu} \in \partial \|\widehat{\beta}\|_1$.
- **Note**: Because the $\ell_1$ subdifferential $\partial \|\widehat{\beta}\|_1$ depends only on coordinate signs (it is positively homogeneous of degree $0$), the inclusion $X^\top \hat{\nu} \in \partial \|\widehat{\beta}\|_1$ holds for any positive rescaling of a primal-optimal vector and does not enforce the primal feasibility constraint $X\widehat{\beta} = X\alpha$. Without primal feasibility, sufficiency fails.
- **Counterexample**: [`app_lemma_dual_prob_converse_counterexample`](Papers/arxiv_2606_03553/InterpolationDuality.lean) constructs $X = \begin{pmatrix} 1 & 1 & 0 \\ 0 & 1 & 0 \end{pmatrix}$ (`X.rank = 2`), unit vector $\alpha = (1, 0, 0)^\top$ ($X\alpha \neq 0$), dual optimizer $\hat{\nu} = (1, 0)^\top$ (`IsDualOpt X α νHat`), and $\widehat{\beta} = (2, 0, 0)^\top \neq 0$. Here $X^\top \hat{\nu} = (1, 1, 0)^\top \in \partial \|\widehat{\beta}\|_1$, yet $X\widehat{\beta} = (2, 0)^\top \neq X\alpha$, $\|\alpha\|_1 < \|\widehat{\beta}\|_1$, and `¬ IsMinL1Interpolator X α βHat`.
- **Formalized statement**: Including primal feasibility $X\widehat{\beta} = X\alpha$ yields the exact KKT biconditionals `isMinL1Interpolator_and_isDualOpt_iff`, `isMinL1Interpolator_and_isDualOpt_iff_subdifferential`, and `isMinL1Interpolator_and_isDualOpt_iff_of_feas` in `InterpolationDuality.lean`.

### 2. Dual-Optimizer Non-Uniqueness and $X\alpha = 0$ Boundary in $\bar{\delta}$ (Section 6 Proposition 4, L449–455, and Appendix B.4, L1078–1130)

- **Compiled claim**: Assuming $n < d$ and full row rank $X \in \mathbb{R}^{n \times d}$, Proposition 4 (L449–455) lets $\hat{\nu}$ denote "the solution of $\max_{\|X^\top \nu\|_\infty \le 1} \nu^\top X\alpha$" and sets $\bar{\delta} = \frac{1}{n} \|\hat{\nu}\|_\infty^{-1}$, asserting that the minimum-$\ell_1$-norm interpolator $\widehat{\beta}$ minimizes $\widehat{\mathcal{R}}_\delta$ if and only if $\delta \in [0, \bar{\delta}]$. In Appendix B.4 (L1101), the proof cancels $\delta \|\widehat{\beta}\|_1$ under the additional phrase "Assuming $\widehat{\beta} \neq 0$".
- **Note**: Two issues arise under the stated assumptions ($n < d$, $X$ full row rank):
  1. **Non-unique dual maximizers with distinct $\|\hat{\nu}\|_\infty$ norms**: Even when $X\alpha \neq 0$, $\|\alpha\|_2 = 1$, and the nonzero primal minimum-$\ell_1$-norm interpolator $\widehat{\beta} \neq 0$ is unique, the dual problem can have multiple maximizers $\hat{\nu}$ whose norms $\|\hat{\nu}\|_\infty$ strictly differ. Evaluating $\frac{1}{n} \|\hat{\nu}\|_\infty^{-1}$ at an arbitrary dual maximizer $\hat{\nu}$ can therefore underestimate the true interpolation threshold $\bar{\delta}$.
  2. **Boundary $X\alpha = 0$ ($\widehat{\beta} = 0$)**: When $\alpha \in \ker X$ (so $X\alpha = 0$), $\widehat{\beta} = 0$ is the unique minimum-$\ell_1$-norm interpolator and minimizes $\widehat{\mathcal{R}}_\delta$ for *all* $\delta \ge 0$, whereas nonzero dual maximizers still give finite values $\frac{1}{n}\|\hat{\nu}\|_\infty^{-1}$ (and $\hat{\nu} = 0$ has $\|\hat{\nu}\|_\infty = 0$).
- **Counterexamples**:
  - [`prop4_nonunique_dual_counterexample`](Papers/arxiv_2606_03553/RegularizationPath.lean) uses the full-row-rank $2 \times 3$ matrix $X = \begin{pmatrix} 1 & 1 & 0 \\ 0 & 1 & 0 \end{pmatrix}$ and $\alpha = (1, 0, 0)^\top$ ($X\alpha \neq 0$, $\|\alpha\|_2^2 = 1$), where $\widehat{\beta} = (1, 0, 0)^\top \neq 0$ is the unique minimum-$\ell_1$-norm interpolator. Both $\hat{\nu} = (1, -2)^\top$ and $\hat{\nu}_* = (1, 0)^\top$ satisfy `IsDualOpt X α ·`, with $\|\hat{\nu}\|_\infty = 2$ and $\|\hat{\nu}_*\|_\infty = 1$; at $\delta = 3/8 > \frac{1}{2} \|\hat{\nu}\|_\infty^{-1} = 1/4$, $\widehat{\beta}$ still globally minimizes `advPCARisk X α (3 / 8)`.
  - [`exists_zero_image_unbounded_delta`](Papers/arxiv_2606_03553/RegularizationPath.lean) takes the same full-row-rank $X$ and unit vector $\alpha = (0, 0, 1)^\top \in \ker X$ ($X\alpha = 0$), where $\hat{\nu} = (1, 0)^\top$ is dual optimal with $\frac{1}{2} \|\hat{\nu}\|_\infty^{-1} = 1/2 < 1$, yet $\widehat{\beta} = 0$ minimizes `advPCARisk X α 1` (and `advPCARisk X α δ` for all $\delta \ge 0$).
- **Formalized statement**: Defining `deltaBar X α := (1 / n) * (lInfVecNorm (minNormDualOpt X α))⁻¹` via a minimum-$\ell_\infty$-norm dual optimizer `minNormDualOpt X α` (`exists_minNormDualOpt`), `isMinOn_advPCARisk_iff_le_deltaBar` gives the exact equivalence for $X\alpha \neq 0$, `isMinOn_advPCARisk_iff_le_of_unique_dual` recovers the stated expression when the dual optimizer is unique, and `isMinOn_advPCARisk_zero_interpolator_of_mulVec_eq_zero` covers the $X\alpha = 0$ regime for all $\delta \ge 0$.

## Source & Attribution

- **Title**: *A Robust Optimization Approach to Sparse Principal Component Analysis*
- **Author(s)**: David Vävinggren, Francis Bach, André M. H. Teixeira, Dave Zachariah, Antônio H. Ribeiro
- **Copyright**: Copyright © 2026 David Vävinggren, Francis Bach, André M. H. Teixeira, Dave Zachariah, Antônio H. Ribeiro (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2606.03553 (`arXiv:2606.03553v1`); arXiv stat.ML (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Mathematical coverage**: Formalizes every mathematical definition, proposition, lemma, algorithm, and proof compiled in `main_preprint.tex` (`arXiv:2606.03553v1`), spanning Sections 1 and 3–6, Section 7 spiked-covariance model setup, Algorithm 1, Algorithm 2, Appendices A.2–A.5, and Appendices B.1–B.7 (including both the deterministic and high-probability spiked-covariance concentration bounds).
- **Out-of-scope experimental plots**: Empirical simulation figures, runtime benchmarks, and genomics data visualizations (Section 7 plots, Appendix A.1 / A.4 figures and cited background Eq. (A.1), and Appendix C.1–C.2 experimental figures) are outside the mathematical theorem scope, while the spiked covariance data model, Stiefel smoothing, variational $\eta$-trick, and algorithm constructions used there are formalized.
- **Source statement notes**: Two minor statement discrepancies in Appendix B.4 (Lemma 1) and Section 6 (Proposition 4) are documented with compiling counterexamples and amended formulations in `## Formalization Notes`.

## Modules

| Module | Source Coverage | Key Declarations |
|:--- |:--- |:--- |
| [`Formulation.lean`](Papers/arxiv_2606_03553/Formulation.lean) | Sec. 1, 3–4, Prop. 1, App. B.1 | `latentHyperrectangle`, `advPCAObj`, `advPCASampleSupLoss_eq_closedForm`, `advPCAObj_eq_closedFormObj`, `isMinOn_advPCAClosedFormObj_B_iff` |
| [`Procrustes.lean`](Papers/arxiv_2606_03553/Procrustes.lean) | Sec. 3, Sec. 4.2, Prop. 2, App. A.4, B.2 | `advPCAMatrixObj`, `advPCAMaxMatrixPert`, `isMinOn_pcaObj_B_self`, `advPCA_procrustes_minimizer`, `smoothed_stiefel_projection_step` |
| [`InputPerturbation.lean`](Papers/arxiv_2606_03553/InputPerturbation.lean) | Sec. 3, Sec. 5, Prop. 3, App. B.3 | `inputAdvLoss`, `latentAdvLoss`, `inputAdvLoss_eq_latentAdvLoss`, `inputAdvLoss_top_eq_advPCASampleSupLoss`, `multiDim_coupling_sSup_gap` |
| [`Subgradient.lean`](Papers/arxiv_2606_03553/Subgradient.lean) | App. A.5, App. B.4 | `dotPairing`, `l1Subdiff`, `fenchelConjugate_l1VecNorm_eq`, `convexOn_advPCARisk`, `halfSubdiffAdvPCARisk`, `isMinOn_advPCARisk_iff` |
| [`InterpolationDuality.lean`](Papers/arxiv_2606_03553/InterpolationDuality.lean) | App. B.4 Lemma 1 | `IsMinL1Interpolator`, `IsDualOpt`, `l1InterpDualFun_eq_sub_fenchelConjugate`, `strong_duality_l1Interpolator`, `isMinL1Interpolator_and_isDualOpt_iff`, `app_lemma_dual_prob_converse_counterexample` |
| [`RegularizationPath.lean`](Papers/arxiv_2606_03553/RegularizationPath.lean) | Sec. 6, Prop. 4, Prop. 5, App. B.4–B.5 | `minNormDualOpt`, `deltaBar`, `isMinOn_advPCARisk_iff_le_deltaBar`, `prop4_nonunique_dual_counterexample`, `deltaMax`, `deltaMax_eq_of_fullSVD`, `deltaBar_le_deltaMax` |
| [`EstimationError.lean`](Papers/arxiv_2606_03553/EstimationError.lean) | App. A.2, Sec. 6, Prop. 6, App. B.6 | `empiricalCovMatrix`, `spikedCovMatrix`, `multiSpikedCovMatrix`, `spectralCovMatrix`, `quad_discriminant_nonpos_of_forall_nonneg`, `advPCA_spiked_estimation_error_l1_bound` |
| [`SpikedModel.lean`](Papers/arxiv_2606_03553/SpikedModel.lean) | App. A.2, App. B.6 Remark | `spikedDataMatrix`, `IsSpikedGaussianMatrixDraw`, `cov_spikedDataMatrix_eq_spikedCovMatrix`, `hasLaw_dotProduct_spikedDataMatrix_row`, `measureReal_spiked_l1VecNorm_le` |
| [`SpikedConcentration.lean`](Papers/arxiv_2606_03553/SpikedConcentration.lean) | Sec. 6 Prop. 6 Remark, App. B.6 | `hasTwoSidedSubGammaMGF_mul_of_indep_gaussianReal`, `measureReal_matrixMaxNorm_spikedCov_sub_empiricalCov_sqrt_log_le`, `measureReal_advPCA_spiked_estimation_error_high_prob` |
| [`EtaTrick.lean`](Papers/arxiv_2606_03553/EtaTrick.lean) | Sec. 4.2, App. A.3, Alg. 2, App. B.7 | `posStdSimplex`, `etaSimplexOpt`, `sum_sq_div_sub_l1VecNorm_sq`, `isLeast_sum_sq_div_posStdSimplex`, `etaTrickJointObj`, `sInf_etaTrickJointObj_eq_advPCARisk` |
| [`WeightedRidge.lean`](Papers/arxiv_2606_03553/WeightedRidge.lean) | Sec. 4.2 Alg. 1, App. A.3 Alg. 2, App. A.4, B.7 | `weightedRidgeObj`, `weightedRidgeMatrix_posDef`, `isMinOn_weightedRidgeObj_iff_normalEq`, `advPCARisk_etaTrickStep_lt_iff_ne`, `advPCAOuterIter_spec` |
