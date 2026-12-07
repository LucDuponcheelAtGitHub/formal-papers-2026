# Graph-Guided Fused Regularization for Single- and Multi-Task Regression on Spatiotemporal Data (`arXiv:2602.14480v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a complete Lean 4 formalization of the mathematical definitions, models, asymptotic theory, and optimization algorithms from:

> Meixia Lin, Ziyang Zeng, Yangjing Zhang,
> *Graph-Guided Fused Regularization for Single- and Multi-Task Regression on Spatiotemporal Data*,
> `arXiv:2602.14480v1` (2026-02-16).

## Module Map

All declarations live inside `namespace Papers.arxiv_2602_14480` and are exported through [`Papers/arxiv_2602_14480.lean`](Papers/arxiv_2602_14480/):

- **[`Model.lean`](Papers/arxiv_2602_14480/Model.lean)** (Sections 1–2):
  - Third-order coefficient tensor space `MultiTensor t s m`, spatial edge set `SpatialEdge G`, linear prediction operator `predOp` and its Frobenius adjoint `predOp_adjoint_apply`, temporal row differences `tempDiffRow`, spatial column differences `spatialDiffCol`, and cross-task tubes `taskTube`.
  - Single-task GGFL objective `ggflObj` and multi-task MultiGGFL objective `multiGgflObj`, including combined `ℓ₁` regrouping (`multiGgflObj_eq_combined`), `λ₂ = 0` decoupling (`multiGgflObj_lam2_zero`), and `m = 1` specialization (`multiGgflObj_fin_one`).
  - Convexity (`convexOn_ggflObj`, `convexOn_multiGgflObj`), continuity (`continuous_ggflObj`, `continuous_multiGgflObj`), strict convexity (`strictConvexOn_ggflObj`, `strictConvexOn_multiGgflObj`), existence (`exists_isMinOn_multiGgflObj`), and uniqueness (`existsUnique_isMinOn_multiGgflObj`) of global minimizers.
  - Exact connection to Graph Total Variation (`gtvObj`) via Kronecker sums (`gtvPenalty_kroneckerSum_eq`, `gtvPenalty_eq_ggfl_l1_of_halved`).
- **[`ScoreCLT.lean`](Papers/arxiv_2602_14480/ScoreCLT.lean)** (Section 3.1):
  - Empirical predictor Gram operator `empGramOp`, positive definite self-adjoint operators (`IsPosDefSelfAdjOp`, `posDefEquiv`), i.i.d. noise (`IsIIDNoise`) and regular-design (`IsDesignRegular`) assumptions, eventual injectivity of `predOp`, and the joint Lindeberg–Feller score central limit theorem with limiting covariance `Σ_ε ⊗ₖ M` (`tendstoInDistribution_scoreFluctuation`, `covariance_limitGaussian_eq`).
- **[`LimitObjective.lean`](Papers/arxiv_2602_14480/LimitObjective.lean)** (Section 3.2):
  - Measurable MultiGGFL estimator `ggflEstimator` (`continuous_ggflEstimator`, `measurable_ggflEstimator`), directional derivatives `lpNormDirDeriv` of `ℓ_α` norms (`lpNormDirDeriv_one`, `lpNormDirDeriv_two`, `convexOn_lpNormDirDeriv`), limiting objective `limitObj`, and unique minimizer `limitArgmin` (`lipschitzWith_limitArgmin`, `limitArgmin_zero`).
- **[`Consistency.lean`](Papers/arxiv_2602_14480/Consistency.lean)** (Section 3.3):
  - Uniform epiconvergence on compact balls, `√n`-asymptotic consistency in distribution (`Theorem 1`, `tendstoInDistribution_sqrt_mul_ggflEstimator_sub`), Gaussian specialization when `λ_i(n) = o(√n)` (`tendstoInDistribution_sqrt_mul_ggflEstimator_sub_zero`), and consistency in probability (`tendsto_measureReal_norm_sub_ggflEstimator_ge`).
- **[`OperatorReformulation.lean`](Papers/arxiv_2602_14480/OperatorReformulation.lean)** (Section 4 intro & Section 4.2):
  - Temporal difference matrix `tempDiffMatrix` (`P`), oriented node-arc incidence matrix `incidenceMatrix` (`B`), block operators `tempDiffOp` (`𝒫`) and `spatialDiffOp` (`𝒬`), unconstrained and three-block constrained reformulations (`multiGgflReforUnconsObj`, `multiGgflConstrainedObj`), temporal and spatial graph Laplacians `tempLaplacian` (`L_P = Pᵀ P`) and `spatialLaplacian` (`L_Q = B Bᵀ`, bridged via `spatialLaplacian_eq_lapMatrix` to `SimpleGraph.lapMatrix`), Step-1 Sylvester and Kronecker-vectorized linear systems (`step1LinOp`, `step1LinEquiv`, `kroneckerSystemMatrix`, `matVecEquiv_step1LinOp`), and `matVecEquiv` bridged to `Matrix.vecLinearEquiv`.
- **[`ProximalCalculus.lean`](Papers/arxiv_2602_14480/ProximalCalculus.lean)** (Notations & Section 4.2):
  - Euclidean proximal calculus instantiated on canonical `VariationalAnalysis.proximalOp` (bridged to `TauCeti.proximalMap`, `EuclideanSpace.softThreshold`, and `Optimization.blockSoftThreshold`), variational subgradient characterization (`proximalOp_coe_spec`, `proximalOp_coe_eq_iff`), firm nonexpansiveness (`isFirmlyNonexpansive_proximalOp_coe`), block soft-thresholding (`proximalOp_mul_norm`), sequential sparse-group-lasso decomposition (`proximalOp_homog_add_l2`, `proximalOp_sparseGroupReg_apply_softThreshold`, `proximalOp_sparseGroupReg_apply_closed`), and separable updates for `Ω/σ` (`proximalOp_tempReg_apply`, `proximalOp_tempReg_two_eq_blockSoftThreshold`) and `Φ/σ` (`proximalOp_spatialReg_apply`).
- **[`KKTSystem.lean`](Papers/arxiv_2602_14480/KKTSystem.lean)** (Sections 4.1 & 4.3):
  - Primal-dual state spaces (`SlackSpace`, `HPRState`), KKT optimality conditions `IsMultiGGFLKKT`, proximal KKT residual `kktResidual` (`isMultiGGFLKKT_iff_kktResidual_eq_zero`), saddle-point lower bound (`kkt_saddle_lower_bound`), and KKT existence (`exists_isMultiGGFLKKT`).
- **[`HPRAlgorithm.lean`](Papers/arxiv_2602_14480/HPRAlgorithm.lean)** (Section 4.1 & Section 4.3):
  - Augmented Lagrangian `multiGgflAugLag` (`ℒ_σ`), Halpern Peaceman–Rachford iteration (`Algorithm 1`, `hprBarState`, `hprNextState`, `hprSeq`, `hprBarSeq`, with Step-1 and Step-3 global optimality `hprBarTheta_isMinOn_augLag` and `hprBarSlack_isMinOn_augLag`), two-block Douglas–Rachford operator `drOp` (`isFirmlyNonexpansive_drOp`, `lipschitzWith_one_reflected_drOp`), initial distance bound `hprInitDistConst`, and KKT fixed-point characterization (`drVar_mem_fixedPoints_drOp_of_kkt`).
- **[`HPRConvergence.lean`](Papers/arxiv_2602_14480/HPRConvergence.lean)** (Section 4.1):
  - Non-ergodic `O(1/k)` convergence rates for both KKT residual and objective gap (`Theorem 3`, `norm_kktResidual_hprBarSeq_le`, `objGap_hprBarSeq_bounds`) and global convergence to a KKT point (`Theorem 2`, `tendsto_hprBarSeq_isMultiGGFLKKT`).
- **[`PracticalHPR.lean`](Papers/arxiv_2602_14480/PracticalHPR.lean)** (Section 4.3 & Section 5.1):
  - Unconditional restart termination (`IsRestartParams`, `exists_shouldHPRRestart_hprProgressMonitor`, `practicalHPRStopIdx`, `practicalHPRInner_snd_le`), practical restart and adaptive penalty updates (`Algorithm 2`, `ShouldHPRRestart`, `practicalHPRInner_spec`, `practicalHPRStep_sigma_update`, `practicalHPRSeq_total_strictMono`), normalized KKT residual `normalizedKKTResidual` (`η_{KKT}`), and a concrete `2 × 2` active convergence witness (`exists_hpr_convergence_witness_fin2`).

## Scope

- All definitions, propositions, theorems, and algorithms in Sections 1–4 and the stopping criterion in Section 5.1 of `arXiv:2602.14480v1` are formalized and proven under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`).
- Section 5 simulation tables and Southwestern United States (SWUS) winter precipitation benchmarks report empirical MATLAB runtime and forecasting experiments and are outside the formal theorem scope.
- Mathematical corrections and notational clarifications discovered during formalization are documented in [Formalization Notes](#formalization-notes).

## Source & Attribution

- **Title**: *Graph-Guided Fused Regularization for Single- and Multi-Task Regression on Spatiotemporal Data*
- **Authors / Creators**: Meixia Lin, Ziyang Zeng, Yangjing Zhang
- **Copyright**: Copyright © 2026 Meixia Lin, Ziyang Zeng, Yangjing Zhang
- **Canonical Source**: [`arXiv:2602.14480v1`](https://arxiv.org/abs/2602.14480) (posted 2026-02-16)
- **Original Source License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`), [https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/) (legal code: [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)), provided as-is without warranties (see CC BY 4.0 Section 5).
- **Modification / Adaptation Notice**: This directory contains an AI-generated Lean 4 formalization and accompanying documentation adapted from the original LaTeX preprint (`arXiv:2602.14480v1`). The Lean 4 formalization code is distributed under the repository's Apache-2.0 license.
- **Non-Endorsement**: No endorsement of this formalization by the original authors is implied.

## Formalization Notes

### Mathematical Errata and Clarifications for `arXiv:2602.14480v1`

This document records mathematical and notational discrepancies identified in `GGFL_arxiv.tex` (`arXiv:2602.14480v1`) during formalization in Lean 4.

### 1. Spatial Covariance Scaling Factor in GTV Equivalence (Section 2.1, Lines 268–272)

- **Location**: `GGFL_arxiv.tex`, Section 2.1, comparison with Graph Total Variation (GTV) in `\label{eq: gtv}` (lines 268–272).
- **Statement in Paper**: When identifying the $p = q = 1$ single-task GGFL penalty with the Kronecker-sum GTV penalty $\lambda_{tv} \sum_{(ij),(i'j')} |\Sigma_{(ij),(i'j')}|^{1/2} |\theta_{ij} - s_{(ij),(i'j')}\theta_{i'j'}|$ where $\Sigma = \Sigma_s \oplus \Sigma_t$ and $s := \operatorname{sgn}(\Sigma)$ (equations `\label{eq: gtv}` and lines 239, 255, with $\lambda_{tv} = 1$), the paper sets the off-diagonal entries of the spatial block $\Sigma_s$ for $(j, j') \in \mathcal{E}$ to
  $$(\Sigma_s)_{jj'} = (\lambda_g w_{jj'})^2,$$
  while setting the off-diagonal entries of the temporal block $\Sigma_t$ for $|i - i'| = 1$ to $(\Sigma_t)_{ii'} = (\lambda_t / 2)^2$.
- **Discrepancy**: In the GTV penalty (`Papers.arxiv_2602_14480.gtvPenalty`), the spatial double sum runs over all ordered pairs $(j, j') \in \{1, \dots, s\}^2$. Because $\Sigma_s$ is symmetric and each undirected edge $\{j, j'\} \in \mathcal{E}$ contributes both ordered pairs $(j, j')$ and $(j', j)$, setting $(\Sigma_s)_{jj'} = (\lambda_g w_{jj'})^2$ produces **twice** the GGFL spatial penalty:
  $$\sum_{j, j'} \sqrt{(\Sigma_s)_{jj'}} \, \|\Theta_{\cdot j} - \Theta_{\cdot j'}\|_1 = 2 \lambda_g \sum_{(j, j') \in \mathcal{E},\, j < j'} w_{jj'} \|\Theta_{\cdot j} - \Theta_{\cdot j'}\|_1.$$
  For instance, when $t = 2$, $s = 2$, $n = 2$, $G = K_2$ with weight $w_{01} = 1$, $\lambda_1 = \lambda_t = \lambda_g = \lambda_{tv} = 1$, $\Sigma_t = \begin{pmatrix} 1 & 1/4 \\ 1/4 & 1 \end{pmatrix} \in \mathbb{S}^2_+$, $\Sigma_s = \begin{pmatrix} 1 & 1 \\ 1 & 1 \end{pmatrix} \in \mathbb{S}^2_+$ (so $\Sigma_s \oplus \Sigma_t \succeq 0$), and $\Theta = \begin{pmatrix} 1 & 0 \\ 1 & 0 \end{pmatrix}$, the spatial GGFL penalty equals $2$ whereas the spatial GTV penalty equals $4$, so the GTV objective exceeds the $p = q = 1$ GGFL objective by $2$ for every predictor family $(X_1, X_2)$ and response vector $y$ (verified in `Papers.arxiv_2602_14480.exists_gtv_unhalved_spatial_counterexample_fin2`).
- **Resolution**: Setting the off-diagonal spatial entries to
  $$(\Sigma_s)_{jj'} = \left(\frac{\lambda_g w_{jj'}}{2}\right)^2 \quad \text{for } (j, j') \in \mathcal{E}$$
  (matching the factor $1/2$ in the temporal block $(\lambda_t / 2)^2$) yields exact equality between the Kronecker-sum GTV penalty and the $p = q = 1$ GGFL temporal and spatial penalties (for $\lambda_{tv} = 1$, formalized in `Papers.arxiv_2602_14480.gtvPenalty_eq_ggfl_l1_of_halved`, and scaled by $\lambda_{tv}$ in `Papers.arxiv_2602_14480.gtvPenalty_eq_ggfl_l1_of_halved_mul`).
