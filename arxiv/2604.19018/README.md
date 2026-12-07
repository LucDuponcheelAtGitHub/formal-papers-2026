# Local Linearity of LLMs Enables Activation Steering via Model-Based Linear Optimal Control

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical theory from Julian Skifstad, Xinyue Annie Yang, and Glen
Chou, *"Local Linearity of LLMs Enables Activation Steering via Model-Based Linear Optimal
Control"* (`arXiv:2604.19018v1`), verified under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Formalization Notes

The notes below record two minor typographical discrepancies between the unrolled recursion formulas
derived in the proofs of Theorem A.2 and Corollary A.3 in Appendix A and the corresponding
displayed inequalities in Section 4.3 and Appendix A of `arXiv:2604.19018v1`
(`arxiv_version.tex`).

### 1. Sign of $\varepsilon_i$ in the Intermediate Bound of Theorem 4.2 / Theorem A.2

- **Location**: Section 4.3, Theorem 4.2 (Eq. (22a), `arxiv_version.tex:331`) and Appendix A,
  Theorem A.2 (Eq. (28a), `arxiv_version.tex:910`).
- **Observation**: In the proof of Theorem A.2 (`arxiv_version.tex:920-972`) and at the beginning
  of the proof of Corollary A.3 (`arxiv_version.tex:1002`), the closed-loop deviation recursion is
  derived as
  $$\delta z_{k+1} = \hat{A}_k \delta z_k + r_k(\delta z_k) - \varepsilon_k$$
  and unrolled by induction to
  $$\delta z_k = \hat{\Phi}_{k,1} \delta z_1 + \sum_{i=1}^{k-1} \hat{\Phi}_{k,i+1}
    \bigl(r_i(\delta z_i) - \varepsilon_i\bigr).$$
  In the first displayed inequality of Eq. (22a) / (28a), the summand factor is written with a plus
  sign as $\|r_i(\delta z_i) + \varepsilon_i\|$ rather than $\|r_i(\delta z_i) - \varepsilon_i\|$.
  When $r_i(\delta z_i) = -\varepsilon_i \neq 0$, the quantity $\|r_i(\delta z_i) + \varepsilon_i\|$
  vanishes while $\|r_i(\delta z_i) - \varepsilon_i\| = 2\|\varepsilon_i\| > 0$. Note that the main
  second inequality Eq. (22b) / (28b),
  $$\|\delta z_k\| \le \|\hat{\Phi}_{k,1}\| \|\delta z_1\| + \sum_{i=1}^{k-1}
    \|\hat{\Phi}_{k,i+1}\| \left(\|\varepsilon_i\| + \frac{L_i}{2} \|\delta z_i\|^2\right),$$
  is unaffected because $\|r_i(\delta z_i) - \varepsilon_i\| \le \|r_i(\delta z_i)\| +
  \|\varepsilon_i\| \le \frac{L_i}{2} \|\delta z_i\|^2 + \|\varepsilon_i\|$.
- **Lean counterexample and amended theorems**:
  - Counterexample to the literal `+ \varepsilon_i` display on a nonlinear $C^2$ (in fact
    $C^\infty$) `transformerBlock` system over `EuclideanSpace ℝ (Fin 2)` with nontrivial Riccati
    feedback (`alqrRiccatiGain = I`):
    `Papers.arxiv_2604_19018.counterexample_tracking_bound_plus_sign`
    (`Papers/arxiv_2604_19018/TrackingBounds.lean`).
  - Repaired intermediate bound and verified main quadratic bound:
    `Papers.arxiv_2604_19018.norm_stateDeviation_le_sum_sub`,
    `Papers.arxiv_2604_19018.norm_stateDeviation_le_quadratic_bound`,
    `Papers.arxiv_2604_19018.norm_stateDeviation_le_trackingErrorBound`,
    `Papers.arxiv_2604_19018.norm_stateDeviation_oneIndexed_le_sum_sub`,
    `Papers.arxiv_2604_19018.norm_stateDeviation_oneIndexed_le_quadratic_bound`, and
    `Papers.arxiv_2604_19018.norm_stateDeviation_oneIndexed_le_of_contDiff_nhds`.

### 2. Summand Index and Nominal Alignment Hypothesis in Corollary 4.3 / Corollary A.3

- **Location**: Section 4.3, Corollary 4.3 (Eqs. (23a)–(23b), `arxiv_version.tex:338-347`) and
  Appendix A, Corollary A.3 (Eqs. (29a)–(29b), `arxiv_version.tex:988-1025`).
- **Observation**:
  1. As in Eq. (22a) / (28a), the intermediate display Eq. (23a) / (29a) writes
     $\|r_i(\delta z_i) + \varepsilon_i\|$ instead of $\|r_i(\delta z_i) - \varepsilon_i\|$ from
     line 1016 of the proof.
  2. In the second display Eq. (23b) / (29b) (`arxiv_version.tex:343, 993`), the summand for index
     $i \in \{1, \dots, k-1\}$ writes $\|\varepsilon_k\|$ (indexed by the outer layer $k$) instead
     of $\|\varepsilon_i\|$ (indexed by the summation variable $i$, as derived in the proof at
     `arxiv_version.tex:1020`).
  3. In the proof of Corollary A.3 (`arxiv_version.tex:1009-1011`), the identity
     $\epsilon_k = v_k^\top z_k - \beta_k^* = v_k^\top \delta z_k$ uses the LFS nominal-setpoint
     alignment condition $v_k^\top \bar{z}_k = \beta_k^*$ stated at line 1009; without this
     alignment condition, an additional offset term $|v_k^\top \bar{z}_k - \beta_k^*|$ appears.
- **Lean counterexample and amended theorems**:
  - Counterexamples to the literal `+ \varepsilon_i` sign, the outer-index $\|\varepsilon_k\|$
    summand, and omitting $v_k^\top \bar{z}_k = \beta_k^*$:
    `Papers.arxiv_2604_19018.counterexample_tracking_bound_plus_sign` and
    `Papers.arxiv_2604_19018.counterexample_feature_tracking_outer_index_and_nominal`
    (`Papers/arxiv_2604_19018/TrackingBounds.lean`).
  - Amended bounds (both under the LFS alignment condition $v_k^\top \bar{z}_k = \beta_k^*$ from
    line 1009 and in general):
    `Papers.arxiv_2604_19018.abs_featureTrackingError_le_sum_sub`,
    `Papers.arxiv_2604_19018.abs_featureTrackingError_le_quadratic_bound`,
    `Papers.arxiv_2604_19018.abs_featureTrackingError_le_of_contDiff_nhds`,
    `Papers.arxiv_2604_19018.abs_featureTrackingError_le_general`,
    `Papers.arxiv_2604_19018.abs_featureTrackingError_oneIndexed_le_sum_sub`,
    `Papers.arxiv_2604_19018.abs_featureTrackingError_oneIndexed_le_quadratic_bound`, and
    `Papers.arxiv_2604_19018.abs_featureTrackingError_oneIndexed_le_of_contDiff_nhds`.

## Source & Attribution

- **Title**: *Local Linearity of LLMs Enables Activation Steering via Model-Based Linear Optimal Control*
- **Author(s)**: Julian Skifstad, Xinyue Annie Yang, Glen Chou
- **Copyright**: Copyright © 2026 Julian Skifstad, Xinyue Annie Yang, Glen Chou (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2604.19018 (`arXiv:2604.19018v1`); arXiv cs.LG (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope and Mathematical Coverage

All mathematical definitions, equations, theorems, corollaries, and proofs across Sections 3–8 and
Appendix A of `arXiv:2604.19018v1` are formalized under standard Lean axioms (`0` external
megatheorems):

- **Section 3 (`Preliminaries and Problem Statement`, architectural dynamics and linearization) — `Papers.arxiv_2604_19018.TransformerDynamics`**:
  - Pre-norm decoder-only transformer block dynamics (`attnResidual`, `transformerBlock`),
    unsteered layer rollouts (`unsteeredRollout`, `oneIndexedRollout`), decoder-only models
    (`decoderLLM`, `transformerBlockDecoderLLM`, `oneIndexedDecoderLLM`), and causal final-token
    reduction (`lastTokenEmbedding`, `lastRowEmbedding`,
    `lastTokenEmbedding_unsteeredRollout_transformerBlock`).
  - Controlled layer step $\rho_k(z_k, u_k) = \phi_k(z_k) + u_k$ (`steeredStep`), open-loop and
    closed-loop steered rollouts (`controlledRollout`, `steeredRollout`, `steeredLLM`,
    `oneIndexedSteeredLLM`, `lastTokenEmbedding_steeredRollout`), first-order Fréchet Taylor
    expansion (`nonlinearTaylorApprox`), state and control Jacobians (`fderiv_steeredStep_fst`,
    `fderiv_steeredStep_snd`, `nonlinearTaylorApprox_steeredStep`), and the transformer block chain
    rule (`hasFDerivAt_transformerBlock`, `fderiv_transformerBlock`).
- **Section 3.1 (`Linear Quadratic Regulator (LQR)`) & Appendix D ($Q_T = q_T I$) — `Papers.arxiv_2604_19018.LtvLqrTracking`**:
  - Time-varying LTV dynamics (`ltvTrajectory`) and objective (`ltvLqrCost`), backward Riccati
    recursion (`ltvRiccatiMatrix`, `ltvGamma`, `ltvGain`) built on
    `PaperLib.Optimization.Control.Riccati.TimeVarying`, equivalence with the paper's factored
    Riccati update (`ltvRiccatiMatrix_eq_paper_riccati`), positive semidefiniteness and
    invertibility (`posSemidef_ltvRiccatiMatrix_of_range`, `posDef_ltvGamma`), completion of
    squares (`ltvLqrCost_eq_completion_of_squares`), global optimality and uniqueness
    (`ltvLqrCost_ltvOptimalControl_le`, `ltvLqrCost_eq_optimal_iff`,
    `ltvLqrCost_oneIndexed_ltvOptimalControl_le`).
  - LTV setpoint tracking objective (`ltvTrackingCost`), optimal affine tracking feedback
    controller $u_k^* = \bar{u}_k - K_k (z_k^* - \bar{z}_k)$ (`ltvTrackingControl`), global
    optimality and uniqueness (`ltvTrackingCost_ltvTrackingControl_le`,
    `ltvTrackingCost_eq_optimal_iff`, `ltvTrackingCost_oneIndexed_ltvTrackingControl_le`), and
    isotropic terminal penalty $Q_T = q_T I$ (`terminalScalarWeight`).
- **Sections 4.1–4.2 (`Linear Feature Setpoint` & `Activation-LQR`), Sections 6 & 8, and Appendix A Theorem A.1 — `Papers.arxiv_2604_19018.LinearFeatureSetpoint`**:
  - Contrastive dataset and rollout mean activations (`datasetMeanActivation`,
    `promptMeanActivation`), mean-difference feature vector $e_k = z_{k,+} - z_{k,-}$
    (`contrastiveVector`, `datasetContrastiveVector`, `promptContrastiveVector`), feature
    magnitude $\mu_k = \|e_k\|_2$ (`featureMagnitude`), and unit feature vector
    $v_k = e_k / \mu_k$ (`unitFeatureVector`, `norm_unitFeatureVector`,
    `inner_unitFeatureVector_self`).
  - Semantic feature strength $\beta_k = v_k^\top z_k$ (`featureStrength`), feature deviation
    $\alpha_k = \beta_k^* - v_k^\top z_k$ (`featureDeviation`), minimum perturbation
    $\alpha_k v_k$ (`minPerturbation`), and target activation $z_k' = z_k + \alpha_k v_k$
    (`targetActivation`, `featureStrength_targetActivation`).
  - **Theorem 4.1 / Theorem A.1**: orthogonal hyperplane decomposition
    (`norm_sq_eq_minPerturbation_add_orthog`), minimum-norm optimality
    (`norm_minPerturbation_le`, `isMinOn_norm_minPerturbation`), strict uniqueness
    (`norm_minPerturbation_lt_of_ne`, `eq_minPerturbation_iff`, `unique_min_norm_perturbation`),
    and the Euclidean $\mathbb{R}^d$ formulation (`min_pert_euclidean`).
  - Linear Feature Setpoint $\beta_k^* = \lambda \mu_k$ (`lfsSetpoint`, `lfsSetpointFromVec`),
    setpoint tracking deviation $\delta z_k = z_k - z_k' = -\alpha_k v_k$ (`lfsTrackingError`,
    `lfsTrackingError_eq_neg_minPerturbation`), linearized layer matrix (`linearizedLayerMatrix`),
    Riccati-synthesized gain and A-LQR feedback policies (`alqrRiccatiMatrix`, `alqrRiccatiGain`,
    `alqrControl`, `alqrControl_eq_smul`, `alqrMatrixControl`, `alqrRiccatiControl`,
    `alqrRiccatiRollout`, `alqrLtvTrackingCost_le`, `alqrLtvDeviationCost_le`,
    `alqrLtvDeviationCost_eq_optimal_iff`, `ltvOptimalControl_step_one_eq_alqrRiccatiControl`,
    `ltvOptimalControl_eq_alqrRiccatiControl_of_eq`), multi-concept parallel steering
    (`multiConceptAlqrControl`), and all-token `A-LQR+` steering (`alqrPlusControl`,
    `alqrPlusRollout`, `lastTokenEmbedding_alqrPlusRollout`).
- **Section 4.3 (`Theoretical Analysis of A-LQR`) and Appendix A Theorem A.2 & Corollary A.3 — `Papers.arxiv_2604_19018.TrackingBounds`**:
  - Nominal control residual $\varepsilon_k = \bar{z}_{k+1} - \phi_k(\bar{z}_k)$
    (`controlResidual`), Taylor remainder $r_k(\delta z) = \phi_k(\bar{z}_k + \delta z) -
    \phi_k(\bar{z}_k) - D\phi_k(\bar{z}_k)\delta z$ (`layerRemainder`) via
    `Convex.taylorRemainder` (`PaperLib.Analysis.Convex.HessianTaylor`), mean-value and
    $C^2$ neighborhood quadratic remainder bounds
    (`exists_quadratic_taylorRemainder_bound_of_contDiff`,
    `exists_nhds_quadratic_taylorRemainder_bound_of_contDiff`,
    `norm_taylorRemainder_le_of_fderiv_sub_le`), closed-loop operator $\hat{A}_k = A_k - K_k$
    (`closedLoopOperator`), transition operators $\hat{\Phi}_{k,j}$ (`closedLoopTransition`),
    closed-loop rollout (`closedLoopTrackingRollout`), state deviation (`stateDeviation`), exact
    one-step deviation recursion (`stateDeviation_succ_eq`), and unrolled deviation formulas
    (`stateDeviation_eq_unrolled`, `stateDeviation_oneIndexed_eq_unrolled`).
  - **Theorem 4.2 / Theorem A.2**: repaired intermediate norm bound
    (`norm_stateDeviation_le_sum_sub`, `norm_stateDeviation_oneIndexed_le_sum_sub`) and quadratic
    tracking error bounds (`trackingErrorBound`, `norm_stateDeviation_le_quadratic_bound`,
    `norm_stateDeviation_le_trackingErrorBound`, `norm_stateDeviation_le_of_mem_nhds`,
    `norm_stateDeviation_le_of_contDiff_nhds`, `norm_stateDeviation_oneIndexed_le_quadratic_bound`,
    `norm_stateDeviation_oneIndexed_le_of_contDiff_nhds`).
  - **Corollary 4.3 / Corollary A.3**: unrolled feature tracking error (`featureTrackingError`,
    `featureTransitionFunctional`, `featureTrackingError_eq_unrolled`), repaired intermediate and
    quadratic feature tracking error bounds (`abs_featureTrackingError_le_sum_sub`,
    `abs_featureTrackingError_le_quadratic_bound`, `abs_featureTrackingError_le_of_contDiff_nhds`,
    `abs_featureTrackingError_oneIndexed_le_sum_sub`,
    `abs_featureTrackingError_oneIndexed_le_quadratic_bound`,
    `abs_featureTrackingError_oneIndexed_le_of_contDiff_nhds`), general unaligned bound
    (`abs_featureTrackingError_le_general`), and Riccati-coupled `transformerBlock` discrepancy
    counterexamples (`counterexample_tracking_bound_plus_sign`,
    `counterexample_feature_tracking_outer_index_and_nominal`).
- **Section 5.1 (`Layer-Wise Jacobian Coupling`, Eqs. (24a)–(24b)) & Appendix E (`Dist-n`, Eq. (30)) — `Papers.arxiv_2604_19018.JacobianAlignment`**:
  - Nuclear-to-Frobenius product inequality (`nuclearNorm_transpose_mul_le_frobenius_mul`),
    orthonormal-factor Frobenius isometries (`frobenius_norm_isometry_mul_left`,
    `frobenius_norm_mul_orthogonal_right`), top-$m$ subspace coupling matrix
    (`subspaceCouplingMatrix`), factor-level and SVD-backed subspace similarity
    $\mathrm{sim}_m(W, X)$ (`subspaceSimilarityFromFactors`, `subspaceSimilarity` built on
    `Matrix.canonicalFullSVD`; the prose following Eq. (24b) writes $\mathrm{sim}_k(W, X)$ in
    place of $\mathrm{sim}_m(W, X)$ and the formalization consistently indexes by $m$), $[0, 1]$
    normalization (`subspaceSimilarity_mem_Icc`, `subspaceSimilarityFromFactors_fullSVD_mem_Icc`),
    symmetry (`subspaceSimilarity_symm`), self-similarity $\mathrm{sim}_m(W, W) = 1$
    (`subspaceSimilarity_self`, `subspaceSimilarityFromFactors_fullSVD_self`), orthogonal
    vanishing (`subspaceSimilarity_eq_zero_of_top_orthogonal`), spectral-gap / full-rank
    `IsFullSVD` invariance (`subspaceSimilarityFromFactors_eq_subspaceSimilarity_of_spectralGap`,
    `subspaceSimilarityFromFactors_fullSVD_eq_canonical`, `subspaceSimilarity_full_eq`), and
    `Dist-n` $n$-gram diversity score (`ngrams`, `distNGramScore`, `distNGramScore_mem_Icc`,
    `distNGramScore_eq_one_of_nodup`).
- **Section 5.2 (`Linearization Tracking Error`) & Figure 3 — `Papers.arxiv_2604_19018.LyapunovStability`**:
  - Positive-definite Lyapunov $P$-norm (`lyapunovNorm` via `Matrix.weightedNorm`), Cholesky
    whitening equivalence (`lyapunovEquiv`), induced operator norms (`lyapunovOpNorm` via
    `Matrix.singleMetricStretching`, `lyapunovClmNorm`), norm equivalence
    (`exists_norm_equiv_lyapunovNorm`), unit-sphere attainment (`exists_unit_lyapunovNorm_attaining`),
    closed-loop matrix $A_{\mathrm{cl}} = A_k - K_k$ (`alqrClosedLoopMatrix`), Stein series matrix
    (`steinLyapunovMatrix` via `Matrix.steinSeries`), strict $P$-norm contraction from Stein's
    equation (`lyapunovOpNorm_lt_one_of_steinLinearMap_eq`,
    `lyapunovOpNorm_steinSeries_lt_one_of_isSchurStable`), Lyapunov $P$-norm Theorem 4.2 and
    transition decay (`lyapunovTrackingErrorBound`,
    `lyapunovNorm_stateDeviation_le_trackingErrorBound`,
    `lyapunovNorm_stateDeviation_le_of_contDiff_nhds`,
    `lyapunovClmNorm_closedLoopTransition_le_pow`), empirical quadratic constants
    (`empiricalQuadraticConst`, `norm_layerRemainder_le_empiricalQuadraticConst`,
    `lyapunovEmpiricalQuadraticConst`, `lyapunovNorm_layerRemainder_le_empiricalConst`,
    `maxEmpiricalQuadraticConst`, `norm_layerRemainder_le_of_mem_maxEmpiricalConst`,
    `lyapunovNorm_layerRemainder_le_of_mem_maxEmpiricalConst`), and normalized Figure 3 tracking
    error bounds (`meanActivationLyapunovNorm`, `normalizedLyapunovTrackingError`,
    `normalizedLyapunovTrackingErrorBound`, `normalizedLyapunovTrackingError_le`,
    `lyapunovNorm_stateDeviation_le_of_maxEmpiricalConst`,
    `normalizedLyapunovTrackingError_le_of_maxEmpiricalConst`).
- **End-to-End Intended-Domain Verification — `Papers.arxiv_2604_19018.PipelineVerification`**:
  - Concrete coupled, non-diagonal, nonlinear 2-layer pre-norm `transformerBlock` model over
    `EuclideanSpace ℝ (Fin 2)` with non-axis-aligned contrastive datasets (`witnessPosData`,
    `witnessNegData`), coupled nonlinear block (`witnessBlock`), non-identity Lyapunov metric
    $P = \mathrm{diag}(1, 2)$ (`witnessP`, `witnessPosDefP`), modular verification theorems
    (`witness_lfs_min_perturbation`, `witness_block_nonlinear_and_riccati`,
    `witness_stein_lyapunov_tracking`, `witness_similarity_diversity_and_alqr_plus`), and unified
    pipeline theorem (`intended_domain_alqr_pipeline_verified`).

The empirical GPU evaluations on pretrained transformer weights (Gemma-2, Llama-3, Qwen-2.5) in
Sections 5–8 and Appendices B–G are experimental studies rather than formal theorems. See
`## Formalization Notes` for minor statement/proof display notes on Theorem 4.2 / A.2
and Corollary 4.3 / A.3.
