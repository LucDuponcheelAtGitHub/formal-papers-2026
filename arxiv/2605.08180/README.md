# Information Density as a Quantitative Measure for AI-enabled Virtual Sensing: Feasibility and Limits (`arXiv:2605.08180v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of the mathematical definitions, optimization problems, theorems, corollaries, information-theoretic error bounds, and neural-network / Adam formulations of Hrishikesh Dutta, Roberto Minerva, Reza Farahbakhsh, and Noel Crespi, *"Information Density as a Quantitative Measure for AI-enabled Virtual Sensing: Feasibility and Limits"* (`arXiv:2605.08180v1`).

## Formalization Notes

All references below are to the compiled LaTeX source `main_final_submission.tex` of `arXiv:2605.08180v1` (Hrishikesh Dutta, Roberto Minerva, Reza Farahbakhsh, and Noel Crespi, *"Information Density as a Quantitative Measure for AI-enabled Virtual Sensing: Feasibility and Limits"*).

### 1. Repeated Transpose in Sample Covariance Formula (Section 4, Equation (5), line 658)

- **Source location**: `arXiv:2605.08180v1`, Section 4, Equation (5) (line 658):
  $$C_m = \frac{1}{n_{\mathcal{D}_m} - 1} (\mathcal{D}_m - \mathbb{E}[\mathcal{D}_m])^T (\mathcal{D}_m - \mathbb{E}[\mathcal{D}_m])^T.$$
- **Note**: For an $n_{\mathcal{D}_m} \times d$ centered data matrix $\tilde{X} = \mathcal{D}_m - \mathbb{E}[\mathcal{D}_m]$, the matrix product $\tilde{X}^T \tilde{X}^T$ has inner dimensions $n_{\mathcal{D}_m}$ and $d$, which is undefined whenever $n_{\mathcal{D}_m} \neq d$. Even when $n_{\mathcal{D}_m} = d$, $\tilde{X}^T \tilde{X}^T = (\tilde{X}^2)^T$ is in general neither symmetric nor positive semidefinite, so it does not define a valid covariance matrix with real nonnegative eigenvalues.
- **Lean counterexample**: `Papers.arxiv_2605_08180.errata_eq5_transpose_mul_transpose_not_hermitian` in [`Papers/arxiv_2605_08180/EigenSpacePhase.lean`](Papers/arxiv_2605_08180/EigenSpacePhase.lean) constructs a column-centered $2 \times 2$ real matrix $X$ (`Matrix.centerCols X = X`) for which `¬ (Xᵀ * Xᵀ).IsHermitian`.
- **Amended formalization**: `sampleCovMatrix` in [`Papers/arxiv_2605_08180/EigenSpacePhase.lean`](Papers/arxiv_2605_08180/EigenSpacePhase.lean) uses the standard symmetric positive-semidefinite sample covariance matrix $\frac{1}{n - 1} \tilde{X}^T \tilde{X}$, proved Hermitian (`isHermitian_sampleCovMatrix`) and positive semidefinite (`posSemidef_sampleCovMatrix`).

### 2. Linear Independence vs. Collinearity in Proof of Theorem 1 (Section 4, lines 767–771)

- **Source location**: `arXiv:2605.08180v1`, Section 4, proof of Theorem 1 (lines 767–771):
  *"The optimal set $\mathcal{S}_{opt}^k$ minimizes $\frac{1}{|\tilde{\mathcal{S}}|-1}\sum \omega_{(m,n)}$ which maximizes linear independence in the selected set."*
- **Note**: By Equation (11) (line 758), $\omega_{(m,n)} = 0$ corresponds to parallel (collinear) principal eigenvectors $v_1^m = c v_1^n$ ($c > 0$), which are linearly *dependent* and represent maximum directional redundancy (used in Equation (7), line 672, to select sensors with the most representative variance patterns for intra-modality virtual sensing). Linear independence and complementary orthogonal directions correspond to $\omega_{(m,n)} = \pi/2$ (Equation (12), line 763), which *maximizes* rather than minimizes the pairwise angle.
- **Lean counterexample**: `Papers.arxiv_2605_08180.errata_thm1_min_angle_collinear_not_linearIndependent` in [`Papers/arxiv_2605_08180/EigenSpacePhase.lean`](Papers/arxiv_2605_08180/EigenSpacePhase.lean) exhibits unit vectors $u, v \in \mathbb{R}^2$ attaining the minimum angle $\omega(u, v) = 0$ that satisfy `¬ LinearIndependent ℝ ![u, v]`, alongside orthogonal unit vectors $u, w \in \mathbb{R}^2$ with $\omega(u, w) = \pi/2$ satisfying `LinearIndependent ℝ ![u, w]`.
- **Amended formalization**: `IsMinAvgAngleSet` in [`Papers/arxiv_2605_08180/EigenSpacePhase.lean`](Papers/arxiv_2605_08180/EigenSpacePhase.lean) formalizes the minimum-average-angle selection objective of Equation (7) as selecting maximally aligned principal variance directions (`imvs_dominant_variance_capture`).

### 3. Array Slice Index Direction in Mutual Information Top-$k$ Selection (Section 4, Equation (17), line 808)

- **Source location**: `arXiv:2605.08180v1`, Section 4, Equation (17) (line 808):
  $$\mathcal{S}_{\text{opt}}^k = \mathrm{argsort}\!\left(\frac{1}{|\tilde{\mathcal{S}}|-1} \sum_{n \in \tilde{\mathcal{S}}, n \neq m} \gamma_{(m,n)}\right)_{[k:]}.$$
- **Note**: Under standard zero-indexed ascending `argsort` (matching `[:k]` in Equation (7), line 677), the slice `[k:]` drops the smallest $k$ indices and retains $|\tilde{\mathcal{S}}| - k$ indices rather than $k$ indices (selecting the top $k$ largest scores requires `[-k:]` for $1 \le k \le |\tilde{\mathcal{S}}|$, or `[:k]` under descending sort).
- **Lean counterexample**: `Papers.arxiv_2605_08180.errata_eq17_tail_slice_card_ne` in [`Papers/arxiv_2605_08180/MutualInfoDensity.lean`](Papers/arxiv_2605_08180/MutualInfoDensity.lean) proves for $N = 3$ sensors with strictly ascending scores `score = ![10, 20, 30]` (`StrictMono score`) and $k = 1$ that the tail slice `{i : Fin 3 | 1 ≤ i.1}` has cardinality $2 \neq 1$, whereas `{2}` is the unique cardinality-$1$ subset maximizing average mutual information.
- **Amended formalization**: `IsMaxAvgMISet` in [`Papers/arxiv_2605_08180/MutualInfoDensity.lean`](Papers/arxiv_2605_08180/MutualInfoDensity.lean) specifies a $k$-element subset maximizing total average pairwise mutual information (`exists_isMaxAvgMISet`, `exists_isMaxAvgMISet_of_variables`).

### 4. Sign Range of Cosine Similarity Score Under Eigenvector Sign Ambiguity (Section 6.3, Equation (23), line 1351)

- **Source location**: `arXiv:2605.08180v1`, Section 6.3 (*Cross-modality Inference*), Equation (23) (line 1351):
  $$\tau_{m,n} = \cos(\omega_{m,n}); \quad 0 \le \tau_{m,n} \le 1.$$
- **Note**: Principal eigenvectors of a covariance matrix are determined only up to sign ($\pm v_1$, `eq_or_eq_neg_principalEigVec_of_rayleighQuotient_eq`), so the unoriented angle $\omega_{m,n} \in [0, \pi]$ can lie in $(\pi/2, \pi]$ and $\cos(\omega_{m,n}) \in [-1, 1]$ can be negative. In particular, Table V (lines 1267–1270) reports angles $119.81^\circ, 108.22^\circ, 102.60^\circ, 102.71^\circ$ (whose cosines are negative) while listing positive similarity scores $0.496205, 0.311757, 0.217257, 0.219130$.
- **Lean counterexample**: `Papers.arxiv_2605_08180.errata_eq23_cos_angle_neg_of_anti_aligned` in [`Papers/arxiv_2605_08180/EigenSpacePhase.lean`](Papers/arxiv_2605_08180/EigenSpacePhase.lean) constructs anti-aligned unit vectors $u, v = -u \in \mathbb{R}^2$ for which $\cos(\omega(u, v)) = -1 < 0$.
- **Amended formalization**: `projectiveCosSim` in [`Papers/arxiv_2605_08180/EigenSpacePhase.lean`](Papers/arxiv_2605_08180/EigenSpacePhase.lean) defines $\tau_{m,n} = |\cos(\omega_{m,n})| \in [0, 1]$, proved invariant under eigenvector sign flips (`projectiveCosSim_neg_left`, `projectiveCosSim_neg_right`, `projectiveCosSim_mem_Icc`).

## Source & Attribution

- **Title**: *Information Density as a Quantitative Measure for AI-enabled Virtual Sensing: Feasibility and Limits*
- **Author(s)**: Hrishikesh Dutta, Roberto Minerva, Reza Farahbakhsh, Noel Crespi
- **Copyright**: Copyright © 2026 Hrishikesh Dutta, Roberto Minerva, Reza Farahbakhsh, Noel Crespi (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2605.08180 (`arXiv:2605.08180v1`); DOI: https://doi.org/10.1109/TSUSC.2026.3688833; arXiv cs.IT (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Formalized scope**: All formal mathematical definitions, optimization formulations, theorems, corollaries, assumptions, operational variance-capture and information-theoretic error bounds, multilayer perceptron architectures, batch MSE training objectives, Adam optimizer updates, and regression evaluation metrics in `main_final_submission.tex` (`arXiv:2605.08180v1`). Empirical benchmark runs on Madrid's open urban traffic and air-quality datasets in Section 6 are experimental evaluations rather than formal theorems, while their mathematical models, architectures, loss/optimizer equations, performance metrics, and theoretical limits are formalized and instantiated on non-degenerate witnesses.

## Module Architecture

- [`Papers/arxiv_2605_08180.lean`](Papers/arxiv_2605_08180/): Root umbrella module re-exporting all four formalization modules.
- [`Papers/arxiv_2605_08180/ProblemFormulation.lean`](Papers/arxiv_2605_08180/ProblemFormulation.lean) (Section 3, Equations (1)–(3), Fig. 1):
  - Planar polar coordinates `PolarCoord`, Euclidean embedding `polarToEuclidean`, and physical multi-modal sensor deployments `SensorNetwork`.
  - Network-coupled information inference functions `SpatialInference` (`localSensors`, `channelAt`), accuracy `IsAccurateInference`, spatial $\epsilon$-consistency `IsSpatiallyConsistent`, sufficiency `IsInformationSufficient`, and minimum-sensor cardinality optimization `IsOptimalSensorSubset`.
  - Existence (`exists_isOptimalSensorSubset_of_isInformationSufficient`), single-sensor virtualization (`isOptimalSensorSubset_card_eq_one_of_singleton`), threshold monotonicity (`card_isOptimalSensorSubset_anti_eps`), and a concrete 3-sensor planar redundancy-reduction witness (`exists_planar_three_sensor_reduction_witness`).
- [`Papers/arxiv_2605_08180/EigenSpacePhase.lean`](Papers/arxiv_2605_08180/EigenSpacePhase.lean) (Section 4 Equations (4)–(14), Theorem 1, Corollary 1, Assumptions 1–4; Section 6.3 Equation (23), Table V):
  - Unbiased sample covariance matrix `sampleCovMatrix`, symmetry (`isHermitian_sampleCovMatrix`), positive semidefiniteness (`posSemidef_sampleCovMatrix`), and sorted orthogonal eigendecomposition (`exists_sortedEigenDecomp_sampleCovMatrix`).
  - Rayleigh quotient `rayleighQuotient`, leading eigenvector `principalEigVec`, Rayleigh–Ritz bounds (`rayleighQuotient_le_top_eigenvalue`, `min_eigenvalue_le_rayleighQuotient`), and spectral-gap uniqueness up to sign (`eq_or_eq_neg_principalEigVec_of_rayleighQuotient_eq`, formalizing Assumption 3).
  - Unoriented principal eigenvector angle `principalAngle`, sign-invariant projective cosine similarity `projectiveCosSim`, alignment and orthogonality characterizations (`principalAngle_eq_zero_iff`, `principalAngle_eq_pi_div_two_iff`, `projectiveCosSim_eq_one_iff`), Theorem 1 spectral variance-alignment sandwich (`rayleighQuotient_between_cos_sq`), and rank-one projector Frobenius distance (`frobInner_rankOneProj_sub`).
  - Sensor-ensemble phase matrix and average principal angle ranking (`principalAngleMatrix`, `eigSpacePhaseMatrix`, `avgPrincipalAngle`, `IsMinAvgAngleSet`, `exists_isMinAvgAngleSet`, `exists_isMinAvgAngleSet_of_eigSpace`, `exists_three_sensor_cov_min_avg_angle_witness`) and Corollary 1 inverse proportionality (`eigenInfoDensity`, `eigenInfoDensity_strictAntiOn`).
- [`Papers/arxiv_2605_08180/MutualInfoDensity.lean`](Papers/arxiv_2605_08180/MutualInfoDensity.lean) (Section 4 Equations (15)–(20), Theorem 2, Corollary 2, Table I):
  - Discrete joint probability mass tables `IsJointPMF`, marginals `marginalFst`/`marginalSnd`, discrete mutual information `discreteJointMI`, and exact bridge `discreteJointMI_eq_toReal_mutualInfo` to Mathlib/TauCeti `InformationTheory.mutualInfo`.
  - Theorem 2 non-negativity and statistical independence characterizations (`discreteJointMI_nonneg`, `discreteJointMI_eq_zero_iff`, `sensorMutualInfo`, `sensorMutualInfo_eq_zero_iff_indepFun`).
  - Table I non-linear coupling separation witness (`exists_nonlinear_dependence_zero_cov_pos_mi`): $Y = X^2$ on uniform $X \in \{-1, 0, 1\}$ has zero covariance and zero Pearson correlation yet strictly positive mutual information.
  - Sensor-ensemble mutual-information matrix and top-$k$ selection (`sensorMutualInfoMatrix`, `avgMutualInfo`, `IsMaxAvgMISet`, `exists_isMaxAvgMISet`, `exists_isMaxAvgMISet_of_variables`) and Corollary 2 direct proportionality (`miInfoDensity`, `miInfoDensity_strictMono`).
- [`Papers/arxiv_2605_08180/VirtualSensing.lean`](Papers/arxiv_2605_08180/VirtualSensing.lean) (Sections 5 & 6, Equations (21)–(22), Tables II–VI, Figs. 2–8):
  - ReLU multilayer perceptron specifications `reluMLPSpec`, the 7-hidden-layer ImVS architecture `imvsMLPSpec` ($|\mathcal{S}_{\mathrm{opt}}| \times 32 \times 64 \times 128 \times 256 \times 512 \times 256 \times 64 \times (|\tilde{\mathcal{S}}| - |\mathcal{S}_{\mathrm{opt}}|)$), and the 8-hidden-layer CmI architecture `cmiMLPSpec` ($|\mathcal{M}_{\mathrm{poll}}| \times 20 \times 50 \times 100 \times 300 \times 300 \times 100 \times 50 \times 20 \times 1$).
  - Batch SSE/MSE loss (`batchSSE`, `batchMSE`, `mlpTotalSSE`), baseline hyperparameters `paperAdamParams` ($\alpha = 0.001$), and Adam optimization rollout `adamTrainRollout` with exact moment and parameter update identities.
  - Evaluation metrics `sensorMAE`, `sensorNMAE`, `sensorR2`, `meanNetworkNMAE`, and the quadratic MSE-to-MAE bound `sensorMAE_sq_le_batchMSE`.
  - Section 5 operational guarantees: dominant-eigenvector variance capture `imvs_dominant_variance_capture`, Data Processing upper bound `cmi_data_processing_bound`, Fano error lower bounds `cmi_fano_error_lower_bound` and `cmi_fano_div_log_card_sub_one_le_error`, zero-MI impossibility `cmi_zero_mi_error_pos`, and unified end-to-end witnesses (`exists_end_to_end_virtual_sensing_witness`, `exists_unified_virtual_sensing_pipeline_witness`).

## Source-to-Lean Correspondence

| Paper Location (`arXiv:2605.08180v1`) | Informal Content | Lean Declaration(s) | Module |
|:--- |:--- |:--- |:--- |
| §3 (lines 527–572) | Polar environment $\mathcal{E}$, sensor deployment $\mathcal{S}$, modalities $\mathcal{M}$ | `PolarCoord`, `polarToEuclidean`, `SensorNetwork` | `ProblemFormulation` |
| §3, Eqn. (1) | Information inference function $I_k(\phi) = f_k(\mathcal{S}', \mathcal{D}')$ | `SpatialInference`, `SpatialInference.localSensors`, `SpatialInference.channelAt` | `ProblemFormulation` |
| §3, Eqns. (2)–(3) | Minimum-sensor accuracy & $\epsilon$-consistency optimization | `IsAccurateInference`, `IsSpatiallyConsistent`, `IsInformationSufficient`, `IsOptimalSensorSubset`, `exists_isOptimalSensorSubset_of_isInformationSufficient`, `sum_card_activeModalitiesAt_minimal` | `ProblemFormulation` |
| §3, Fig. 1 | Error-budget vs. physical sensor count trade-off | `card_isOptimalSensorSubset_anti_eps`, `exists_planar_three_sensor_reduction_witness` | `ProblemFormulation` |
| §4, Eqns. (4) & (8) | Principal eigenvector Rayleigh quotient maximization | `rayleighQuotient`, `principalEigVec`, `rayleighQuotient_le_top_eigenvalue`, `rayleighQuotient_principalEigVec` | `EigenSpacePhase` |
| §4, Eqn. (5) | Sample covariance matrix $C_m$ | `sampleCovMatrix`, `isHermitian_sampleCovMatrix`, `posSemidef_sampleCovMatrix` | `EigenSpacePhase` |
| §4, Eqns. (6) & (9)–(12) | Principal eigenvector angle $\omega_{(m,n)}$, alignment & orthogonality | `principalAngle`, `cos_principalAngle_eq`, `abs_cos_principalAngle_le_one`, `principalAngle_eq_zero_iff`, `principalAngle_eq_pi_div_two_iff` | `EigenSpacePhase` |
| §4, Eqns. (7) & (13) | Average-angle sensor ranking $\mathcal{S}_{\mathrm{opt}}^k$ | `principalAngleMatrix`, `eigSpacePhaseMatrix`, `avgPrincipalAngle`, `IsMinAvgAngleSet`, `exists_isMinAvgAngleSet_of_eigSpace`, `exists_three_sensor_cov_min_avg_angle_witness` | `EigenSpacePhase` |
| §4, Theorem 1 & Assumptions 1–4 | Spectral-gap uniqueness & dominant variance alignment | `eq_or_eq_neg_principalEigVec_of_rayleighQuotient_eq`, `rayleighQuotient_between_cos_sq`, `frobInner_rankOneProj_sub` | `EigenSpacePhase` |
| §4, Corollary 1, Eqn. (14) | $ID_{\mathrm{angle}} \propto 1 / \bar{\omega}$ | `eigenInfoDensity`, `eigenInfoDensity_strictAntiOn`, `eigenInfoDensity_pos` | `EigenSpacePhase` |
| §4, Eqns. (15)–(16) | Discrete & random-variable mutual information $I(X_m; X_n)$ | `discreteJointMI`, `discreteJointMI_eq_toReal_mutualInfo`, `sensorMutualInfo`, `sensorMutualInfoMatrix` | `MutualInfoDensity` |
| §4, Eqn. (17) | Top-$k$ mutual-information sensor selection | `avgMutualInfo`, `IsMaxAvgMISet`, `exists_isMaxAvgMISet`, `exists_isMaxAvgMISet_of_variables` | `MutualInfoDensity` |
| §4, Theorem 2 & Eqns. (18)–(19) | Non-negativity & statistical independence characterization | `discreteJointMI_nonneg`, `discreteJointMI_eq_zero_iff`, `sensorMutualInfo_eq_zero_iff_indepFun` | `MutualInfoDensity` |
| §4, Corollary 2, Eqn. (20) | $ID_{\mathrm{MI}} \propto \bar{\gamma}$ | `miInfoDensity`, `miInfoDensity_strictMono`, `miInfoDensity_eq_zero_iff` | `MutualInfoDensity` |
| §4, Table I | Linear vs. non-linear dependence capture | `exists_nonlinear_dependence_zero_cov_pos_mi` | `MutualInfoDensity` |
| §5 | ImVS variance capture & CmI mutual-information / Fano error limits | `imvs_dominant_variance_capture`, `cmi_data_processing_bound`, `cmi_fano_error_lower_bound`, `cmi_zero_mi_error_pos` | `VirtualSensing` |
| §5, Table II | ReLU MLP activation, MSE loss, $\alpha = 0.001$ | `reluMLPSpec`, `paperAdamParams`, `paperAdamParams_isAdmissible` | `VirtualSensing` |
| §6.2, Tables III–IV, Figs. 2–4 & 6–7 | 7-hidden-layer ImVS MLP & MAE/NMAE/$R^2$ metrics | `imvsMLPSpec`, `sensorMAE`, `sensorNMAE`, `sensorR2`, `sensorMAE_sq_le_batchMSE` | `VirtualSensing` |
| §6.2, Eqn. (21) | Batch MSE training loss $\mathcal{L}(s_m; \theta_k)$ | `batchSSE`, `batchMSE`, `mlpChannelSSE`, `mlpTotalSSE` | `VirtualSensing` |
| §6.2, Eqn. (22) | Adam moment & parameter update equations | `adamTrainRollout`, `adamTrainRollout_succ_firstMoment`, `adamTrainRollout_succ_secondMoment`, `adamTrainRollout_succ_params` | `VirtualSensing` |
| §6.3, Eqn. (23), Table V, Figs. 5 & 8 | 8-hidden-layer CmI MLP & projective cosine similarity | `cmiMLPSpec`, `projectiveCosSim`, `projectiveCosSim_mem_Icc`, `projectiveCosSim_eq_one_iff` | `VirtualSensing`, `EigenSpacePhase` |
| §6.4, Table VI | End-to-end Information Density pipeline vs. baselines | `exists_end_to_end_virtual_sensing_witness`, `exists_unified_virtual_sensing_pipeline_witness` | `VirtualSensing` |

## Verification

```bash
lake build
lake exe runLinter --no-build
lake exe module-system 'Papers.arxiv_2605_08180'
lake exe axioms --module 'Papers.arxiv_2605_08180'
```
