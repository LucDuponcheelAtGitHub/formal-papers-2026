# Annotation-Free Indoor Radio Mapping via Physics-Informed Trajectory Inference

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of `arXiv:2605.11037v1` under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Annotation-Free Indoor Radio Mapping via Physics-Informed Trajectory Inference*
- **Author(s)**: Zheng Xing, Mengru Wu, Yi Zhang, Guanghui Zhang, Jun Gao, Weibing Zhao, Xuhui Zhang, Jinke Ren, Shuguang Cui
- **Copyright**: Copyright © 2026 Zheng Xing, Mengru Wu, Yi Zhang, Guanghui Zhang, Jun Gao, Weibing Zhao, Xuhui Zhang, Jinke Ren, Shuguang Cui (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2605.11037 (`arXiv:2605.11037v1`); arXiv cs.IT (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Mathematical Overview

This formalization covers all mathematical models, definitions, equations, analytical properties,
and Proposition 1 of `arXiv:2605.11037v1` inside `namespace Papers.arxiv_2605_11037` under
standard Lean axioms:

1. **Core Model Parameters and Shared Helpers (`Papers/arxiv-2605.11037/Defs.lean`)**:
   - Propagation parameter vector $\bm{\Theta}_{\mathrm{p}}$ (`PropagationParams`), entrywise
     complex modulus matrix `absMatrix`, step displacement `stepDisplacement`, and the local affine
     PADP surrogate observation and variance (`padpSurrogateObservation`, `padpSurrogateVariance`,
     `padpSurrogateVariance_pos`).

2. **MIMO-OFDM Propagation & Floor-Plan-Constrained Markov Mobility (Section II,
   `Papers/arxiv-2605.11037/SystemModel.lean`)**:
   - General array steering vector $\mathbf{a}_q(\boldsymbol{\vartheta}) \in \mathbb{C}^{N_{\mathrm{ant}}}$
     (Equation (1), `steeringVector`), its unit-modulus and Lipschitz continuity properties, planar
     2D rotation (`rotationLinearMap2D`), wrapped absolute azimuth (`absoluteAzimuthAngle`), the
     2D azimuth direction $\mathbf{u}(\theta) = [\cos\theta, \sin\theta]^{\mathrm{T}}$
     (`azimuthDirection`), and the Uniform Linear Array (ULA) reduction theorems
     (`steeringVector_eq_ulaSteeringVector`, `steeringVector_rotated_eq_ulaSteeringVector`).
   - Multipath MIMO-OFDM subcarrier channel vector $\mathbf{h}_{t,q}^{(m)}$ (Equation (2),
     `subcarrierChannel`) and stacked CSI matrix $\mathbf{H}_{t,q} \in \mathbb{C}^{N_{\mathrm{ant}} \times N_{\mathrm{sub}}}$
     (`channelMatrix`).
   - Floor-plan- and speed-constrained walkable graph edge set $\mathcal{E}$ (`IsFeasibleEdge`) using
     Euclidean displacement $\lVert \mathbf{p}_i - \mathbf{p}_j \rVert_2 \le D_{\mathrm{m}}$ and
     convex line-segment containment $\operatorname{seg}(\mathbf{p}_i, \mathbf{p}_j) \subseteq \mathcal{R}$,
     together with the truncated Gaussian Markov transition matrix $P_{ij}$ (Equation (3),
     `transitionProb`) and its row-stochasticity theorem $\sum_{j=1}^N P_{ij} = 1$
     (`sum_transitionProb_eq_one`).

3. **Power-Angle-Delay Profile (PADP) Metric & Stability (Section III-A,
   `Papers/arxiv-2605.11037/SpatialContinuity.lean`)**:
   - Bridges to Mathlib's matrix Frobenius norm (`Matrix.Norms.Frobenius`,
     `frobenius_norm_eq_sqrt_sum`) and `PaperLib`'s 1D unitary DFT matrix
     (`Matrix.unitaryDFT1D`, `frobenius_norm_mul_unitaryDFT1D_conjTranspose`), the angular dictionary
     $\mathbf{A}_q$ (`angularDictionary`), and the stabilized power-normalized CSI matrix
     $\bar{\mathbf{H}}_{t,q} = \mathbf{H}_{t,q} / (\lVert \mathbf{H}_{t,q} \rVert_{\mathrm{F}} + \epsilon_{\mathrm{H}})$
     (`normalizedCSI`) with its global Lipschitz bound `norm_normalizedCSI_sub_le`.
   - The PADP feature matrix $\mathbf{P}_{t,q} = \lvert \mathbf{A}_q^{\mathrm{H}} \bar{\mathbf{H}}_{t,q} \mathbf{F}^{\mathrm{H}} \rvert$
     (Equation (4), `padpFeature`), the normalized PADP feature distance $g_{i,j,q} = D(\mathbf{H}_{i,q}, \mathbf{H}_{j,q})$
     (Equation (5), `padpDistance`), invariance under asynchronous global phase offsets
     (`padpFeature_smul_unit_phase`, `padpDistance_smul_unit_phase`), Lipschitz bounds
     (`padpDistance_le_lipschitz`, `padpDistance_unitaryDFT1D_le_lipschitz`), and additive-noise
     stability (`abs_padpDistance_add_noise_sub_le`).

4. **Proposition 1: Local PADP Continuity (Section III-A,
   `Papers/arxiv-2605.11037/LocalContinuity.lean`)**:
   - Multipath Equation (2) channel Lipschitz steps (`norm_noiselessSubcarrierChannel_sub_le`,
     `frobenius_norm_noiselessChannelMatrix_sub_le`, `dominantChannelMap`).
   - **Proposition 1 (Local PADP Continuity)**: oracle-free Equation (2) formulation
     (`local_padp_continuity`), general locally Lipschitz formulation
     (`local_padp_continuity_unconditional`), and non-degenerate positive lower-slope formulation
     (`local_padp_continuity_nondegenerate`) via the vector mean-value theorem.
   - Expected affine surrogate observation (`integral_padpSurrogateObservation`) and an explicit
     positive-slope non-vacuity check on an Equation (2) MIMO-OFDM channel
     (`intended_domain_local_padp_continuity_pos_c1_nonvacuous`).

5. **CSI Power/Direction Likelihoods & Spatially Regularized Bayesian Objective (Sections III-B &
   III-C, `Papers/arxiv-2605.11037/BayesianFormulation.lean`)**:
   - Effective received signal strength $r_{t,q} = 10 \log_{10}(\lVert \mathbf{H}_{t,q} \rVert_{\mathrm{F}}^2 + \epsilon_{\mathrm{H}})$
     (Equation (6), `effectiveRSS`) and log-distance path-loss Gaussian log-likelihood (Equation (7),
     `rssPathLossMean`, `rssLogLikelihood`, bridged to `ProbabilityTheory.gaussianPDFReal`).
   - Sample spatial covariance matrix $\mathbf{V}_{t,q} = \frac{1}{N_{\mathrm{sub}}} \mathbf{H}_{t,q} \mathbf{H}_{t,q}^{\mathrm{H}}$
     (`sampleSpatialCovariance`) with Hermitian symmetry (`sampleSpatialCovariance_isHermitian`) and
     positive-semidefiniteness (`sampleSpatialCovariance_posSemidef`), spectral MUSIC noise subspace
     `musicNoiseSubspace` with noiseless rank-1 exact orthogonality
     (`musicDenominator_noiseSubspace_noiseless_rankOne_eq_zero`), the `WithTop ℝ` MUSIC
     pseudo-spectrum (`musicDenominator`, `musicSpectrum`), the finite-grid `arg max` estimator
     (Equation (8), `musicAngleEstimate`, `musicDenominator_musicAngleEstimate_le`), and exact
     noiseless rank-1 peak recovery (`musicSpectrum_musicAngleEstimate_noiseless_rankOne_eq_top`,
     `musicAngleEstimate_noiseless_ula_nonvacuous`).
   - Angle wrapping operator $\operatorname{wrap}(\cdot) \in (-\pi, \pi]$ via `Real.Angle.toReal`
     (`wrapAngle`), geometric bearing $\phi(\mathbf{x}_t, \mathbf{o}_q)$ (`geometricBearing`), and
     wrapped Gaussian angular log-likelihood (Equation (9), `angleLogKernel`, `angleLogLikelihood`,
     bridged to `ProbabilityTheory.gaussianPDFReal`).
   - Unary emission score $\ell_t(\mathbf{x}_t)$ (Equation (10), `emissionScore`), PADP pairwise
     continuity energy $\psi_{t,q}(\mathbf{x}_{t-1}, \mathbf{x}_t)$ (Equation (11),
     `padpPairwiseEnergy`), spatially regularized Bayesian objective
     $\mathcal{J}(\mathcal{X}_T, \bm{\Theta}_{\mathrm{p}})$ (Equation (12), `regularizedObjective`),
     unregularized initialization at $\eta = 0$ (Equation (13), `unregularizedObjective`), and their
     `WithBot ℝ` feasibility-guarded counterparts (`regularizedObjectiveWithBot`,
     `unregularizedObjectiveWithBot`).

6. **Alternating Parameter Estimation Updates (Section III-D.2,
   `Papers/arxiv-2605.11037/ParameterEstimation.lean`)**:
   - Path-loss OLS design matrix $\mathbf{B}_q$ (`rssDesignMatrix`) and estimator
     (`pathLossOlsEstimate`), bridged to `PaperLib`'s `ProbabilityTheory.multipleOlsEstimate`
     and Cramer's rule (`pathLossOlsEstimate_eq_cramer`), with Gram-determinant invertibility and
     positive-definiteness (`rssGramDet_pos_iff`, `posDef_gramMatrix_rssDesignMatrix`) and unique
     global least-squares optimality (`isMinOn_rssResidualSumSq_iff_eq_pathLossOlsEstimate`).
   - RSS variance update (Equation (14), `rssVarianceUpdate`) and angular noise variance update
     (Equation (15), `angleVarianceUpdate`), with global Gaussian MLE optimality
     (`rssVarianceUpdate_maximizes_logLikelihood`, `angleVarianceUpdate_maximizes_logLikelihood`)
     and the $\pi^2$ angular variance bound (`angleVarianceUpdate_le_pi_sq`).
   - Ridge-regularized PADP continuity slope update (Equation (16), `gamma1Update`) with its
     unique global ridge-optimality characterization (`isMinOn_gamma1RidgeObjective_iff`), and the
     clipped PADP variance coefficient update (Equation (17), `gamma2Update`, `gamma2Update_pos`).

7. **Viterbi Decoding, Kernel Radio Map Construction & Evaluation Metrics (Sections III-D.3, III-E
   & IV-B, `Papers/arxiv-2605.11037/TrajectoryInference.lean`)**:
   - Candidate-pruned `WithBot ℝ` Viterbi dynamic-programming recursion $\Omega_t(x)$
     (Equation (18), `viterbiValueWithBot`), equivalence with `regularizedObjectiveWithBot`
     (`prefixTrajectoryScoreWithBot_eq_regularizedObjectiveWithBot`), Bellman upper-bound and
     backtracking achievability theorems (`prefixTrajectoryScoreWithBot_le_viterbiValueWithBot`,
     `exists_trajectory_eq_viterbiValueWithBot`), and specialization to the nonempty-predecessor
     real-valued recursion (`viterbiValue`, `viterbiValueWithBot_eq_coe_viterbiValue`).
   - Gaussian kernel weight $\omega_t(\mathbf{p})$ (`spatialKernelWeight`), Nadaraya-Watson kernel
     radio maps (`estimatedRSSMap`, `estimatedPADPMap`, `estimatedChannelMap`) bridged to
     `PaperLib`'s `ProbabilityTheory.nadarayaWatsonEstimator`, and the predicted beam-codebook
     gain map $\hat{e}_{q,b}(\mathbf{p})$ (Equation (19), `predictedBeamGain`) with codebook
     optimality (`bestBeamIndex`, `predictedBeamGain_le_bestBeamIndex`).
   - Evaluation metrics from Section IV-B: average localization error $E_{\mathrm{loc}}$
     (`localizationError`), relative beam estimation error $E_{\mathrm{Beam}}$
     (`relativeBeamError`), channel reconstruction error $E_{\mathrm{RMSE}}$
     (`channelReconstructionError`), and PADP-domain channel-distance deviation $E_{\mathrm{CD}}$
     (`padpChannelDistanceDeviation`), plus the Lipschitz comparison
     `padpChannelDistanceDeviation_le_channelReconstructionError`.
   - The empirical benchmark numbers on the *dichasus-cf0x* industrial dataset reported in Table I
     and Figures 1–3 of Section IV are experimental evaluations; the mathematical definitions and
     properties of all four evaluation metrics are formalized in `TrajectoryInference.lean`.

## Section-to-Module Mapping

| Paper Section | Content | Lean Module |
|:--- |:--- |:--- |
| Shared Parameters & Surrogate (`main.tex:417, 544-549, 644`) | Propagation parameters $\bm{\Theta}_{\mathrm{p}}$, `absMatrix`, `stepDisplacement`, affine PADP surrogate | `Papers/arxiv-2605.11037/Defs.lean` |
| Section II-A (`main.tex:296-332`) | General steering vector (Eq. 1), planar rotation, azimuth & ULA steering vectors, multipath MIMO-OFDM subcarrier channel & stacked CSI matrix (Eq. 2) | `Papers/arxiv-2605.11037/SystemModel.lean` |
| Section II-B (`main.tex:333-368`) | Walkable spatial graph edges $\mathcal{E}$, truncated Gaussian Markov transition probabilities $P_{ij}$ (Eq. 3), row-stochasticity | `Papers/arxiv-2605.11037/SystemModel.lean` |
| Section III-A (`main.tex:371-397`) | Angular dictionary $\mathbf{A}_q$, unitary DFT matrix $\mathbf{F}$, Frobenius-normalized CSI $\bar{\mathbf{H}}_{t,q}$, PADP feature (Eq. 4), PADP distance (Eq. 5), phase invariance & noise stability | `Papers/arxiv-2605.11037/SpatialContinuity.lean` |
| Section III-A (`main.tex:398-418`) | Multipath channel Lipschitz steps, Proposition 1 (Local PADP Continuity), pairwise surrogate expectation & positive-slope non-vacuity | `Papers/arxiv-2605.11037/LocalContinuity.lean` |
| Section III-B (`main.tex:420-494`) | Effective RSS (Eq. 6), log-distance path-loss model (Eq. 7), sample spatial covariance & spectral MUSIC spectrum (Eq. 8), angle wrapping & angular likelihood (Eq. 9) | `Papers/arxiv-2605.11037/BayesianFormulation.lean` |
| Section III-C & Eq. 13 (`main.tex:496-599`) | Local emission log-likelihood (Eq. 10), PADP pairwise energy (Eq. 11), spatially regularized Bayesian objective (Eq. 12), unregularized initialization (Eq. 13) | `Papers/arxiv-2605.11037/BayesianFormulation.lean` |
| Section III-D.2 (`main.tex:601-686`) | Path-loss OLS & Gram invertibility, RSS variance MLE (Eq. 14), angular variance MLE (Eq. 15), PADP parameter updates (Eqs. 16–17) | `Papers/arxiv-2605.11037/ParameterEstimation.lean` |
| Section III-D.3 (`main.tex:687-709`) | Candidate-pruned `WithBot ℝ` & real Viterbi recursion, objective equivalence, Bellman upper bound & backtracking achievability (Eq. 18) | `Papers/arxiv-2605.11037/TrajectoryInference.lean` |
| Section III-E (`main.tex:710-729`) | Gaussian kernel radio map estimators (RSS, PADP, channel) & predicted beam-gain map with codebook argmax (Eq. 19) | `Papers/arxiv-2605.11037/TrajectoryInference.lean` |
| Section IV-B (`main.tex:751-755`) | Evaluation metrics $E_{\mathrm{loc}}$, $E_{\mathrm{Beam}}$, $E_{\mathrm{RMSE}}$, $E_{\mathrm{CD}}$, and $E_{\mathrm{CD}} \le C \cdot E_{\mathrm{RMSE}}$ | `Papers/arxiv-2605.11037/TrajectoryInference.lean` |
