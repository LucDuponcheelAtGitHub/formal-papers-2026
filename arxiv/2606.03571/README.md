# Channel Chart Location Privacy Based on Geo-Indistinguishability

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of the mathematical framework, mechanisms, utility metrics, and privacy theorems in *Channel Chart Location Privacy Based on Geo-Indistinguishability* (`arXiv:2606.03571v1`). Every definition, proposition, and theorem is proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no `sorry`s and no custom axioms. Empirical simulation results and experimental datasets from Section VI are outside the scope of deductive proof.

## Source & Attribution

- **Title**: *Channel Chart Location Privacy Based on Geo-Indistinguishability*
- **Author(s)**: Atsu Kokuvi Angélo Passah, Rodrigo C. de Lamare, Arsenia Chorti
- **Copyright**: Copyright © 2026 Atsu Kokuvi Angélo Passah, Rodrigo C. de Lamare, Arsenia Chorti (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2606.03571 (`arXiv:2606.03571v1`); arXiv cs.CR (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Main Results

- **Core Definitions & Encoder Architecture (`Defs.lean`)**:
  - Defines Gaussian DP variance calibration (`gaussianDPVariance`), metric indistinguishability (`SatisfiesMetricIndistinguishability`), geo-indistinguishability (`SatisfiesGI`), and chart location indistinguishability (`SatisfiesCLI`).
  - Defines the 5-layer channel charting encoder architecture (`reluVec`, `denseLayer`, `BatchNormLayer`, `batchNorm`, `ChartEncoder5LayerBN`, absorbed `ChartEncoder5Layer`) matching Table I and Fig. 4, together with the canonical `ChartEncoder5Layer.toANN` map to `NeuralNetwork.ANN`.
- **Neighborhood Metrics & $K$-NN Bridges (`NeighborhoodMetrics.lean`)**:
  - Formalizes trustworthiness (`trustworthiness`, TW) and continuity (`continuity`, CT) with rank normalization `rankNormalization`, tie-broken neighbor ranks (`neighborRank`), and $K$-nearest neighbor sets (`kNearestNeighbors`).
  - Proves exact `[0, 1]` bounds, extremal rank-excess sums, unit characterizations under preserved neighborhoods, and canonical bridges to `ProbabilityTheory.IsKNearestNeighborSet` and `ProbabilityTheory.knnClusterEnergy`.
- **Range Query Error & Quality Loss (`UtilityMetrics.lean`)**:
  - Formalizes empirical and distributional range query error (`rangeQueryError`, `probRangeQueryError`) and discrete/continuous quality loss (`discreteQualityLoss`, `expectedQualityLoss`).
  - Proves `[0, 1]` bounds, radius antitonicity, complement identities, Markov first- and second-moment tail upper bounds, and expected quality-loss evaluations and bounds.
- **Privacy Guarantees & Gaussian DP (`PrivacyDefinitions.lean`)**:
  - Proves the eventwise characterization of $(\alpha, \beta)$-differential privacy and the calibrated $(\varepsilon, \delta)$-differential privacy theorem for the multivariate Gaussian mechanism (`gaussianDP_isDifferentiallyPrivate` via `isDifferentiallyPrivate_gaussianEuclidean`).
  - Establishes the equivalence between symmetric $\varepsilon$-CLI and pairwise $(\varepsilon\, d_c(z, z'), 0)$-indistinguishability, a pointwise density-ratio sufficiency criterion, measurable post-processing invariance, privacy-budget monotonicity, $\ell = \varepsilon r$ protection-radius bounds, a Hamming-metric DP bridge, and non-privacy of deterministic Dirac outputs.
- **Planar Laplace Mechanism (`PlanarLaplace.lean`)**:
  - Defines the 2D planar Laplace density and measure (`planarLaplacePDFReal`, `planarLaplacePDF`, `planarLaplaceMeasure`), establishes normalization ($\int p_\varepsilon = 1$), $\varepsilon$-GI, $\varepsilon$-CLI, and $\ell = \varepsilon r$ privacy guarantees, polar-coordinate sampling via $\mathrm{Gamma}(2, \varepsilon) \otimes \mathrm{Uniform}(0, 2\pi)$ and $\mathrm{Uniform}(-\pi, \pi)$, and exact radial first and second moments ($2/\varepsilon$ and $6/\varepsilon^2$).
- **CSI Feature Pipeline, Chart Objectives & Encoder Bridges (`ChannelCharting.lean`)**:
  - Formalizes CSI scaling (`scaleCSI`), raw second-order moment $\mathbf{h}\mathbf{h}^H$ (`csiSecondMoment`) bridged to `TauCeti.sampleSecondMoment`, unitary beamspace transformation (`beamspaceMatrix`), and vectorized feature extractor `extractCSIFeatures`, proving global carrier-phase invariance and exact feature Frobenius energy $(N / \|\mathbf{h}\|_2)^{2/\gamma}$.
  - Formalizes Siamese and triplet channel charting losses (`siameseChartLoss`, `tripletChartLoss`), zero-loss characterizations, isometry invariance, encoder continuity/measurability, batch-normalization absorption (`ChartEncoder5LayerBN.evalBN_eq_toChartEncoder5Layer_eval`), and `NeuralNetwork.ANN` realization theorems.
- **Local Chart Covariance & Perturbation Geometry (`ChartCovariance.lean`)**:
  - Formalizes local $K$-NN empirical mean and covariance (`localNeighborMean`, `localNeighborCov`) bridged to `TauCeti.finiteMean` and `TauCeti.sampleSecondMoment`, sorted orthogonal eigendecomposition (`Matrix.IsSortedEigenDecomp`), and Rayleigh extremal variance bounds.
  - Constructs the directional perturbation matrix $S = \sigma_p^2 \mathbf{u}_p \mathbf{u}_p^\top + \sigma_o^2 \mathbf{u}_o \mathbf{u}_o^\top$ (`mnplPerturbationCov` and $D$-dimensional `mnplPerturbationCovDim`), proves symmetry, positive semidefiniteness, strict positive definiteness for $\sigma_p, \sigma_o \ne 0$, determinant $\det(S) = \sigma_p^2 \sigma_o^2$, planar Laplace reduction at $\sigma_p = \sigma_o = 1$, directional anisotropy for $\sigma_p < \sigma_o$, and exact `CFC.sqrt` operator norm $\max(\sigma_p, \sigma_o)$.
- **Mahalanobis Norm Planar Laplace Mechanism & Pipeline (`MNPL.lean`)**:
  - Establishes the whitened norm identity $d_M(S, z, z') = \|S^{-1/2}(z' - z)\|_2$ and triangle inequality on `EuclideanSpace ℝ ι` using canonical `ProbabilityTheory.mahalanobisDist`.
  - Defines `mnplPDFReal`, `mnplPDF`, `mnplNoisePDFReal`, and `mnplMeasure`, proves specialization to the planar Laplace mechanism at $S = I$, and proves **Proposition 1** (`mnplPDFReal_eq_planarLaplacePDFReal_mul_abs_det`, `mnplNoisePDFReal_eq_planarLaplacePDFReal_mul_abs_det`, `mnplMeasure_eq_map_planarLaplace`, `mnplMeasure_eq_map_polar`): sampling $w \sim \mathrm{PL}_\varepsilon(0)$ and outputting $z + S^{1/2} w$ recovers `mnplMeasure ε S z` and hence normalizes to probability $1$.
  - Proves **Theorem 1** (`mnpl_satisfiesCLI`, `mnpl_perturbationCov_satisfiesCLI`, `mnpl_ell_privacy_within_radius`, `mnpl_ell_privacy_of_budget`): `mnplMeasure ε S` satisfies $\varepsilon$-CLI with respect to `ProbabilityTheory.mahalanobisDist S` for every $\varepsilon > 0$ and symmetric positive definite $S$.
  - Establishes Gaussian DP covariance evaluation (`gaussianDP_multivariateGaussian_cov_eval`), PL/MNPL expected quality-loss and Markov RQE utility bounds (including strict improvement over PL when $\sigma_p, \sigma_o \in (0, 1)$), and an explicit 4-user DFT + 5-layer encoder + $K$-NN MNPL constructive pipeline witness (`exists_cc_mnpl_pipeline_witness`).

## Module Structure

| Module | Paper Sections | Key Declarations |
|:--- |:--- |:--- |
| [`Papers.arxiv_2606_03571`](Papers/arxiv_2606_03571/) | Root re-export | Imports all eight modules |
| [`Defs.lean`](Papers/arxiv_2606_03571/Defs.lean) | Sections II.B, IV, VI.A.2 (`def_dp_`, `def_geo`, `def_CLI`, `table_encoder`) | `gaussianDPVariance`, `SatisfiesGI`, `SatisfiesCLI`, `BatchNormLayer`, `ChartEncoder5LayerBN`, `ChartEncoder5Layer`, `ChartEncoder5Layer.toANN` |
| [`NeighborhoodMetrics.lean`](Papers/arxiv_2606_03571/NeighborhoodMetrics.lean) | Section V.A (`eq_tw`, `eq_ct`) | `rankNormalization`, `neighborRank`, `kNearestNeighbors`, `trustworthiness`, `continuity`, `isKNearestNeighborSet_image_kNearestNeighbors` |
| [`UtilityMetrics.lean`](Papers/arxiv_2606_03571/UtilityMetrics.lean) | Sections V.B–C (`eq_rqe`, `eq_ql`) | `rangeQueryError`, `probRangeQueryError`, `discreteQualityLoss`, `expectedQualityLoss`, `probRangeQueryError_le_div_of_integrable` |
| [`PrivacyDefinitions.lean`](Papers/arxiv_2606_03571/PrivacyDefinitions.lean) | Sections II.B, IV (`def_dp_`, `def_geo`, `def_CLI`) | `isDifferentiallyPrivate_iff_eventwise`, `gaussianDP_isDifferentiallyPrivate`, `satisfiesCLI_iff_isApproxIndistinguishable`, `SatisfiesCLI.ell_privacy_within_radius` |
| [`PlanarLaplace.lean`](Papers/arxiv_2606_03571/PlanarLaplace.lean) | Section IV.A (`eq_pl`) | `planarLaplacePDFReal`, `planarLaplaceMeasure`, `planarLaplace_satisfiesCLI`, `planarLaplaceMeasure_eq_map_polar`, `integral_norm_sub_planarLaplaceMeasure` |
| [`ChannelCharting.lean`](Papers/arxiv_2606_03571/ChannelCharting.lean) | Sections II.A, III.C, VI.A.2 (`eq_cost`, `eq_csi_scale`) | `scaleCSI`, `csiSecondMoment`, `beamspaceMatrix`, `extractCSIFeatures`, `siameseChartLoss`, `tripletChartLoss`, `ChartEncoder5LayerBN.evalBN_eq_toChartEncoder5Layer_eval`, `ChartEncoder5Layer.toANN_realize` |
| [`ChartCovariance.lean`](Papers/arxiv_2606_03571/ChartCovariance.lean) | Section IV.B.3 | `localNeighborMean`, `localNeighborCov`, `principalEigenDir`, `orthogonalEigenDir`, `mnplPerturbationCov`, `mnplPerturbationCov_posDef`, `det_mnplPerturbationCov`, `opNorm_cfcSqrt_mnplPerturbationCov` |
| [`MNPL.lean`](Papers/arxiv_2606_03571/MNPL.lean) | Sections II.B, IV.B (`eq_mnpl`, `theo_cli`, `propo_v`, `eq_v`) | `mnplPDFReal`, `mnplNoisePDFReal`, `mnplMeasure`, `mnplMeasure_eq_map_planarLaplace`, `mnpl_satisfiesCLI`, `expectedQualityLoss_mnpl_perturbationCov_lt_planarLaplace`, `probRangeQueryError_mnpl_le`, `exists_cc_mnpl_pipeline_witness` |
