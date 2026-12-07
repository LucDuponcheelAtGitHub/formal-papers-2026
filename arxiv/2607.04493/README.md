# Beyond DSA: Conjugacy-based Comparison of Dynamical Systems

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Beyond DSA: Conjugacy-based Comparison of Dynamical Systems* (`arXiv:2607.04493v1`), written entirely inside `namespace Papers.arxiv_2607_04493` and verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Beyond DSA: Conjugacy-based Comparison of Dynamical Systems*
- **Author(s)**: Prakhar Godara, Pang Shiang Tay, Marcelo G. Mattar
- **Copyright**: Copyright © 2026 Prakhar Godara, Pang Shiang Tay, Marcelo G. Mattar (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2607.04493 (`arXiv:2607.04493v1`); arXiv q-bio.NC (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

The preprint investigates when operator-level comparisons of discrete-time dynamical systems reflect topological conjugacy ($h \circ f = g \circ h$) rather than arbitrary orthogonal similarity of finite-dimensional Koopman matrices. Every mathematical definition, construction, proposition, algorithm, invariance theorem, and counterexample in Sections 2–6 and Appendices A–J of `arXiv:2607.04493v1` is formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). Empirical simulation plots in Section 5 and Appendices F/J (Figures 1–5, `app1.pdf`, `appendix_residual.pdf`) are represented through their formal mathematical definitions and exact invariant identities (pairwise distance matrices, normalized affine RMSE, Pearson correlation, Grassmannian projector distance, delay-embedding Hankel SVD energy, and held-out state-prediction residual) rather than floating-point simulation runs.

## Module Map & Paper Correspondence

| Paper Location | Module | Main Declarations |
| :--- | :--- | :--- |
| Section 2 (Theory, Eqs. 1–11) | `Papers/arxiv-2607.04493/ConjugacyKoopman.lean` | `IsConjugate`, `IsTopConjugate`, `IsConjugate.ncard_fixedPoints_iterate_eq`, `compOp`, `compAlgHom`, `compOp_comp_discreteKoopmanOp`, `compMeasurePreserving_comp_koopmanL2CLM`, `matrix_intertwining_eq`, `matrix_similarity_iff` |
| Section 3 (Why DSA fails as a test of conjugacy, Eq. 12) | `Papers/arxiv-2607.04493/CSAAndDSA.lean` | `dsaObjective`, `dsaDistance`, `isLeast_dsaDistance`, `dsaDistance_comm`, `dsaDistance_triangle`, `abs_norm_sub_norm_le_dsaDistance`, `exists_conjugate_dsaDistance_pos_finTwo` |
| Sections 4 & 6, Appendix I (CSA, Discussion, Algorithm 1) | `Papers/arxiv-2607.04493/CSAAndDSA.lean` | `csaInnerLoss`, `csaIntertwiningRatio`, `csaDistance`, `csaDistance_eq_zero_of_exact_conjugacy`, `exists_csaDistance_not_symm_finTwo`, `exists_csaDistance_not_triangle_finTwo`, `ridgeEstimator`, `ridgeLoss`, `csaRegressionOp`, `csaAlgTransferMatrix`, `csaCoarseSelect`, `csaRefineList`, `csaDistance_le_sqrt_refined_le_coarse` |
| Section 5, Appendices D, F, G, I.2, J (Results, Delay-Embedding Krylov SVD, Pseudocode, Convergence) | `Papers/arxiv-2607.04493/ControlledKrylov.lean` | `logisticMap`, `sineTwinLogistic`, `isTopConjugate_logisticMapIcc_sineTwinLogistic`, `linearContraction`, `sineConjugacy`, `sineHomeomorph`, `oscConjugacy`, `oscHomeomorph`, `isTopConjugate_linearContractionIcc_oscTwinContraction`, `pairwiseDistMatrix`, `symmetrizedBaseline`, `affineNRMSE`, `pearsonCorr_affine_eq_one`, `delayHankelMatrix`, `hankelKoopmanMatrix`, `krylovSubspace`, `krylovFeatureObs`, `csaKrylovTransferMatrix`, `truncatedRightSingularBasis`, `svdCapturedEnergy`, `statePredictionResidual`, `krylovSubspace_linearContraction_eq`, `statePredictionResidual_linearContraction_eq_zero` |
| Appendix A (Unitary operators need not be composition operators) | `Papers/arxiv-2607.04493/UnitaryVsComposition.lean` | `unitarySwapV`, `unitarySwapMatrix`, `unitarySwapV_mem_unitary`, `not_exists_compOp_eq_unitarySwap` |
| Appendix C (When is $P$ unitary?) | `Papers/arxiv-2607.04493/UnitaryVsComposition.lean` | `unitary_compositionCLMOfHasBoundedPullback_iff_measurePreserving`, `measurePreserving_restrict_iff_abs_det_fderiv_ae_eq_one`, `affinePullbackCLM_mem_unitary_iff`, `sinePerturbPullbackCLM_mem_unitary_iff`, `mirrorCompCLM_mem_unitary`, `mirrorCompEquiv_matrix_reflected_eq_one`, `mirrorCompEquiv_matrix_parity_eq_diagonal` |
| Appendix B.1 (Spectral decomposition of Bernoulli shifts) | `Papers/arxiv-2607.04493/BernoulliBasis.lean` | `bernoulliMeasure`, `bernoulliShiftMap`, `discreteFourierChar`, `bernoulliHilbertBasis`, `koopmanL2CLM_bernoulliBasisVec`, `equivBernoulliPattern`, `bernoulliKoopmanIntertwiner`, `bernoulliKoopmanIntertwiner_comp_koopmanL2CLM` |
| Appendix B, Proposition 1 & Appendix B.2 (Bernoulli counterexample & non-measure-preserving variant) | `Papers/arxiv-2607.04493/BernoulliCounterexample.lean` | `bernoulliProdShift`, `bernoulliProdKoopmanIntertwiner_comp_koopmanL2CLM`, `ncard_fixedPoints_bernoulliProdShift_iterate`, `not_isConjugate_bernoulliProdShift_two_three`, `bernoulli_spectral_isomorphic_not_conjugate`, `not_isConjugate_bernoulliHalvingShift_two_three` |
| Appendix E (Distance between observable subspaces) | `Papers/arxiv-2607.04493/SubspaceDistance.lean` | `ambientGramMatrix`, `gramWhitening`, `subspaceProjectorDist`, `subspaceProjectorDist_sq_eq_sum_sin_sq`, `grassmannGeodesic`, `exists_geodesicCompletion`, `not_geodesic_endpoints_eq_frames_finTwo`, `not_isUnit_sin_diag_of_shared_direction` |
| Appendix H, Proposition 2 (Finite-data transfer as an empirical projection, Eq. 25) | `Papers/arxiv-2607.04493/EmpiricalProjection.lean` | `empiricalGramMatrix`, `empiricalTransferMatrix`, `empiricalMeanSqLoss_ge`, `empiricalProjection_unique`, `empiricalTransferMatrix_mulVec_orthogonal` |
| Appendix H, Propositions 3 & 4 (Infinite-data & complete-basis limits, Eq. 26) | `Papers/arxiv-2607.04493/PopulationAndCompleteLimit.lean` | `populationGramMatrix`, `populationTransferMatrix`, `populationProjection_unique`, `tendsto_empiricalTransferMatrix_norm_ae`, `HasBoundedPullback`, `tendsto_projectedComposition_sot` |

## Building

From the repository root:

```bash
lake build
```

## Formalization Notes

1. **Appendix E, Distance between observable subspaces (`NIPS_v1.tex`, line 823)**: The orthonormal completion along the principal Grassmannian geodesic is written as $W = (U_L Q - U_F P \cos\Theta)\sin^{-1}\Theta$, where $\Theta = \mathrm{diag}(\theta_1, \dots, \theta_m)$ collects the principal angles between $U_F$ and $U_L$. Whenever the two $m$-dimensional subspaces share a unit direction $U_F a = U_L b$ with $\|a\|_2 = 1$ (which occurs in the paper's Fourier–Legendre experiment because both dictionaries contain the constant observable $1$), at least one principal angle has $\theta_i = 0$, so $\sin\Theta = \mathrm{diag}(\sin\theta_1, \dots, \sin\theta_m)$ has determinant $0$ and $\sin^{-1}\Theta$ is not invertible.
   - **Formal counterexample & repair** (`Papers/arxiv-2607.04493/SubspaceDistance.lean`): `Papers.arxiv_2607_04493.not_isUnit_sin_diag_of_shared_direction` proves $\det(\mathrm{diag}(\sin\theta)) = 0$ and $\neg\,\mathrm{IsUnit}(\mathrm{diag}(\sin\theta))$ whenever $U_F a = U_L b$ for a unit vector $a$, instantiated concretely in `Papers.arxiv_2607_04493.not_isUnit_sin_diag_finTwo_shared_e0`. The sharp repair is given by `Papers.arxiv_2607_04493.exists_geodesicCompletion`, which constructs $W \in \mathrm{St}(m, p)$ satisfying $U_F^\top W = 0$ and the linear equation $U_L Q - U_F P \cos\Theta = W \sin\Theta$ by completing zero-angle columns in $\mathrm{span}(U_F)^\perp$.

2. **Appendix E, Geodesic equation (`NIPS_v1.tex`, line 824)**: Immediately following $U(t) = U_F P \cos(t\Theta) + W \sin(t\Theta)$, the text states *"By construction $U(0) = U_F$ and $U(1) = U_L$"*. Because $U_F^\top U_L = P \cos\Theta\, Q^\top$ rotates both frames by $P, Q \in O(m)$, the geodesic curve satisfies $U(0) = U_F P$ and $U(1) = U_L Q$; these match the endpoint subspaces and orthogonal projectors ($U(0)U(0)^\top = U_F U_F^\top$ and $U(1)U(1)^\top = U_L U_L^\top$) rather than the raw coordinate frames $U_F$ and $U_L$ when $P \ne I_m$ or $Q \ne I_m$.
   - **Formal counterexample & repair** (`Papers/arxiv-2607.04493/SubspaceDistance.lean`): `Papers.arxiv_2607_04493.not_geodesic_endpoints_eq_frames_finTwo` exhibits $U_F, U_L \in \mathrm{St}(2, 2)$ and an SVD $U_F^\top U_L = P \cos\Theta\, Q^\top$ with $U(0) \ne U_F$ and $U(1) \ne U_L$, while `Papers.arxiv_2607_04493.grassmannGeodesic_zero_projector` and `Papers.arxiv_2607_04493.grassmannGeodesic_one_projector` prove $U(0)U(0)^\top = U_F U_F^\top$ and $U(1)U(1)^\top = U_L U_L^\top$.
