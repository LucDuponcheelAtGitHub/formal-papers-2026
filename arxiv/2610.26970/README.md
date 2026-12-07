# Gaussian Lower Bounds for Distinct Subset Sums in Higher Dimensions (`arXiv:2610.26970v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Zijie Gu**, *"Gaussian Lower Bounds for Distinct Subset Sums in Higher
Dimensions"*, `arXiv:2610.26970v1` (`arXiv:2610.26970v1`, 2026-10-18).

## Formalization Notes

**Paper**: Zijie Gu, *"Gaussian Lower Bounds for Distinct Subset Sums in Higher Dimensions"*,
`arXiv:2610.26970v1` (`arXiv:2610.26970v1`, 2026-10-18), https://arxiv.org/abs/2610.26970.

None.

## Source & Attribution

- **Title**: *Gaussian Lower Bounds for Distinct Subset Sums in Higher Dimensions*
- **Author(s)**: Zijie Gu
- **Copyright**: Copyright © 2026 Zijie Gu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2610.26970 (`arXiv:2610.26970v1`, `arXiv:2610.26970v1`); arXiv math.CO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

Every definition, construction, lemma, proposition, theorem, equation, concluding two-sided bound,
and geometric appendix remark in `Erdos_Distinct_Sum_Problem.tex` is
formalized inside `namespace Papers.arxiv_2610_26970` under **standard Lean axioms** (`propext`,
`Classical.choice`, `Quot.sound`), with zero additional megatheorems and zero conditional open-conjecture
or preprint hypotheses.

Introductory historical survey remarks in Section 1 (discussing one-dimensional bounds of Erdős–Moser,
Dubroff–Fox–Xu, Costa–Della Fiore, Steinerberger, and the reported disproof of the Erdős conjecture by
Adamczewski–Bloom) appear only as motivational context in the source prose rather than formal claims of
the paper; the multidimensional Euclidean variance benchmark $M(\Sigma) \ge (D_{k,2} - o(1)) 2^{n/k} / \sqrt{n}$
of Costa, Dalai, and Della Fiore is proved directly under standard Lean
axioms as the $A = I_k$ specialization `exists_tendsto_zero_maxCoord_ge_varianceBenchmarkConst` in
`Papers/arxiv_2610_26970/VarianceComparison.lean`.

## Module Structure

### Shared `PaperLib` Prerequisites

- `PaperLib.Probability.GaussianLattice.RademacherKernel`: quartic cosine lower bounds, standard
  Gaussian fourth moments, positive-semidefinite Gaussian quadratic Laplace transforms, and uniform
  $O(n^{-1})$ Rademacher-to-Gaussian quadratic-kernel lower bounds without covariance invertibility.
- `PaperLib.Probability.GaussianLattice.ThetaBound`: spectral trace-determinant arithmetic-geometric
  mean inequalities (including strictness for non-scalar positive definite matrices), anisotropic
  Gaussian integrals, ellipsoid volumes, and shift-uniform continuous-comparison upper bounds on
  translated anisotropic Gaussian lattice sums.

### Paper Modules (`namespace Papers.arxiv_2610_26970`, umbrella `Papers/arxiv_2610_26970.lean`)

- `Papers/arxiv_2610_26970/Defs.lean`: admissible sequences (`IsAdmissible`, `IsAdmissibleInt`),
  largest coordinate $M(\Sigma)$ (`maxCoord`) and extremal minimum $m_k(n)$ (`minMaxCoord`),
  axis-distributed binary upper bound $m_k(n) \le 2^{\lceil n/k\rceil - 1}$ (`axisBinarySeq`,
  `minMaxCoord_le_two_rpow_ceil`), scalar $k = 1$ strictly-increasing sequence equivalence
  (`minMaxCoord_one_eq_sInf_strictMono`), constants $D_{k,2}$ (`varianceBenchmarkConst`) and $C_k$
  (`gaussianBoundConst`), centred and normalised subset-sum models (`centeredSubsetSum`,
  `normalisedSubsetSum`, `latticeSpacing`, `gaussianKernelExpectation`), and positive definiteness,
  determinant, and cube maximum of $H = I_k - \frac{1}{k+1}\mathbf{1}\mathbf{1}^{\mathsf T}$
  (`optimalMatrix`, `optimalMatrix_posDef`, `det_optimalMatrix`, `cubeQuadMax_optimalMatrix`,
  `quadFormConst_optimalMatrix`).
- `Papers/arxiv_2610_26970/GaussianBound.lean`: Rademacher product-measure bridge
  (`integral_pi_rademacher_eq_sum_signIndicator`), Lemma 2.1 (`rademacher_gaussian_kernel_ge_trace`,
  `exists_const_rademacher_gaussian_kernel_ge`), Lemma 2.2 (`gaussian_lattice_sum_le`,
  `isBigO_gaussian_lattice_exp_factor`), geometric expectation upper bound
  (`gaussianKernelExpectation_le_geometric`), Proposition 3.1 (`exists_nat_maxCoord_ge_quadFormConst_sub`,
  `exists_tendsto_zero_maxCoord_ge_quadFormConst`), Theorem 1.2 (`exists_nat_maxCoord_ge_gaussianBoundConst_sub`,
  `exists_tendsto_zero_maxCoord_ge_gaussianBoundConst`, `exists_tendsto_zero_minMaxCoord_ge_gaussianBoundConst`),
  and Section 5 two-sided bounds and covariance-retaining refinement (`exists_tendsto_zero_minMaxCoord_sandwich`,
  `gaussianKernelExpectation_ge_det`).
- `Papers/arxiv_2610_26970/QuadraticOptimality.lean`: cube-vertex probability distribution and exact
  second-moment matrix $S = \frac{b_H}{k}(I_k + \mathbf{1}\mathbf{1}^{\mathsf T}) = \frac{b_H}{k} H^{-1}$
  (`vertexWeight`, `vertexSecondMoment`, `vertexSecondMoment_eq`), Theorem 3.3
  (`quadFormConst_le_gaussianBoundConst`, `sSup_quadFormConst_eq`), strict inequality $C_1 < C_k$ for
  $k \ge 2$ (`quadFormConst_one_lt_gaussianBoundConst`, `gaussianBoundConst_one_lt_of_two_le`), and
  Appendix A geometric interpretation in terms of minimum-volume enclosing ellipsoids of
  $K = \mathrm{conv}([0, 1]^k \cup [-1, 0]^k)$, orthogonal hyperplane projection onto
  $\mathbf{1}_{k+1}^{\perp}$, and the closed Voronoi cell of the root lattice $A_k$
  (`shifted_ellipsoid_reduction`, `volume_real_quadFormEllipsoid_optimalMatrix_le_shifted`,
  `hyperplaneLiftEquiv`, `image_hyperplaneLift_signedCubeHull`, `voronoiCell_rootLatticeA`).
- `Papers/arxiv_2610_26970/VarianceComparison.lean`: Proposition 4.1 (`unitBallVolume_eq`,
  `volume_real_closedBall_eq`, `setIntegral_closedBall_norm_sq`), Proposition 4.2
  (`varianceBenchmarkConst_comparison_chain`, `varianceBenchmarkConst_lt_gaussianBoundConst`), and
  Proposition 4.3 (`ellipsoidalVarianceConst`, `optimisedVarianceConst`,
  `normalisedRatio_ge_ellipsoidalVarianceConst_rpow`, `exists_tendsto_zero_maxCoord_ge_ellipsoidalVarianceConst`,
  `sSup_ellipsoidalVarianceConst_eq`, `optimisedVarianceConst_eq`,
  `varianceBenchmarkConst_le_optimisedVarianceConst`, `optimisedVarianceConst_lt_gaussianBoundConst`,
  `optimisedVarianceConst_one`, `varianceBenchmarkConst_lt_optimisedVarianceConst`,
  `quadFormConst_div_ellipsoidalVarianceConst`).

## Source Correspondence Summary

| Source item (`Erdos_Distinct_Sum_Problem.tex`) | Primary Lean declarations (`Papers.arxiv_2610_26970`) |
|:--- |:--- |
| Definition 1.1 & binary axis construction | `IsAdmissible`, `IsAdmissibleInt`, `maxCoord`, `minMaxCoord`, `axisBinarySeq`, `isAdmissible_axisBinarySeq`, `minMaxCoord_le_two_rpow_ceil` |
| Theorem 1.2 | `gaussianBoundConst`, `exists_nat_maxCoord_ge_gaussianBoundConst_sub`, `exists_tendsto_zero_maxCoord_ge_gaussianBoundConst`, `exists_tendsto_zero_minMaxCoord_ge_gaussianBoundConst` |
| Lemma 2.1 | `rademacher_gaussian_kernel_ge_trace`, `signIndicator_gaussian_kernel_ge_trace`, `exists_const_rademacher_gaussian_kernel_ge` |
| Lemma 2.2 & `\label{eq:geometric-bound}` | `centeredCube_quadForm_average`, `gaussian_lattice_sum_le`, `isBigO_gaussian_lattice_exp_factor`, `gaussianKernelExpectation_le_geometric` |
| Proposition 3.1 | `cubeQuadMax`, `quadFormConst`, `quadFormScaleFn`, `exists_consts_normalisedRatio_ge_quadFormScaleFn`, `exists_nat_maxCoord_ge_quadFormConst_sub`, `exists_tendsto_zero_maxCoord_ge_quadFormConst` |
| Proposition 3.2 | `optimalMatrix`, `optimalMatrix_posDef`, `det_optimalMatrix`, `cubeQuadMax_optimalMatrix`, `quadFormConst_optimalMatrix` |
| Theorem 3.3 | `vertexSecondMoment`, `vertexSecondMoment_eq`, `det_mul_vertexSecondMoment_le_cubeQuadMax`, `quadFormConst_le_gaussianBoundConst`, `sSup_quadFormConst_eq` |
| Proposition 4.1 | `unitBallVolume`, `unitBallVolume_eq`, `volume_real_closedBall_eq`, `setIntegral_closedBall_norm_sq` |
| Proposition 4.2 | `varianceBenchmarkConst_le_one`, `varianceBenchmarkConst_one_lt_gaussianBoundConst_one`, `varianceBenchmarkConst_comparison_chain` |
| Proposition 4.3 | `ellipsoidalVarianceConst`, `optimisedVarianceConst`, `normalisedRatio_ge_ellipsoidalVarianceConst_rpow`, `exists_tendsto_zero_maxCoord_ge_ellipsoidalVarianceConst`, `sSup_ellipsoidalVarianceConst_eq`, `optimisedVarianceConst_lt_gaussianBoundConst`, `varianceBenchmarkConst_lt_optimisedVarianceConst` |
| Section 5 | `exists_tendsto_zero_minMaxCoord_sandwich`, `gaussianKernelExpectation_ge_det` |
| Remark A.1 | `signedCubeHull`, `quadFormEllipsoid`, `volume_real_quadFormEllipsoid`, `shifted_ellipsoid_reduction`, `hyperplaneLiftEquiv`, `image_hyperplaneLift_signedCubeHull`, `voronoiCell_rootLatticeA` |
