# The Generalized Friendship Paradox for Eigenvectors (`arXiv:2607.19549v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *The Generalized Friendship Paradox for Eigenvectors* by Bishakh
Bhattacharya, Arijit Chakrabarty, and Rajat Subhra Hazra, studying the eigenvector centrality
analogue of the friendship paradox on finite connected graphs and its distributional limit on
dense and sparse inhomogeneous random graphs sampled from a continuous graphon.

## Formalization Notes

None.

All compiled definitions, standing assumptions, lemmas, theorems, remarks, and section examples
in `EFP_Arxiv1.tex` (`arXiv:2607.19549v1`) formalize directly
without mathematical discrepancy.

## Source & Attribution

- **Title**: *The Generalized Friendship Paradox for Eigenvectors*
- **Author(s)**: Bishakh Bhattacharya, Arijit Chakrabarty, Rajat Subhra Hazra
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2607.19549 (`arXiv:2607.19549v1`, compiled from `EFP_Arxiv1.tex`); arXiv `math.PR` (2026)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Formalized coverage**: Every definition, standing assumption (**Assumptions A1–A3**), lemma,
  theorem, remark, and illustrative example in the compiled source
  `EFP_Arxiv1.tex` (`arXiv:2607.19549v1`) is formalized in Lean 4
  inside the namespace `Papers.arxiv_2607_19549` and re-exported by `Papers/arxiv_2607_19549.lean`.
- **Canonical mathematical carriers**: Finite simple graphs are modeled via `SimpleGraph` and
  Perron–Frobenius spectral radius `SimpleGraph.adjSpectralRadius`; graphons and symmetric integral
  operators on $L^2([0, 1])$ use `TauCeti.DenseGraphLimits.Graphon`, `SymmKernel`, and
  `TauCeti.integralOperatorLp`; random graph laws and Markov kernels use `MeasureTheory.Measure`,
  `MeasureTheory.ProbabilityMeasure`, `ProbabilityTheory.Kernel`, and `Measure.compProd`; and
  weak convergence of empirical bias distributions uses the Lévy–Prokhorov metric
  `MeasureTheory.levyProkhorovDist`.

## Module Map

All declarations live in `namespace Papers.arxiv_2607_19549`:

1. **`Papers/arxiv_2607_19549/Basic.lean`** — Finite-graph eigen-friendship bias, Lemma 2.1,
   graphon degree/integral operators, and inhomogeneous random graph Models A and B:
   - Vertex and mean eigen-friendship bias (`efpBias`, `avgEfpBias`), row-stochastic transition
     matrix (`transitionMatrix`), empirical bias probability measure (`efpEmpiricalMeasure`), and
     normalized Perron–Frobenius principal eigenvector (`principalEigenvector`).
   - **Lemma 2.1**: `connected_avgEfpBias_nonneg`,
     `connected_avgEfpBias_eq_zero_iff_regular`, and
     `connected_avgEfpBias_principalEigenvector_nonneg`.
   - Continuous graphon degree profile (`degreeFun`), symmetric bounded linear integral operator
     (`kernelOp`, `graphonOp`), and limiting bias law $\mu_\infty$ (`limitBiasFn`,
     `limitBiasMeasure`).
   - Random graph Models A and B (`inhomogeneousGraphMeasure`, `IsModelA`,
     `modelACanonicalMeasure`, `orderStat`, `IsIIDUniform`, `IsModelBKernel`,
     `modelBEdgeKernel`, `IsSparseSequence`).
2. **`Papers/arxiv_2607_19549/SpectralTools.lean`** — Functional-analytic, spectral perturbation,
   and weak-convergence toolkit:
   - Step-function isometric embedding `stepEmbed` ($S_n^1$) and adjoint projection `stepProj`
     ($S_n^2$), step kernel `matrixKernel`, operator identity
     `stepEmbed_comp_toEuclideanLin_comp_stepProj` ($S_n^1 M S_n^2 = n T_M$), and nonzero spectrum
     correspondence (`kernelOp_matrixKernel_stepEmbed_of_mulVec_eq_smul`,
     `mulVec_stepProj_of_kernelOp_matrixKernel_eq_smul`).
   - Compactness of continuous symmetric kernel operators (`isCompactOperator_kernelOp_of_continuous`),
     Rayleigh–Weyl top-eigenvalue stability (`topEigVal`, `abs_topEigVal_sub_le`,
     `topEigVal_kernelOp_matrixKernel`), infinite-dimensional rank-1 Davis–Kahan inequality
     (`davis_kahan_rank_one`, `davis_kahan_rank_one_half_gap`), and $L^1$-to-Lévy–Prokhorov /
     bounded-Lipschitz convergence bridges (`levyProkhorovDist_map_le_sqrt_lintegral`,
     `abs_integral_sub_integral_le_lipschitz`).
3. **`Papers/arxiv_2607_19549/DegreeConcentration.lean`** — Edge-indicator Bernstein tail bounds,
   Model A degree concentration, and uniform SLLN:
   - Scalar Bernstein concentration for vertex degrees (`edgeIndicator`,
     `degree_eq_sum_edgeIndicator`, `degree_sub_expected_tail`).
   - Uniform Riemann-sum convergence (`riemannSum_sub_integral_le`,
     `sup_riemannSum_sub_degreeFun_tendsto`), **Lemma 3.1** for **Model A**
     (`degMaxDev_modelA`), and uniform strong law of large numbers for graphon degree averages
     (`uniform_slln_graphon_degreeFun`).
4. **`Papers/arxiv_2607_19549/SparseDegreeConcentration.lean`** — Order-statistic concentration,
   Model B degree concentration, and Remark 3.1:
   - Uniform Glivenko–Cantelli convergence of order statistics (`glivenkoCantelli_orderStat_tendsto`).
   - **Lemma 3.1** for **Model B** (`degMaxDev_modelB`).
   - **Remark 3.1**: $L^1([0, 1])$ convergence of rescaled step degrees to $K$
     in both models (`degDevL1_modelA`, `degDevL1_modelB`).
5. **`Papers/arxiv_2607_19549/Concentration.lean`** — Matrix Bernstein spectral-norm concentration
   around the expected adjacency matrix:
   - Expected adjacency matrix `meanAdjMatrix`, non-asymptotic matrix Bernstein tail inequality
     (`norm_adjMatrix_sub_meanAdjMatrix_tail`), and **Lemma 3.2** for Model A
     (`concentrationAroundMean_modelA`) and Model B (`concentrationAroundMean_modelB`).
6. **`Papers/arxiv_2607_19549/SpectralConvergence.lean`** — Leading eigenvalue convergence,
   Assumptions A1–A3, and eigenvalue-to-degree ratio convergence:
   - Spectral-gap remark for positive graphons and Weyl perturbation of $\lambda_1(P_n)$ following
     Lemma 3.2 (`abs_adjSpectralRadius_sub_meanAdjMatrix_maxEigenvalue_le`,
     `adjSpectralRadius_sub_meanAdjMatrix_tendsto_modelA`,
     `adjSpectralRadius_sub_meanAdjMatrix_tendsto_modelB`).
   - **Lemma 3.3**: convergence in probability of
     $\lambda_1 / n$ (Model A) and $\lambda_1 / (n\varepsilon_n)$ (Model B) to $\rho = \lambda_1(T_W)$
     (`largestEigenvalueConvergence_modelA`, `largestEigenvalueConvergence_modelB`).
   - **Assumptions A1–A3** and non-vacuity witness: `IsGraphonSpectralSpec` and
     `concreteQuadraticRankOneGraphon_isGraphonSpectralSpec`.
   - **Lemma 3.4**: $L^2([0, 1])$ convergence in probability of
     $\lambda_1 / d_{\lceil nx \rceil}$ to $\rho / K(x)$ under Assumption A1 (`part1_modelA`,
     `part1_modelB`).
7. **`Papers/arxiv_2607_19549/MainTheorem.lean`** — Principal eigenvector convergence, Theorem 2.1,
   and Remark 3.4:
   - **Lemma 3.5**: $L^2([0, 1])$ convergence in probability of the normalized
     step eigenvector $r_n$ to $\phi$ under Assumptions A2–A3 (`stepEigFn`, `part2_modelA`,
     `part2_modelB`).
   - **Theorem 2.1** and Equations (3.5)–(3.7): $L^1([0, 1])$ step-bias
     convergence (`efpStepL1_tendsto_zero_modelA`, `efpStepL1_tendsto_zero_modelB`), convergence
     for Lipschitz test functions (`efpBoundedLipschitz_tendsto_modelA`,
     `efpBoundedLipschitz_tendsto_modelB`), and weak convergence in probability
     $\mu_n^E \Rightarrow \mu_\infty$ in the Lévy–Prokhorov metric
     (`efpEmpiricalMeasure_weak_tendsto_modelA`, `efpEmpiricalMeasure_weak_tendsto_modelB`).
   - **Remark 3.4** and continuity of eigenfunctions:
     `continuous_of_graphonOp_eigen`, Markov bound $\mu_\infty([0, \infty)) \ge 1 - \rho^{-1} \iint_{[0, 1]^2} W(x, y)\,dx\,dy$ (`efpSignificance_bound`), and the EFP significance criterion
     $\iint_{[0, 1]^2} W(x, y)\,dx\,dy < \rho / 2$ (`efpSignificance_of_integral_lt_half_rho`).
8. **`Papers/arxiv_2607_19549/Examples.lean`** — Illustrative examples (Section 4):
   - **Section 4.1 (`d`-regular finite graphs)**: `dRegular_adjMatrix_mulVec_const`,
     `dRegular_adjSpectralRadius`, `dRegular_principalEigenvector`, `dRegular_efpBias_eq_zero`,
     `dRegular_avgEfpBias_eq_zero`, `dRegular_efpEmpiricalMeasure`, and `dRegular_efpSignificance`.
   - **Section 4.2 (Rank-1 graphons $W(x, y) = r(x)r(y)$)**: `rankOneGraphon`,
     `degreeFun_rankOneGraphon`, `rankOneGraphon_eigen_formula`, `rankOneGraphon_limitBiasFn`,
     `rankOneGraphon_expected_bias_nonneg`, `rankOneGraphon_efpSignificance_cond`, and a concrete
     non-constant continuous quadratic witness `concreteQuadraticRankOneGraphon`
     ($r(x) = (1 + x^2)/2$, $\rho = 7/15$) verifying Assumptions A1–A3 and strict EFP significance
     (`concreteQuadraticRankOneGraphon_spec`, `concreteCubicRankOne_efpSignificance`).
   - **Section 4.3 (Two-block graphons)**: `twoBlockKernel`, `twoBlockGraphon`, `twoBlockDeg₁`,
     `twoBlockDeg₂`, `twoBlockRho`, `twoBlockRho_charEq`, `twoBlockPhi`, `twoBlockPhi_pos`,
     `twoBlockPhi_l2_norm`, `twoBlock_eigensystem`, `twoBlock_expected_bias_eq`, and
     `twoBlockPhi_expected_bias_nonneg`.

## Result Correspondence

| Compiled Source Result (`EFP_Arxiv1.tex`) | Lean Module | Primary Lean Declarations |
| --- | --- | --- |
| Eq. (2.1)–(2.5) (finite-graph EFP bias & $\mu_n^E$) | `Basic` | `efpBias`, `avgEfpBias`, `transitionMatrix`, `efpEmpiricalMeasure`, `principalEigenvector` |
| Eq. (2.6) & $\mu_\infty$ (graphon operator & limit law) | `Basic` | `degreeFun`, `kernelOp`, `graphonOp`, `limitBiasFn`, `limitBiasMeasure` |
| Models A & B (inhomogeneous & sparse random graphs) | `Basic` | `inhomogeneousGraphMeasure`, `IsModelA`, `modelACanonicalMeasure`, `IsModelBKernel`, `modelBEdgeKernel`, `IsSparseSequence` |
| **Lemma 2.1** (finite-graph EFP) | `Basic` | `connected_avgEfpBias_nonneg`, `connected_avgEfpBias_eq_zero_iff_regular` |
| **Theorem 2.1** (weak convergence $\mu_n^E \Rightarrow \mu_\infty$) | `MainTheorem` | `efpStepL1_tendsto_zero_modelA`, `efpStepL1_tendsto_zero_modelB`, `efpEmpiricalMeasure_weak_tendsto_modelA`, `efpEmpiricalMeasure_weak_tendsto_modelB` |
| Eq. (3.13) & spectral approximation / Davis–Kahan | `SpectralTools` | `stepEmbed`, `stepProj`, `stepEmbed_comp_toEuclideanLin_comp_stepProj`, `isCompactOperator_kernelOp_of_continuous`, `davis_kahan_rank_one` |
| **Lemma 3.1** (max degree deviation) | `DegreeConcentration`, `SparseDegreeConcentration` | `degMaxDev_modelA`, `glivenkoCantelli_orderStat_tendsto`, `degMaxDev_modelB` |
| **Remark 3.1** ($L^1$ degree convergence) | `SparseDegreeConcentration` | `degDevL1_modelA`, `degDevL1_modelB` |
| **Lemma 3.2** ($\|A_n - P_n\|$) | `Concentration` | `meanAdjMatrix`, `norm_adjMatrix_sub_meanAdjMatrix_tail`, `concentrationAroundMean_modelA`, `concentrationAroundMean_modelB` |
| **Lemma 3.3** ($\lambda_1$ limit) | `SpectralConvergence` | `largestEigenvalueConvergence_modelA`, `largestEigenvalueConvergence_modelB` |
| **Lemma 3.4** ($L^2$ ratio convergence) | `SpectralConvergence` | `IsGraphonSpectralSpec`, `concreteQuadraticRankOneGraphon_isGraphonSpectralSpec`, `part1_modelA`, `part1_modelB` |
| **Lemma 3.5** ($L^2$ eigenvector convergence) | `MainTheorem` | `stepEigFn`, `part2_modelA`, `part2_modelB` |
| **Remark 3.4** (EFP significance) | `MainTheorem` | `continuous_of_graphonOp_eigen`, `efpSignificance_bound`, `efpSignificance_of_integral_lt_half_rho` |
| **Section 4.1** (`d`-regular finite graphs) | `Examples` | `dRegular_adjSpectralRadius`, `dRegular_principalEigenvector`, `dRegular_avgEfpBias_eq_zero`, `dRegular_efpSignificance` |
| **Section 4.2** (rank-1 graphons & concrete witness) | `Examples` | `rankOneGraphon`, `rankOneGraphon_expected_bias_nonneg`, `rankOneGraphon_efpSignificance_cond`, `concreteQuadraticRankOneGraphon_spec` |
| **Section 4.3** (two-block graphons) | `Examples` | `twoBlockGraphon`, `twoBlockRho_charEq`, `twoBlock_eigensystem`, `twoBlock_expected_bias_eq`, `twoBlockPhi_expected_bias_nonneg` |
