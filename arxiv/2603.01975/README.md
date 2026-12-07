# Density-Matrix Spectral Embeddings for Categorical Data: Operator Structure and Stability

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical results of **Raquel Bosch-Romeu, Antonio Falcó, and
José-Antonio Rodríguez-Gallego**, *Density-Matrix Spectral Embeddings for Categorical Data:
Operator Structure and Stability* (`arXiv:2603.01975v1`), inside
`namespace Papers.arxiv_2603_01975` under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Formalization Notes

The notes below record compiled-source statement discrepancies identified while formalizing
Raquel Bosch-Romeu, Antonio Falcó, and José-Antonio Rodríguez-Gallego,
*Density-Matrix Spectral Embeddings for Categorical Data: Operator Structure and Stability*
(`arXiv:2603.01975v1`, `DMM_paper_v1.tex`).

All three items below stem from a single classical constant-factor distinction in matrix
perturbation theory: under a **one-sided** population spectral gap
$\delta = \lambda_r(A) - \lambda_{r+1}(A) > 0$ (without restricting the perturbed eigenvalues of
$\widetilde{A}$ relative to $\lambda_r(A)$), the universal Davis–Kahan $\sin\Theta$ inequality in
the spectral norm carries a factor of $2$ (cf. Yu, Wang, and Samworth, *Biometrika* 102(2):315–323,
2015, Theorem 2; Weyl's inequality shifts $\lambda_{r+1}(\widetilde{A})$ by up to $\|E\|_2$),
whereas factor $1$ holds under a **two-sided** / cross-operator separation
$\lambda_{r+1}(\widetilde{A}) + \delta \le \lambda_r(A)$ (Davis and Kahan, *SIAM J. Numer. Anal.*
7(1):1–46, 1970). Each item is accompanied by a compiling counterexample on genuine canonical
carriers in `Papers/arxiv_2603_01975/Errata.lean` and by both the sharp factor-$2$ one-sided
theorem and the factor-$1$ two-sided theorem in `Papers/arxiv_2603_01975/SubspaceStability.lean`.

---

### 1. Theorem 5.8 (`DMM_paper_v1.tex:673–690`, `arXiv:2603.01975v1`)

- **Compiled statement**: For symmetric matrices $A, \widetilde{A} \in \mathbb{R}^{d \times d}$
  with $E := \widetilde{A} - A$, $r \in \{1, \dots, d - 1\}$, and one-sided spectral gap
  $\delta := \lambda_r(A) - \lambda_{r+1}(A) > 0$,
  \[
    \bigl\|\sin\Theta(\widetilde{U}_r, U_r)\bigr\|_2 \le \frac{\|E\|_2}{\delta}.
  \]
- **Note**: With only the one-sided gap $\lambda_r(A) - \lambda_{r+1}(A) > 0$ on $A$,
  the perturbation $E$ can simultaneously lower the $r$-th eigenvalue and raise the $(r+1)$-st
  eigenvalue, causing $\|\sin\Theta(\widetilde{U}_r, U_r)\|_2$ to exceed $\|E\|_2 / \delta$ by up
  to a factor approaching $2$.
- **Counterexample (`Errata.lean`)**: For $d = 2$, $r = 1$,
  \[
    A = \begin{pmatrix} 1 & 0 \\ 0 & 0 \end{pmatrix}, \qquad
    \widetilde{A} = \begin{pmatrix} 1/2 & 1/4 \\ 1/4 & 1/2 \end{pmatrix}, \qquad
    E = \widetilde{A} - A = \begin{pmatrix} -1/2 & 1/4 \\ 1/4 & 1/2 \end{pmatrix},
  \]
  both $A$ and $\widetilde{A}$ are symmetric, $\lambda_1(A) = 1$, $\lambda_2(A) = 0$, so
  $\delta = 1 > 0$. The unique top unit eigenvectors (up to sign) are $U_1 = (1, 0)^\top$ and
  $\widetilde{U}_1 = (1/\sqrt{2}, 1/\sqrt{2})^\top$ (corresponding to
  $\lambda_1(\widetilde{A}) = 3/4 > 1/4 = \lambda_2(\widetilde{A})$), giving
  \[
    \bigl\|\sin\Theta(\widetilde{U}_1, U_1)\bigr\|_2 = \frac{1}{\sqrt{2}},
    \qquad
    \frac{\|\widetilde{A} - A\|_2}{\delta} = \frac{\sqrt{5}}{4},
  \]
  and $\sqrt{5}/4 < 1/\sqrt{2}$ since $(\sqrt{5}/4)^2 = 5/16 < 8/16 = (1/\sqrt{2})^2$.
- **Amended statements (`SubspaceStability.lean`)**:
  - `davis_kahan_general_repaired`: under the one-sided gap $\delta = \lambda_r(A) - \lambda_{r+1}(A) > 0$,
    $\|\sin\Theta(U_r, \widetilde{U}_r)\|_2 \le 2 \|\widetilde{A} - A\|_2 / \delta$ (together with
    `davis_kahan_perturbed_gap`: $\|\sin\Theta(U_r, \widetilde{U}_r)\|_2 \le \|E\|_2 / (\delta - \|E\|_2)$
    whenever $\|E\|_2 < \delta$).
  - `davis_kahan_two_sided_gap` and `davis_kahan_cross_gap`: factor $1$ under the cross-operator
    separation $\lambda_{r+1}(\widetilde{A}) + g \le \lambda_r(A)$.

---

### 2. Theorem 5.11 (`DMM_paper_v1.tex:721–730`, `arXiv:2603.01975v1`)

- **Compiled statement**: Under Assumption 5.9, for the
  population density operator $\rho_\star = \Psi\Psi^\top / \mathrm{tr}(\Psi\Psi^\top)$ of
  categorical class profiles $p_1, \dots, p_k \in \Delta^{d-1}$ with spectral gap
  $\delta_r = \lambda_r(\rho_\star) - \lambda_{r+1}(\rho_\star) > 0$ and empirical class-normalized
  density operator $\widehat{\rho}_\star$,
  \[
    \bigl\|\sin\Theta(\widehat{U}_{\star, r}, U_{\star, r})\bigr\|_2
    \le \frac{\|\widehat{\rho}_\star - \rho_\star\|_2}{\delta_r}.
  \]
- **Note**: Theorem 5.11 directly invokes Theorem 5.8 with $A = \rho_\star$ and
  $\widetilde{A} = \widehat{\rho}_\star$. Even when both $\rho_\star$ and $\widehat{\rho}_\star$ are
  genuine class-normalized density operators arising from strictly positive categorical simplex
  profiles realized by a valid one-hot survey dataset, the factor-$1$ bound need not hold.
- **Counterexample (`Errata.lean`)**: Take $q = 1$, $m_1 = 2$ ($d = 2$), $k = 2$ classes, and
  $r = 1$. Let the population simplex profiles be
  \[
    p_1 = p_2 = \left(\frac{9}{25}, \frac{16}{25}\right) \in \Delta^1,
  \]
  and let the empirical profiles (realized by a $50$-observation valid one-hot survey dataset with
  $25$ observations per class and count matrix $F = \bigl(\begin{smallmatrix} 9 & 16 \\ 16 & 9 \end{smallmatrix}\bigr)$)
  be
  \[
    \widehat{p}_1 = \left(\frac{9}{25}, \frac{16}{25}\right), \qquad
    \widehat{p}_2 = \left(\frac{16}{25}, \frac{9}{25}\right).
  \]
  Then $\psi_1 = \psi_2 = (3/5, 4/5)^\top$, $\widehat{\psi}_1 = (3/5, 4/5)^\top$, and
  $\widehat{\psi}_2 = (4/5, 3/5)^\top$, yielding
  \[
    \rho_\star = \begin{pmatrix} 9/25 & 12/25 \\ 12/25 & 16/25 \end{pmatrix}, \qquad
    \widehat{\rho}_\star = \begin{pmatrix} 1/2 & 12/25 \\ 12/25 & 1/2 \end{pmatrix}, \qquad
    \widehat{\rho}_\star - \rho_\star = \begin{pmatrix} 7/50 & 0 \\ 0 & -7/50 \end{pmatrix}.
  \]
  Here $\rho_\star$ has eigenvalues $\lambda_1(\rho_\star) = 1$ and $\lambda_2(\rho_\star) = 0$
  ($\delta_1 = 1 > 0$) with top eigenvector $U_{\star, 1} = (3/5, 4/5)^\top$, while
  $\widehat{\rho}_\star$ has eigenvalues $49/50 > 1/50$ with top eigenvector
  $\widehat{U}_{\star, 1} = (1/\sqrt{2}, 1/\sqrt{2})^\top$. Consequently,
  \[
    \bigl\|\sin\Theta(\widehat{U}_{\star, 1}, U_{\star, 1})\bigr\|_2 = \frac{1}{5\sqrt{2}},
    \qquad
    \frac{\|\widehat{\rho}_\star - \rho_\star\|_2}{\delta_1} = \frac{7}{50},
  \]
  and $7/50 < 1/(5\sqrt{2})$ since $(7/50)^2 = 49/2500 < 50/2500 = 1/50$.
- **Amended statements (`SubspaceStability.lean`)**:
  - `davis_kahan_stability_repaired`: under `PopulationGapAssumption p r`,
    $\|\sin\Theta(U_{\star, r}, \widehat{U}_{\star, r})\|_2 \le 2 \|\widehat{\rho}_\star - \rho_\star\|_2 / \delta_r$.
  - `davis_kahan_stability_two_sided_gap`: factor $1$ under two-sided spectral separation.

---

### 3. Corollary 5.24 (`DMM_paper_v1.tex:1166–1186`, `arXiv:2603.01975v1`)

- **Compiled statement**: For the count-based operator $\rho_{\mathcal{D}}$ and class-normalized
  operator $\rho_{\mathrm{CN}}$ of a categorical count matrix $F \in \mathbb{R}^{d \times k}_{\ge 0}$
  with positive class masses $s_y > 0$, $r \le k$, and spectral gap
  $\lambda_r(\rho_{\mathrm{CN}}) > \lambda_{r+1}(\rho_{\mathrm{CN}})$,
  \[
    \bigl\|\sin\Theta\bigl(U_r^{(\mathcal{D})}, U_r^{(\mathrm{CN})}\bigr)\bigr\|_2
    \le \frac{\|\rho_{\mathcal{D}} - \rho_{\mathrm{CN}}\|_2}{\lambda_r(\rho_{\mathrm{CN}}) - \lambda_{r+1}(\rho_{\mathrm{CN}})}
    \le \frac{\|\Psi\|_2^2\,\delta_w}{\lambda_r(\rho_{\mathrm{CN}}) - \lambda_{r+1}(\rho_{\mathrm{CN}})}.
  \]
- **Note**: Corollary 5.24 applies Theorem 5.8 to $A = \rho_{\mathrm{CN}}$ and
  $\widetilde{A} = \rho_{\mathcal{D}}$ followed by Proposition 5.22.
  While the second step $\|\rho_{\mathcal{D}} - \rho_{\mathrm{CN}}\|_2 \le \|\Psi\|_2^2\,\delta_w$ holds
  with constant $1$, the first step requires factor $2$ under a one-sided gap on $\rho_{\mathrm{CN}}$;
  both stated upper bounds can be strictly smaller than
  $\|\sin\Theta(U_r^{(\mathcal{D})}, U_r^{(\mathrm{CN})})\|_2$.
- **Counterexample (`Errata.lean`)**: Consider a valid one-hot survey dataset $\mathcal{D}$ with
  $q = 1$ question of $m_1 = 3$ modalities ($d = 3$), $k = 5$ classes, $r = 2$, and $n = 25$
  observations having class counts $s = (6, 6, 3, 3, 7)$ concentrated on modalities
  $(e_1, e_1, e_2, e_2, e_3)$:
  \[
    F = \begin{pmatrix}
      6 & 6 & 0 & 0 & 0 \\
      0 & 0 & 3 & 3 & 0 \\
      0 & 0 & 0 & 0 & 7
    \end{pmatrix}.
  \]
  All class masses $s_y$ are strictly positive with total mass $S = 25$, class weights
  $w = (6/25, 6/25, 3/25, 3/25, 7/25)$, and imbalance $\delta_w = \max_y |w_y - 1/5| = 2/25$.
  The normalized amplitude matrix $\Psi$ has columns $(e_1, e_1, e_2, e_2, e_3)$, so
  $\Psi\Psi^\top = \mathrm{diag}(2, 2, 1)$ and $\|\Psi\|_2^2 = 2$. Thus
  \[
    \rho_{\mathrm{CN}} = \mathrm{diag}\!\left(\frac{2}{5}, \frac{2}{5}, \frac{1}{5}\right), \qquad
    \rho_{\mathcal{D}} = \mathrm{diag}\!\left(\frac{12}{25}, \frac{6}{25}, \frac{7}{25}\right).
  \]
  For $r = 2$, $\lambda_2(\rho_{\mathrm{CN}}) - \lambda_3(\rho_{\mathrm{CN}}) = 2/5 - 1/5 = 1/5 > 0$.
  The unique $2$-dimensional dominant eigenspace of $\rho_{\mathrm{CN}}$ is $\mathrm{span}\{e_1, e_2\}$,
  whereas $\rho_{\mathcal{D}}$ has eigenvalues $12/25 > 7/25 > 6/25$ with unique $2$-dimensional
  dominant eigenspace $\mathrm{span}\{e_1, e_3\}$, giving
  $\|\sin\Theta(U_2^{(\mathcal{D})}, U_2^{(\mathrm{CN})})\|_2 = 1$. Meanwhile,
  $\|\rho_{\mathcal{D}} - \rho_{\mathrm{CN}}\|_2 = \|\mathrm{diag}(2/25, -4/25, 2/25)\|_2 = 4/25$, so
  both right-hand sides equal
  \[
    \frac{\|\rho_{\mathcal{D}} - \rho_{\mathrm{CN}}\|_2}{\lambda_2(\rho_{\mathrm{CN}}) - \lambda_3(\rho_{\mathrm{CN}})}
    = \frac{4/25}{1/5} = \frac{4}{5} < 1,
    \qquad
    \frac{\|\Psi\|_2^2\,\delta_w}{\lambda_2(\rho_{\mathrm{CN}}) - \lambda_3(\rho_{\mathrm{CN}})}
    = \frac{2 \cdot (2/25)}{1/5} = \frac{4}{5} < 1.
  \]
- **Amended statements (`SubspaceStability.lean`)**:
  - `rho_hat_rho_embedding_equivalence_repaired`: under `0 < spectralGap (classNormDensityOp_isHermitian F) r`,
    \[
      \bigl\|\sin\Theta\bigl(U_r^{(\mathcal{D})}, U_r^{(\mathrm{CN})}\bigr)\bigr\|_2
      \le \frac{2\,\|\rho_{\mathcal{D}} - \rho_{\mathrm{CN}}\|_2}{\delta_r}
      \le \frac{2\,\|\widehat{\Psi}\|_2^2\,\delta_w}{\delta_r}.
    \]
  - `rho_hat_rho_embedding_equivalence_two_sided_gap`: factor $1$ under two-sided separation.

## Source & Attribution

- **Title**: *Density-Matrix Spectral Embeddings for Categorical Data: Operator Structure and Stability*
- **Author(s)**: Raquel Bosch-Romeu, Antonio Falcó, José-Antonio Rodríguez-Gallego
- **Copyright**: Copyright © 2026 Raquel Bosch-Romeu, Antonio Falcó, José-Antonio Rodríguez-Gallego (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2603.01975 (`arXiv:2603.01975v1`); arXiv stat.ML (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This formalization covers Sections 2–7 of `arXiv:2603.01975v1` under standard Lean axioms, with
zero external axiomatized pillars and zero conditional conjecture assumptions. Section 8 of the
preprint consists solely of empirical synthetic simulation benchmarks
(`S1`–`S4`) and contains no additional mathematical theorems or propositions.

In Subsections 5.3 and 5.6 (Theorem 5.8, Theorem 5.11, and Corollary 5.24),
the preprint states factor-`1` spectral-norm
Davis–Kahan $\sin\Theta$ bounds under only a one-sided population spectral gap
$\delta = \lambda_r(A) - \lambda_{r+1}(A) > 0$. Without a two-sided cross-operator eigenvalue
separation $\lambda_{r+1}(\widetilde{A}) + \delta \le \lambda_r(A)$, the universal one-sided bound
carries constant factor $2$ rather than $1$. Both the sharp factor-$2$ one-sided theorems and the
factor-$1$ two-sided theorems are proved in `SubspaceStability.lean`, and compiling counterexamples
on genuine categorical survey datasets and simplex profiles are provided in `Errata.lean` and
documented in `## Formalization Notes`.

## Canonical Shared Carriers

- **Probability simplex**: `Convexity.StdSimplex ℝ (Fin d)` (`Mathlib.Geometry.Convex.ConvexSpace.Defs`).
- **Quantum / operator density matrices & PSD**: `Matrix.IsDensityMatrix`
  (`PaperLib.InformationTheory.QuantumEntropy.Gibbs`), `Matrix.PosSemidef`, `Matrix.IsHermitian`.
- **Hellinger & Bhattacharyya divergences**: `InformationTheory.bhattacharyyaCoeff`
  (`PaperLib.InformationTheory.ChannelCoding.Basic`), `InformationTheory.hellingerAffinity`, and
  `InformationTheory.hellingerSq` (`PaperLib.InformationTheory.KullbackLeibler.DivergenceBounds`).
- **Orthonormal frames, principal angles & orthogonal Procrustes**: `Matrix.IsOrthonormalCols`
  (`PaperLib.LinearAlgebra.TensorProduct.ModeProduct`), `Matrix.spectralNorm`
  (`PaperLib.Analysis.Matrix.SingularSubspacePerturbation`), `Matrix.exists_real_svd`
  (`PaperLib.Analysis.Matrix.OrthogonalProcrustes`), `Submodule.projectionGap`,
  `Submodule.directedProjectionGap`, and `Submodule.principalSines`
  (`TauCeti.Analysis.InnerProductSpace.Projection.*`).
- **Sub-Gaussian concentration & multivariate Lebesgue integration**:
  `ProbabilityTheory.HasSubgaussianMGF` (`Mathlib.Probability.Moments.SubGaussian`),
  `HasSubgaussianMGF.measureReal_abs_ge_le_two_mul_exp`
  (`PaperLib.Probability.Concentration.BoundedMomentsMGF`), `PMF.toMeasure`, `Measure.pi`, and
  Bochner integration on `EuclideanSpace ℝ (Fin r)` with `MeasureTheory.volume`.

## Section-to-Module Mapping

| Source Section (`DMM_paper_v1.tex`) | Module | Principal Formalized Results |
|:--- |:--- |:--- |
| Sec. 2 & Sec. 3 | `Papers/arxiv_2603_01975/CategoricalData.lean` | Blockwise one-hot survey space (`surveyBlockSpace`, `surveyConcatSpace`, `sum_surveyConcatSpace`, `norm_surveyConcatSpace`), outer-product encoding (`tensorEncode`), frequency aggregation (`freqVector`, `freqMatrix`), amplitude lifting (`amplitudeMatrix`), density operator (`densityMatrix`, `datasetDensityMatrix`), density-matrix axioms (`densityMatrix_isDensityMatrix`, `datasetDensityMatrix_isDensityMatrix`), and intrinsic rank bound (`densityMatrix_rank_le`, `datasetDensityMatrix_rank_le`). |
| Sec. 4 & Sec. 7 | `Papers/arxiv_2603_01975/SpectralEmbedding.lean` | Spectral decomposition (`densityMatrix_spectral_decomp`), normalized survey vector (`normalizedSurveyVec`, `norm_normalizedSurveyVec`), truncated spectral embedding (`latentEmbed`) and unit-ball support constraint (`norm_latentEmbed_le_one`), surrogate dataset (`surrogateDataset`, `surrogateTensorSet`), Gram spectral equivalence (`filter_map_eigenvalues_transpose_mul_self`, `sortedEigenvalue_mul_transpose_eq_transpose_mul`, `rank_mul_transpose_eq_rank_transpose_mul`, `densityMatrix_eigenpair_of_gram`, `mul_transpose_eq_gramLiftBasis_recon`), DMM projection (`dmmProjection`), and sparse vs dense operation-count bounds (`gramSpectralCost_lt_dense_of_lt`, `trainingSparseCost_le_dense`, `querySparseCost_le_dense`). |
| Subsec. 5.1, 5.2, & 5.5 | `Papers/arxiv_2603_01975/HellingerGeometry.lean` | Class-normalized simplex profiles (`classProfileSimplex`), amplitude profiles (`amplitudeProfileMatrix`), class-normalized density operator (`classNormDensityOp`, `simplexDensityOp`, `classNormDensityOp_eq_secondMomentOp`, `centeredCovarianceOp`), Bhattacharyya affinity and Hellinger distance (`bhattacharyyaAffinity`, `hellingerDist`, `hellingerDist_eq_sqrt_one_sub_bc`, links to `hellingerAffinity` and `hellingerSq`), Hellinger Gram matrix and PSD kernel (`hellingerGram_eq_kernel`, `hellingerKernel_posSemidef`, `hellingerGram_posSemidef`), and two-class boundary characterizations (`bhattacharyya_eq_one_iff`, `bhattacharyya_eq_zero_of_disjoint`). |
| Subsec. 5.3 & 5.6 | `Papers/arxiv_2603_01975/SubspaceStability.lean` | Principal-angle norm (`sinThetaNorm`), dominant spectral subspaces (`IsTopSpectralSubspace`), two-sided and repaired one-sided Davis–Kahan bounds (`davis_kahan_two_sided_gap`, `davis_kahan_general_repaired`, `davis_kahan_stability_two_sided_gap`, `davis_kahan_stability_repaired`), orthogonal coordinate alignment with $C = \sqrt{2}$ (`exists_orthogonal_sub_le_sqrt_two_mul_sinTheta`, `latent_coordinate_stability`), exact operator decomposition (`exact_relation_rho_hat_rho`), balanced equivalence (`balanced_equivalence`), imbalance deviation bound (`operator_deviation_bound`), and repaired embedding equivalence (`rho_hat_rho_embedding_equivalence_repaired`). |
| Subsec. 5.4 | `Papers/arxiv_2603_01975/MultinomialConcentration.lean` | Uniform profile positivity (`HasMinProfilePositivity`), factor-to-operator perturbation (`amplitudeDensityOp_sub_norm_le`), square-root Lipschitz transfer (`l2_opNorm_amplitudeMatrixFromFn_sub_le`), finite-sample multinomial concentration (`hoeffding_empProfile_coord`, `rho_perturbation_multinomial`, `rho_perturbation_multinomial_supNorm`), and i.i.d. one-hot survey specialization (`rho_perturbation_survey`). |
| Sec. 6 | `Papers/arxiv_2603_01975/LatentKDE.lean` | Class-conditional latent clouds (`latentCloudSet`, `latentCloudSet_subset_closedBall`), multivariate KDE (`kdeEstimator`, `kdeClassDensity`) and unit-integral density properties (`kdeClassDensity_nonneg_and_integral_eq_one`), empirical priors (`empiricalPrior`, `sum_empiricalPrior`), MAP / ML / log-posterior classifiers (`IsMapLabel`, `mapClassifyLatent`, `mapClassifySurvey`, `isMapLabel_uniformPrior_iff_isMaxLikelihoodLabel`, `isMapLabel_iff_isLogMapLabel`), and Bayes risk optimality (`misclassificationRisk_le_of_isMapLabel`, `misclassificationRisk_mapLabelLatent_le`). |
| Formalization notes Counterexamples | `Papers/arxiv_2603_01975/Errata.lean` | Genuine-carrier counterexamples `not_davis_kahan_general_factor_one`, `not_davis_kahan_stability_factor_one`, and `not_rho_hat_rho_embedding_equivalence_factor_one` accompanying `## Formalization Notes`. |
