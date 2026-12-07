# Bridging Differential Privacy and Random Triangles

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Bridging Differential Privacy and Random Triangles*
- **Author(s)**: Tianxi Ji
- **Copyright**: Copyright © 2026 Tianxi Ji (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2608.01412 (`arXiv:2608.01412v1`); arXiv cs.IT (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This directory contains a Lean 4 formalization of Tianxi Ji's preprint *Bridging Differential Privacy and Random Triangles* (`arXiv:2608.01412v1`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). All paper-specific definitions, lemmas, propositions, theorems, and corollaries are placed inside `namespace Papers.arxiv_2608_01412` and built on canonical Mathlib, TauCeti, and PaperLib carriers (`EuclideanSpace ℝ (Fin M)`, `Matrix`, `Matrix.FullSVD`, `LinearMap.singularValues`, `MeasureTheory.Measure`, `MeasureTheory.llr`, `ProbabilityTheory.multivariateGaussian`, `ProbabilityTheory.gaussianReal`, `TauCeti.Probability.chiSquaredMeasure`, `InformationTheory.IsDifferentiallyPrivate`, `InformationTheory.AdjacentDatasets`, and `Real.arctan2`).

Three mathematical discrepancies in the preprint are documented with compiling Lean counterexample witnesses and proved in corrected form in [Formalization Notes](#formalization-notes):
- **Sign errors in Corollary 1 and Corollary 2**: proved in sign-corrected form (`gaussianPLRVFormula_eq_simplexPLRVFormula`, `gaussianPLRVFormula_eq_hemispherePLRVFormula`), alongside explicit interior counterexamples to the printed expressions.
- **Column-space vs. row-space Gram matrices and SVD transpose convention (Eq. (9), Eq. (10), Proposition 2, Proposition 3, Theorem 4.2, Corollary 2)**: Eq. (9) places the rotation matrix in the $\mathbf{V}^\top$ slot with the transpose of the convention used in Proposition 2 and Appendix A.4; Proposition 2 (`colGramNorm_hemisphere_coords`) is proved for the column-space Gram matrix `colGramNorm` via `PaperLib.Analysis.Matrix.CompactSVD`, whereas Proposition 3, Theorem 4.2, and Corollary 2 are formalized for the corrected row-space coordinates `noiseToHemisphere` (`rowGramNorm`) used in Appendices A.5 and A.6 (and fail under `colGramNorm`'s longitude $\theta_{\mathrm{col}}$, as proved in `colGramNorm_longitude_fails_hemispherePLRV_example`). Because `rowGramNorm` and `colGramNorm` share the same ordered singular values $(\sigma_1, \sigma_2)$ and determinant, Proposition 4 holds identically for both conventions (`triangleHeight_eq_hemisphereHeight_singularValues`, `singularValues_equatorial_drift`).

## Module Structure

- [Papers/arxiv_2608_01412.lean](Papers/arxiv_2608_01412/): Entry module re-exporting all eight paper submodules below.
- [Basic.lean](Papers/arxiv_2608_01412/Basic.lean): Closed-triangle geometry for additive perturbations, Frobenius-normalized $M \times 3$ triangle matrix $\widetilde{\triangle}$ and simplex coordinates $(x, y, z)$, parallel/orthogonal noise decomposition $\mathbf{n} = n_\parallel \bm{v}/\|\bm{v}\|_2 + \mathbf{n}_\perp$ with independent $(\mathcal{N}(0, \sigma^2), \sigma^2 \chi^2_{M-1})$ laws, almost-sure nonvanishing of $\mathbf{n}_\perp$ for $M \ge 2$, bridge to `MeasureTheory.llr`, `ProbabilityTheory.multivariateGaussian`, and Dwork--Roth $(\varepsilon, \delta)$-differential privacy, and a 2D open-diffeomorphism Lebesgue density pushforward theorem.
- [Simplex.lean](Papers/arxiv_2608_01412/Simplex.lean): View 1 embedding normalized triangles into the simplex plane $x + y + z = 1$, rotated elliptical support $\mathcal{S}_{\mathrm{ell}}$, almost-sure support containment, open diffeomorphism $(a, r^2) \leftrightarrow (x, y)$, exact joint Lebesgue density $f_{X,Y}(x, y)$ (Theorem 4.1), and simplex PLRV reconstruction together with an interior counterexample and sign correction for Corollary 1.
- [HelmertGram.lean](Papers/arxiv_2608_01412/HelmertGram.lean): $3 \times 2$ orthonormal Helmert contrast matrix $\mathbf{H}$ and outer-Gram invariance $(\widetilde{\triangle}\mathbf{H})(\widetilde{\triangle}\mathbf{H})^\top = \widetilde{\triangle}\widetilde{\triangle}^\top$, canonical `Matrix.FullSVD` / `LinearMap.singularValues` bridge proving shared singular values $(\sigma_1, \sigma_2)$ with $\sigma_1^2 + \sigma_2^2 = 1$, SVD Gram bijection $(\theta, \phi)$ for `colGramNorm` (Proposition 2), separation between column-space `colGramNorm` and row-space `rowGramNorm` with equal-determinant proof and separation witness.
- [HemisphereDiffeo.lean](Papers/arxiv_2608_01412/HemisphereDiffeo.lean): Open diffeomorphism $(n_\parallel, n_\perp) \leftrightarrow (\theta, \phi)$ between the branch-cut noise half-plane and $(0, 2\pi) \times (0, \pi/2)$ with trigonometric bridge to `rowGramNorm`, explicit Fréchet derivative and inverse Jacobian determinant (Proposition 3, row-space `noiseToHemisphere`), and normalized noise energy factor $\Phi(\theta, \phi)$.
- [HemisphereDensity.lean](Papers/arxiv_2608_01412/HemisphereDensity.lean): Exact joint Lebesgue density $f(\theta, \phi)$ on $(0, 2\pi) \times (0, \pi/2)$ (Theorem 4.2, row-space `noiseToHemisphere`), hemisphere PLRV reconstruction, `MeasureTheory.llr` bridge, interior sign-error witness for Corollary 2, and concrete failure witness `colGramNorm_longitude_fails_hemispherePLRV_example` showing `colGramNorm`'s longitude fails Corollary 2 and Proposition 3.
- [NoiseConcentration.lean](Papers/arxiv_2608_01412/NoiseConcentration.lean): Dimension-uniform Chebyshev tail bounds and simultaneous high-probability bounds for $n_\parallel$ and $\|\mathbf{n}_\perp\|_2^2$ across all $M \ge 2$ and $\bm{v} \ne \mathbf{0}$.
- [SimplexAsymptotics.lean](Papers/arxiv_2608_01412/SimplexAsymptotics.lean): Deterministic rate bounds and high-dimensional simplex collapse $M x_M \xrightarrow{p} \Delta^2 / (2\sigma^2)$, $x_M = \Theta_p(1/M)$, $y_M = \frac{1}{2} + O_p(1/M)$, $z_M = \frac{1}{2} + O_p(1/M)$, and $(x_M, y_M, z_M) \xrightarrow{p} (0, 1/2, 1/2)$ (Proposition 1, Part 2).
- [HemisphereAsymptotics.lean](Papers/arxiv_2608_01412/HemisphereAsymptotics.lean): Spectral latitude/height definitions with bridges to `noiseToHemisphere`, `rowGramNorm`, `colGramNorm`, and the actual ordered singular values $(\sigma_1, \sigma_2)$ of `normalizedTriangle`, deterministic $O(1/M)$ band bounds, and equatorial drift at polynomial rate $M^{-1/2}$ with $O_p(1/M)$ band concentration (Proposition 4).

Supporting general-purpose Gaussian mechanism, indistinguishability, likelihood-ratio, polar-coordinate, and singular-value foundations are imported directly from:
- [`InformationTheory.IsDifferentiallyPrivate`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/InformationTheory/DifferentialPrivacy/Indistinguishability.lean)
- [`InformationTheory.isDifferentiallyPrivate_gaussianEuclidean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/InformationTheory/DifferentialPrivacy/MultivariateGaussianMechanism.lean)
- [`ProbabilityTheory.rnDeriv_multivariateGaussian_eq_likelihoodRatio`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Probability/Distributions/GaussianLikelihoodRatio.lean)
- [`Real.arctan2`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Geometry/Euclidean/AnnularSector.lean)
- [`Matrix.FullSVD`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Analysis/Matrix/CompactSVD.lean)

## Statement-to-Declaration Correspondence

| Source Reference (`arXiv:2608.01412v1`) | Lean Declaration(s) | Module |
| :--- | :--- | :--- |
| Definition 1 | `InformationTheory.IsDifferentiallyPrivate` | `PaperLib` |
| Theorem 3.1 | `InformationTheory.isDifferentiallyPrivate_gaussianEuclidean`, `gaussianMechanism_isDifferentiallyPrivate` | `PaperLib`, `Basic.lean` |
| Definition 2, Eqs. (1) & (2) | `gaussianPLRVFormula`, `log_gaussian_exp_ratio_eq_plrv`, `gaussianPLRVFormula_eq_norm_sq_diff`, `ae_llr_gaussianMechanism_eq_plrv`, `map_llr_gaussianMechanism_eq` | `Basic.lean` |
| Eqs. (3), (4), (5) | `triangle_closed_iff`, `normalizedTriangle`, `simplexCoords`, `normalizedTriangle_col_sum_zero`, `normalizedTriangle_frobSq_eq_one`, `normalizedTriangle_col_norm_sq`, `simplexCoords_sum_eq_one`, `simplexCoords_pos` | `Basic.lean` |
| Orthogonal decomposition & Appendix A.1 | `noiseParallel`, `noiseOrth`, `noiseOrthNormSq`, `triangleFrobSq_eq_decomp`, `simplexCoords_eq_decomp`, `hasLaw_noiseParallel_and_orthNormSq`, `ae_noiseOrthNormSq_pos`, `ae_noiseOrth_ne_zero`, `ae_noiseOrth_sub_ne_zero` | `Basic.lean` |
| Theorem 4.1 & Eqs. (6), (7) | `simplexInvP`, `simplexInvQ`, `simplexForward`, `simplexInv`, `hasFDerivAt_simplexInv`, `det_simplexInvFDeriv`, `simplexJointPDF`, `hasLaw_simplexCoords_2d` | `Simplex.lean` |
| Corollary 1 & Eq. (8) (sign-corrected) | `simplexPLRVFormula`, `gaussianPLRVFormula_eq_simplexPLRVFormula`, `ae_llr_gaussianMechanism_eq_simplexPLRVFormula`, `simplexPLRVPaperFormula`, `simplexPLRVPaperFormula_ne_gaussianPLRVFormula_example` | `Simplex.lean` |
| Proposition 1, Part 1 (elliptical support) | `simplexEllipticalSupport`, `mem_simplexEllipticalSupport_iff`, `isOpen_simplexEllipticalSupport`, `simplexInvQ_pos_iff`, `simplexCoords_mem_ellipticalSupport`, `ae_simplexCoords_mem_ellipticalSupport` | `Simplex.lean` |
| Helmert reduction & Eq. (10) (Eq. (9) bridge) | `helmertMatrix`, `helmertMatrix_transpose_mul_self`, `helmertMatrix_transpose_mul_ones`, `helmertMatrix_mul_transpose`, `normalizedTriangle_mul_helmert_gram`, `normalizedTriangle_mul_helmert_singularValues_eq`, `normalizedTriangle_singularValues_eq_zero_of_two_le`, `normalizedTriangle_leading_singularValues_sq_sum`, `hemisphereLongitude`, `hemisphereHeight`, `hemisphereLatitude` | `HelmertGram.lean` |
| Proposition 2 & Appendix A.4 (`colGramNorm`) | `svdGramMatrix`, `svdGramMatrix_diag_sub`, `svdGramMatrix_two_mul_offDiag`, `svdGramMatrix_trace`, `svdGramMatrix_det`, `svdGramMatrix_hemisphere_coords`, `rowGramUnnorm`, `rowGramNorm`, `colGramNorm`, `colGramNorm_trace`, `colGramNorm_diag_sub`, `colGramNorm_two_mul_offDiag`, `colGramNorm_det`, `colGramNorm_ne_rowGramNorm_example`, `exists_svdGramMatrix_eq_colGramNorm`, `colGramNorm_hemisphere_coords`, `hemisphereHeight_singularValues_eq`, `hemisphereLatitude_singularValues_eq` | `HelmertGram.lean` |
| Proposition 3 & Eq. (11) (row-space `noiseToHemisphere`) | `hemisphereRect`, `noiseHemisphereDomain`, `hemisphereToNoise`, `noiseToHemisphere`, `noiseToHemisphere_trig_formulas`, `rowGramNorm_hemisphere_coords`, `hemisphereToNoise_mem_domain`, `noiseToHemisphere_mem_rect`, `hemisphereToNoise_left_inv`, `hemisphereToNoise_right_inv`, `hasFDerivAt_hemisphereToNoise`, `det_hemisphereToNoiseFDeriv` | `HemisphereDiffeo.lean` |
| Theorem 4.2 (row-space `noiseToHemisphere`; fails for `colGramNorm` per [Formalization Notes](#formalization-notes)) | `hemispherePhi`, `noiseEnergy_eq_hemispherePhi`, `hemisphereJointPDF`, `hasLaw_hemisphereCoords` | `HemisphereDiffeo.lean`, `HemisphereDensity.lean` |
| Corollary 2 (sign-corrected & row-space `noiseToHemisphere`; `colGramNorm` failure witness) | `hemispherePLRVFormula`, `gaussianPLRVFormula_eq_hemispherePLRVFormula`, `ae_llr_gaussianMechanism_eq_hemispherePLRVFormula`, `hemispherePLRVPaperFormula`, `hemispherePLRVPaperFormula_ne_gaussianPLRVFormula_example`, `colGramNorm_longitude_fails_hemispherePLRV_example` | `HemisphereDensity.lean` |
| Noise concentration (Appendices A.3, A.8) | `prob_abs_noiseParallel_gt_le`, `prob_abs_noiseOrthNormSq_sub_le`, `exists_highProb_noise_bounds` | `NoiseConcentration.lean` |
| Proposition 1, Part 2 | `simplexCoords_asymptotic_bounds`, `simplexCoords_high_dim_collapse` | `SimplexAsymptotics.lean` |
| Proposition 4 (shared singular values) | `triangleLatSin`, `triangleLat`, `triangleHeight`, `triangleLat_eq_noiseToHemisphere`, `triangleLatSin_eq_sin_noiseToHemisphere`, `triangleHeight_eq_sqrt_det_rowGramNorm`, `triangleHeight_eq_sqrt_det_colGramNorm`, `triangleHeight_eq_hemisphereHeight_singularValues`, `triangleLatSin_eq_two_mul_singularValues`, `triangleLat_eq_hemisphereLatitude_singularValues`, `hemisphere_asymptotic_bounds`, `hemisphere_equatorial_drift_and_band_concentration`, `singularValues_equatorial_drift` | `HemisphereAsymptotics.lean` |

## Verification

Build and audit the full formalization with:

```bash
lake build
lake exe runLinter --no-build
lake exe module-system Papers.arxiv_2608_01412
lake exe axioms --module Papers.arxiv_2608_01412
```

## Formalization Notes

This section documents mathematical sign and matrix-convention discrepancies identified while
formalizing Tianxi Ji, *Bridging Differential Privacy and Random Triangles*, `arXiv:2608.01412v1`
(<https://arxiv.org/abs/2608.01412>).

### 1. Sign Discrepancy in Simplex PLRV Reconstruction (Corollary 1)

- **Compiled source location**: `sections/3_tasks_t1.tex`, lines 213–218
  (Corollary 1, Eq. (8)), and proof in
  `sections/appendix.tex`, lines 109–128 (Appendix A.2), in `arXiv:2608.01412v1`.
- **Discrepancy**: In Eq. (1) (`sections/1_intro.tex`, lines 21–45), the privacy
  loss random variable for the Gaussian mechanism $\mathcal{M}(\bm{x}) = f(\bm{x}) + \mathbf{n}$
  with $\mathbf{n} \sim \mathcal{N}(\mathbf{0}, \sigma^2 \mathbf{I}_M)$ and
  $\bm{v} = f(\bm{x}) - f(\bm{x}')$ is defined as
  $$\mathrm{PLRV} = \ln \frac{\exp\!\bigl(-\|\mathcal{M}(\bm{x}) - f(\bm{x})\|_2^2 / (2\sigma^2)\bigr)}{\exp\!\bigl(-\|\mathcal{M}(\bm{x}) - f(\bm{x}')\|_2^2 / (2\sigma^2)\bigr)} = \frac{\|\mathbf{n} + \bm{v}\|_2^2 - \|\mathbf{n}\|_2^2}{2\sigma^2} = \frac{\langle \mathbf{n}, \bm{v} \rangle}{\sigma^2} + \frac{\|\bm{v}\|_2^2}{2\sigma^2}.$$
  Expressing this quantity in terms of the simplex coordinates $x = \|\bm{v}\|_2^2 / S =
  (\Delta_2 f)^2 / S$, $y = \|\mathbf{n}\|_2^2 / S$, and $z = \|\mathbf{n} + \bm{v}\|_2^2 / S =
  1 - x - y$ gives
  $$\mathrm{PLRV} = \frac{S(z - y)}{2\sigma^2} = \frac{(\Delta_2 f)^2}{2\sigma^2 x}\bigl((1 - x - y) - y\bigr) = \frac{(\Delta_2 f)^2}{2\sigma^2} \cdot \frac{1 - x - 2y}{x}.$$
  In Appendix A.2 (`sections/appendix.tex`, line 123), the derivation
  starts from $-\frac{1}{2\sigma^2}(\|\bm{v}\|_2^2 + 2\langle \mathbf{n}, \bm{v} \rangle)$ with
  an extraneous leading minus sign, resulting in the negated expression
  $$L_{\mathrm{paper}}(x, y) = \frac{(\Delta_2 f)^2}{2\sigma^2} \cdot \frac{x + 2y - 1}{x} = -L(x, y)$$
  in Eq. (8).
- **Counterexample**: Take $M = 2$, $\bm{v} = (1, 0)$ (so $\Delta_2 f = \|\bm{v}\|_2 = 1$),
  $\mathbf{n} = (1, 1)$ (so $S = 8$, $\|\mathbf{n}_\perp\|_2 = 1 > 0$), and $\sigma = 1$. Then
  $(x, y) = (1/8, 1/4)$ lies strictly inside the open elliptical support
  $\mathcal{S}_{\mathrm{ell}}$, and Eq. (1) gives $\mathrm{PLRV} = 3/2$, whereas
  Eq. (8) evaluates to $-3/2$. This interior counterexample is proved under
  standard Lean axioms in
  `Papers.arxiv_2608_01412.simplexPLRVPaperFormula_ne_gaussianPLRVFormula_example`
  (`Papers/arxiv_2608_01412/Simplex.lean`).
- **Repaired formalization**: `Papers.arxiv_2608_01412.gaussianPLRVFormula_eq_simplexPLRVFormula`
  and `Papers.arxiv_2608_01412.ae_llr_gaussianMechanism_eq_simplexPLRVFormula` in
  `Papers/arxiv_2608_01412/Simplex.lean` prove the corrected identity
  $$\mathrm{PLRV} = \frac{\|\bm{v}\|_2^2}{2\sigma^2} \cdot \frac{1 - x - 2y}{x}.$$

### 2. Sign Discrepancy in Hemisphere PLRV Reconstruction (Corollary 2)

- **Compiled source location**: `sections/insights.tex`, lines 26–31
  (Corollary 2), and proof in `sections/appendix.tex`, lines 426–433
  (Appendix A.7), in `arXiv:2608.01412v1`.
- **Discrepancy**: Substituting the inverse coordinate formula $n_\parallel =
  \frac{\sqrt{3}\Delta_2 f}{2}\cot\phi\sin\theta - \frac{\Delta_2 f}{2}$ from Proposition 3
  into Eq. (1) yields
  $$\mathrm{PLRV}(\theta, \phi) = \frac{(\Delta_2 f)^2 + 2(\Delta_2 f) n_\parallel}{2\sigma^2} = \frac{\sqrt{3}(\Delta_2 f)^2}{2\sigma^2}\cot\phi\sin\theta.$$
  In Appendix A.7 (`sections/appendix.tex`, line 429), the derivation
  again begins with $-\frac{1}{2\sigma^2}(\|\bm{v}\|_2^2 + 2(\Delta_2 f) n_\parallel)$, producing
  the negated formula
  $$\mathrm{PLRV}_{\mathrm{paper}}(\theta, \phi) = -\frac{\sqrt{3}(\Delta_2 f)^2}{2\sigma^2}\cot\phi\sin\theta = -\mathrm{PLRV}(\theta, \phi)$$
  in Corollary 2.
- **Counterexample**: Take $M = 2$, $\bm{v} = (1, 0)$ (so $\Delta_2 f = \|\bm{v}\|_2 = 1$),
  $\mathbf{n} = (1, 1)$ (so $n_\parallel = 1$ and $n_\perp = 1 > 0$), and $\sigma = 1$. Then the
  induced hemisphere coordinates $(\theta, \phi)$ lie strictly inside the open coordinate rectangle
  $(0, 2\pi) \times (0, \pi/2)$ (`hemisphereRect`), and Eq. (1) gives
  $\mathrm{PLRV} = 3/2$, whereas Corollary 2's printed formula evaluates to $-3/2$. This
  counterexample is proved under standard Lean axioms in
  `Papers.arxiv_2608_01412.hemispherePLRVPaperFormula_ne_gaussianPLRVFormula_example`
  (`Papers/arxiv_2608_01412/HemisphereDensity.lean`).
- **Repaired formalization**: `Papers.arxiv_2608_01412.gaussianPLRVFormula_eq_hemispherePLRVFormula`
  and `Papers.arxiv_2608_01412.ae_llr_gaussianMechanism_eq_hemispherePLRVFormula` in
  `Papers/arxiv_2608_01412/HemisphereDensity.lean` prove the corrected identity
  $$\mathrm{PLRV} = \frac{\sqrt{3}\|\bm{v}\|_2^2}{2\sigma^2}\cot\phi\sin\theta.$$

### 3. Column-Space vs. Row-Space Gram Matrix Convention and SVD Transpose Slip (Eq. (9), Eq. (10), Proposition 2, Proposition 3, Theorem 4.2, Corollary 2)

- **Compiled source location**: `sections/spheretool.tex`, lines 53–65 (Eq. (9)),
  lines 79–85 (Eq. (10)), lines 122–155 (Proposition 2), lines
  158–185 (Proposition 3), and lines 193–203 (Theorem 4.2);
  `sections/insights.tex`, lines 26–31 (Corollary 2); and
  `sections/appendix.tex`, lines 247–292 (Appendix A.4, Gram matrix expansion at
  lines 255–265), lines 297–375 (Appendix A.5, normalized-to-unnormalized Gram matrix relation at
  lines 336–344), lines 377–423 (Appendix A.6), and lines 426–433
  (Appendix A.7), in `arXiv:2608.01412v1`.
- **Discrepancies**:
  1. **Transpose slip in Eq. (9) vs. Proposition 2**: `sections/spheretool.tex` (lines 55–64,
     Eq. (9)) writes $\widetilde{\triangle}\mathbf{H} = \mathbf{I}\mathbf{\Sigma}\mathbf{V}^\top$
     with the matrix $\begin{bmatrix}\cos\alpha & -\sin\alpha \\ \sin\alpha & \cos\alpha\end{bmatrix}$
     substituted into the $\mathbf{V}^\top$ position, whereas Proposition 2
     (lines 137–145) and Appendix A.4 (`appendix.tex`, lines 255–265) expand
     $\mathbf{G} = (\widetilde{\triangle}\mathbf{H})^\top
     (\widetilde{\triangle}\mathbf{H}) = \mathbf{V}\mathrm{diag}(\sigma_1^2, \sigma_2^2)
     \mathbf{V}^\top$ using $\mathbf{V} = \begin{bmatrix}\cos\alpha & -\sin\alpha \\ \sin\alpha &
     \cos\alpha\end{bmatrix}$ (so $\mathbf{V}^\top = \begin{bmatrix}\cos\alpha & \sin\alpha \\
     -\sin\alpha & \cos\alpha\end{bmatrix}$). That convention yields $\mathbf{G}_{11} -
     \mathbf{G}_{22} = \cos\phi\cos(2\alpha)$ and $2\mathbf{G}_{12} = \cos\phi\sin(2\alpha)$.
     `Papers.arxiv_2608_01412.svdGramMatrix` follows Proposition 2 and Appendix A.4.
  2. **Column-space vs. row-space Gram matrix and downstream failure under Eq. (10)**:
     Proposition 2 defines the normalized $2 \times 2$ column-space
     Gram matrix $\mathbf{G}_{\mathrm{col}} = (\widetilde{\triangle}\mathbf{H})^\top
     (\widetilde{\triangle}\mathbf{H})$ (right-singular matrix
     $\mathbf{V}\mathrm{diag}(\sigma_1^2, \sigma_2^2)\mathbf{V}^\top$), whose entries satisfy
     $(\mathbf{G}_{\mathrm{col}})_{11} - (\mathbf{G}_{\mathrm{col}})_{22} = 1 - 3z$ and
     $2(\mathbf{G}_{\mathrm{col}})_{12} = \sqrt{3}(x - y)$.
     In Appendix A.5, the proof instead forms the $2 \times 3$ local-plane
     triangle matrix $\mathbf{Y}$ in the orthonormal $(\bm{v}/\|\bm{v}\|_2,
     \mathbf{n}_\perp/\|\mathbf{n}_\perp\|_2)$ frame and computes the normalized $2 \times 2$
     row-space (left-singular) Gram matrix $\mathbf{G}_{\mathrm{row}} = \mathbf{G}_{\mathrm{un}} /
     \mathrm{Tr}(\mathbf{G}_{\mathrm{un}})$ with $\mathbf{G}_{\mathrm{un}} = \mathbf{Y}\mathbf{Y}^\top$,
     asserting in lines 332–344 that $\mathbf{G}_{\mathrm{row}}$
     coincides with $\mathbf{G}_{\mathrm{col}}$ and deriving the $(\theta, \phi)$ coordinate map
     of Proposition 3 (`noiseToHemisphere`) from
     $\mathbf{G}_{\mathrm{row}}$. Because $\mathbf{G}_{\mathrm{col}}$ and
     $\mathbf{G}_{\mathrm{row}}$ share the same nonzero singular values $\sigma_1 \ge \sigma_2 \ge 0$,
     they have identical traces ($\mathrm{Tr} = 1$) and identical determinants
     ($\det = \sigma_1^2 \sigma_2^2$, hence identical latitude $\phi$ and height $h$ in
     Proposition 4), **but they are not the same matrix in general**.
     Consequently, although Theorem 4.2 (`spheretool.tex:194`) defines
     $(\theta, \phi)$ "as in Eq. (10)" (which comes from Eq. (9)
     and Proposition 2's $\mathbf{G}_{\mathrm{col}}$) and Proposition 3 / Corollary 2 inherit that
     coordinate convention, **Proposition 3, Theorem 4.2, and Corollary 2 hold for the row-space
     longitude $\theta_{\mathrm{row}}$ (`noiseToHemisphere`, derived from $\mathbf{G}_{\mathrm{row}}$
     in Appendices A.5 and A.6) and fail under
     Proposition 2's column-space longitude $\theta_{\mathrm{col}}$ (`colGramNorm`)**. (Indeed, in
     the high-dimensional limit $M \to \infty$ where $(x, y, z) \to (0, 1/2, 1/2)$,
     $(\mathbf{G}_{\mathrm{col}})_{11} - (\mathbf{G}_{\mathrm{col}})_{22} \to -1/2$ and
     $2(\mathbf{G}_{\mathrm{col}})_{12} \to -\sqrt{3}/2$ so $\theta_{\mathrm{col}} \to 4\pi/3$,
     whereas $\theta_{\mathrm{row}} \to \pi$.)
- **Counterexamples**:
  1. **Matrix non-equality**: At $M = 2$, $\bm{v} = (1, 0)$, and $\mathbf{n} = (1, 1)$,
     $(\mathbf{G}_{\mathrm{col}})_{11} - (\mathbf{G}_{\mathrm{col}})_{22} = 1 - 3(5/8) = -7/8$,
     whereas $(\mathbf{G}_{\mathrm{row}})_{11} - (\mathbf{G}_{\mathrm{row}})_{22} = 1/2$. Proved
     under standard Lean axioms in
     `Papers.arxiv_2608_01412.colGramNorm_ne_rowGramNorm_example`
     (`Papers/arxiv_2608_01412/HelmertGram.lean`).
  2. **Downstream failure of Proposition 3 & Corollary 2 under $\theta_{\mathrm{col}}$**: At
     $M = 2$, $\bm{v} = (1, 0)$, $\mathbf{n} = (1, 1)$, and $\sigma = 1$, there exists a genuine
     pair $(\theta_{\mathrm{col}}, \phi) \in (0, 2\pi) \times (0, \pi/2)$ satisfying Proposition 2's
     column-space equations for `colGramNorm`, and for *every* $(\theta_{\mathrm{col}}, \phi)$
     satisfying those equations, the hemisphere PLRV formula evaluates to $-\sqrt{3}/4 \ne 3/2 =
     \mathrm{PLRV}(\bm{v}, \mathbf{n}, 1)$ and the inverse diffeomorphism `hemisphereToNoise`
     evaluates to $(-\sqrt{3}/4 - 1/2, 15/4) \ne (1, 1) = (n_\parallel, n_\perp)$. Proved under
     standard Lean axioms in
     `Papers.arxiv_2608_01412.colGramNorm_longitude_fails_hemispherePLRV_example`
     (`Papers/arxiv_2608_01412/HemisphereDensity.lean`).
- **Formalized resolution**:
  - `Papers/arxiv_2608_01412/HelmertGram.lean` separates `colGramNorm` and `rowGramNorm`,
    constructs the canonical SVD bridge via `PaperLib.Analysis.Matrix.CompactSVD`
    (`normalizedTriangle_mul_helmert_singularValues_eq`, `exists_svdGramMatrix_eq_colGramNorm`,
    `colGramNorm_hemisphere_coords`, `hemisphereHeight_singularValues_eq`,
    `hemisphereLatitude_singularValues_eq`), and establishes the shared determinant identity
    `colGramNorm_det`.
  - `Papers/arxiv_2608_01412/HemisphereDiffeo.lean` and
    `Papers/arxiv_2608_01412/HemisphereDensity.lean` formalize Proposition 3,
    Theorem 4.2, and the sign-corrected Corollary 2
    faithfully for the corrected row-space map `noiseToHemisphere` (`rowGramNorm`).
  - `Papers/arxiv_2608_01412/HemisphereAsymptotics.lean` proves `triangleHeight` and
    `triangleLat` match both `rowGramNorm` and `colGramNorm` and the ordered singular values
    $(\sigma_1, \sigma_2)$ of `normalizedTriangle` (`triangleHeight_eq_sqrt_det_rowGramNorm`,
    `triangleHeight_eq_sqrt_det_colGramNorm`, `triangleHeight_eq_hemisphereHeight_singularValues`,
    `triangleLat_eq_hemisphereLatitude_singularValues`, `singularValues_equatorial_drift`), so
    Proposition 4 holds identically under both conventions.
