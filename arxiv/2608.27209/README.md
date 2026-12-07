# Connecting Riemannian Geometry and Statistical Inference for Correlation Matrices (`arXiv:2608.27209v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) of
Argyn Kuketayev, *"Connecting Riemannian Geometry and Statistical Inference for Correlation
Matrices"*, [`arXiv:2608.27209v1`](https://arxiv.org/abs/2608.27209) (2026).

## Formalization Notes

Target source: Argyn Kuketayev, *"Connecting Riemannian Geometry and Statistical Inference for
Correlation Matrices"*, [`arXiv:2608.27209v1`](https://arxiv.org/abs/2608.27209)
(`paper.tex`).

### Summary

No mathematical discrepancies were found in the compiled theorems, propositions, corollaries, or
equations of `arXiv:2608.27209v1` formalized in this directory.

### Formalization Scope Notes

1. **Almost-sure positive definiteness of finite-sample correlation matrices (`Section 4`, Corollary 1, `paper.tex:254-281`)**:
   In `paper.tex:254-257`, $R_1, R_2$ denote independent sample correlation matrices from
   Gaussian populations with common full-rank correlation matrix $C \in \operatorname{Cor}_+(p)$.
   `Papers.arxiv_2608_27209.ae_posDef_sampleCovMatrix` and
   `Papers.arxiv_2608_27209.ae_posDef_sampleCorrMatrix` prove directly from Gaussianity and
   $C \succ 0$ that `sampleCovMatrix` and `sampleCorrMatrix` are positive definite (with unit
   diagonal for `sampleCorrMatrix`) almost surely whenever $n_r > p$ (`Fintype.card n < N`).
   Because `Matrix.PosDefMatrix.quotientAffineDist` is typed on `Matrix.PosDefMatrix n`, the
   totalized measurable wrapper `Papers.arxiv_2608_27209.quotientAffineDistMat` extends
   `Matrix.PosDefMatrix.quotientAffineDist` by `0` outside positive-definite matrices (covering
   the finite small-sample prefix $n_r \le p$ and the probability-zero degenerate event) and
   agrees almost surely with `Matrix.PosDefMatrix.quotientAffineDist` eventually as
   $n_1(m), n_2(m) \to \infty$. All Corollary 1 theorems
   (`tendstoInDistribution_neff_mul_quotientAffineDist_sq` and its location-scale, equal-sample,
   and bivariate Fisher-$z$ specializations) are stated directly on `sampleCorrMatrix` with no
   auxiliary `PosDefCorrMatrix`-valued parameters or a.e.-agreement hypotheses.

## Source & Attribution

- **Title**: Connecting Riemannian Geometry and Statistical Inference for Correlation Matrices
- **Author**: Argyn Kuketayev
- **arXiv**: [`arXiv:2608.27209v1`](https://arxiv.org/abs/2608.27209) (math.ST, 2026)
- **Copyright**: Original paper copyright (c) 2026 Argyn Kuketayev.
- **License**: Licensed under [Creative Commons Attribution 4.0 International (CC BY 4.0)](https://creativecommons.org/licenses/by/4.0/) ([legal code](https://creativecommons.org/licenses/by/4.0/legalcode)), provided without warranties.
- **Modifications & Non-Endorsement**: Mathematical definitions, statements, and proofs have been translated and formalized in Lean 4 by the Formal Papers contributors; no endorsement by the original author is implied.

## Module Structure

### Paper Modules (`namespace Papers.arxiv_2608_27209`)

- [`JennrichIdentity.lean`](Papers/arxiv_2608_27209/JennrichIdentity.lean): Bivariate ($p = 2$) closed-form quotient-affine metric and Fisher-$z$ distance (`Section 2`), Jennrich's statistic $\chi^2_J(Y, C) = \frac{1}{2} g^Q_C(Y, Y)$ (`Proposition 1`), Gaussian Fisher information $I_\Sigma = \frac{1}{2} G_\Sigma$ and horizontal Schur-complement decomposition (`Equations (1)–(5)`), and the two-sample Jennrich identity $J_n = \frac{a_n}{2} g^Q_{\bar R}(R_1 - R_2, R_1 - R_2)$ (`Equation (6)`).
- [`GaussianSampleCorrelation.lean`](Papers/arxiv_2608_27209/GaussianSampleCorrelation.lean): Empirical sample covariance and correlation matrices, location and positive-diagonal-scale invariance, Isserlis fourth-moment covariance $\Gamma(C)$ of Gaussian outer products, Fréchet derivative $D\Phi(C)(H) = H - \frac{1}{2}(\operatorname{diag}(H) C + C \operatorname{diag}(H))$ and vertical-invariance of $g^Q_C$, central limit theorems for $\sqrt{n}(\hat\Sigma_n - C)$ and $\sqrt{n}(R_n - C)$, and almost-sure positive definiteness of $\hat\Sigma_n$ and $R_n$ for $n > p$ (`ae_posDef_sampleCovMatrix`, `ae_posDef_sampleCorrMatrix`).
- [`HorizontalWishartChiSquared.lean`](Papers/arxiv_2608_27209/HorizontalWishartChiSquared.lean): Symmetric matrix subspace $\operatorname{Sym}(p)$ of dimension $p(p+1)/2$, vertical log-scale subspace of dimension $p$, horizontal orthogonal complement of dimension $d = p(p-1)/2$, horizontal Parseval identity, and $\chi^2_d$ distribution of $\frac{1}{2} g^Q_C(D\Phi(C)(Z), D\Phi(C)(Z))$ under the Wishart limit.
- [`GeodesicAsymptotics.lean`](Papers/arxiv_2608_27209/GeodesicAsymptotics.lean): Measurable totalized quotient-affine distance `quotientAffineDistMat`, two-sample joint CLT, and **Corollary 1** ($n_{\mathrm{eff}}\, d_Q^2(R_1, R_2) \xrightarrow{d} 4\chi^2_d$) with location-scale, equal-sample ($n_1 = n_2 = n$), and bivariate ($d = 1$) specializations stated directly on `sampleCorrMatrix`.

### Reusable `PaperLib` Geometry Carriers

- [`PaperLib/Geometry/Riemannian/QuotientAffineCorrelation.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Geometry/Riemannian/QuotientAffineCorrelation.lean): Positive-definite correlation manifold `Matrix.PosDefCorrMatrix`, tangent space `PosDefCorrMatrix.IsTangent`, Hadamard self-inverse $A(C) = C \circ C^{-1}$, scaling information matrix $T(C) = I + A(C)$, quotient-affine metric $g^Q_C$, vertical log-scale directions $E_k(C)$, and horizontal lift $Y^{\mathrm{hor}}$.
- [`PaperLib/Geometry/Riemannian/PositiveDefiniteTaylor.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Geometry/Riemannian/PositiveDefiniteTaylor.lean): Frobenius norm bounds and third-order Taylor expansion of squared affine-invariant distance $d_{\mathrm{AI}}^2(A, B) = G_C(B - A, B - A) + O((\|A - C\|_F + \|B - C\|_F)\|B - A\|_F^2)$ around $(C, C)$.
- [`PaperLib/Geometry/Riemannian/QuotientAffineDistance.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Geometry/Riemannian/QuotientAffineDistance.lean): Quotient-affine distance $d_Q(P, Q) = \inf_{D \in \operatorname{Diag}_+(n)} d_{\mathrm{AI}}(P, D Q D)$ on `Matrix.PosDefMatrix`, diagonal-congruence invariance, pseudometric properties, and bivariate closed form $d_Q(C(\rho_1), C(\rho_2)) = \sqrt{2}\,|\operatorname{arctanh}(\rho_2) - \operatorname{arctanh}(\rho_1)|$.
- [`PaperLib/Geometry/Riemannian/QuotientTaylorUpper.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Geometry/Riemannian/QuotientTaylorUpper.lean): Coercivity of the ambient trace metric on vertical directions, operator-norm bounds for horizontal lifts, and local upper third-order Taylor bound for $d_Q^2$.
- [`PaperLib/Geometry/Riemannian/QuotientAffineTaylor.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Geometry/Riemannian/QuotientAffineTaylor.lean): Two-sided local third-order Taylor expansion $|d_Q(C_1, C_2)^2 - g^Q_C(C_1 - C_2, C_1 - C_2)| \le K(\|C_1 - C\|_F^3 + \|C_2 - C\|_F^3)$ around $(C, C)$.

## Source-to-Lean Fidelity Table

| Source label (file:line) | Lean declaration(s) | Hypotheses: source vs Lean | Conclusion: source vs Lean | Definitions used | Fidelity rules checked | Verdict |
|:--- |:--- |:--- |:--- |:--- |:--- |:--- |
| `paper.tex:157-170` (Section 2, Bivariate case) | `Papers.arxiv_2608_27209.bivariateQuotientAffineMetric`, `Papers.arxiv_2608_27209.bivariateQuotientAffineDist`, `Matrix.PosDefMatrix.quotientAffineDist_bivariate` | Matches $\rho, \rho_1, \rho_2 \in (-1, 1)$ (`Set.Ioo (-1 : ℝ) 1`) and $Y \in T_{C(\rho)}\operatorname{Cor}_+(2)$ (`PosDefCorrMatrix.IsTangent Y`). | Exact match: $g^Q_{C(\rho)}(Y, Y) = 2 Y_{01}^2 / (1 - \rho^2)^2$ and $d_Q(C(\rho_1), C(\rho_2)) = \sqrt{2}\,\lvert z(\rho_2) - z(\rho_1)\rvert$ with $z = \operatorname{arctanh}$. | Canonical `Matrix.PosDefCorrMatrix.bivariate`, `Matrix.PosDefMatrix.quotientAffineMetric`, `Matrix.PosDefMatrix.quotientAffineDist`, `Real.fisherZ`. | Checked on explicit `Fin 2` matrices; all binders inferable; no junk values on `(-1, 1)`. | `FAITHFUL` |
| `paper.tex:183-207` (Section 3, Eq. (1), Eq. (2), Proposition 1) | `Papers.arxiv_2608_27209.jennrichStat`, `Papers.arxiv_2608_27209.jennrichStat_eq_half_quotientAffineMetric` | Quantifies over every finite `n` (`[Fintype n] [DecidableEq n]`), $C \in \operatorname{Cor}_+(p)$ (`Matrix.PosDefCorrMatrix n`), and $Y \in T_C \operatorname{Cor}_+(p)$ (`PosDefCorrMatrix.IsTangent Y`). | Exact match: $\chi^2_J(Y, C) = \frac{1}{2} g^Q_C(Y, Y)$ (`jennrichStat C Y = (1 / 2) * C.quotientAffineMetric Y Y`). | Canonical `Matrix.PosDefCorrMatrix`, `Matrix.PosDefMatrix.quotientAffineMetric`, `Matrix.PosDefMatrix.diagInvMul`, `Matrix.PosDefMatrix.scaleInfoMatrix`. | Jointly witnessed on `Fin 3` (`witness_jennrich_fin_three`) with $0 < \chi^2_J(Y, C)$; all typeclasses inferred cleanly. | `FAITHFUL` |
| `paper.tex:212-249` (Section 3, Eqs. (3)–(5), Schur complement & horizontal info) | `Papers.arxiv_2608_27209.gaussianFisherMetric`, `Papers.arxiv_2608_27209.gaussianFisherMetric_verticalScaleDir`, `Papers.arxiv_2608_27209.efficientFisherInfo`, `Papers.arxiv_2608_27209.efficientFisherInfo_eq_horizontal`, `Papers.arxiv_2608_27209.efficientFisherInfo_self_eq_jennrichStat` | Matches $C \in \operatorname{SPD}(p)$ / $\operatorname{Cor}_+(p)$, vertical scale directions $E_k = e_k c_k^\top + c_k e_k^\top$, and symmetric tangent perturbations $Y_1, Y_2$. | Exact match: $I_\Sigma = \frac{1}{2} G_\Sigma$, $I_C(E_k, E_l) = T(C)_{kl}$, and $I_{\mathrm{eff}}(Y, Y) = I_C(Y^{\mathrm{hor}}, Y^{\mathrm{hor}}) = \frac{1}{2} g^Q_C(Y, Y) = \chi^2_J(Y, C)$. | Canonical `Matrix.PosDefMatrix.traceMetric`, `Matrix.PosDefMatrix.verticalScaleDir`, `Matrix.PosDefMatrix.horizontalLift`, `Matrix.PosDefMatrix.scaleInfoMatrix`. | Verified orthogonal projection characterization and Schur-complement identity without hidden hypothesis binders. | `FAITHFUL` |
| `paper.tex:254-263` (Section 4, Eq. (6)) | `Papers.arxiv_2608_27209.twoSampleRate`, `Papers.arxiv_2608_27209.effectiveSampleSize`, `Papers.arxiv_2608_27209.pooledCorrMatrix`, `Papers.arxiv_2608_27209.twoSampleContrast`, `Papers.arxiv_2608_27209.twoSampleJennrichStat_eq` | Matches positive sample sizes $n_1, n_2 > 0$ and correlation matrices $R_1, R_2 \in \operatorname{Cor}_+(p)$. | Exact match: $a_n = n_1 n_2 / (n_1 + n_2)$, $n_{\mathrm{eff}} = 2 a_n$, $\bar R = (n_1 R_1 + n_2 R_2)/(n_1 + n_2) \in \operatorname{Cor}_+(p)$, $X_n = \sqrt{a_n}(R_1 - R_2) \in T_{\bar R}\operatorname{Cor}_+(p)$, and $J_n = \chi^2_J(X_n, \bar R) = \frac{a_n}{2} g^Q_{\bar R}(R_1 - R_2, R_1 - R_2)$. | Canonical `Matrix.PosDefCorrMatrix`, `jennrichStat`, `Matrix.PosDefMatrix.quotientAffineMetric`. | Positive-definiteness and unit diagonal of $\bar R$ proved from $n_1, n_2 > 0$; zero junk values. | `FAITHFUL` |
| `paper.tex:265-275` (Section 4, Eq. (7) & sample correlation CLT) | `Matrix.PosDefMatrix.exists_quotientAffineDist_sq_sub_quotientAffineMetric_le`, `Papers.arxiv_2608_27209.tendstoInDistribution_sampleCovMatrix_multivariateGaussian`, `Papers.arxiv_2608_27209.tendstoInDistribution_sampleCorrMatrix_multivariateGaussian`, `Papers.arxiv_2608_27209.ae_posDef_sampleCorrMatrix` | Matches $C \in \operatorname{Cor}_+(p)$ and i.i.d. Gaussian observations $X_k \sim \mathcal{N}_p(0, C)$. | Exact match: $\lvert d_Q(C_1, C_2)^2 - g^Q_C(C_1 - C_2, C_1 - C_2)\rvert \le K(\Vert C_1 - C\Vert_F^3 + \Vert C_2 - C\Vert_F^3)$ locally around $(C, C)$, $\sqrt{N}(R_N - C) \xrightarrow{d} D\Phi(C)(Z)$ with $Z \sim \mathcal{N}(0, \Gamma(C))$, and $R_N \in \operatorname{Cor}_+(p)$ a.s. for $N > p$. | Canonical `ProbabilityTheory.multivariateGaussian`, `MeasureTheory.TendstoInDistribution`, `Matrix.PosDefMatrix.quotientAffineDist`, `Matrix.PosDefMatrix.frobNorm`. | Local Taylor remainder bound proved unconditionally via horizontal/vertical decomposition; delta method uses Fréchet derivative `hasFDerivAt_corrNormalize`. | `FAITHFUL` |
| `paper.tex:276-288` (Section 4, Corollary 1 & specializations) | `Papers.arxiv_2608_27209.quotientAffineDistMat`, `Papers.arxiv_2608_27209.tendstoInDistribution_neff_mul_quotientAffineDist_sq`, `Papers.arxiv_2608_27209.tendstoInDistribution_neff_mul_quotientAffineDist_sq_locationScale`, `Papers.arxiv_2608_27209.tendstoInDistribution_equalSample_mul_quotientAffineDist_sq`, `Papers.arxiv_2608_27209.tendstoInDistribution_neff_mul_bivariate_fisherZ_sq`, `Papers.arxiv_2608_27209.witness_corollary1_bivariate` | Matches fixed dimension $p = \operatorname{card}(n)$, independent Gaussian samples with common $C \in \operatorname{Cor}_+(p)$ (and arbitrary $\mu_r, \sigma_r > 0$), $n_1, n_2 \to \infty$, and $n_1/(n_1 + n_2) \to \eta \in (0, 1)$, with no auxiliary `PosDefCorrMatrix` parameters or a.e.-agreement hypotheses. | Exact match: $n_{\mathrm{eff}}\, d_Q^2(R_1, R_2) \xrightarrow{d} 4\chi^2_d$ where $d = p(p - 1)/2$ directly on `sampleCorrMatrix`, together with $n_{\mathrm{eff}} = n$ when $n_1 = n_2 = n$ and $4\chi^2_1$ via Fisher $z$ in the bivariate $p = 2$ case. | Canonical `TauCeti.Probability.chiSquaredMeasure`, `ProbabilityTheory.multivariateGaussian`, `MeasureTheory.TendstoInDistribution`, `Matrix.PosDefMatrix.quotientAffineDist`, `quotientAffineDistMat`, `Real.fisherZ`. | `quotientAffineDistMat` agrees a.s. with `Matrix.PosDefMatrix.quotientAffineDist` for $n_r > p$ via `ae_posDef_sampleCorrMatrix`; `witness_corollary1_bivariate` constructs a genuine `Fin 2` probability space witnessing all joint hypotheses, `finrank (horizSubspace C.val) = 1`, a.s. `PosDef`/unit-diagonal `sampleCorrMatrix` for $m + 1 > 2$, and all three convergence conclusions (`tendstoInDistribution_twoSampleContrast`, `tendstoInDistribution_neff_mul_quotientAffineDist_sq`, `tendstoInDistribution_neff_mul_bivariate_fisherZ_sq`). | `FAITHFUL` |
