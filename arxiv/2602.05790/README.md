# Formalization of `arXiv:2602.05790v2`: Price of Metric Universality in Vector Quantization

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Price of metric universality in vector quantization is at most 0.11 bit*
- **Author(s)**: Alina Harbuzova, Or Ordentlich, Yury Polyanskiy
- **Copyright**: Copyright © 2026 Alina Harbuzova, Or Ordentlich, Yury Polyanskiy (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2602.05790 (`arXiv:2602.05790v2`); arXiv cs.IT / math.IT (2026), submitted 2026-06-15, updated 2026-06-17.
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion documentation are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Scope and Fidelity

All compiled definitions, theorems, propositions, lemmas, corollaries, claims, and remarks from `arXiv:2602.05790v2` (`main.tex`, `intro.tex`, `ProofSketch.tex`, `prelim.tex`, `random_coding_general.tex`, `random_coding_gaussian.tex`, `worst_case_gap_analytic.tex`, and `proofs.tex`) are formalized inside `namespace Papers.arxiv_2602_05790` using canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers. All proofs compile with zero `sorry`s and depend strictly on **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`).

Key fidelity notes:

1. **Analytic proof of Theorem 3 and Theorem 6 (Appendix D)**: In `arXiv:2602.05790v2` (`intro.tex:283–315`, `worst_case_gap_analytic.tex:29–207`), Appendix D replaces the pre-revision numerical sweep over five-valued spectra with a measure-theoretic analysis over $\mu \in \mathcal{P}_1([0, \infty))$ across all active distortions $D^\star \in (0, 1)$, deducing Theorem 3 via the empirical spectral measure $\mu_\Lambda = \frac{1}{n} \sum_{i=1}^n \delta_{\lambda_i}$. [`WorstCaseGapMeasure.lean`](Papers/arxiv_2602_05790/WorstCaseGapMeasure.lean) formalizes the measure-theoretic curves, rescaling identities (`rescaleMeasure`), Step I estimates (`step1_rateGapMeas_bounds`), Theorem 6 (`worst_case_rateGap_measure_le`) via Padé logarithm bounds and a pointwise Lagrangian majorant proving
   $$\mathbf{R}_{\mathrm{rc}}(\mu, D^\star) - \mathbf{R}_{\mathrm{wf}}(\mu, D^\star) \le \frac{19}{250 \ln 2} < 0.11\,,$$
   the empirical-measure bridge (`rateGapMeas_empirical`), and the full unrestricted Theorem 3 (`worst_case_rateGap_le_of_measure`, `worst_case_rateGap_matrix_le`, `worst_case_rateGap_all_dim_le`). Complementarily, [`WorstCaseGapBound.lean`](Papers/arxiv_2602_05790/WorstCaseGapBound.lean) defines `rateGap` and `IsNormalizedSpectrum` and establishes the direct finite-dimensional analytic upper bound (`rateGap_le_sharp_const`, `worst_case_rateGap_le_Ioo`, `worst_case_rateGap_le_nonneg_orthant_Ioo`), subsuming Figure 1 (`worst_case_gap_plot2.png`).
2. **Theorem 1 formulations**: [`MainResults.lean`](Papers/arxiv_2602_05790/MainResults.lean) provides:
   - `exists_universal_codebook_rcDistortion_rateGap_le`: proves the universal codebook distortion bound $D(\mathbf{C}, \Sigma_X) \le \mathbf{D}_{\mathrm{rc}}(\mathrm{spec}(\Sigma_X), R^\star) + \eta \frac{\mathrm{tr}(\Sigma_X)}{n}$ together with the rate-overhead inequality against $\mathbf{R}_{\mathrm{wf}}(\mathrm{spec}(\Sigma_X), \mathbf{D}_{\mathrm{rc}}(\mathrm{spec}(\Sigma_X), R^\star))$ simultaneously for all nonzero $\Sigma_X \in \mathbb{S}_+^n$ without a distortion floor;
   - `exists_universal_codebook_rateGap_le`: proves the codebook-distortion formulation $R \le \mathbf{R}_{\mathrm{wf}}(\mathrm{spec}(\Sigma_X), D(\mathbf{C}, \Sigma_X)) + 0.11$ under an explicit normalized distortion floor $D(\mathbf{C}, \Sigma_X) \ge d_{\min} \frac{\mathrm{tr}(\Sigma_X)}{n}$ ($d_{\min} > 0$), which keeps the one-sided Lipschitz constant of $\mathbf{R}_{\mathrm{wf}}(\mathrm{spec}(\Sigma_X), \cdot)$ bounded when transferring from $\mathbf{D}_{\mathrm{rc}}$ to $D(\mathbf{C}, \Sigma_X)$;
   - `exists_universal_codebook_rateGap_nonvacuous`: exhibits a concrete multi-codeword ($|\mathbf{C}| \ge 2$) non-degenerate witness at $R^\star = 1/2$, $d_{\min} = 5/1000$, and $\Sigma_X = I_n$.
3. **Minor covering-number statement repairs**: Three literal statement slips in Appendix C.2 (`random_coding_gaussian.tex:200–223`) remain in `arXiv:2602.05790v2` and are refuted by self-contained counterexamples in [`Errata.lean`](Papers/arxiv_2602_05790/Errata.lean) and proved in sharp repaired form in [`Covering.lean`](Papers/arxiv_2602_05790/Covering.lean). See [Formalization Notes](#formalization-notes) for details.

## Module Inventory

Root umbrella: [`Papers/arxiv_2602_05790.lean`](Papers/arxiv_2602_05790/).

| Module | Source Coverage | Key Declarations |
| --- | --- | --- |
| [`Defs.lean`](Papers/arxiv_2602_05790/Defs.lean) | `intro.tex`, `prelim.tex`, `random_coding_general.tex` | `quadDistortion`, `matrixSigmaSeminorm`, `codebookDistortion`, `OracleQuantizer`, `UniversalQuantizer`, `SharedUniversalQuantizer`, `symmSpectrum`, `IsAdmissibleWSigma`, `wfDistortionParam`, `wfRateParam`, `rcDistortionParam`, `rcRateParam` |
| [`WaterfillingCurves.lean`](Papers/arxiv_2602_05790/WaterfillingCurves.lean) | `intro.tex` (Section 2), `worst_case_gap_analytic.tex` (Appendix D, waterfilling rate-distortion curves) | `wfLevelOfRate`, `wfDistortionVec`, `wfDistortion`, `wfLevelOfDistortion`, `wfRate`, `wfRate_smul` |
| [`RandomCodingCurves.lean`](Papers/arxiv_2602_05790/RandomCodingCurves.lean) | `intro.tex` (Section 2), `random_coding_general.tex` (Appendix B), `worst_case_gap_analytic.tex` (Appendix D, random-coding rate-distortion curves), `proofs.tex` | `rcParamOfRate`, `rcDistortionVec`, `rcDistortion`, `rcParamOfDistortion`, `rcRate`, `rcRate_rcDistortion` |
| [`RateDistortionCurves.lean`](Papers/arxiv_2602_05790/RateDistortionCurves.lean) | `intro.tex`, `ProofSketch.tex`, `random_coding_general.tex` | `tauVec`, `tauMatrix`, `tauClamped`, `tauMatrix_eq_tauVec_of_orthogonal_diagonal`, `IsSemiFlatSpectrum`, `rcDistortion_eq_wfDistortionVec_of_isSemiFlat`, `rcRate_eq_wfRate_of_isSemiFlat` |
| [`Covering.lean`](Papers/arxiv_2602_05790/Covering.lean) | `random_coding_gaussian.tex` (Fact C.1, Fact C.2, Corollary C.1) | `exists_orthogonalGroup_net_of_pos`, `exists_orthogonalGroup_net`, `coveringNumber_orthogonalGroup_le`, `exists_l1Ball_net`, `exists_subsimplex_net`, `exists_simplex_net` |
| [`Perturbation.lean`](Papers/arxiv_2602_05790/Perturbation.lean) | `proofs.tex` (Lemma E.1), `random_coding_gaussian.tex` | `abs_rcParamOfRate_sub_le`, `abs_tauVec_sub_le`, `abs_tauMatrix_sub_le`, `abs_rcDistortion_sub_le` |
| [`Errata.lean`](Papers/arxiv_2602_05790/Errata.lean) | `random_coding_gaussian.tex:200–223` | `not_exists_simplex_net_min_dist_eq`, `not_exists_orthogonalGroup_net_of_gt_const`, `exists_radius_not_coveringNumber_orthogonalGroup_le`, `not_exists_simplex_net_of_gt_const`, `not_exists_subsimplex_net_of_gt_const` |
| [`WaterfillingUpper.lean`](Papers/arxiv_2602_05790/WaterfillingUpper.lean) | `intro.tex` (Proposition 2.1, Eq. (3)), `proofs.tex` (Appendix F) | `oracleQuantizer_exists_distortion_le_wfDistortion_param`, `oracleQuantizer_exists_distortion_le_wfDistortion` |
| [`Waterfilling.lean`](Papers/arxiv_2602_05790/Waterfilling.lean) | `intro.tex` (Proposition 2.1, Eq. (2)), `proofs.tex` (Appendix G) | `oracleQuantizer_distortion_ge_wfDistortion`, `mmseFilterMatrix`, `mmseFilter_distortion_eq_rcDistortionParam`, `mmseFilter_mutualInfo_eq_rcRateParam` |
| [`GaussianConcentration.lean`](Papers/arxiv_2602_05790/GaussianConcentration.lean) | `prelim.tex` (Proposition A.1), `random_coding_general.tex` (Claim B.1, Claim B.2) | `hanson_wright_stdGaussian`, `tauMatrix_bounds_of_isAdmissibleWSigma`, `tau_quantization_distortion_bound`, `measureReal_norm_gt_stdGaussian_le` |
| [`CodewordSuccess.lean`](Papers/arxiv_2602_05790/CodewordSuccess.lean) | `random_coding_general.tex` (Lemma B.1, Lemma B.2) | `codewordSuccessProb_log_ge`, `codebook_success_prob_ge`, `codewordSuccessNormProb_log_ge_of_norm`, `codebook_success_norm_prob_ge` |
| [`CodewordSlack.lean`](Papers/arxiv_2602_05790/CodewordSlack.lean) | `random_coding_general.tex` (Theorem 4, Lemma B.2) | `codewordSuccessNormProb_ge_of_small_norm`, `codebook_success_norm_prob_ge_of_small_norm` |
| [`WorstCaseInput.lean`](Papers/arxiv_2602_05790/WorstCaseInput.lean) | `random_coding_general.tex` (Theorem 4 and Remark) | `universalCodebookReconstruct`, `universalScheme`, `fixed_sigma_remark_alpha_lt`, `fixed_sigma_guarantee` |
| [`GaussianFixedSigma.lean`](Papers/arxiv_2602_05790/GaussianFixedSigma.lean) | `random_coding_gaussian.tex` (Theorem 5 and conditional codebook guarantee) | `codebookNormEvent`, `goodGaussianCodebooks`, `universalScheme_fixed_sigma_gaussian_cond_with_map`, `fixed_sigma_gaussian_guarantee` |
| [`UnionBound.lean`](Papers/arxiv_2602_05790/UnionBound.lean) | `random_coding_gaussian.tex` (Claim C.1) | `integrable_quadDistortion_universalCodebookReconstruct`, `dist_perturb_union`, `dist_perturb_union_abs` |
| [`WorstCaseGapBound.lean`](Papers/arxiv_2602_05790/WorstCaseGapBound.lean) | `intro.tex` (Theorem 3), `worst_case_gap_analytic.tex` (Appendix D) | `rateGap`, `IsNormalizedSpectrum`, `sharp_const_lt_eleven_hundredths`, `rateGap_le_sharp_const`, `rateGap_le_sharp_const_of_normalized`, `worst_case_rateGap_le_Ioo`, `worst_case_rateGap_le_nonneg_orthant_Ioo`, `exists_pos_rateGap_lt_eleven_hundredths` |
| [`WorstCaseGapMeasure.lean`](Papers/arxiv_2602_05790/WorstCaseGapMeasure.lean) | `intro.tex` (Theorem 3), `worst_case_gap_analytic.tex` (Theorem 6, Appendix D) | `IsUnitMeanNonnegMeasure`, `rateGapMeas`, `rescaleMeasure`, `step1_rateGapMeas_bounds`, `rateGapMeas_le_sharp_const`, `worst_case_rateGap_measure_le`, `empiricalSpectrumMeasure`, `rateGapMeas_empirical`, `worst_case_rateGap_le_of_measure`, `worst_case_rateGap_matrix_le`, `worst_case_rateGap_all_dim_le`, `exists_pos_rateGapMeas_lt_eleven_hundredths` |
| [`MainResults.lean`](Papers/arxiv_2602_05790/MainResults.lean) | `intro.tex` (Theorem 1, Theorem 2, Corollary 2.1), `random_coding_gaussian.tex` | `oracleQuantizer_rate_ge_wfRate`, `codebook_rate_ge_wfRate`, `wfRate_sub_le`, `universal_gaussian_guarantee`, `universal_gaussian_guarantee_sSup`, `exists_universal_quantizer`, `exists_universal_codebook_rcDistortion_rateGap_le`, `exists_universal_codebook_rateGap_le`, `exists_universal_codebook_rateGap_nonvacuous` |

## Upstream Reusable Components

This formalization reuses existing `Mathlib`, `TauCeti`, and `PaperLib` carriers and theorems directly, including:
- `Mathlib.Analysis.InnerProductSpace.PiL2`, `Mathlib.Analysis.Matrix.Spectrum`, `Mathlib.LinearAlgebra.UnitaryGroup`, `Mathlib.Topology.MetricSpace.CoveringNumbers`, `Mathlib.Probability.Distributions.Gaussian.Multivariate`, `Mathlib.MeasureTheory.Constructions.Polish.EmbeddingReal`
- `TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm`, `TauCeti.Analysis.SpecialFunctions.Log.NegLogOneSub`, `TauCeti.Data.Fintype.Fiber`, `TauCeti.Probability.Distributions.Gaussian.{ChiSquared,Moments,Multivariate,QuadraticForm}`, `TauCeti.Probability.Quantile`
- `PaperLib.InformationTheory.KullbackLeibler.{Gaussian,MultivariateGaussian,MutualInformation}`

## Formalization Notes

The following discrepancies were identified while formalizing Alina Harbuzova, Or Ordentlich, and Yury Polyanskiy, *"Price of metric universality in vector quantization is at most 0.11 bit"* (`arXiv:2602.05790v2`, `https://arxiv.org/abs/2602.05790`).

### 1. Covering-Number Statement Discrepancies (Repaired in `Covering.lean`, Refuted in `Errata.lean`)

1. **Equality typo in Corollary C.1 (Corollary of Fact C.2, `random_coding_gaussian.tex:221`, `arXiv:2602.05790v2`)**
   - **Printed statement**: Requires a $(\gamma\sqrt{n})$-covering $s_1, \dots, s_{N'}$ of $\{s \in \mathbb{R}_+^n : \sum_j s_j = n\}$ satisfying $\min_{i \in N'} \|s_i - \lambda\|_2 = \gamma \sqrt{n}$ for every $\lambda$ in the simplex.
   - **Issue**: Evaluating at $\lambda = s_{i_0}$ gives $\min_{i \in N'} \|s_i - s_{i_0}\|_2 = 0 \ne \gamma \sqrt{n}$ for every $n \ge 1$ and $\gamma > 0$.
   - **Formalization**: Refuted literally in `Papers.arxiv_2602_05790.not_exists_simplex_net_min_dist_eq` (`Errata.lean`) and repaired with the intended inequality $\le \gamma \sqrt{n}$ in `Papers.arxiv_2602_05790.exists_simplex_net` (`Covering.lean`).

2. **Omitted small-radius restriction $\gamma \le 1$ in Fact C.1 (`random_coding_gaussian.tex:201, 206`, `arXiv:2602.05790v2`)**
   - **Printed statement**: Claims $N(\gamma, \mathcal{O}_n, \|\cdot\|_{\mathrm{op}}) \le (c / \gamma)^{n^2}$ and a $\gamma$-covering of $\mathcal{O}_n$ of size $N \le (c / \gamma)^{n^2}$ for a universal constant $c$, without restricting $\gamma \le 1$.
   - **Issue**: At any $\gamma > c$ (for instance $\gamma = 2c > 0$) and $n \ge 1$, $(c / \gamma)^{n^2} = (1/2)^{n^2} < 1$, whereas $\mathcal{O}_n$ is nonempty ($I_n \in \mathcal{O}_n$) so any cover requires cardinality at least $1$.
   - **Formalization**: Literal counterexamples are proved in `not_exists_orthogonalGroup_net_of_gt_const` and `exists_radius_not_coveringNumber_orthogonalGroup_le` (`Errata.lean`); the sharp $\gamma \in (0, 1]$ forms are proved in `exists_orthogonalGroup_net` and `coveringNumber_orthogonalGroup_le` (`Covering.lean`), alongside the unrestricted-radius bound $(1 + 2/\gamma)^{n^2}$ in `exists_orthogonalGroup_net_of_pos`.

3. **Omitted small-radius restriction $\gamma \le 1$ in Fact C.2 and Corollary C.1 (`random_coding_gaussian.tex:215, 222`, `arXiv:2602.05790v2`)**
   - **Printed statement**: Claims $(c / \tilde{\gamma})^n$ and $(c / \gamma)^n$ covering bounds for the sub-simplex and trace-$n$ simplex without restricting $\tilde{\gamma} \le 1$ or $\gamma \le 1$ (dropping the $+ c$ additive term from $(c + c/\delta)^d$ in line 210).
   - **Issue**: At $\gamma = 2c > 0$, $(c / \gamma)^n < 1$ even though both simplices are nonempty for $n \ge 1$.
   - **Formalization**: Literal counterexamples are proved in `not_exists_subsimplex_net_of_gt_const` and `not_exists_simplex_net_of_gt_const` (`Errata.lean`); the repaired $\gamma \in (0, 1]$ covering theorems are `exists_subsimplex_net` and `exists_simplex_net` (`Covering.lean`), alongside the unrestricted $\ell_1$-ball covering $(8 + 8/\delta)^d$ in `exists_l1Ball_net` and `coveringNumber_l1Ball_le`.

### 2. Minor Notational and Prose Notes

- **Unnormalized vs. normalized distortion factor (`ProofSketch.tex:130, 141, 145, 151, 155`, `proofs.tex:119`)**: `intro.tex:62` defines $D(\mathbf{C}, \Sigma_X) := \frac{1}{n} \mathbb{E}_W[\min_{c \in \mathbf{C}} d_{\Sigma_X}(W, c)]$, matching the normalized per-coordinate quantity (and `v2` corrected `ProofSketch.tex:6` to $n D(\mathbf{C}, \Sigma_X)$), whereas `ProofSketch.tex:130–155` and `proofs.tex:119` still write $\frac{1}{n} D(\mathbf{C}, \Lambda)$ or omit the $n$ factor. The formalization uses the normalized per-coordinate convention throughout (`codebookDistortion`, `wfDistortion`, `rcDistortion`).
- **Count of zero singular values (`ProofSketch.tex:60`)**: Reads "$m - n$ zero singular values" in place of "$n - m$ zero singular values" for $m \le n$.
- **Net cardinality sign (`ProofSketch.tex:153, 170`)**: Reads $N = \exp(-2^{o(n)})$ instead of $N = \exp(2^{o(n)})$ for the matrix covering size; the actual proof in `random_coding_gaussian.tex:251` uses $N N' \le 2^{5(n^3 + n^2)R^\star}$.
- **Theorem 1 distortion floor (`intro.tex:79–86`)**: Theorem 1 is stated informally without an explicit lower bound on $D(\mathbf{C}, \Sigma_X) / (\mathrm{tr}(\Sigma_X)/n)$ when comparing against $\mathbf{R}_{\mathrm{wf}}(\Sigma_X, D(\mathbf{C}, \Sigma_X))$ rather than $\mathbf{R}_{\mathrm{wf}}(\Sigma_X, \mathbf{D}_{\mathrm{rc}}(\mathrm{spec}(\Sigma_X), R^\star))$. [`MainResults.lean`](Papers/arxiv_2602_05790/MainResults.lean) formalizes both the floor-free benchmark version (`exists_universal_codebook_rcDistortion_rateGap_le`) and the codebook-distortion version with an explicit normalized floor $d_{\min} > 0$ (`exists_universal_codebook_rateGap_le`).
