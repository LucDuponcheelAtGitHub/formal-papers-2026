# Overview of Bayesian Solvers in EEG Distributed Source Models

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical formulations, scale-mixture prior marginalizations, iterative optimization algorithms, and signal-to-noise ratio (SNR) sensitivity weighting calibrations from *Overview of Bayesian Solvers in EEG Distributed Source Models: Prior Selection, Algorithmic Implementation, and Depth Bias Reduction* by Joonas Lahtinen and Alexandra Koulouri (`arXiv:2604.05913v1`).

## Formalization Notes

All items below refer to the compiled LaTeX source `imag-ms-template-instr.tex` (`arXiv:2604.05913v1`, submitted 2026-04-07; compiled body ends at `\end{document}`, line 2228). Each note documents a formula discrepancy under the paper's own standing assumptions, together with the compiling Lean 4 counterexample on genuine carriers and the amended statement proved in `Papers.arxiv_2604_05913`.

1. **Section 2.1, MCE MAP objective (line 179)**
   - **Note**: From `\label{eq:MAP}` (line 144) and the Laplace prior $\mathrm{Lap}(\mathbf{x} \mid 0, \gamma) = \prod_{k=1}^{dn} \frac{\gamma}{2} \exp(-\gamma |x_k|)$ (line 172), the negative log-posterior is $\frac{1}{2}(\mathbf{y} - L\mathbf{x} - \bm{\xi}^*)^\top \Gamma_{\bm{\xi}}^{-1}(\mathbf{y} - L\mathbf{x} - \bm{\xi}^*) + \gamma \|\mathbf{x}\|_1$ (equivalently $(\mathbf{y} - L\mathbf{x} - \bm{\xi}^*)^\top \Gamma_{\bm{\xi}}^{-1}(\mathbf{y} - L\mathbf{x} - \bm{\xi}^*) + 2\gamma \|\mathbf{x}\|_1$). Line 179 drops the factor $\frac{1}{2}$ on the quadratic misfit term without multiplying $\gamma \|\mathbf{x}\|_1$ by $2$, changing the minimizer.
   - **Counterexample**: `Papers.arxiv_2604_05913.mceUnscaled_fin_one_discrepancy_witness` (`ForwardModel.lean`): for $m = n = d = 1$, $L = 1$, $\Gamma_{\bm{\xi}} = 1$, $\bm{\xi}^* = 0$, $y = 1$, $\gamma = 3/4$, the unhalved objective has unique minimizer $5/8$, whereas the exact MAP estimate is $1/4 \ne 5/8$.
   - **Formalized statement**: `mceObjective`, `isMaxOn_eegPosteriorDensity_productLaplace_iff`, and `exists_isMinOn_mceObjective` (`ForwardModel.lean`).

2. **Section 2.2.1, Algorithm 1 (`\label{algo:IAS_CG}`, line 311, $s = -1$ Inverse-Gamma $\gamma_k$-update)**
   - **Note**: Setting $s = -1$ in the stationarity condition (line 279), $\frac{\|\mathbf{x}_k\|^2}{2\gamma_k^2} + \frac{\beta}{\gamma_k^2} - \frac{\alpha + (d+2)/2}{\gamma_k} = 0$, yields $\gamma_k = \frac{\|\mathbf{x}_k\|^2 / 2 + \beta}{\alpha + (d + 2)/2}$. Line 311 prints $\alpha - \frac{d + 2}{2}$ in the denominator instead of $\alpha + \frac{d + 2}{2}$.
   - **Counterexample**: `Papers.arxiv_2604_05913.cgIasGammaPaperLine311_counterexample` (`ConditionallyGaussianIAS.lean`): for valid parameters $d = 2, \alpha = 3/2, \beta = 1, \|\mathbf{x}_k\|^2 = 1$, line 311 evaluates to $-3 < 0$ outside $(0, \infty)$; even when $\alpha > (d+2)/2$ ($d = 2, \alpha = 4, \beta = 1, \|\mathbf{x}_k\|^2 = 4$), line 311 evaluates to $3/2$ with strictly larger block penalty than the unique global minimizer $1/2$.
   - **Formalized statement**: `cgIasGammaUpdateIG`, `cgGammaBlockPenalty_strict_min_ig`, `isMinOn_cgGammaBlockPenalty_ig_iff`, and `antitone_cgJointObjective_iterate_cgIasStepIG` (`ConditionallyGaussianIAS.lean`).

3. **Section 2.2.1, GIG conditional posterior normalizing prefactor (line 332, $s = 1$)**
   - **Note**: For $\mathrm{GIG}(\gamma_k \mid a, b, p)$ with $a = 2/\beta$, $b = \|\hat{\mathbf{x}}_k\|^2$, $p = \alpha - d/2$ (line 327), the normalizing constant has numerator $(a / b)^{p / 2} = \left(\frac{2}{\beta \|\hat{\mathbf{x}}_k\|^2}\right)^{(\alpha - d/2)/2}$. Line 332 prints the inverted ratio $\left(\frac{\|\hat{\mathbf{x}}_k\|^2 \cdot \beta}{2}\right)^{(\alpha - d/2)/2}$.
   - **Counterexample**: `Papers.arxiv_2604_05913.gig_prefactor_line332_counterexample` (`GaussianScaleMixtures.lean`): at $d = 1, \alpha = 3/2, \beta = 1, \hat{\mathbf{x}}_k = (2)$ ($\|\hat{\mathbf{x}}_k\|^2 = 4$), the printed density integrates to $2 \ne 1$.
   - **Formalized statement**: `multivariateGaussianPDFReal_mul_generalizedGammaPDFReal_one`, `integral_multivariateGaussianPDFReal_mul_generalizedGammaPDFReal_one` (`GaussianScaleMixtures.lean`), and `cgCondPosteriorGa_eq_gigPDFReal` (`ConditionallyGaussian.lean`).

4. **Section 2.2.1 & Algorithm 2 (`\label{algo:EM_CG}`, lines 344, 349, 374, $s = -1$ Inverse-Gamma E-step)**
   - **Note**: Combining $\mathcal{N}(\hat{\mathbf{x}}_k \mid 0, \gamma_k I_d) \propto \gamma_k^{-d/2} \exp(-\|\hat{\mathbf{x}}_k\|^2 / (2\gamma_k))$ with $\mathrm{IG}(\alpha, \beta) \propto \gamma_k^{-\alpha - 1} \exp(-\beta / \gamma_k)$ gives conjugate conditional posterior $\mathrm{IG}(\alpha + d/2, \|\hat{\mathbf{x}}_k\|^2 / 2 + \beta)$ and $\mathbb{E}[\gamma_k^{-1} \mid \hat{\mathbf{x}}_k] = \frac{\alpha + d/2}{\|\hat{\mathbf{x}}_k\|^2 / 2 + \beta}$. Lines 344, 349, and 374 omit the factor $1/2$ on $\|\hat{\mathbf{x}}_k\|^2$, writing $\|\hat{\mathbf{x}}_k\|^2 + \beta$.
   - **Counterexample**: `Papers.arxiv_2604_05913.cgEmPaperLine374_counterexample` (`ConditionallyGaussian.lean`): at $d = 2, \alpha = 2, \beta = 1, \hat{\mathbf{x}}_k = (2, 0)$ ($\|\hat{\mathbf{x}}_k\|^2 = 4$), the true conditional expectation $\mathbb{E}[\gamma_k^{-1} \mid \hat{\mathbf{x}}_k]$ is $1$, whereas line 374 evaluates to $3/5 \ne 1$.
   - **Formalized statement**: `cgCondPosteriorIG_eq_inverseGammaPDFReal`, `integral_inv_mul_inverseGammaPDFReal_cg`, `cgEmWeightIG`, and `antitone_cgStudentTMargObjective_iterate_cgEmStepIG` (`ConditionallyGaussian.lean`).

5. **Section 2.2.1, Algorithm 2 (`\label{algo:EM_CG}`, line 368, $s = 1$ Gamma prior variance entry)**
   - **Note**: In the exact $Q$-function (line 341), the penalty term is $-\sum_{k=1}^n \frac{\|\mathbf{x}_k\|^2}{\sqrt{2\beta}\|\hat{\mathbf{x}}_k\|} \frac{K_{\alpha - d/2 - 1}}{K_{\alpha - d/2}} = -\frac{1}{2} \sum_{k=1}^n w_k \|\mathbf{x}_k\|^2$, so $w_k = \mathbb{E}[\gamma_k^{-1} \mid \hat{\mathbf{x}}_k] = \sqrt{\frac{2}{\beta}} \|\hat{\mathbf{x}}_k\|^{-1} \frac{K_{\alpha - d/2 - 1}}{K_{\alpha - d/2}}$ and $1 / w_k = \sqrt{\frac{\beta}{2}} \|\hat{\mathbf{x}}_k\| \frac{K_{\alpha - d/2}}{K_{\alpha - d/2 - 1}}$. Line 368 prints $\sqrt{2\beta}$ instead of $\sqrt{\beta / 2}$ (a factor of $2$).
   - **Counterexample**: `Papers.arxiv_2604_05913.cgEmPaperLine368_counterexample` (`ConditionallyGaussian.lean`): for $d = m = n = 1, \alpha = 1, \beta = 2, \delta = 0, L = 1, \Gamma_{\bm{\xi}} = 1, y = 2, \hat{x} = 1$, the unique maximizer of line 341's $Q$-function is $x = 1$, whereas line 368 yields $x = 4/3 \ne 1$.
   - **Formalized statement**: `cgEmPriorVarGa`, `inv_cgEmPriorVarGa_zero_eq_expectation`, and `cgEmQFunctionGa_strict_max` (`ConditionallyGaussian.lean`).

6. **Section 2.2.1, Multivariate Student-$t$ marginal density (lines 456–458, $s = -1$)**
   - **Note**: Marginalizing $\mathcal{N}(\mathbf{x}_k \mid 0, \gamma_k I_d)$ against $\mathrm{InvGamma}(\alpha, \beta)$ (lines 411–414) yields $\mathrm{Student}\text{-}t_{2\alpha}(0, \frac{\beta}{\alpha} I_d)$ (line 450) with density $\frac{\Gamma(\alpha + d/2)}{\Gamma(\alpha)(2\pi\beta)^{d/2}} \left(1 + \frac{\|\mathbf{x}_k\|^2}{2\beta}\right)^{-\alpha - d/2}$. Lines 456–458 omit the factor $2$ in both $(2\pi\beta)^{d/2}$ and $1 + \|\mathbf{x}_k\|^2 / (2\beta)$.
   - **Counterexample**: `Papers.arxiv_2604_05913.studentT_line456_counterexample` (`GaussianScaleMixtures.lean`): at $d = 2, \alpha = 2, \beta = 1, \mathbf{x}_k = 0$, the exact density is $1/\pi$, whereas lines 456–458 evaluate to $2/\pi \ne 1/\pi$.
   - **Formalized statement**: `integral_multivariateGaussianPDFReal_mul_generalizedGammaPDFReal_neg_one`, `multivariateTPDFReal_smul_one_eq_closedForm`, and `integral_mul_multivariateTPDFReal_smul_one` (`GaussianScaleMixtures.lean`).

7. **Section 2.2.2, HAL1R $x$-update (line 508)**
   - **Note**: Line 508 writes $\arg\max$ instead of $\arg\min$ on the positive-semidefinite quadratic plus $\ell_1$ penalty cost (Algorithm 3 on line 527 writes $\arg\min$).
   - **Counterexample**: `Papers.arxiv_2604_05913.hal1r_line508_argmax_unbounded_counterexample` (`ConditionallyLaplace.lean`): for $m = n = d = 1, L = 1, \Gamma_{\bm{\xi}} = 1, y = 0, \gamma = 1$, the cost is unbounded above and admits no global maximizer on $\mathbb{R}$, whereas $0$ is its global minimizer.
   - **Formalized statement**: `coordWeightedL1Objective`, `exists_isMinOn_coordWeightedL1Objective` (`MmLqaSolvers.lean`), and `isMinOn_coordWeightedL1Objective_zero_iff` (`ConditionallyLaplace.lean`).

8. **Section 3 & Table 1, Weighted block Laplace prior (`\label{eq:LapPrior}`, lines 609, 722)**
   - **Note**: For $d$-dimensional blocks $\mathbf{x}_k \in \mathbb{R}^d$, normalizing $\exp(-w_k \|\mathbf{x}_k\|_1)$ over $\mathbb{R}^d$ requires $(w_k / 2)^d$. Lines 609 and 722 write the equality $p(\mathbf{x}) = \prod_{k=1}^n \frac{w_k}{2} \exp(-w_k \|\mathbf{x}_k\|_1)$, omitting the exponent $d$.
   - **Counterexample**: `Papers.arxiv_2604_05913.blockLaplace_normConst_line609_counterexample` (`ScaleMixtureBase.lean`): at $d = 2, w = 1$, the unnormalized expression integrates to $2 \ne 1$.
   - **Formalized statement**: `blockLaplacePDF`, `integral_blockLaplacePDF_eq_one`, and `integral_mul_blockLaplacePDF` (`ScaleMixtureBase.lean`).

9. **Section 3 & Table 1, Generalized Gamma mean and `wCG` scale parameter (lines 632, 635, 734)**
   - **Note**: Under the paper's parametrization `\label{eq:GenGamma}` (line 240), $\mathrm{GenGamma}(\gamma; \alpha, \beta, s) \propto \gamma^{s\alpha - 1} \exp(-(\gamma / \beta)^s)$, the first moment for $s > 0$ is $\mathbb{E}[\gamma_k] = \beta_k \frac{\Gamma(\alpha_k + 1/s)}{\Gamma(\alpha_k)}$ rather than $\beta_k \frac{\Gamma((\alpha_k + 1)/s)}{\Gamma(\alpha_k / s)}$ (line 632). Consequently, matching $\mathbb{E}[\gamma_k] = \theta_k$ requires $\beta_k = \frac{\Gamma(\bar{\alpha})}{\Gamma(\bar{\alpha} + 1/s)} \theta_k$ rather than $\frac{\Gamma(\bar{\alpha}/s)}{\Gamma((\bar{\alpha}+1)/s)} \theta_k$ (lines 635 and 734).
   - **Counterexamples**: `Papers.arxiv_2604_05913.generalizedGamma_mean_line632_counterexample` (`ScaleMixtureBase.lean`, showing at $\alpha = 2, \beta = 1, s = 2$ that the true mean is $3\sqrt{\pi}/4$ while line 632 gives $\sqrt{\pi}/2$) and `Papers.arxiv_2604_05913.snrScaleGenGammaPaperLine734_discrepancy` (`SensitivityWeighting.lean`, showing at $\bar{\alpha} = 2, s = 2$ that the printed $\beta_k$ induces hyperprior mean $(3/2)\theta_k \ne \theta_k$).
   - **Formalized statement**: `integral_id_mul_generalizedGammaPDFReal` (`ScaleMixtureBase.lean`), `snrScaleGenGamma`, and `integral_id_mul_generalizedGammaPDFReal_snrScaleGenGamma` (`SensitivityWeighting.lean`).

10. **Section 3 & Table 1, Group Laplace via `wCG` scale parameter (lines 653, 744)**
    - **Note**: Line 651 establishes $\mathrm{cov}[\mathbf{x}_k] = \theta_k I_d = \beta_k \frac{d + 1}{2} I_d$ (and Table 1 line 742 gives $\beta_k = 2 / w_k^2$ with $w_k^2 = (d + 1) / \theta_k$), which yields $\beta_k = \frac{2}{(d + 1) q} \frac{(\mathrm{SNR} - 1)\operatorname{tr}(\Gamma_{\bm{\xi}})}{\|L_k\|_F^2}$. Lines 653 and 744 print $(d + 2) q$ in the denominator instead of $(d + 1) q$.
    - **Counterexamples**: `Papers.arxiv_2604_05913.snrScaleGroupLaplacePaperLine653_variance_ne` and `Papers.arxiv_2604_05913.eegModelSNR_snrScaleGroupLaplacePaperLine653_ne` (`SensitivityWeighting.lean`), showing for every $d$ that the printed formula gives induced variance $\frac{d+1}{d+2} \theta_k \ne \theta_k$ and model SNR $1 + \frac{d+1}{d+2}(\mathrm{SNR} - 1) \ne \mathrm{SNR}$.
    - **Formalized statement**: `snrScaleGroupLaplaceCG`, `snrScaleGroupLaplaceCG_eq_two_div_sq`, and `integral_mul_groupLaplacePDF_via_snrScaleGroupLaplaceCG` (`SensitivityWeighting.lean`).

11. **Section 3, Multivariate Lomax (`wCL`) normalizing constant (line 675)**
    - **Note**: Marginalizing the $d$-dimensional block Laplace density $(\gamma_k / 2)^d \exp(-\gamma_k \|\mathbf{x}_k\|_1)$ against $\mathrm{Ga}(\alpha_k, \beta_k)$ yields normalizing denominator $2^d \Gamma(\alpha_k)$. Line 675 writes $2 \Gamma(\alpha_k)$, omitting the exponent $d$.
    - **Counterexample**: `Papers.arxiv_2604_05913.multivariateLomax_line675_counterexample` (`LomaxPriors.lean`): at $d = 2, \alpha = 1, \beta = 1$, the printed density integrates to $2 \ne 1$.
    - **Formalized statement**: `multivariateLomaxPDF`, `integral_blockLaplacePDF_mul_gammaPDFReal`, and `integral_multivariateLomaxPDF_eq_one` (`LomaxPriors.lean`).

12. **Section 3.1, Algorithm 5 (`\label{MM-LQA_L_p}`, lines 768–784, $p = 1$ branch for $d \ge 2$)**
    - **Note**: For $p = 1$ and block dimension $d \ge 2$, forming an isotropic block weight $q_k^{(t)} I_d$ with $q_k^{(t)} = w_k / (\|\mathbf{x}_k^{(t)}\|_1 + \epsilon)$ does not yield an MM-LQA surrogate for $w_k \|\mathbf{x}_k\|_1$ (which requires coordinatewise diagonal weights $w_k / (|x_{k,i}^{(t)}| + \epsilon)$ as in Algorithm 4 `\label{Alg:MM-LQA }`).
    - **Counterexample**: `Papers.arxiv_2604_05913.mmLqaBlockL1Step_fin_two_discrepancy_witness` (`MmLqaSolvers.lean`): on the orthogonal $m = 2, n = 1, d = 2$ system $L = I_2, \Gamma_{\bm{\xi}} = I_2, w_1 = 1, \mathbf{y} = (3, 2)^\top$, the unique global minimizer of `weightedLaplaceObjective` is $\mathbf{x}^* = (2, 1)^\top$, whereas `mmLqaBlockL1Step` maps $\mathbf{x}^*$ at $\epsilon = 0$ to $(9/4, 3/2)^\top \ne \mathbf{x}^*$ and never fixes $\mathbf{x}^*$ for any $\epsilon \ge 0$.
    - **Formalized statement**: `mmLqaCoordStep`, `mmLqaCoordSmoothedObjective_step_lt` ($p = 1$), and `mmLqaGroupStep`, `mmLqaGroupSmoothedObjective_step_lt` ($p = 2$, matching `\label{MM-LQA_L_p}`) (`MmLqaSolvers.lean`).

13. **Section 3.1, Algorithm 6 (`\label{Algo:WeightedL1}`, lines 797, 822, 826, `wCL` IAS and EM hyperparameter updates for $d \ge 2$)**
    - **Note**: For $d$-dimensional blocks $\mathbf{x}_k \in \mathbb{R}^d$ with a single block hyperparameter $\gamma_k$, the conditional prior $p(\mathbf{x}_k \mid \gamma_k) \propto \gamma_k^d \exp(-\gamma_k \|\mathbf{x}_k\|_1)$ (line 663) combined with $\mathrm{Ga}(\bar{\alpha}, \beta_k)$ yields conditional posterior $\mathrm{Ga}(\bar{\alpha} + d, \beta_k + \|\mathbf{x}_k\|_1)$, so the exact IAS (mode) numerator is $\bar{\alpha} + d - 1$ and the exact EM (mean) numerator is $\bar{\alpha} + d$ (as in Algorithm 7 for `wCGL`, lines 845–846, 878, 883). Lines 797, 822, and 826 retain the scalar ($d = 1$) numerators $\bar{\alpha}$ and $\bar{\alpha} + 1$.
    - **Counterexamples**: `Papers.arxiv_2604_05913.wcl_line822_ias_discrepancy_witness` and `Papers.arxiv_2604_05913.wcl_line826_em_discrepancy_witness` (`ConditionallyLaplace.lean`): at $d = 2, \bar{\alpha} = 3, \beta_k = 1, \mathbf{x}_k = 0$, the printed IAS value $3$ gives a strictly higher joint objective than the unique minimizer $4$, and the printed EM value $4$ differs from the exact conditional expectation $5$.
    - **Formalized statement**: `wclIasGammaUpdate`, `isMinOn_wclIasGammaUpdate`, `wclJointObjective_ias_step_le`, `wclEmGammaUpdate`, `integral_mul_gammaPDFReal_wcl`, and `wclMarginalObjective_em_step_le` (`ConditionallyLaplace.lean`).

14. **Section 3.1, Algorithm 7 (`\label{algo:l1-l2weighted}`, line 858, `wCGL` weight rescaling index)**
    - **Note**: Line 858 writes $\hat{\gamma}_k^{(0)} \leftarrow \hat{\gamma}_k^{(0)} \cdot \mu \cdot \max_{j=1,\dots,n} \left\{\frac{1}{\gamma_k^{(0)}} \left\| [L^\top \Gamma_{\bm{\xi}}^{-1} \mathbf{y}]_{(j)} \right\|_2 \right\}$ with $\gamma_k^{(0)}$ rather than $\gamma_j^{(0)}$ inside the maximum over $j$ (contrast Algorithm 6 line 806, which uses $1/\hat{\gamma}_j^{(0)}$). This cancels $\hat{\gamma}_k^{(0)}$ and collapses distinct depth-balanced weights to an identical constant for all $k$.
    - **Counterexample**: `Papers.arxiv_2604_05913.wcgl_line858_index_discrepancy_witness` (`ConditionallyLaplace.lean`): on $m = 2, n = 2, d = 2$ with $\|L_0\|_F = 2$, $\|L_1\|_F = 1$, initial depth weights $\gamma = (4, 2)$ (ratio $2$), $\Gamma_{\bm{\xi}} = I_2$, $\mathbf{y} = (1, 1)$, $\mu = 1/2$, the initial non-degeneracy check fails ($\max_k \|g_k\|_2 / \gamma_k = 1/2 \le 1$); the literal line-858 update maps both weights to $1$ (ratio $1 \ne 2$), whereas the repaired $1/\gamma_j^{(0)}$ update gives $(1, 1/2)$ preserving the ratio $2$.
    - **Formalized statement**: `wcgl_weight_rescaling` (`ConditionallyLaplace.lean`).

## Source & Attribution

- **Title**: *Overview of Bayesian Solvers in EEG Distributed Source Models: Prior Selection, Algorithmic Implementation, and Depth Bias Reduction*
- **Author(s)**: Joonas Lahtinen, Alexandra Koulouri
- **Copyright**: Copyright © 2026 Joonas Lahtinen, Alexandra Koulouri (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2604.05913 (`arXiv:2604.05913v1`, submitted 2026-04-07); arXiv math.NA (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Formalized mathematical scope**: All mathematical definitions, prior and marginal density derivations, exact second-moment covariances, MAP objectives, iterative algorithms (Algorithms 1–7), KKT non-degeneracy and weight-rescaling criteria, statistical SNR derivations, Table 1 sensitivity calibrations, and Table 2 MAP cost functions from Sections 2, 3, and Section 4 (Table 2) of `imag-ms-template-instr.tex` (`arXiv:2604.05913v1`, submitted 2026-04-07).
- **Out of formal scope**: Sections 4.1–4.4 report empirical FEM/SimNIBS 3D MRI head-model simulations, reconstructed brain-slice visualizations, Earth Mover's Distance (EMD) boxplots and summary statistics, and qualitative experimental discussion, which are empirical numerical studies outside the scope of formal proof.
- **Namespace & carriers**: All declarations live inside `namespace Papers.arxiv_2604_05913` and are stated on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers (`Matrix`, `EuclideanSpace ℝ (Fin d)`, `MeasureTheory`, `TauCeti.Probability` Gaussian/Laplace/Gamma/Inverse-Gamma/Generalized-Gamma/Multivariate-t densities and moments, `PaperLib` GIG and Normal–Inverse-Gamma / Gamma–Laplace scale mixtures, and `Real.besselK`).

## Section-to-Module Mapping

| Source section / item | Lean module | Main formalized content |
|:--- |:--- |:--- |
| Entrypoint | [`Papers/arxiv_2604_05913.lean`](Papers/arxiv_2604_05913/) | Public re-export of all 9 modules |
| Section 2, 2.1, 2.2 | [`ForwardModel.lean`](Papers/arxiv_2604_05913/ForwardModel.lean) | Linear EEG forward model, Gaussian likelihood, MAP equivalence, dual/primal MNE, Laplace MCE, and general IAS/EM descent |
| Section 2.2.1 & Section 3 | [`ScaleMixtureBase.lean`](Papers/arxiv_2604_05913/ScaleMixtureBase.lean) | Generalized Gamma hyperprior and exact mean, Euclidean scale-mixture Fubini infrastructure, and multivariate block Laplace density and covariance |
| Section 2.2.1 & Section 3 | [`GaussianScaleMixtures.lean`](Papers/arxiv_2604_05913/GaussianScaleMixtures.lean) | Conditionally Gaussian scale mixtures: GIG conditional posterior and Variance-Gamma marginal (`s = 1`), Group Laplace special case, and multivariate Student-$t$ marginal (`s = -1`) with exact covariances |
| Section 3 (`wCL`, `wCGL` marginals & covariances) | [`LomaxPriors.lean`](Papers/arxiv_2604_05913/LomaxPriors.lean) | Multivariate Lomax (`wCL`, Gamma–Laplace) and Group Lomax (`wCGL`, Gamma–Group-Laplace) marginal densities, normalizations, and second-moment covariances |
| Section 2.2.1 Algorithm 1 & Table 2 (`wMNE`, `wCG`) | [`ConditionallyGaussianIAS.lean`](Papers/arxiv_2604_05913/ConditionallyGaussianIAS.lean) | Weighted Gaussian (`wMNE`), Conditionally Gaussian joint posterior, primal/dual Step 1, Gamma/Inverse-Gamma Step 2 updates, and monotone IAS descent |
| Section 2.2.1 Algorithm 2 | [`ConditionallyGaussian.lean`](Papers/arxiv_2604_05913/ConditionallyGaussian.lean) | Dual Woodbury M-step, Bessel-$K$ GIG E-step (`s = 1`), conjugate Inverse-Gamma E-step (`s = -1`), and Student-$t$ marginal EM descent |
| Section 2.2.2 Algorithm 4, Section 3.1 Algorithm 5, Table 2 (`wMCE`, `wGL`) | [`MmLqaSolvers.lean`](Papers/arxiv_2604_05913/MmLqaSolvers.lean) | Weighted Laplace and Group Laplace MAP objectives (convexity, coercivity, existence), $\epsilon$-smoothed quadratic majorization, and strict MM-LQA descent |
| Section 2.2.2 Algorithm 3, Section 3.1 Algorithms 6 & 7, Table 2 (`wCL`, `wCGL`) | [`ConditionallyLaplace.lean`](Papers/arxiv_2604_05913/ConditionallyLaplace.lean) | Exact KKT zero-minimizer criteria, ratio-preserving weight rescaling, joint/marginal `wCL` and `wCGL` objectives, and monotone IAS/EM descent |
| Section 3 & Table 1 | [`SensitivityWeighting.lean`](Papers/arxiv_2604_05913/SensitivityWeighting.lean) | Measure-theoretic SNR identity, sensitivity-balanced location variance, depth-attenuation monotonicity, all 8 Table 1 calibrations, and a 3D two-dipole witness |
