# Formalization of `arXiv:2605.17976v1`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

**Unleashing LLMs in Bayesian Optimization: Preference-Guided Framework for Scientific Discovery**

Lean 4 formalization of the mathematical theory of LLM-Guided Bayesian Optimization (LGBO) from `arXiv:2605.17976v1` (ICLR 2026), verified completely **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero external axioms or `sorry`.

## Formalization Notes

All references below are to the compiled LaTeX source `iclr2026_conference.tex` (`arXiv:2605.17976v1`). Every discrepancy identified during formalization is paired with a compiling counterexample on genuine mathematical carriers in [`Counterexamples.lean`](Papers/arxiv_2605_17976/Counterexamples.lean) and an amended statement in [`GaussianLift.lean`](Papers/arxiv_2605_17976/GaussianLift.lean), [`Defs.lean`](Papers/arxiv_2605_17976/Defs.lean), and [`RegretBounds.lean`](Papers/arxiv_2605_17976/RegretBounds.lean).

### 1. Confidence Parameter $\beta_t(B)$: Missing Cross-Term and Small-$\sigma$ Noise Factor

- **Source locations**:
  - Appendix A, Lemma 1 (`iclr2026_conference.tex:652–685`, inequalities at lines 671–685).
  - Appendix A, Theorem 3 (`iclr2026_conference.tex:721`).
- **Source claim**: Lemma 1 first states the linear confidence multiplier
  $$B + R\sqrt{2\bigl(\gamma_{t-1} + 1 + \ln(1/\delta)\bigr)},$$
  and then asserts an equivalence ("Equivalently, defining $\beta_t(B) := B^2 + 2R^2(\gamma_{t-1} + 1 + \ln\frac{1}{\delta})$, we have $|f(x) - \mu_{t-1}(x)| \le \sqrt{\beta_t(B)}\,s_{t-1}(x)$").
- **Note**:
  1. **Omitted cross-term**: For $B > 0$, $R > 0$, and $\delta \in (0, 1)$, expanding the square gives
     $$\Bigl(B + R\sqrt{2(\gamma_{t-1} + 1 + \ln(1/\delta))}\Bigr)^2 > B^2 + 2R^2\bigl(\gamma_{t-1} + 1 + \ln(1/\delta)\bigr),$$
     missing the cross-term $2BR\sqrt{2(\gamma_{t-1} + 1 + \ln(1/\delta))}$. Thus the two expressions are not equivalent and $\sqrt{\beta_t(B)}$ is strictly smaller than the stated linear bound even at $\sigma = 1$.
  2. **Omitted $|\sigma|^{-1}$ scaling for $0 < \sigma < 1$**: In Chowdhury and Gopalan (2017, Theorem 2), the regularized noise confidence term carries a factor $\sigma^{-1}$ (which is bounded by $1$ only when $\sigma \ge 1$). For $0 < \sigma < 1$, neither the unscaled linear radius nor $\sqrt{\beta_t(B)}$ holds uniformly with probability at least $1 - \delta$. (Line 683 also contains the literal TeX typo `big|f(x)-\mu_{t-1}(x)\big|` missing the backslash before `big|`.)
- **Counterexamples**:
  - `paperBetaParam_lt_ucbBetaParam_of_sigma_le_one` and `paperBetaParam_lt_ucbBetaParam` prove `paperBetaParam k σ R δ n B < ucbBetaParam k σ R δ n B` for all $\sigma \in (0, 1]$, $R > 0$, $\delta \in (0, 1)$, and $B > 0$.
  - `exists_small_sigma_rkhs_ucb_counterexample` constructs the constant kernel $k \equiv 1$ on $[0, 1]$, its Kolmogorov RKHS $H$, unit-norm $f \in H$, constant sampling $x_n = 0$, i.i.d. $\mathcal{N}(0, 1)$ noise ($R = 1$), $\delta = 1/2$, and $\sigma = 1/100$, proving that both the unscaled linear bound and the uncrossed `paperBetaParam` bound hold with probability at most $1/4 < 1 - \delta = 1/2$.
- **Amended formalization**: `ucbBetaParam k σ R δ t B := (B + |σ|⁻¹ * R * Real.sqrt (2 * (gpMaxInfoGain k σ t + 1 + Real.log (1 / δ)))) ^ 2` gives the uniform confidence bound `rkhs_ucb_confidence_bound` (and sharper `rkhs_ucb_confidence_bound_tight` without $+1$), while `unscaledBetaParam` recovers the $\sigma$-independent factor for $\sigma \ge 1$ (`rkhs_ucb_confidence_bound_of_one_le_sigma`, `lifted_gp_ucb_regret_of_one_le_sigma`).

### 2. Capped Variance Sum and Width-Sum Bounds: Missing Natural-Log Factors

- **Source locations**:
  - Appendix A, Lemma 2 (lines 686–706).
  - Propagated to Section 3.4, Theorem 1 (lines 361, 372).
  - Propagated to Appendix A, Theorem 3 (lines 731, 735, 763–776).
- **Source claim**: Part 2 states $\sum_{t=1}^T \min\{1, \sigma^{-2} s_{t-1}^2(x_t)\} \le 2\gamma_T$, and Part 3 concludes $\sum_{t=1}^T s_{t-1}(x_t) \le \sqrt{2T\,\gamma_T}$ under $k(x, x) \le 1$, where $\gamma_t$ (line 669) and Part 1 (line 693) use the natural logarithm $\log = \ln$.
- **Note**: For $u \in [0, 1]$, the tight bound is $u \le \frac{1}{\ln 2}\ln(1 + u)$, and on $[0, \sigma^{-2}]$ one has $u \le \frac{\sigma^{-2}}{\ln(1 + \sigma^{-2})}\ln(1 + u)$ (Srinivas et al., 2012, Lemmas 5.3–5.4). Consequently:
  - Part 2 requires the factor $1/\ln 2$: $\sum_{t=1}^T \min\{1, \sigma^{-2} s_{t-1}^2(x_t)\} \le \frac{2}{\ln 2}\gamma_T$, which fails without $1/\ln 2$.
  - Part 3 requires the denominator $\ln(1 + \sigma^{-2})$: $\sum_{t=1}^T s_{t-1}(x_t) \le \sqrt{\frac{2T\,\gamma_T}{\ln(1 + \sigma^{-2})}}$, which fails without the log factor whenever $\sigma > (e - 1)^{-1/2} \approx 0.7629$ (in particular at $\sigma = 1$).
- **Counterexamples**:
  - `exists_compact_squaredExp_width_sum_counterexample` constructs the squared-exponential kernel $k(a, b) = \exp(-(a - b)^2 / 2)$ on compact $[0, 1]$ ($k(z, z) = 1$, $k(0, 1) < 1$), showing that at $T = 1$ and $\sigma = 1$ every sequence $x$ violates both $2\gamma_1$ and $\sqrt{2T\,\gamma_1}$.
  - `lt_sum_gpPostStd_one_of_one_div_sqrt_exp_sub_one_lt` proves for every nonempty $X$, every unit-diagonal kernel, every $\sigma > (e - 1)^{-1/2}$, and every $x$ that $\sqrt{2 \cdot 1 \cdot \gamma_1} < \sum_{t=0}^0 s_t(x_t)$.
- **Amended formalization**: `sum_min_one_sq_gpPostStd_le_two_div_log_two_mul_gpMaxInfoGain` (with factor $2/\ln 2$, plus rational bound `4 * gpMaxInfoGain`), `width_sum_le_sqrt_div_log` (with $\ln(1 + \sigma^{-2})$ denominator), and `width_sum_le_sqrt_of_sigma_le` proving the unscaled bound $\sqrt{2T\,\gamma_T}$ in the regime $0 < \sigma \le (e - 1)^{-1/2}$.

### 3. Fixed-Lift Alignment Circularity, Step Size, Unabsoluted $|\lambda|$, and Unshifted Residual UCB

- **Source locations**:
  - Section 3.4, alignment definition and Theorem 1 (lines 340–380).
  - Appendix A, Theorem 3 (lines 707–777).
- **Mathematical discrepancies**:
  1. **Omitted $|\lambda|$ in conservative radius (lines 364 and 770)**: Section 3.4 line 364 and the proof on line 770 write $B_{\mathrm{out}} = B_0 + \lambda\|g\|_{\mathcal{H}_k}$ instead of $B_0 + |\lambda|\,\|g\|_{\mathcal{H}_k}$ (used at line 726). Without constraining $\lambda \ge 0$, negative $\lambda$ can shrink $B_0 + \lambda\|g\|_{\mathcal{H}_k}$ below $\|f - \mu - \tau\|_{\mathcal{H}_k}$, so the bound need not hold (`exists_neg_lift_unabsoluted_radius_regret_counterexample` gives $\lambda = -1$, $B_0 + \lambda\|g\| = 0$, and linear regret $R_T = \frac{1}{5}T > 0$).
  2. **Post-lift alignment circularity and arbitrary $\lambda$ (lines 342–376, 772–776)**: The alignment definition in Section 3.4 (line 343) defines $c$ using the *post-lift* residual $f - \tau$ ($h = f - \tau$, $c = \langle h, g\rangle / (\|h\|\|g\|)$ on line 772), while the proof substitutes $\lambda = \frac{c B_0}{\|g\|}$ and the quadratic identity $\|f - \tau\|_{\mathcal{H}_k}^2 = (\lambda\|g\| - cB_0)^2 + B_0^2(1 - c^2) = B_0^2(1 - c^2)$, which holds when $c$ is the *pre-lift* alignment and $\lambda$ takes an aligned step size. With post-lift $c$, the orthogonal projection already has $c_{\mathrm{post}} = 0$ (missing contraction), at fixed points with $c_{\mathrm{post}} > 0$ the quadratic completion fails (`exists_postLift_alignment_quadratic_counterexample`), and for an arbitrary $\lambda > 0$ the bound $B_0\sqrt{1 - c^2}$ can vanish even while $\|f_0 - \tau\| > 0$, yielding linear regret (`exists_arbitrary_lift_aligned_regret_counterexample`).
  3. **Unshifted residual UCB score (lines 719, 756)**: Theorem 3 chooses $x_t \in \arg\max_x \mu'_{t-1}(x) + \sqrt{\beta_t(B)}\,s_{t-1}(x)$ without adding $\mu(x) + \tau(x)$ back, and line 756 writes $f(x^\star) - f(x_t) = f'(x^\star) - f'(x_t)$, omitting $\tau(x^\star) - \tau(x_t)$. When $f = \tau$ ($B_{\mathrm{in}} = 0$, $R = 0$), maximizing the unshifted residual score can pick a suboptimal arm with linear regret (`exists_unshifted_residual_ucb_regret_counterexample`).
  4. **Minor notation notes**: Line 352 writes $f \sim \mathrm{GP}(\mu, k)$ alongside deterministic $\|f - \mu\|_{\mathcal{H}_k} \le B_0$ under frequentist bandit noise (Lemma 1 and Theorem 3 treat deterministic $f - \mu \in \mathcal{H}_k$), and line 776 omits parentheses in $\beta_T(B_0\sqrt{1 - c^2})$.
- **Amended formalization**: `conservativeRadius B₀ lam g := B₀ + |lam| * ‖g‖` (`lifted_gp_ucb_regret_misaligned`), pre-lift `radiusAlignment` and `rkhsCosineAlignment` paired with explicit aligned step sizes (`lifted_gp_ucb_regret_aligned_radiusStep`, `lifted_gp_ucb_regret_aligned_orthProj`, `lifted_gp_ucb_regret_aligned_cosineStep`), and mean-restored `liftedUCBScore` (`IsLiftedGPSelection`).

### 4. Zero-Variance Degeneracy in Expected Lift Achievability

- **Source location**: Appendix A, Theorem 2 (line 618).
- **Source claim**: "Thus a prescribed increment $\delta$ is achievable iff $\mathrm{Var}_{\mathbb{P}}[\ell(f)] > 0$, in which case $\lambda = \Delta/\mathrm{Var}_{\mathbb{P}}[\ell(f)]$."
- **Note**: Aside from printing $\delta$ instead of $\Delta$ (used on lines 614 and 618–647), for $\Delta = 0$ the lift increment is $0 = \lambda \cdot 0$ for every $\lambda \in \mathbb{R}$, so $\exists \lambda,\, \Delta(\lambda) = 0$ holds even when $\mathrm{Var}_{\mathbb{P}}[\ell(f)] = 0$, including on non-Dirac Gaussian measures with a degenerate coordinate functional $\ell \neq 0$.
- **Counterexamples**: `exists_expectedLift_zero_of_var_eq_zero_dirac` (Dirac measure on $\mathbb{R}$) and `not_iff_exists_expectedLift_zero_multivariateGaussian` (non-Dirac 2D Gaussian $\mathcal{N}(0, \mathrm{diag}(1, 0))$ on `EuclideanSpace ℝ (Fin 2)` with $\ell_1 = \mathrm{proj}_1 \neq 0$).
- **Amended formalization**: `forall_exists_expectedLift_iff_var_pos` (universal achievability $\forall \Delta$) and `exists_expectedLift_iff_var_pos_of_ne_zero` ($\Delta \neq 0$), paired with `expectedLift_eq_iff_of_var_pos`.

## Source & Attribution

- **Title**: *Unleashing LLMs in Bayesian Optimization: Preference-Guided Framework for Scientific Discovery*
- **Author(s)**: Xinzhe Yuan, Zhuo Chen, Jianshu Zhang, Huan Xiong, Nanyang Ye, Yuqiang Li, Qinying Gu
- **Copyright**: Copyright © 2026 Xinzhe Yuan, Zhuo Chen, Jianshu Zhang, Huan Xiong, Nanyang Ye, Yuqiang Li, Qinying Gu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2605.17976 (`arXiv:2605.17976v1`); International Conference on Learning Representations (ICLR), 2026
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Modeling Notes

All mathematical claims of the paper (Sections 3.1–3.4 and Appendix A, plus the mathematical equations illustrated in Figure 1) are formalized **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with four verified statement discrepancies documented and repaired in `## Formalization Notes`:

- **Cameron–Martin exponential tilting setting (Appendix A, Theorem 2)**: Appendix A states Theorem 2 for a separable real topological vector space equipped with a mean $m \in E$ and covariance operator $C : E^* \to E$. The Lean formalization instantiates this in the canonical setting of a **separable real Banach space** (`[NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E] [CompleteSpace E] [SecondCountableTopology E]`), where Mathlib defines Bochner expectation $m = \int x\,dP \in E$, square-integrability of `ProbabilityTheory.IsGaussian` measures, and characteristic-function uniqueness.
- **Frequentist RKHS bandit setup (Theorem 1, Lemma 1, Theorem 3)**: Following Lemma 1 and Theorem 3, the target objective is formalized deterministically as $f = \mu + f_0$ with $f_0 \in \mathcal{H}_k$ and $\|f_0\|_{\mathcal{H}_k} \le B_0$, under either adapted compact-domain continuous-kernel query sequences with conditionally $R$-sub-Gaussian noise (`Measurable[ℱ n] (x n)`, `HasCondSubgaussianMGF`) or deterministic designs with independent $R$-sub-Gaussian noise (`_of_iIndepFun`). Round indices `n : ℕ` are `0`-indexed (`n = 0, \dots, T - 1` corresponds to `1`-indexed `t = n + 1`, so `gpMaxInfoGain k σ n` matches $\gamma_{t-1}$).
- **Verified repairs**: Sharp statements in [`RegretBounds.lean`](Papers/arxiv_2605_17976/RegretBounds.lean) and [`GaussianLift.lean`](Papers/arxiv_2605_17976/GaussianLift.lean) incorporate the exact Chowdhury–Gopalan confidence factor `ucbBetaParam` (with unscaled `unscaledBetaParam` recovered for $\sigma \ge 1$), the natural-logarithm constants $1/\ln 2$ and $1/\ln(1 + \sigma^{-2})$ (recovering the unscaled width bound for $0 < \sigma \le (e - 1)^{-1/2}$), mean-restored acquisition `liftedUCBScore`, pre-lift alignment `radiusAlignment` / `rkhsCosineAlignment` with optimal step sizes, conservative radius $B_0 + |\lambda|\|g\|$, and $\Delta \neq 0$ (or universal $\forall \Delta$) in the zero-variance characterization.
- **Empirical sections out of scope**: Heuristic discretization/prompt protocols (Sections 3.2–3.3), benchmark and wet-lab experimental evaluations (Sections 4–5, Appendices C–E), and LLM prompt templates (Appendix B) contain empirical setups and plots without mathematical theorems and are not formalized.

## Repository Module Map

### Supporting `PaperLib` Modules

- [`PaperLib/Statistics/GaussianProcess/InformationGain.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Statistics/GaussianProcess/InformationGain.lean): GP posterior predictive mean/variance/std (`gpPostMean`, `gpPostVar`, `gpPostStd`), RKHS ridge variance and bias bounds, Schur determinant/inverse recursions, mutual-information identities (`gpSampleInfoGain`, `gpMaxInfoGain`, `IsMeanCovGaussianProcess.mutualInfoRV_toLp_add`), capped variance and Srinivas width-sum bounds, and sharpness witnesses.
- [`PaperLib/Statistics/GaussianProcess/Concentration.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Statistics/GaussianProcess/Concentration.lean): Kernelized self-normalized noise quadratic form (`gpSelfNormSq`), Gaussian-mixture exponential supermartingale (`gpMixtureSupermartingale`, `supermartingale_gpMixtureSupermartingale`), filtration bridge (`noiseFiltration`, `hasCondSubgaussianMGF_noiseFiltration`), uniform anytime RKHS posterior confidence bounds (Chowdhury–Gopalan, 2017), compact-domain kernel measurability, and small-$\sigma$ sharpness witness.

### Paper Modules (`Papers.arxiv_2605_17976`)

- [`Papers/arxiv_2605_17976/GaussianLift.lean`](Papers/arxiv_2605_17976/GaussianLift.lean): Banach-space Cameron–Martin exponential tilting (`expLinearLift`, `cgf_dual_eq`, `expLinearLift_eq_map_add`, `isGaussian_expLinearLift`, `integral_id_expLinearLift`, `covarianceBilinDual_expLinearLift`, `covarianceOp_expLinearLift`, increment achievability equivalences on `ProbabilityTheory.covarianceOp` and `ProbabilityTheory.cgf`), preference reweighting (`pairwiseSigmoidPref`, `prefPosterior`), region-lifted GP mean shifts (`isMeanCovGaussianProcess_regionalLiftMeasure`, `tilted_gaussianProcessLaw`, `hasLaw_toLp_regionalLiftMeasure`), and confidence calibration (`calibratedGuidanceStrength`, `expectedRegionalLift_calibratedGuidanceStrength`).
- [`Papers/arxiv_2605_17976/Defs.lean`](Papers/arxiv_2605_17976/Defs.lean): Grid-weighted RKHS preference direction (`rkhsPrefDir`, `norm_rkhsPrefDir_sq`), scaled lift (`rkhsLift`), residual (`residualElement`), pre-lift cosine and radius-normalized alignments (`rkhsCosineAlignment`, `radiusAlignment`), quadratic completion and optimal step contractions (`norm_sub_smul_sq_eq_aligned`, `norm_sub_orthProj_eq`), effective radii (`inRegionRadius`, `conservativeRadius`, `alignedRadiusBound`), confidence parameters (`ucbBetaParam`, `paperBetaParam`), Lifted-GP-UCB acquisition (`liftedUCBScore`, `unshiftedResidualUCBScore`, `IsLiftedGPSelection`), and one-step regret (`instRegret`, `cumRegret`, `instRegret_le_two_mul_gpPostStd`).
- [`Papers/arxiv_2605_17976/RegretBounds.lean`](Papers/arxiv_2605_17976/RegretBounds.lean): Anytime uniform RKHS confidence bounds (`rkhs_ucb_confidence_bound`), mutual-information and width-sum bounds (`gpSampleInfoGain_eq_sum_sq_gpPostStd`, `width_sum_le_sqrt_div_log`, `width_sum_le_sqrt_of_sigma_le`), deterministic cumulative regret reduction (`cumRegret_lifted_le_ucbBetaParam`), high-probability Lifted-GP-UCB regret bounds (`lifted_gp_ucb_regret_inRegion`, `lifted_gp_ucb_regret_conservative`, `lifted_gp_ucb_regret_misaligned`, `lifted_gp_ucb_regret_aligned_radiusStep`, `lifted_gp_ucb_regret_aligned_orthProj`), and standard GP-UCB comparisons (`liftedRegretBound_alignedRadiusBound_lt`, `liftedRegretBound_conservativeRadius_sub_le`).
- [`Papers/arxiv_2605_17976/Counterexamples.lean`](Papers/arxiv_2605_17976/Counterexamples.lean): Concrete genuine-carrier counterexamples witnessing each discrepancy in `## Formalization Notes`, plus the non-degenerate stochastic joint non-vacuity witness (`exists_liftedGPUCB_joint_nonvacuity_witness`).

## Source-to-Lean Correspondence

| Paper Location (`iclr2026_conference.tex`, `arXiv:2605.17976v1`) | Lean Declarations (`Papers.arxiv_2605_17976`) |
|:--- |:--- |
| Section 3.1 (L168–173): Pairwise sigmoid & adjusted posterior | `pairwiseSigmoidPref`, `prefPosterior`, `prefPosterior_exp`, `prefPosterior_regionLiftPref` |
| Section 3.2, Proposition 1 (L174–207; Figure 1, L265–270): Exponential regional lift equals GP mean shift | `regionalFunctional`, `regionLiftPref`, `shiftedGPMean`, `crossCovMatrix`, `regionalLiftMeasure`, `isMeanCovGaussianProcess_regionalLiftMeasure`, `hasLaw_toLp_regionalLiftMeasure`, `expectedRegionalLift_regionalLiftMeasure`, `tilted_gaussianProcessLaw` |
| Section 3.2 (L242–261): Confidence-calibrated guidance strength | `calibratedGuidanceStrength`, `variance_regionalFunctional`, `expectedRegionalLift_calibratedGuidanceStrength`, `expectedRegionalLift_calibratedGuidanceStrength_eq_mul_sqrt_variance` |
| Section 3.4 (L320–348): Lift representation, RKHS norm, alignment | `rkhsPrefDir`, `norm_rkhsPrefDir_sq`, `rkhsLift`, `residualElement`, `rkhsCosineAlignment`, `radiusAlignment` |
| Section 3.4, Theorem 1 (L350–380): Lifted regret bounds (misaligned & aligned) | `lifted_gp_ucb_regret_misaligned`, `lifted_gp_ucb_regret_misaligned_of_nonneg`, `lifted_gp_ucb_regret_aligned_radiusStep`, `lifted_gp_ucb_regret_aligned_orthProj`, `lifted_gp_ucb_regret_aligned_cosineStep` |
| Section 3.4, Remark 1 (L382–387): Comparison with standard GP-UCB | `liftedRegretBound`, `liftedRegretBound_conservativeRadius_zero_lam`, `liftedRegretBound_alignedRadiusBound_zero`, `liftedRegretBound_inRegionRadius_zero_lam`, `liftedRegretBound_alignedRadiusBound_lt`, `liftedRegretBound_conservativeRadius_sub_le` |
| Appendix A, Theorem 2 (L599–648): Cameron–Martin Gaussian exponential lift | `cgf_dual_eq`, `expLinearLift`, `rnDeriv_expLinearLift`, `expLinearLift_eq_map_add`, `isGaussian_expLinearLift`, `integral_id_expLinearLift`, `covarianceBilinDual_expLinearLift`, `covarianceOp_expLinearLift`, `expectedLift_expLinearLift_eq_mul_variance`, `forall_exists_expectedLift_iff_var_pos`, `exists_expectedLift_iff_var_pos_of_ne_zero`, `expectedLift_eq_iff_of_var_pos` |
| Appendix A, Lemma 1 (L652–685): RKHS confidence bound | `rkhs_ucb_confidence_bound`, `rkhs_ucb_confidence_bound_tight`, `rkhs_ucb_confidence_bound_of_one_le_sigma`, `_of_iIndepFun` variants |
| Appendix A, Lemma 2 (L686–706): Info gain, capped variance, width sum | `gpSampleInfoGain_eq_sum_sq_gpPostStd`, `toReal_mutualInfoRV_toLp_add_eq_sum_sq_gpPostStd`, `sum_min_one_sq_gpPostStd_le_two_div_log_two_mul_gpMaxInfoGain`, `width_sum_le_sqrt_div_log`, `width_sum_le_sqrt_of_sigma_le` |
| Appendix A, Theorem 3 (L707–777): Lifted-GP-UCB regret | `cumRegret_lifted_le_ucbBetaParam`, `lifted_gp_ucb_regret_of_residual_norm_le`, `lifted_gp_ucb_regret_inRegion`, `lifted_gp_ucb_regret_conservative`, `lifted_gp_ucb_regret_of_one_le_sigma`, `lifted_gp_ucb_regret_of_sigma_le` |
