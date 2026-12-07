# Adaptive Kernel Ridge Regression with Linear Structure (`arXiv:2605.11806`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

All references below are to the compiled LaTeX source `main.tex` of Xin Bing and Chao Wang, *"Adaptive Kernel Ridge Regression with Linear Structure: Sharp Oracle Inequalities and Minimax Optimality"*, `arXiv:2605.11806v1` (dated 2026-05-12).

---

### E1. Missing $\sqrt{n}$ and $n^{-1/2}$ Factors in Sample Evaluation and Weight Formulas

- **Source location**: `main.tex`, Section 2, line 308 (immediately preceding eq. (10)), and Appendix A.1, line 1007 (`arXiv:2605.11806v1`).
- **Note**: With the paper's normalization $\widehat{g}(x) = n^{-1/2}\sum_{i=1}^n \widehat{w}_i K(X_i, x)$ (`main.tex`, line 294) and $\mathbb{K}_{ij} = n^{-1} K(X_i, X_j)$, evaluating $\widehat{g}$ at the design points yields $\widehat{g}(\mathbb{X}) = \sqrt{n}\,\mathbb{K}\widehat{w}$ rather than $\widehat{g}(\mathbb{X}) = \mathbb{K}\widehat{w}$ (line 308). Similarly, in Appendix A.1 (line 1007), the $n^{-1/2}$ factor present in line 300 (eq. (9)) and line 1003 is dropped when writing $\widehat{\omega} = (Q_{\mathbb{X}}\mathbb{K} + \lambda \mathbb{I}_n)^{-1} Q_{\mathbb{X}}\mathbb{Y}$. Note that the combined fit formula (10) (`main.tex`, line 311) cancels the two factors and is unaffected.
- **Counterexample**: `Papers.arxiv_2605_11806.erratum_coeff_and_fit_missing_sqrt_n` in [`ErrataWitnesses.lean`](Papers/arxiv_2605_11806/ErrataWitnesses.lean) constructs a full-rank design $X = (-1, 1)$ ($n = 2, d = 1$), positive semidefinite kernel $K \equiv 1$, $y = (1, 1)$, and $\lambda = 1$, where both line-308 and line-1007 equalities fail and the unscaled weight vector yields a strictly larger objective value than $\widehat{w}$.
- **Amended formalization**: `akrrW_def`, `akrrG_apply_sample_eq_sqrt_mulVec`, `akrrG_apply_sample`, and `akrrPred_apply_sample` in [`Estimators.lean`](Papers/arxiv_2605_11806/Estimators.lean) preserve the exact $\sqrt{n}$ and $n^{-1/2}$ scaling.

---

### E2. Head Sum vs. Tail Sum in the Definition of Kernel Regularity

- **Source location**: `main.tex`, Section 3.2, Remark 6 (*Minimax optimality*), line 553 (`arXiv:2605.11806v1`).
- **Note**: Line 553 defines a kernel with eigenvalues $(\mu_j)$ to be *regular* if $\sum_{j=1}^{d(\delta_n)} \mu_j \lesssim d(\delta_n)\delta_n$, and subsequently uses regularity to deduce the minimax rate $\delta_n \lesssim d(\delta_n)/n$. Because $\mu_j \ge \delta_n$ for $j \le d(\delta_n)$, the head sum $\sum_{j=1}^{d(\delta_n)} \mu_j$ can be bounded above by $d(\delta_n)\delta_n$ (for instance when $\mu_1 = \dots = \mu_{d(\delta_n)} = \delta_n$) even when the tail eigenvalues $\mu_j$ ($j > d(\delta_n)$) decay arbitrarily slowly, in which case $\delta_n$ is not $O(d(\delta_n)/n)$. The standard regularity condition of Yang, Pilanci, and Wainwright (2017) bounds the *tail* sum $\sum_{j > d(\delta_n)} \mu_j \lesssim d(\delta_n)\delta_n$.
- **Counterexample**: `Papers.arxiv_2605_11806.erratum_head_sum_not_regular_tail` in [`ErrataWitnesses.lean`](Papers/arxiv_2605_11806/ErrataWitnesses.lean) constructs, for every $C \in \mathbb{R}$, a compact domain $\{0\} \cup \{2^{-k} e_0 : k \in \mathbb{N}\} \subseteq \mathbb{R}^1$ with a genuine Mercer decomposition (`HasMercerDecomposition`) having $\delta_n = 1$, $d(\delta_n) = 100 \ge 128 \log 2$, and head sum $\sum_{j < d(\delta_n)} \mu_j = d(\delta_n)\delta_n$, while both the tail sum exceeds $C\,d(\delta_n)\delta_n$ and $\delta_n > C\,d(\delta_n)/n$.
- **Amended formalization**: `IsRegularKernel` and `criticalRadius_le_one_add_mul_statDim_div` in [`MinimaxRates.lean`](Papers/arxiv_2605_11806/MinimaxRates.lean) state regularity via the tail sum $\sum_{k=0}^\infty \mu_{k + d(\delta_n)} \le c\,d(\delta_n)\delta_n$, recovering $\delta_n \le (1 + c)\,d(\delta_n)/n$ and the minimax lower bounds in [`MinimaxLowerBounds.lean`](Papers/arxiv_2605_11806/MinimaxLowerBounds.lean).

---

### E3. Continuity at $0$ for Nontrivial Sub-Root Functions

- **Source location**: `main.tex`, Appendix A.5, Lemma 4, line 1296 (`arXiv:2605.11806v1`).
- **Note**: Lemma 4 states that any nontrivial sub-root function $\psi : [0, \infty) \to [0, \infty)$ is continuous on $[0, \infty)$. In Bartlett, Bousquet, and Mendelson (2005, Lemma 3.2), sub-root functions are continuous on $(0, \infty)$, whereas a jump discontinuity at $0$ is permitted whenever $\lim_{r \to 0^+} \psi(r) > \psi(0)$ (note that the paper's own complexity function $R(\lambda)$ does satisfy $\lim_{\lambda \to 0^+} R(\lambda) = 0 = R(0)$).
- **Counterexample**: `Papers.arxiv_2605_11806.erratum_subroot_not_continuousAt_zero` in [`ErrataWitnesses.lean`](Papers/arxiv_2605_11806/ErrataWitnesses.lean) (wrapping `indicator_Ioi_isNontrivialSubRoot_not_continuousAt_zero` in [`SubRoot.lean`](Papers/arxiv_2605_11806/SubRoot.lean)) exhibits $\psi = \mathbf{1}_{(0, \infty)}$, which is a nontrivial sub-root function discontinuous at $0$.
- **Amended formalization**: `IsSubRoot.continuousOn_Ioi`, `IsSubRoot.continuousOn_Ici_of_tendsto_zero`, and `continuousOn_kernelComplexity_Ici` in [`SubRoot.lean`](Papers/arxiv_2605_11806/SubRoot.lean) prove continuity on $(0, \infty)$ in general and continuity on $[0, \infty)$ under $\lim_{r \to 0^+} \psi(r) = \psi(0)$, including for `kernelComplexity`.

---

### E4. Reversed Variance Comparison and Missing $+ d$ Scaling in Lemma 5

- **Source location**: `main.tex`, Appendix B, Lemma 5, lines 1337 and 1348 (`arXiv:2605.11806v1`).
- **Note**: Two discrepancies appear in Lemma 5:
  1. The displayed inequality on line 1337 reverses the left- and right-hand sides relative to the surrounding text (line 1333) and proof (line 1348), writing $\mathrm{Tr}(Q_{\mathbb{X}} \mathbb{K}^2 \mathbb{K}_\lambda^{-2}) \le \mathrm{Tr}(\mathbb{V}^2 \mathbb{V}_\lambda^{-2}) + \sigma^2 d/n$.
  2. Even in the intended direction (line 1348), multiplying $\mathrm{Tr}(P_{\mathbb{X}} \mathbb{K}^2 \mathbb{K}_\lambda^{-2})$ by $\sigma^2 / n$ is inconsistent with the unscaled traces $\mathrm{Tr}(\mathbb{V}^2 \mathbb{V}_\lambda^{-2})$ and $\mathrm{Tr}(Q_{\mathbb{X}} \mathbb{K}^2 \mathbb{K}_\lambda^{-2})$: the step from line 1344 to line 1348 introduces a spurious $\sigma^2 / n$ factor in front of $\mathrm{Tr}(P_{\mathbb{X}} \mathbb{K}^2 \mathbb{K}_\lambda^{-2})$, producing $+\,\sigma^2 d/n$ instead of $+\,d$ (after multiplying both sides of the trace inequality by $\sigma^2/n$, the variance gap between AKRR and two-step OLS+KRR is $\sigma^2 d/n$, i.e., $+ d$ at the trace level).
- **Counterexamples**:
  - `Papers.arxiv_2605_11806.erratum_lem_var_com_stated_false` in [`ErrataWitnesses.lean`](Papers/arxiv_2605_11806/ErrataWitnesses.lean) ($n = 82, d = 1, \sigma = 1, \lambda = 162/41$, $X = (1, 0, \dots, 0)$, $K(x,y) = (1 + 17x_0)(1 + 17y_0)$) gives $\mathrm{Tr}(Q_{\mathbb{X}}\mathbb{K}^2\mathbb{K}_\lambda^{-2}) = 5/81 > 1/25 + 1/82 = \mathrm{Tr}(\mathbb{V}^2\mathbb{V}_\lambda^{-2}) + \sigma^2 d/n$.
  - `Papers.arxiv_2605_11806.erratum_lem_var_com_proof_false` in [`ErrataWitnesses.lean`](Papers/arxiv_2605_11806/ErrataWitnesses.lean) ($n = 2, d = 1, \sigma = 1, \lambda = 2$, $X = (1, 0)$, $K(x,y) = (4 + 6x_0)(4 + 6y_0)$) gives $\mathrm{Tr}(\mathbb{V}^2\mathbb{V}_\lambda^{-2}) = 16/25 > 29/225 + 1/2 = \mathrm{Tr}(Q_{\mathbb{X}}\mathbb{K}^2\mathbb{K}_\lambda^{-2}) + \sigma^2 d/n$.
- **Amended formalization**: `akrr_var_le_twoStep_var_add_dim` in [`FixedDesignRidge.lean`](Papers/arxiv_2605_11806/FixedDesignRidge.lean) proves the exact unscaled trace inequality $\mathrm{Tr}(\mathbb{V}^2\mathbb{V}_\lambda^{-2}) \le \mathrm{Tr}(Q_{\mathbb{X}}\mathbb{K}^2\mathbb{K}_\lambda^{-2}) + d$.

---

### E5. Non-Idempotence of $Q_\mu$ in Ridge Projection Identities

- **Source location**: `main.tex`, Appendix C.2, Lemma 7, lines 1604–1605, and line 1634 (`arXiv:2605.11806v1`).
- **Note**: For $\mu > 0$, the ridge complement matrix $Q_\mu = \mathbb{I}_n - \mathbb{X}(\mathbb{X}^\top \mathbb{X} + n\mu\mathbb{I}_d)^{-1}\mathbb{X}^\top$ has eigenvalues $\mu / (\widehat{\tau}_j + \mu) \in (0, 1)$ on the column space of $\mathbb{X}$ and is therefore not idempotent ($Q_\mu^2 \ne Q_\mu$). Consequently, the three matrix identities in lines 1604–1605 and 1634—namely $Q_\mu P_{\mu,\lambda} = \widetilde{\mathbb{V}}\widetilde{\mathbb{V}}_\lambda^{-1}$, $Q_\mu Q_{\mu,\lambda} = \lambda Q_\mu \widetilde{\mathbb{V}}_\lambda^{-1} Q_\mu$, and $\mathrm{Tr}((Q_\mu P_{\mu,\lambda})^2) = \mathrm{Tr}(\widetilde{\mathbb{V}}^2 \widetilde{\mathbb{V}}_\lambda^{-2})$—do not hold as equalities for $\mu > 0$. Because $0 \preceq Q_\mu \preceq \mathbb{I}_n$, the upper bound $\mathrm{Tr}((Q_\mu P_{\mu,\lambda})^2) \le \mathrm{Tr}(\widetilde{\mathbb{V}}^2 \widetilde{\mathbb{V}}_\lambda^{-2})$ and operator norm bounds $\|Q_\mu P_{\mu,\lambda}\|_{\mathrm{op}} \le 1$, $\|Q_\mu Q_{\mu,\lambda}\|_{\mathrm{op}} \le 1$ hold, leaving Theorem 4 completely valid.
- **Counterexample**: `Papers.arxiv_2605_11806.erratum_ridge_projComp_identities_false` in [`ErrataWitnesses.lean`](Papers/arxiv_2605_11806/ErrataWitnesses.lean) ($n = 2, d = 1, \mu = 1, \lambda = 1$, $X = (1, -1)$, $K(x,y) = x_0 y_0$) shows that the $(0,0)$ entries of $Q_\mu P_{\mu,\lambda}$ vs. $\widetilde{\mathbb{V}}\widetilde{\mathbb{V}}_\lambda^{-1}$ are $1/12 \ne 1/10$, those of $Q_\mu Q_{\mu,\lambda}$ vs. $\lambda Q_\mu \widetilde{\mathbb{V}}_\lambda^{-1} Q_\mu$ are $2/3 \ne 3/5$, and the squared traces are $1/36 \ne 1/25$.
- **Amended formalization**: `ridge_projComp_resolvent_bounds` in [`MatrixSpectralTools.lean`](Papers/arxiv_2605_11806/MatrixSpectralTools.lean) establishes the operator-norm bounds $\|Q_\mu P_{\mu,\lambda}\|_{\mathrm{op}} \le 1$, $\|Q_\mu Q_{\mu,\lambda}\|_{\mathrm{op}} \le 1$, and trace inequality $\mathrm{Tr}((Q_\mu P_{\mu,\lambda})^2) \le \mathrm{Tr}(\widetilde{\mathbb{V}}^2 \widetilde{\mathbb{V}}_\lambda^{-2})$ used in `akrrRidge_predRisk_le` ([`FixedDesignRidge.lean`](Papers/arxiv_2605_11806/FixedDesignRidge.lean)).

## Source & Attribution

- **Title**: *Adaptive Kernel Ridge Regression with Linear Structure: Sharp Oracle Inequalities and Minimax Optimality*
- **Author(s)**: Xin Bing, Chao Wang
- **Copyright**: Copyright © 2026 Xin Bing, Chao Wang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2605.11806 (`arXiv:2605.11806v1`, dated 2026-05-12); arXiv math.ST (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

---

## Overview & Formalization Scope

This Lean 4 formalization covers the mathematical definitions, algorithms, lemmas, theorems, and remarks of Xin Bing and Chao Wang, *"Adaptive Kernel Ridge Regression with Linear Structure: Sharp Oracle Inequalities and Minimax Optimality"* (`arXiv:2605.11806v1`, dated 2026-05-12). Every declaration lives inside `namespace Papers.arxiv_2605_11806` and is proved **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with no additional axioms.

All theoretical results in Sections 1–4 and Appendices A, B, and C are formalized, including unpenalized and ridge-regularized Adaptive Kernel Ridge Regression (AKRR), comparison with standard KRR and the two-step OLS+KRR estimator, fixed-design and random-design sharp oracle inequalities, $L^2(\rho)$ orthogonal-projection simplifications, universal consistency on compact domains, minimax upper rates under polynomial, Sobolev, and exponential eigenvalue decay, matching random-design minimax lower bounds over $\mathcal{B}_{\mathcal{H}_K}$, linear predictors, and the additive class $\mathcal{F}$, intended-domain non-vacuity models, and formal counterexamples for the five source discrepancies recorded in `## Formalization Notes`. Section 5 and Appendices B.1 and D report empirical Monte Carlo simulation experiments.

---

## Module & Theorem Mapping

| Lean Module (`Papers.arxiv_2605_11806.*`) | Paper Reference (`main.tex`) | Key Declarations |
|:--- |:--- |:--- |
| `Basic` | Sections 1–2 (eqs. (1)–(5)), Section 3.1 Assumption 1 | `IsKernelPSD`, `kernelMatrix`, `designMatrix`, `projMatrix`, `projCompMatrix`, `ridgeProjMatrix`, `ridgeCompMatrix`, `predRisk`, `fixedPredRisk`, `IsZeroMeanVarNoise`, `krrFitVec` |
| `SubRoot` | Section 3.2 ($R(\lambda)$, $\delta_n$, eq. (20)), Appendix A.5 Lemmas 3–4 | `IsSubRoot`, `IsNontrivialSubRoot`, `subRootFixedPoint`, `existsUnique_fixedPoint_of_isNontrivialSubRoot`, `kernelComplexity`, `criticalRadius`, `criticalRadius_ge_min_div` |
| `EigenvalueDecay` | Section 3.2 Remark 7 (polynomial & exponential rates for $\delta_n$) | `criticalRadius_polynomial_rate`, `criticalRadius_exponential_rate` |
| `Estimators` | Section 2 (eqs. (8)–(11)), Remark 1, Appendix A.1 | `akrrObjective`, `akrrProfileAlpha`, `akrrReducedObjective`, `akrrW`, `akrrG`, `akrrAlpha`, `akrrPred`, `isMinOn_akrrObjective`, `twoStepPred`, `iterPred`, `iterPred_one`, `akrrAlpha_fixedPoint`, `akrrG_fixedPoint`, `tendsto_iterAlpha_atTop`, `tendsto_iterG_atTop`, `tendsto_iterPred_atTop` |
| `RidgeEstimators` | Section 4 (eqs. (25)–(27)), Appendix C.1 Lemma 6 | `akrrRidgeObjective`, `akrrRidgeProfileAlpha`, `akrrRidgeReducedObjective`, `akrrRidgeBeta`, `akrrRidgeG`, `akrrRidgeAlpha`, `akrrRidgePred`, `isMinOn_akrrRidgeObjective` |
| `RidgeLimits` | Section 4 ($\mu = 0$, $\mu \to \infty$, $\lambda \to \infty$ limiting estimators) | `tendsto_akrrRidgeAlpha_atTop_mu`, `tendsto_akrrRidgeG_atTop_mu`, `tendsto_akrrRidgePred_atTop_mu`, `tendsto_akrrRidgeG_atTop_lam`, `tendsto_akrrRidgeAlpha_atTop_lam`, `tendsto_akrrRidgePred_atTop_lam` |
| `MatrixSpectralTools` | Appendices A.2, A.4, C.2 Lemmas 1, 2, 7 | `sortedEig`, `sortedEig_conj_le_of_posSemidef_le_one`, `sum_div_add_sq_conj_le`, `ols_projComp_resolvent_identities`, `ridge_projComp_resolvent_bounds`, `ridgeProjMatrix_sq_trace_eq` |
| `FixedDesign` | Section 3.1 Theorems 1–2 (eqs. (13), (15)), Remarks 2–3, Appendices A.2–A.4 | `krr_predRisk_le`, `akrr_predRisk_le`, `akrr_var_sum_le_krr_var_sum`, `akrr_fixed_bound_le_krr_fixed_bound`, `akrr_predRisk_linear_le` |
| `FixedDesignRidge` | Section 4 Theorem 4 (eq. (28)), Appendix B Theorem 6 & Lemma 5, Appendix C.2 | `twoStep_predRisk_le`, `akrr_var_le_twoStep_var_add_dim`, `ridge_hat_matrix_sq_trace_le`, `akrrRidge_predRisk_le`, `akrrRidge_var_sum_le_krr_var_sum` |
| `OperatorJensen` | Appendices A.5 & C.3 (resolvent operator convexity & Bochner Jensen inequality) | `convexOn_resolventQuadForm`, `concaveOn_filterQuadForm`, `integral_filterQuadForm_le` |
| `RandomDesignSpectral` | Sections 3.2 & 4, Appendices A.5 & C.3 (effective dimension & empirical filter traces) | `traceEffectiveDim`, `popCovMatrix`, `integral_traceEffectiveDim_sampleCov_le`, `empiricalFilterOp`, `tsum_inner_empiricalFilter_eq_trace_kernelMatrix` |
| `MercerSpectral` | Section 3.2 Assumptions 2–3 (eqs. (18)–(19)), Appendix A.5 | `HasMercerDecomposition`, `rkhsEigenbasis`, `integral_empiricalCovOp_eq_covOp`, `integral_trace_kernelMatrix_filter_le`, `integral_sum_projCompMatrix_eig_sq_le`, `integral_sum_ridgeCompMatrix_eig_sq_le` |
| `RandomDesignNoise` | Section 3.2 (conditional noise model & measurability) | `IsCondZeroMeanVarNoise`, `memLp_rkhs_of_mercer`, `memLp_linear_of_integrable_sq`, `predRisk_det_eq_integral`, `memLp_hatMatrix_residual` |
| `RandomDesign` | Section 3.2 Theorem 3 (eq. (21)), Appendix A.5 | `krr_random_predRisk_le`, `akrr_random_predRisk_le` |
| `RandomDesignRidge` | Section 4 Theorem 5 & linear ridge specialization, Appendix C.3 | `akrrRidge_random_predRisk_le`, `akrrRidge_random_predRisk_linear_le`, `akrrRidge_random_predRisk_linear_ridge_rate`, `exists_lam_akrrRidge_random_predRisk_linear_ridge_rate` |
| `OracleSimplifications` | Section 3.2 Remarks 4–5 (eqs. (22)–(24)) | `projLinearL2`, `projLinearOrthL2`, `iInf_predRisk_eq_iInf_projLinearOrthL2`, `akrr_random_predRisk_wellSpecified_le`, `akrr_random_predRisk_kappa_le`, `akrr_random_predRisk_wellSpecified_piecewise_le`, `akrr_random_predRisk_universal_le`, `akrr_random_predRisk_universal_piecewise_le` |
| `MinimaxRates` | Section 3.2 Remarks 6–7 ($d(\delta_n)$, regularity, $\mathcal{F}$, explicit polynomial/Sobolev/exponential upper rates) | `statDim`, `IsRegularKernel`, `criticalRadius_ge_statDim_div`, `criticalRadius_le_one_add_mul_statDim_div`, `adaptiveModelClass`, `akrr_random_predRisk_adaptiveModelClass_le`, `akrr_random_predRisk_polynomial_rate`, `akrr_random_predRisk_sobolev_rate`, `akrr_random_predRisk_exponential_rate` |
| `MinimaxLowerBounds` | Section 3.2 Remark 6 (*Minimax optimality*, `main.tex` ll. 551–560) | `gaussianRegSampleKernel`, `l2PredLoss`, `rkhsUnitBall_minimaxRisk_lower_bound`, `linear_minimaxRisk_lower_bound`, `adaptiveModelClass_minimaxRisk_lower_bound`, `adaptiveModelClass_iSup_risk_lower_bound`, `minimax_optimality_joint_nonvacuity` |
| `NonVacuity` | Sections 3.1, 3.2, 4 (joint satisfiability & non-degeneracy witnesses) | `isZeroMeanVarNoise_rademacher`, `fixedDesign_joint_nonvacuity`, `atomicMercerDecomposition`, `randomDesign_polynomial_joint_nonvacuity`, `randomDesign_exponential_joint_nonvacuity` |
| `ErrataWitnesses` | `## Formalization Notes` E1–E5 (`main.tex` ll. 308, 553, 1007, 1296, 1337, 1348, 1604–1605, 1634) | `erratum_coeff_and_fit_missing_sqrt_n`, `erratum_head_sum_not_regular_tail`, `erratum_subroot_not_continuousAt_zero`, `erratum_lem_var_com_stated_false`, `erratum_lem_var_com_proof_false`, `erratum_ridge_projComp_identities_false` |

---
