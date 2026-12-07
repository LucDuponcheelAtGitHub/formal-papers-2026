# Empirical Likelihood Inference for Sen and Sen--Shorrocks--Thon Indices (`arXiv:2603.17327v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

All items below concern compiled statements in `Final_04_March.tex` (`arXiv:2603.17327v1`, lines 1--1624). Each discrepancy is demonstrated by a Lean 4 counterexample in `Papers/arxiv-2603.17327/Counterexamples.lean` on the continuous $\mathrm{Uniform}(0, 2)$ income distribution at poverty line $z = 1$ (where $F(1) = 1/2$, $S = 1/3$, and $S_h = 5/12$), and its sharp corrected form is proved in `Papers/arxiv-2603.17327/SenInference.lean` and `Papers/arxiv-2603.17327/SSTInference.lean`.

---

### 1. Theorem 3 (`Final_04_March.tex` lines 204--214): Missing Factors and Poverty-Line Indicator in $h_1(x)$

- **Compiled statement (`arXiv:2603.17327v1`, lines 204--214)**:
  Theorem 3 states that $\sqrt{n}(\widehat{S} - S) \xrightarrow{d} \mathcal{N}(0, \sigma^2)$ with $\sigma^2 = \frac{4}{z^2}\big(\frac{1}{F^2(z)}\sigma_1^2 + \frac{\Delta_1^2}{F^4(z)}\sigma_2^2 - \frac{2\Delta_1}{F^3(z)}\sigma_{12}\big)$, where $\sigma_1^2 = \mathrm{Var}(h_1^{\mathrm{paper}}(X))$, $\sigma_2^2 = \frac{1}{4}F(z)(1 - F(z))$, $\sigma_{12} = \frac{1}{2}\int_0^z \big[x(F(x) - F(z)) - \int_0^x y\,dF(y)\big]\,dF(x)$, and
  $$h_1^{\mathrm{paper}}(x) = x\big(F(x) - F(z)\big) - \int_0^x y\,dF(y).$$
- **Note**:
  For the symmetric degree-$2$ kernel $\psi_1(x, y) = \frac{1}{2}(z - \min(x, y))\mathbf{1}_{\max(x, y) \le z}$, conditioning on $X_1 = x$ for continuous $F$ supported on $(0, \infty)$ gives
  $$g_1(x) = \mathbb{E}[\psi_1(x, X_2)] = \frac{1}{2}\Big[z F(z) + x\big(F(x) - F(z)\big) - \int_{(0, x]} y\,dF(y)\Big]\mathbf{1}_{x \le z}.$$
  The expression $h_1^{\mathrm{paper}}(x)$ omits the factor $1/2$, the additive constant $\frac{1}{2}z F(z)$ (which shifts the mean so $\mathbb{E}[h_1^{\mathrm{paper}}(X)] \neq 0$), and the indicator $\mathbf{1}_{x \le z}$ (which truncates the support at $z$), and the outer factor in $\sigma^2$ is $4/z^2$ rather than $16/z^2$.
- **Counterexample (`Counterexamples.lean`: `counterexample_theorem3_asympVar`)**:
  For $\mu = \mathrm{Uniform}(0, 2)$ and $z = 1$, $h_1^{\mathrm{paper}}(x) = x^2/4 - x/2$ on $(0, 2)$ yields $\sigma_{1,\mathrm{paper}}^2 = 1/180$, $\sigma_2^2 = 1/16$, $\sigma_{12,\mathrm{paper}} = -1/24$, and $\sigma_{\mathrm{paper}}^2 = 61/180$, whereas the true first-order projection $g_1(x) = (\frac{1}{4} - \frac{1}{4}x + \frac{1}{8}x^2)\mathbf{1}_{x \le 1}$ gives $\sigma_1^2 = 11/1440$, $\sigma_{12} = 1/48$, and $\sigma^2 = 7/45 \neq 61/180$.
- **Amended formalization (`SenInference.lean`)**:
  `senProj1` and `senAsympVar` define $g_1(x)$ and $\sigma^2$ with the exact Hoeffding projection (`uStatProj1_senKernel1_eq`), and `tendstoInDistribution_senEstimator_normal` proves $\sqrt{n}(\widehat{S} - S) \xrightarrow{d} \mathcal{N}(0, \sigma^2)$.

---

### 2. Theorem 4 (`Final_04_March.tex` lines 303--308): Uncalibrated Wilks Limit After Plugging In $F_n$

- **Compiled statement (`arXiv:2603.17327v1`, lines 260--265, 303--308)**:
  Using the empirical plug-in estimating equation $\widehat{K}(X_i, S) = \big(2(z - X_i)(F_n(z) - F_n(X_i)) - z S\big)\mathbf{1}_{X_i \le z}$, Theorem 4 states that $-2\log L(S) \xrightarrow{d} \chi^2_1$.
- **Note**:
  Replacing $F$ by $F_n$ inside $\widehat{K}(X_i, S)$ introduces an additional $U$-statistic projection term in the sample average $n^{-1}\sum_{i=1}^n \widehat{K}(X_i, S) = \frac{2(n-1)}{n}U_{1,n} - z S U_{2,n}$ (`avg_senEmpiricalELScoreFn_eq_of_injective`), whose asymptotic variance is
  $$\sigma_3^2 = \mathrm{Var}\big((4 g_1(X) - z S)\mathbf{1}_{X \le z}\big),$$
  whereas the empirical second moment $n^{-1}\sum_{i=1}^n \widehat{K}(X_i, S)^2$ converges in probability to $\sigma_4^2 = \mathbb{E}[K(X, S)^2]$. Consequently, $-2\log L(S)$ converges in distribution to $(\sigma_3^2 / \sigma_4^2)\chi^2_1$ rather than $\chi^2_1$.
- **Counterexample (`Counterexamples.lean`: `counterexample_theorem4_wilks_scale`)**:
  For $\mu = \mathrm{Uniform}(0, 2)$ and $z = 1$, $\sigma_3^2 = 7/180$ while $\sigma_4^2 = 2/45 = 8/180$, giving scaling factor $\sigma_3^2 / \sigma_4^2 = 7/8 \neq 1$.
- **Amended formalization (`SenELInference.lean`)**:
  `tendstoInDistribution_senProfileEL_scaled_chiSquared` proves $-2\log L(S) \xrightarrow{d} (\sigma_3^2 / \sigma_4^2)\chi^2_1$ whenever $\sigma_3^2, \sigma_4^2 > 0$.

---

### 3. Theorem 6 (`Final_04_March.tex` lines 448--454 vs. Appendix line 1612): Main-Text Expression for $\sigma_2^2$

- **Compiled statement (`arXiv:2603.17327v1`, lines 448--454)**:
  The main-text statement of Theorem 6 writes
  $$\sigma_{2,\mathrm{main}}^2 = \mathrm{Var}\!\left(\Big(F(X) - \frac{1}{z}\int_0^X y\,dF(y)\Big)\mathbf{1}_{X > z} + \Big(1 - \frac{X}{z} + F(X) - \frac{1}{z}\Big(X + \int_0^X y\,dF(y)\Big)\Big)\mathbf{1}_{X \le z}\right).$$
- **Note**:
  As derived in the paper's own Appendix proof (`Final_04_March.tex`, lines 1605--1617), the true first-order Hoeffding projection of the SST kernel $\psi_3(X_1, X_2) = (1 - \min(X_1, X_2)/z)\mathbf{1}_{\min(X_1, X_2) \le z}$ is
  $$g_2(x) = \Big(F(z) - \frac{1}{z}\int_{(0, z]} y\,dF(y)\Big)\mathbf{1}_{x > z} + \Big(1 - \frac{1}{z}\Big(x(1 - F(x)) + \int_{(0, x]} y\,dF(y)\Big)\Big)\mathbf{1}_{x \le z}.$$
  The main-text display replaces $F(z)$ and $\int_0^z$ with $F(X)$ and $\int_0^X$ on $\{X > z\}$ and expands $-x(1 - F(x))/z$ with incorrect signs on $\{X \le z\}$.
- **Counterexample (`Counterexamples.lean`: `counterexample_theorem6_mainText_asympVar`)**:
  For $\mu = \mathrm{Uniform}(0, 2)$ and $z = 1$, the main-text formula evaluates to $4\sigma_{2,\mathrm{main}}^2 = 47/90$, whereas the Appendix formula gives $4\sigma_2^2 = 37/180 \neq 47/90$.
- **Amended formalization (`SSTInference.lean`)**:
  `sstProj1` and `sstAsympVar` follow the Appendix projection (`uStatProj1_sstKernel_eq`), and `tendstoInDistribution_sstEstimator_normal` proves $\sqrt{n}(\widehat{S}_h - S_h) \xrightarrow{d} \mathcal{N}(0, 4\sigma_2^2)$.

---

### 4. Theorem 7 (`Final_04_March.tex` lines 483--497): Omitted Poverty-Line Indicator and Plug-In Variance Scaling

- **Compiled statement (`arXiv:2603.17327v1`, lines 483--497)**:
  Theorem 7 defines $M(X_i, S_h) = 2(z - X_i)(1 - F(X_i)) - z S_h$ and $\widehat{M}(X_i, S_h) = 2(z - X_i)(1 - F_n(X_i)) - z S_h$ without the indicator $\mathbf{1}_{X_i \le z}$, and claims $J_1(S_h) \xrightarrow{d} \chi^2_1$.
- **Note**:
  1. Because $S_h = \frac{2}{z}\int_{(0, z]} (z - x)(1 - F(x))\,dF(x)$ integrates only over $(0, z]$, omitting $\mathbf{1}_{X_i \le z}$ includes negative contributions $2(z - X_i)(1 - F(X_i)) < 0$ for $X_i > z$, so $\mathbb{E}[M(X, S_h)] \neq 0$ whenever $F(z) < 1$ and the profile EL constraint becomes asymptotically infeasible with probability $1$.
  2. Even after inserting $\mathbf{1}_{X_i \le z}$ so that $\mathbb{E}[M_{\mathrm{rep}}(X, S_h)] = 0$, plugging in $F_n$ yields the exact sample-average identity $n^{-1}\sum_{i=1}^n \widehat{M}(X_i, S_h) = \frac{n-1}{n} z \widehat{S}_h - z S_h$ (`avg_sstEmpiricalELScoreFn_eq_of_injective`), whose asymptotic variance is $\sigma_{3,\mathrm{SST}}^2 = z^2 \cdot 4\sigma_2^2$, whereas the empirical second moment converges to $\sigma_{4,\mathrm{SST}}^2 = \mathbb{E}[M_{\mathrm{rep}}(X, S_h)^2]$. Thus the Wilks limit is $(\sigma_{3,\mathrm{SST}}^2 / \sigma_{4,\mathrm{SST}}^2)\chi^2_1$.
- **Counterexample (`Counterexamples.lean`: `counterexample_theorem7_sstel`)**:
  For $\mu = \mathrm{Uniform}(0, 2)$ and $z = 1$, $\mathbb{E}[M(X, S_h)] = -1/12 \neq 0$; after restoring $\mathbf{1}_{X_i \le z}$, $\sigma_{3,\mathrm{SST}}^2 = 37/180$ while $\sigma_{4,\mathrm{SST}}^2 = 247/720$, giving scaling ratio $148/247 \neq 1$.
- **Amended formalization (`SSTELInference.lean`)**:
  `sstELScoreFn` and `sstEmpiricalELScoreFn` include $\mathbf{1}_{X_i \le z}$, and `tendstoInDistribution_sstProfileEL_scaled_chiSquared` proves $-2\log \widetilde{EL}(S_h) \xrightarrow{d} (\sigma_{3,\mathrm{SST}}^2 / \sigma_{4,\mathrm{SST}}^2)\chi^2_1$.

## Source & Attribution

- **Title**: *Empirical Likelihood Inference for Sen and Sen--Shorrocks--Thon Indices*
- **Author(s)**: Sreelakshmi N, Saparya Suresh, Sudheesh K. Kattumannil
- **Copyright**: Copyright © 2026 Sreelakshmi N, Saparya Suresh, Sudheesh K. Kattumannil (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2603.17327 (`arXiv:2603.17327v1`); arXiv stat.ME (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

---

## Overview & Verification Scope

This directory contains a Lean 4 formalization of the nonparametric $U$-statistic estimators, asymptotic normality theorems, profile empirical likelihood (EL) confidence intervals, and jackknife empirical likelihood (JEL) confidence intervals for the **Sen poverty index** $S$ and the **Sen--Shorrocks--Thon (SST) poverty index** $S_h$ developed in Sreelakshmi N, Saparya Suresh, and Sudheesh K. Kattumannil (*"Empirical Likelihood Inference for Sen and Sen--Shorrocks--Thon Indices"*, `arXiv:2603.17327v1`, `stat.ME`).

All theorems in `Papers.arxiv_2603_17327` are proved with zero `sorry`s under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) using `Mathlib`, `TauCeti`, and `PaperLib`:

- **Section 2 (Sen Index Estimation & Inference, Theorems 1--5)**:
  - Population Sen index $S = H(I + (1 - I)G_p)$ and its symmetric degree-$2$ $U$-statistic representation $S = 2\delta_1 / (z\delta_2)$ (`senIndex_eq_senIndexRatio`).
  - Ratio estimator $\widehat{S} = 2 U_{1,n} / (z U_{2,n})$, order-statistic simplification (Eq. (9)), weak consistency (`tendsto_prob_abs_senEstimator_sub_ge`, **Theorem 1**), and asymptotic unbiasedness (`tendsto_integral_senEstimator`, **Theorem 2**).
  - Asymptotic normality $\sqrt{n}(\widehat{S} - S) \xrightarrow{d} \mathcal{N}(0, \sigma^2)$ with the repaired Hoeffding first-order projection variance (`tendstoInDistribution_senEstimator_normal`, **Theorem 3**; see `## Formalization Notes` Item 1).
  - Profile empirical likelihood Wilks limit $-2\log L(S) \xrightarrow{d} (\sigma_3^2 / \sigma_4^2)\chi^2_1$ with explicit variance calibration accounting for plug-in $F_n$ estimation (`tendstoInDistribution_senProfileEL_scaled_chiSquared`, **Theorem 4**; see `## Formalization Notes` Item 2).
  - Jackknife empirical likelihood Wilks limit $-2\log R_{\mathrm{JEL}}(S) \xrightarrow{d} \chi^2_1$ via delete-one $U$-statistic pseudo-values (`tendstoInDistribution_senJEL_chiSquared`, **Theorem 5**).
- **Section 3 (SST Index Estimation & Inference, Theorems 6--8)**:
  - Population SST index $S_h = 2\int_0^z (1 - x/z)(1 - F(x))\,dF(x)$, unbiased symmetric degree-$2$ $U$-statistic estimator $\widehat{S}_h$ (`integral_sstEstimator_eq`), order-statistic simplification (Eq. (24)), and weak consistency (`tendsto_prob_abs_sstEstimator_sub_ge`).
  - Asymptotic normality $\sqrt{n}(\widehat{S}_h - S_h) \xrightarrow{d} \mathcal{N}(0, 4\sigma_2^2)$ using the Appendix Hoeffding projection (`tendstoInDistribution_sstEstimator_normal`, **Theorem 6**; see `## Formalization Notes` Item 3).
  - Profile empirical likelihood Wilks limit $-2\log \widetilde{EL}(S_h) \xrightarrow{d} (\sigma_{3,\mathrm{SST}}^2 / \sigma_{4,\mathrm{SST}}^2)\chi^2_1$ with restored poverty-line indicator $\mathbf{1}_{X_i \le z}$ and $\sigma_{3,\mathrm{SST}}^2 = z^2 \cdot 4\sigma_2^2$ (`tendstoInDistribution_sstProfileEL_scaled_chiSquared`, **Theorem 7**; see `## Formalization Notes` Item 4).
  - Jackknife empirical likelihood Wilks limit $-2\log J_2(S_h) \xrightarrow{d} \chi^2_1$ (`tendstoInDistribution_sstJEL_chiSquared`, **Theorem 8**).
- **Section 4 & Section 5**: Section 4 discusses empirical data illustrations, and Section 5 reports numerical simulation studies and confidence interval coverage tables (non-theorem empirical evaluation).

---

## Module & Source Mapping

| Lean Module | Source Section / Theorems | Key Declarations |
|:--- |:--- |:--- |
| `Papers/arxiv-2603.17327/EmpiricalLikelihood.lean` | Owen (1990) EL foundations used in §§2.2, 3.2 | `elSimplex`, `elRatio`, `elLogRatio`, `measurable_elLogRatio`, `HasInteriorZero`, `elMultiplier`, `elLogRatio_eq_two_sum_log`, `deterministic_wilks_bound`, `tendstoInDistribution_elLogRatio_scaled_chiSquared`, `tendstoInDistribution_elLogRatio_chiSquared` |
| `Papers/arxiv-2603.17327/JackknifeEL.lean` | Jing--Yuan--Zhou (2009) JEL foundations used in §§2.3, 3.3 | `uStat2PseudoValues`, `avg_uStat2PseudoValues_eq_empiricalUStat`, `tendstoInDistribution_jelLogRatio_uStat2_chiSquared` |
| `Papers/arxiv-2603.17327/SenIndex.lean` | §2, §2.1, Theorems 1 & 2 | `headcountRatio`, `incomeGapRatio`, `poorGiniIndex`, `senIndex`, `senKernel1`, `senKernel2`, `senIndexRatio`, `senIndex_eq_senIndexRatio`, `senEstimator`, `integral_senUStat1_and_senUStat2`, `senEstimator_eq_orderStats`, `tendsto_prob_abs_senEstimator_sub_ge`, `tendsto_integral_senEstimator` |
| `Papers/arxiv-2603.17327/SenInference.lean` | §2.1, Theorem 3 | `senProj1`, `senProj2`, `senAsympVar`, `senAsympVar_eq_four_var_linComb`, `tendstoInDistribution_senEstimator_normal` |
| `Papers/arxiv-2603.17327/SenELInference.lean` | §§2.2--2.3, Theorems 4 & 5 | `senELScoreFn`, `senEmpiricalELScoreFn`, `avg_senEmpiricalELScoreFn_eq_of_injective`, `tendstoInDistribution_senProfileEL_scaled_chiSquared`, `senJELKernel`, `senJELPseudoValues`, `tendstoInDistribution_senJEL_chiSquared` |
| `Papers/arxiv-2603.17327/SSTInference.lean` | §§3, 3.1, Theorem 6 | `sstIndex`, `sstKernel`, `sstEstimator`, `integral_sstEstimator_eq`, `sstEstimator_eq_orderStats`, `tendsto_prob_abs_sstEstimator_sub_ge`, `sstProj1`, `sstAsympVar`, `tendstoInDistribution_sstEstimator_normal` |
| `Papers/arxiv-2603.17327/SSTELInference.lean` | §§3.2--3.3, Theorems 7 & 8 | `sstELScoreFn`, `sstEmpiricalELScoreFn`, `avg_sstEmpiricalELScoreFn_eq_of_injective`, `tendstoInDistribution_sstProfileEL_scaled_chiSquared`, `sstJELKernel`, `sstJELPseudoValues`, `tendstoInDistribution_sstJEL_chiSquared` |
| `Papers/arxiv-2603.17327/Counterexamples.lean` | Counterexamples & joint non-vacuity on $\mathrm{Uniform}(0, 2)$ | `unif02`, `senIndexRatio_unif02_one`, `sstIndex_unif02_one`, `counterexample_theorem3_asympVar`, `counterexample_theorem4_wilks_scale`, `counterexample_theorem6_mainText_asympVar`, `counterexample_theorem7_sstel`, `joint_nonvacuity_unif02_one` |
| `Papers/arxiv-2603.17327.lean` | Root export module | Re-exports all eight submodules above |
