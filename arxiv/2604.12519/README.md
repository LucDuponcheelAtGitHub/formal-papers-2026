# Instantiating Bayesian CVaR Lower Bounds in Interactive Decision Making Problems (`arXiv:2604.12519v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of:

- **Title**: *Instantiating Bayesian CVaR lower bounds in Interactive Decision Making Problems*
- **Authors**: Raghav Bongole, Tobias J. Oechtering, Mikael Skoglund
- **Source**: [`arXiv:2604.12519v1`](https://arxiv.org/abs/2604.12519) (`bare_jrnl.tex`)

## Source & Attribution

- **Title**: *Instantiating Bayesian CVaR lower bounds in Interactive Decision Making Problems*
- **Author(s)**: Raghav Bongole, Tobias J. Oechtering, Mikael Skoglund
- **Copyright**: Copyright © 2026 Raghav Bongole, Tobias J. Oechtering, Mikael Skoglund (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2604.12519 (`arXiv:2604.12519v1`); arXiv cs.LG (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Notes

All compiled definitions, intermediate lemmas, propositions, corollaries, theorems, and remarks in `arXiv:2604.12519v1` are formalized inside `namespace Papers.arxiv_2604_12519` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

Two threshold-domain subtleties appear in the compiled text of `arXiv:2604.12519v1` (`bare_jrnl.tex`) and are formalized with sharp repaired domains alongside explicit counterexamples in [`Errata.lean`](Papers/arxiv_2604_12519/Errata.lean):

1. **Threshold domain of the bounded-hinge transform and benchmark (`cor:hinge-lower`, `bare_jrnl.tex:1019–1050`)**: For a loss satisfying $0 \le L(M, X) \le L_{\max}$ ($L_{\max} > 0$), the statement fixes an arbitrary $t \in \mathbb{R}$ and writes $\phi_t(\ell) := (\ell - t)_+ / L_{\max} \in [0, 1]$ and $\mathrm{Bern}(b_t)$ where $b_t := \mathbb{E}_{\mu \otimes Q}[\phi_t(L)]$. When $t < 0$, $\phi_t(\ell)$ can strictly exceed $1$ on $[0, L_{\max}]$ (e.g., $\phi_t(L_{\max}) = (L_{\max} - t)/L_{\max} > 1$) and $b_t$ can exceed $1$, leaving $\mathrm{Bern}(b_t)$ undefined.
   - **Verified counterexamples**: `Papers.arxiv_2604_12519.exists_hingeTransform_gt_one_of_lt_zero`, `Papers.arxiv_2604_12519.hingeTransform_not_mem_unitInterval_of_neg_t` (`Lmax = 1`, `ℓ = 1`, `t = -1`), and `Papers.arxiv_2604_12519.hingeBenchmark_not_mem_unitInterval_of_neg_t` (`μ = twoPointPrior 1 (-1)`, `Q = gaussianReal 0 1`, `L ≡ 1`, `t = -1`).
   - **Formalized repair**: In `bounded_hinge_fDiv_lower_bound` and `bounded_hinge_hellinger_lower_bound` ([`TwoPointHellinger.lean`](Papers/arxiv_2604_12519/TwoPointHellinger.lean)), the threshold hypothesis is $t \ge 0$, ensuring $\phi_t(\ell) \in [0, 1]$ and $b_t \in [0, 1]$.

2. **Compact vs. unconstrained threshold minimization in `cor:cvar-lower-bt` (`bare_jrnl.tex:1052–1063`), `lem:two-point-hellinger-cvar` (`bare_jrnl.tex:1073–1109, 1638–1686`), `cor:balanced-two-point-hellinger` (`bare_jrnl.tex:1120–1144, 1688–1704`), Theorem 1 (`prop:gaussian-mean-hellinger-cvar`, `bare_jrnl.tex:1258–1271, 1791–1815`), and Theorem 2 (`thm:two-armed-gaussian-hellinger-cvar`, `bare_jrnl.tex:1328–1342, 1896–1920`)**: Each result writes $\min_{t \in \mathbb{R}}$ around the Hellinger--CVaR objective and Theorems 1–2 equate it with $L_{\max}\Psi_\alpha(\dots)$. Allowing $t < 0$ changes the minimization:
   - At $\alpha = 0, \Gamma_H > 0$, for $t \le L_{\max}/2 - L_{\max}\Gamma_H$, the balanced objective equals $L_{\max}/2 + L_{\max}\Gamma_H - 2\sqrt{L_{\max}\Gamma_H}\sqrt{L_{\max}/2 - t}$, which diverges to $-\infty$ as $t \to -\infty$ (`Papers.arxiv_2604_12519.balancedHellingerObj_zero_eq_of_le`, `Papers.arxiv_2604_12519.not_bddBelow_balancedHellingerObj_zero_of_pos`, `Papers.arxiv_2604_12519.not_exists_isLeast_balancedHellingerObj_zero_of_pos`, `Papers.arxiv_2604_12519.not_bddBelow_twoPointHellingerObj_zero_of_pos`).
   - For $0 < \alpha < 1$, negative $t$ values strictly undercut both $\min_{t \in [0, L_{\max}]}$ and $L_{\max}\Psi_\alpha(\sqrt{2\Gamma_H})$: e.g., for Theorem 1 parameters $(n, \Delta, \alpha) = (2, 1/2, 1/2)$ at $t = -7/2$ (`Papers.arxiv_2604_12519.gaussianMean_unconstrained_min_strictly_lt_psiAlpha`), for positive-regime $(n, \Delta, \alpha) = (1, 1/4, 1/4)$ at $t = -1/4$ (`Papers.arxiv_2604_12519.gaussianMean_unconstrained_min_strictly_lt_positive_psiAlpha`), and for Theorem 2 parameters $(T, g, \alpha) = (2, 1, 1/2)$ at $t = -7/2$ (`Papers.arxiv_2604_12519.gaussianBandit_unconstrained_min_strictly_lt_psiAlpha`).
   - **Formalized repair**: In `bayesianCVaR_fDiv_lower_bound`, `bayesianCVaR_hellinger_lower_bound`, `two_point_hellinger_cvar_lower_bound`, `balanced_two_point_hellinger_cvar_lower_bound`, `gaussian_mean_hellinger_cvar_variational`, and `two_armed_gaussian_hellinger_cvar_variational`, the infimum is taken over $t \in [0, L_{\max}]$ ($[0, 2\Delta]$ in Theorem 1, $[0, gT]$ in Theorem 2). Because the Rockafellar–Uryasev representation of CVaR for a $[0, L_{\max}]$-valued loss attains its minimum on $[0, L_{\max}]$ (`isLeast_bayesianCVaR_Icc`), all variational lower bounds hold faithfully and yield the exact closed-form $\Psi_\alpha$ and $c_\alpha$ bounds in Lemma 1, Corollary 3, Theorem 1, and Theorem 2.

## Module Map

### Paper Modules (`Papers/arxiv_2604_12519/`)

| Module | Source Coverage | Key Declarations |
| :--- | :--- | :--- |
| [`../arxiv-2604.12519.lean`](Papers/arxiv_2604_12519/) | Umbrella export | Re-exports all modules of the formalization |
| [`ScalarMinimization.lean`](Papers/arxiv_2604_12519/ScalarMinimization.lean) | Section 4, Lemma `lem:scalar-min`, Remark `rem:comparison-with-bayes-risk` | `psiAlpha`, `cAlpha`, `optimalRho`, `scalarMinObj`, `isLeast_scalarMinObj`, `isGreatest_mul_psiAlpha`, `cAlpha_strictMonoOn`, `two_div_twenty_seven_lt_cAlpha`, `psiAlpha_monoOn_alpha` |
| [`TwoPointHellinger.lean`](Papers/arxiv_2604_12519/TwoPointHellinger.lean) | Section 2, `cor:hinge-lower`, `cor:cvar-lower-bt`, Section 3 (`lem:two-point-hellinger-cvar`, `cor:balanced-two-point-hellinger`, `prop:cvar-dominates-bayes-risk`) | `bayesRisk`, `bayesianCVaR`, `hingeTransform`, `hingeBenchmark`, `bernoulliFDivLower`, `bernoulliHellingerInv`, `bounded_hinge_fDiv_lower_bound`, `bounded_hinge_hellinger_lower_bound`, `bayesianCVaR_fDiv_lower_bound`, `bayesianCVaR_hellinger_lower_bound`, `two_point_hellinger_cvar_lower_bound`, `balanced_two_point_hellinger_cvar_psiAlpha`, `bayesRisk_le_bayesianCVaR` |
| [`GaussianEstimation.lean`](Papers/arxiv_2604_12519/GaussianEstimation.lean) | Section 4.1, Theorem 1 (`prop:gaussian-mean-hellinger-cvar`), Remark `rem:comparison-with-bayes-risk` | `gaussianRealKernel`, `gaussianSampleKernel`, `estTranscriptKernel`, `gaussianMeanTruncLoss`, `gaussianMeanAbsLoss`, `klDiv_estTranscriptKernel`, `gaussian_mean_hellinger_cvar_variational`, `gaussian_mean_hellinger_cvar_psiAlpha`, `gaussian_mean_hellinger_cvar_optimal`, `gaussian_mean_worst_case_cvar_ereal`, `gaussian_mean_worst_case_cvar_sSup`, `gaussian_mean_cvar_strictly_exceeds_bayes_benchmark` |
| [`GaussianBandit.lean`](Papers/arxiv_2604_12519/GaussianBandit.lean) | Section 4.2, Theorem 2 (`thm:two-armed-gaussian-hellinger-cvar`), Remark `rem:comparison-with-bayes-risk` | `gaussianBanditEnv`, `gaussianBanditTrajKernel`, `twoArmedRegret`, `toReal_klDiv_gaussianBanditTrajKernel`, `two_armed_gaussian_hellinger_cvar_variational`, `two_armed_gaussian_hellinger_cvar_psiAlpha`, `two_armed_gaussian_hellinger_cvar_optimal`, `two_armed_gaussian_worst_case_cvar_ereal`, `two_armed_gaussian_worst_case_cvar_sSup_Ioc`, `two_armed_gaussian_cvar_strictly_exceeds_bayes_benchmark` |
| [`Errata.lean`](Papers/arxiv_2604_12519/Errata.lean) | Threshold-domain counterexamples | `exists_hingeTransform_gt_one_of_lt_zero`, `hingeBenchmark_not_mem_unitInterval_of_neg_t`, `not_bddBelow_balancedHellingerObj_zero_of_pos`, `gaussianMean_unconstrained_min_strictly_lt_psiAlpha`, `gaussianMean_unconstrained_min_strictly_lt_positive_psiAlpha`, `gaussianBandit_unconstrained_min_strictly_lt_psiAlpha` |

### Reusable Background Modules (`PaperLib/`)

| Module | Purpose |
| :--- | :--- |
| [`../../PaperLib/InformationTheory/Renyi/BernoulliHellinger.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/InformationTheory/Renyi/BernoulliHellinger.lean) | Squared Hellinger vs. KL dominance, Bernoulli Hellinger inversion `bernoulliHellingerLower`, expectation contraction for `[0, 1]`-valued maps, and composition-product Hellinger disintegration |
| [`../../PaperLib/Probability/Decision/BoundedRiskMeasure.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Probability/Decision/BoundedRiskMeasure.lean) | Compact-interval Rockafellar–Uryasev attainment `isLeast_rockafellarUryasev_Icc_of_bounded`, monotonicity, and dual density representation of Expected Shortfall / CVaR |
| [`../../PaperLib/Probability/Decision/OnlineRegret/SequentialBanditKL.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Probability/Decision/OnlineRegret/SequentialBanditKL.lean) | Sequential `SeqBanditHistory`, `banditHistoryPullCount`, `banditTrajMeasure`, and exact pull-count KL divergence decomposition |

## Verification

Verified on a frozen git commit under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

```bash
lake build
lake exe runLinter --no-build
lake env .lake/build/bin/module-system 'Papers.arxiv_2604_12519'
```
