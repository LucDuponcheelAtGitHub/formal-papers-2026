# Lower Bounds for Bayesian CVaR in Interactive Problems with Local Differential Privacy

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

Source: Raghav Bongole, Amirreza Zamani, Tobias J. Oechtering, and Mikael Skoglund, *Lower bounds for Bayesian CVaR in interactive problems with local differential privacy*, `arXiv:2610.28153v1` (https://arxiv.org/abs/2610.28153).

All fixed-prior lower bounds and all explicit optimized-parameter lower bounds (`eq:gaussian-mean-fixed`, `eq:gaussian-mean-optimized`, `eq:kbandit-fixed`, `eq:kbandit-optimized`, `eq:gaussian-ldp-mean-fixed`, `eq:gaussian-ldp-mean-fixed-simple`, `eq:gaussian-ldp-mean-optimized`, `eq:gaussian-ldp-bandit-fixed`, `eq:gaussian-ldp-bandit-simple`, `eq:gaussian-ldp-bandit-optimized`, `eq:bounded-ldp-fixed`, and `eq:bounded-ldp-rate`), together with Generalized Interactive Fano (`thm:generalized-fano`), the Bayesian CVaR Corollary (`cor:general-cvar`), the Reverse-KL Bernoulli Lemma (`lem:reverse-kl`), and Adaptive LDP Transcript Contraction (`prop:ldp-transcript`), hold verbatim as stated in `arXiv:2610.28153v1`.

In four theorems, the trailing `≳` rate display replaces `\log(1 / [8(1 - \alpha)])` (or `\log(K / [8(K - 1)(1 - \alpha)])`) by `\log(1 / (1 - \alpha))` while keeping the specific balanced parameter `\Delta` or `g` over the open sub-range `1 - \alpha < 1/8` (or `1 - \alpha < K / [8(K - 1)]`). Near the upper endpoint of that sub-range, the balanced parameter approaches `0` whereas `\log(1 / (1 - \alpha))` remains strictly positive, so no single constant holds uniformly up to the boundary for that specific parameter choice. Below we record each location in `arXiv:2610.28153v1`, the verified genuine-carrier boundary counterexample, and both sharp rate statements proved in Lean.

---

### 1. Theorem 6.1 (`thm:gaussian-mean`, `sections/06_gaussian.tex:95-106`)

- **Compiled statement**: After setting `\Delta^2 := \min\{R^2, \frac{\sigma^2}{4n} \log \frac{1}{8(1 - \alpha)}\}` (`eq:gaussian-mean-choice`) for `\delta := 1 - \alpha < 1/8` and proving `eq:gaussian-mean-optimized`, lines 95–106 write:
  > *"In particular, `\inf_{\widehat\theta} \mathrm{CVaR}_\alpha^{\mu_\Delta}((\widehat\theta - \theta)^2) \gtrsim \min\{R^2, \frac{\sigma^2}{n} \log \frac{1}{1 - \alpha}\}`, up to universal constants in the stated range of `\alpha`."*
- **Boundary behavior & verified counterexample**: As `1 - \alpha \uparrow 1/8`, `\Delta^2 = \mathrm{gaussianMeanOptSepSq}(R, \sigma, n, \alpha) \to 0`, and evaluating at the constant estimator `\widehat\theta \equiv 0` gives `\mathrm{CVaR}_\alpha^{\mu_\Delta}((0 - \theta)^2) = \Delta^2 \to 0`, whereas `\min\{R^2, \frac{\sigma^2}{n} \log \frac{1}{1 - \alpha}\} \to \min\{R^2, \frac{\sigma^2}{n} \log 8\} > 0`. This is formalized for `R = 1, \sigma = 1, n = 1` in `Papers.arxiv_2610_28153.gaussianMeanOptSep_not_uniform_rate_on_lt_one_eighth` (`GaussianModels.lean`).
- **Formalized sharp statements**:
  1. `gaussian_mean_cvar_optimized` proves `eq:gaussian-mean-optimized` verbatim on the full range `1 - \alpha < 1/8`.
  2. `gaussian_mean_cvar_rate_of_le_inv_64` proves the uniform constant `1 / 16` for the exact parameter `gaussianMeanOptSep R σ n α` whenever `1 - \alpha \le 1 / 64` (so `\log \frac{1}{8(1 - \alpha)} \ge \frac{1}{2} \log \frac{1}{1 - \alpha}`).
  3. `gaussian_mean_cvar_exists_prior_rate` proves that choosing `\widetilde\Delta^2 := \min\{R^2, \frac{\sigma^2}{4n} \log \frac{1}{1 - \alpha}\} \in (0, R^2]` yields the rate with universal constant `1 / 64` across **all** `\alpha \in (0, 1)`.

### 2. Theorem 6.3 (`thm:gaussian-k-bandit`, `eq:kbandit-optimized-rate`, `sections/06_gaussian.tex:188-200`)

- **Compiled statement**: After setting `g^2 := \min\{1, \frac{K\sigma^2}{2T} \log \frac{K}{8(K - 1)(1 - \alpha)}\}` (`eq:kbandit-gap`) on `1 - \alpha < K / [8(K - 1)]` and proving `eq:kbandit-optimized`, lines 188–200 state `\inf_{\mathsf{ALG} \in \mathcal{D}_T} \mathrm{CVaR}_\alpha^{\mu_g^K}(R_T) \gtrsim \min\{T, \sigma \sqrt{K T \log \frac{1}{1 - \alpha}}\}` *"for the stated range of `\alpha`"*.
- **Boundary behavior & verified counterexample**: Since `0 \le R_T \le T g` pointwise, `\mathrm{CVaR}_\alpha^{\mu_g^K}(R_T) \le T g \to 0` as `1 - \alpha \uparrow K / [8(K - 1)]`, while `\min\{T, \sigma \sqrt{K T \log \frac{1}{1 - \alpha}}\}` remains bounded away from `0` (as `K / [8(K - 1)] \le 1/4 < 1` for `K \ge 2`). Formalized for every `K \ge 2` (`T = 1, \sigma = 1`) in `Papers.arxiv_2610_28153.gaussianBanditOptGap_not_uniform_rate_near_threshold` (`GaussianModels.lean`).
- **Formalized sharp statements**:
  1. `gaussian_bandit_cvar_optimized` proves `eq:kbandit-optimized` verbatim on `1 - \alpha < K / [8(K - 1)]`.
  2. `gaussian_bandit_cvar_rate_of_le_sq` proves the rate with universal constant `1 / 8` (independent of `K`) for `gaussianBanditOptGap K σ T α` whenever `1 - \alpha \le (K / [8(K - 1)])^2`.
  3. `gaussian_bandit_cvar_exists_prior_rate` proves the hard-prior existence rate with universal constant `1 / (16\sqrt{2})` across **all** `\alpha \in (0, 1)`.

### 3. Theorem 8.1 (`thm:gaussian-ldp-mean`, `eq:gaussian-ldp-mean-rate`, `sections/08_ldp_applications.tex:106-118`)

- **Compiled statement**: After setting `\Delta^2 := \min\{R^2, \frac{\sigma^2}{2\Lambda_n} \log \frac{1}{8(1 - \alpha)}\}` on `1 - \alpha < 1/8` and proving `eq:gaussian-ldp-mean-optimized`, lines 106–118 state that when `\varepsilon_i \le 1`, `\inf_{\mathsf{ALG}} \mathrm{CVaR}_\alpha^{\mu_\Delta}((\widehat\theta - \theta)^2) \gtrsim \min\{R^2, \sigma^2 \log(1 / (1 - \alpha)) / \sum_{i=1}^n \varepsilon_i^2\}`.
- **Boundary behavior & verified counterexample**: As `1 - \alpha \uparrow 1/8`, `gaussianLDPMeanOptSep R σ ε α \to 0`, so the constant-zero estimator achieves Bayesian CVaR `\Delta^2 \to 0` while `\min\{R^2, \sigma^2 \log(1 / (1 - \alpha)) / \sum_i \varepsilon_i^2\}` stays bounded below by a positive constant. Formalized for `R = 1, \sigma = 1, n = 1, Z = \mathrm{Bool}, \varepsilon \equiv 1` in `Papers.arxiv_2610_28153.gaussianLDPMeanOptSep_not_uniform_rate_on_lt_one_eighth` (`PrivateMeanEstimation.lean`).
- **Formalized sharp statements**:
  1. `gaussian_ldp_mean_cvar_lower_bound_optimized` proves `eq:gaussian-ldp-mean-optimized` verbatim on `1 - \alpha < 1/8`.
  2. `gaussian_ldp_mean_cvar_rate_of_le_one_sixtyfourth` proves the rate with universal constant `1 / 128` for `gaussianLDPMeanOptSep R σ ε α` whenever `1 - \alpha \le 1 / 64`.
  3. `exists_gaussian_ldp_mean_cvar_rate` proves the hard-prior existence rate with universal constant `1 / 512` across **all** `\alpha \in (0, 1)`.

### 4. Theorem 8.5 (`thm:gaussian-ldp-bandit`, `eq:gaussian-ldp-two-rate` & `eq:gaussian-ldp-k-rate`, `sections/08_ldp_applications.tex:219-242`)

- **Compiled statement**: After setting `g^2 := \min\{1, \frac{K\sigma^2}{\Lambda_T} \log \frac{K}{8(K - 1)(1 - \alpha)}\}` (`eq:gaussian-ldp-bandit-gap`) on `1 - \alpha < K / [8(K - 1)]` and proving `eq:gaussian-ldp-bandit-optimized`, lines 219–242 state the homogeneous-LDP (`0 < \varepsilon_t = \varepsilon \le 1`) rate bounds `eq:gaussian-ldp-two-rate` (`K = 2`) and `eq:gaussian-ldp-k-rate` (general `K \ge 2`) with `\log \frac{1}{1 - \alpha}` under `\mu_g^K`.
- **Boundary behavior & verified counterexample**: As `1 - \alpha \uparrow K / [8(K - 1)]`, `gaussianLDPBanditOptGap K σ ε α \to 0` and hence `\mathrm{CVaR}_\alpha^{\mu_g^K}(R_T) \le T g \to 0`, whereas `\min\{T, (\sigma / \varepsilon)\sqrt{K T \log(1 / (1 - \alpha))}\}` stays bounded away from `0`. Formalized for every `K \ge 2` (`T = 1, \sigma = 1, \varepsilon_0 = 1, Z = \mathrm{Bool}`) in `Papers.arxiv_2610_28153.gaussianLDPBanditOptGap_not_uniform_rate_near_threshold` (`PrivateBandits.lean`).
- **Formalized sharp statements**:
  1. `optimalLDPBayesianCVaR_gaussianRawBanditEnv_optGap_ge` proves `eq:gaussian-ldp-bandit-optimized` verbatim on `1 - \alpha < K / [8(K - 1)]`.
  2. `optimalLDPBayesianCVaR_gaussianRawBanditEnv_homogeneous_optGap_rate` (and `..._two_homogeneous_optGap_rate` for `K = 2`) proves the rate with universal constant `1 / (16\sqrt{2})` for `gaussianLDPBanditOptGap` whenever `1 - \alpha \le (K / [8(K - 1)])^2` (`1 - \alpha \le 1 / 16` at `K = 2`).
  3. `optimalLDPBayesianCVaR_gaussianRawBanditEnv_homogeneous_rate` and `exists_prior_optimalLDPBayesianCVaR_homogeneous_rate` (plus `..._two_homogeneous_rate` for `K = 2`) prove the hard-prior rate with universal constant `1 / 64` across **all** `\alpha \in (0, 1)`.

## Source & Attribution

- **Title**: *Lower bounds for Bayesian CVaR in interactive problems with local differential privacy*
- **Author(s)**: Raghav Bongole, Amirreza Zamani, Tobias J. Oechtering, Mikael Skoglund
- **Copyright**: Copyright © 2026 Raghav Bongole, Amirreza Zamani, Tobias J. Oechtering, Mikael Skoglund (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2610.28153 (`arXiv:2610.28153v1`); arXiv cs.IT (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Verification Scope

This directory formalizes `arXiv:2610.28153v1` in Lean 4 inside `namespace Papers.arxiv_2610_28153`. Every definition, lemma, proposition, theorem, corollary, and appendix proof in the compiled source is verified under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero external megatheorems and zero unproved conjecture or preprint hypotheses.

Reusable paper-independent prerequisites introduced for this formalization live in two general domain modules:
- `PaperLib.InformationTheory.FDivergence.Csiszar`: Csiszár `f`-divergences on arbitrary measures via Lebesgue decomposition (`InformationTheory.csiszarFDiv`), unconditional reverse-KL bridge (`csiszarFDiv_neg_log`), data processing (`csiszarFDiv_map_le`), product invariance, and conditional kernel convex upper bounds.
- `PaperLib.InformationTheory.DifferentialPrivacy.LocalContraction`: `ε`-locally differentially private Markov kernels (`InformationTheory.IsLocalDPKernel`), symmetrized and one-sided KL contraction with coefficient `κ(ε) = min(4, e^{2ε})(e^ε - 1)^2` (`jeffreysDiv_comp_le_ldpContractionCoeff`, `klDiv_comp_le_ldpContractionCoeff`), quadratic bound `κ(ε) ≤ 16 ε^2` on `[0, 1]`, and joint measurability of parameterized kernel total variation distances.

## Module Architecture

- `Papers/arxiv_2610_28153/Defs.lean`: Interactive statistical decision making (`History`, `Transcript`, `ISDMProcedure`, `ISDMEnv`, `stepKernel`, `transcriptKernel`, `transcriptLaw`, `bayesianJointLaw`), extended Rockafellar–Uryasev CVaR (`cvarEReal`, `bayesianCVaR`, `bayesianCVaRReal`, `optimalBayesianCVaR`) bridged to `ProbabilityTheory.rvExpectedShortfall`, and the Gaussian mean, `K`-armed Gaussian bandit, and Rademacher bounded-mean models.
- `Papers/arxiv_2610_28153/GeneralizedFano.lean`: Generalized interactive Fano inequality (`generalized_fano_bernoulli_fDiv_le`, `generalized_fano_two_sided`) and indicator tail specialization (`generalized_fano_tail_prob_two_sided`), fixed-prior Bayesian CVaR lower bound (`bayesian_cvar_lower_bound`, `bayesian_cvar_lower_bound_ereal`, `bayesian_cvar_subclass_inf_lower_bound`), reverse-KL Bernoulli inverse (`reverse_kl_bernoulli_lower_bound`, `bernoulliLowerInv_reverse_kl_ge_of_beta`, `bernoulliLowerInv_reverse_kl_ge_quarter`), and the Section V reverse-KL proxy-loss converse templates.
- `Papers/arxiv_2610_28153/AdaptiveKL.lean`: Finite-horizon adaptive KL chain rule (`klDiv_transcriptLaw_two_env_eq_sum`, `klDiv_transcriptLaw_eq_sum`), sequential local differential privacy (`RawObsEnv`, `LDPProcedure`, `IsChannelLDP`, `IsSequentialLDP`), released ISDM kernel embedding (`releasedObsKernel`, `releasedISDMEnv`, `releasedISDMProcedure`), and adaptive LDP transcript KL contraction (`klDiv_ldpTranscriptLaw_two_env_le`, `klDiv_ldpTranscriptLaw_le`).
- `Papers/arxiv_2610_28153/GaussianModels.lean`: Equal-variance Gaussian KL formulas and Bayesian CVaR lower bounds for non-private Gaussian mean estimation (`gaussian_mean_cvar_fixed`, `gaussian_mean_cvar_optimized`, `gaussian_mean_cvar_rate_of_le_inv_64`, `gaussian_mean_cvar_exists_prior_rate`) and `K`-armed Gaussian bandits (`gaussian_bandit_cvar_fixed`, `gaussian_bandit_cvar_optimized`, `gaussian_bandit_cvar_rate_of_le_sq`, `gaussian_bandit_cvar_exists_prior_rate`).
- `Papers/arxiv_2610_28153/PrivateMeanEstimation.lean`: Cumulative LDP contraction `cumLDPContraction`, noninteractive heterogeneous-LDP embedding (`noninteractiveLDPProcedure`), Gaussian mean estimation under heterogeneous LDP (`gaussian_ldp_mean_cvar_lower_bound_fixed`, `gaussian_ldp_mean_cvar_lower_bound_fixed_simple`, `gaussian_ldp_mean_cvar_lower_bound_optimized`, `gaussian_ldp_mean_cvar_rate_of_le_one_sixtyfourth`, `exists_gaussian_ldp_mean_cvar_rate`, `gaussian_ldp_mean_cvar_lower_bound_zero_contraction`), and Rademacher bounded mean estimation under heterogeneous LDP (`tvDist_div_two_rademacherSignMeasure_neg`, `bounded_ldp_mean_cvar_lower_bound_fixed`, `bounded_ldp_mean_cvar_lower_bound_optimized`, `exists_bounded_ldp_mean_cvar_rate`).
- `Papers/arxiv_2610_28153/PrivateBandits.lean`: Released-transcript arm pull counts and pseudo-regret (`ldpArmPullCount`, `ldpPseudoRegret`) and `K`-armed Gaussian bandit Bayesian CVaR lower bounds under sequential LDP (`ldpBayesianCVaRReal_gaussianRawBanditEnv_ge`, `ldpBayesianCVaRReal_gaussianRawBanditEnv_ge_of_le_one`, `optimalLDPBayesianCVaR_gaussianRawBanditEnv_optGap_ge`, `optimalLDPBayesianCVaR_gaussianRawBanditEnv_homogeneous_optGap_rate`, `optimalLDPBayesianCVaR_gaussianRawBanditEnv_homogeneous_rate`, `optimalLDPBayesianCVaR_gaussianRawBanditEnv_of_sum_eq_zero`).

## Source-to-Lean Correspondence

| Paper Item (`arXiv:2610.28153v1`) | Lean Declaration(s) in `Papers.arxiv_2610_28153` | Module |
|:--- |:--- |:--- |
| Section II: ISDM & Bayesian CVaR (`eq:cvar-ru`, `eq:fixed-prior-value`) | `ISDMProcedure`, `ISDMEnv`, `transcriptLaw`, `cvarEReal`, `bayesianCVaR`, `bayesianCVaRReal`, `optimalBayesianCVaR` | `Defs.lean` |
| Theorem 3.1 (`thm:generalized-fano`) | `generalized_fano_bernoulli_fDiv_le`, `generalized_fano_two_sided`, `generalized_fano_tail_prob_two_sided` | `GeneralizedFano.lean` |
| Corollary 4.1 (`cor:general-cvar`) | `bayesian_cvar_lower_bound`, `bayesian_cvar_lower_bound_ereal`, `bayesian_cvar_subclass_inf_lower_bound` | `GeneralizedFano.lean` |
| Lemma 4.3 (`lem:reverse-kl`) | `reverse_kl_bernoulli_lower_bound`, `bernoulliLowerInv_reverse_kl_ge_of_beta`, `bernoulliLowerInv_reverse_kl_ge_quarter` | `GeneralizedFano.lean` |
| Section V: Converse Methodology | `bayesian_cvar_reverse_kl_beta_method`, `bayesian_cvar_reverse_kl_quarter_method`, `optimalBayesianCVaR_reverse_kl_quarter_method` | `GeneralizedFano.lean` |
| Theorem 6.1 (`thm:gaussian-mean`) | `gaussian_mean_cvar_fixed`, `gaussian_mean_isdm_cvar_fixed`, `gaussian_mean_cvar_optimized`, `gaussian_mean_cvar_rate_of_le_inv_64`, `gaussian_mean_cvar_exists_prior_rate` | `GaussianModels.lean` |
| Theorem 6.3 (`thm:gaussian-k-bandit`) | `gaussian_bandit_cvar_fixed`, `gaussian_bandit_optimalBayesianCVaR_fixed`, `gaussian_bandit_cvar_optimized`, `gaussian_bandit_cvar_rate_of_le_sq`, `gaussian_bandit_cvar_exists_prior_rate` | `GaussianModels.lean` |
| Definition 7.1 (`def:sequential-ldp`) | `LDPProcedure`, `IsChannelLDP`, `IsSequentialLDP`, `releasedObsKernel`, `releasedISDMEnv` | `AdaptiveKL.lean` |
| Proposition 7.3 (`prop:ldp-transcript`) | `klDiv_ldpTranscriptLaw_two_env_le`, `klDiv_ldpTranscriptLaw_le`, `toReal_klDiv_ldpTranscriptLaw_le` | `AdaptiveKL.lean` |
| Theorem 8.1 (`thm:gaussian-ldp-mean`) | `gaussian_ldp_mean_cvar_lower_bound_fixed`, `gaussian_ldp_mean_cvar_lower_bound_fixed_simple`, `gaussian_ldp_mean_cvar_lower_bound_optimized`, `gaussian_ldp_mean_cvar_rate_of_le_one_sixtyfourth`, `exists_gaussian_ldp_mean_cvar_rate`, `gaussian_ldp_mean_cvar_lower_bound_zero_contraction` | `PrivateMeanEstimation.lean` |
| Theorem 8.5 (`thm:gaussian-ldp-bandit`) | `ldpBayesianCVaRReal_gaussianRawBanditEnv_ge`, `ldpBayesianCVaRReal_gaussianRawBanditEnv_ge_of_le_one`, `optimalLDPBayesianCVaR_gaussianRawBanditEnv_optGap_ge`, `optimalLDPBayesianCVaR_gaussianRawBanditEnv_homogeneous_optGap_rate`, `optimalLDPBayesianCVaR_gaussianRawBanditEnv_homogeneous_rate`, `optimalLDPBayesianCVaR_gaussianRawBanditEnv_of_sum_eq_zero` | `PrivateBandits.lean` |
| Theorem 8.9 (`thm:bounded-ldp-mean`) | `bounded_ldp_mean_cvar_lower_bound_fixed`, `bounded_ldp_mean_cvar_lower_bound_optimized`, `exists_bounded_ldp_mean_cvar_rate` | `PrivateMeanEstimation.lean` |

See `## Formalization Notes` for formalization notes on boundary thresholds in the asymptotic rate displays of Theorems 6.1, 6.3, 8.1, and 8.5.
