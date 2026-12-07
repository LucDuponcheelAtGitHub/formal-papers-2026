# VLSF Decoding with Reliability Guarantees over Correlated Noncoherent Fading Channels (`arXiv:2604.16062v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The notes below record mathematical discrepancies identified in the compiled source of:

- **Title**: *VLSF Decoding with Reliability Guarantees over Correlated Noncoherent Fading Channels*
- **Author(s)**: Guodong Sun, Samir M. Perlaza, Philippe Mary, Jean-Marie Gorce
- **Version**: `arXiv:2604.16062v1` (https://arxiv.org/abs/2604.16062)

---

### 1. Theorem 1: Finite-Stopping-Time Condition in the Reliability Bound

- **Source location**: Section II, Theorem 1, `2_VLSF_decoder.tex` lines 60–72 (`arXiv:2604.16062v1`).
- **Compiled statement**: For $\epsilon > 0$, $M \in \mathbb{N}_{>0}$, and threshold $\gamma \ge \log \frac{M - 1}{\epsilon}$, Theorem 1 states $\mathbb{P}[W \ne \hat{W}] \le \epsilon$ for an arbitrary single-letter input distribution $P_X$, where $\tau = \inf\{n \in \mathbb{N}_{>0} : \exists \bar{m} \in \{1, \dots, M\},\; \imath(x_{\bar{m}}^n; y^n) \ge \gamma\}$ and an error is declared if $\tau = \infty$ or no unique codeword crosses $\gamma$ at time $\tau$.
- **Note**: Without an almost-sure finite stopping-time condition ($\tau < \infty$ a.s.), the literal inequality $\mathbb{P}[W \ne \hat{W}] \le \epsilon$ fails for degenerate input distributions. For example, if $M \ge 2$ and $P_X = \delta_0$ (the Dirac mass at $0$), then $X_{m, k} = 0$ almost surely for all $m, k$, so $P_{Y^n \mid X^n = 0} = P_{Y^n} = \mathcal{N}(0, \sigma_z^2 I_n)$ and $\imath(x_{\bar{m}}^n; y^n) = 0$ almost surely for every $\bar{m}$ and $n$. Whenever $\gamma > 0$ (e.g., for $0 < \epsilon < M - 1$), no codeword ever crosses $\gamma$, so $\tau = \infty$ almost surely and an error is declared with probability $1 > \epsilon$.
- **Formalized adjustment** (`Papers/arxiv_2604_16062/VLSFDecoder.lean`, `Papers/arxiv_2604_16062/VLSFSampleSpace.lean`):
  - `Papers.arxiv_2604_16062.vlsf_stopping_error_prob_le`, `Papers.arxiv_2604_16062.vlsfSampleMeasure_stopping_error_prob_le`, and `Papers.arxiv_2604_16062.vlsfJointMeasure_stopping_error_prob_le` bound the stopping-error event $\mathbb{P}[\tau < \infty \wedge \hat{W} \ne \mathrm{some}\, W] \le (M - 1)e^{-\gamma} \le \epsilon$ (intersecting the error event with `τ < ⊤`) unconditionally for arbitrary $P_X$ (with $\sigma_z \ne 0$).
  - `Papers.arxiv_2604_16062.vlsf_error_prob_le_of_ae_finite`, `Papers.arxiv_2604_16062.vlsfSampleMeasure_error_prob_le_of_ae_finite`, and `Papers.arxiv_2604_16062.vlsfJointMeasure_error_prob_le_of_ae_finite` establish the full error bound $\mathbb{P}[\hat{W} \ne \mathrm{some}\, W] \le \epsilon$ under the explicit almost-sure termination hypothesis `hfin : ∀ᵐ ω, τ < ⊤`.

---

### 2. Lemma 1, Equation (20): Numerator of the Asymptotic Szegő Integral

- **Source location**: Section III-B, Lemma 1, Equation (20), `3_Main_Results.tex` lines 111–125 (`arXiv:2604.16062v1`).
- **Compiled statement**: For $Q_{H^n} = \mathcal{N}(0, \sigma_h^2 I_n)$, $P_{H^n} = \mathcal{N}(0, \Sigma_{H^n})$, $r > 1$, and $\sigma_h^2 > \frac{r - 1}{r}\frac{1 + \rho}{1 - \rho}$ (Equation (19)), Equation (20) states
  $$\lim_{n \to \infty} \frac{1}{n} \log \mathbb{E}_{Q_{H^n}}\left[L(h^n)^r\right] = \frac{1}{2} \int_{-\pi}^{\pi} \log \frac{r \sigma_h^2 S_H(\omega)}{r \sigma_h^2 - (r - 1) S_H(\omega)} \frac{\mathrm{d}\omega}{2\pi},$$
  where $S_H(\omega) = \frac{1 - \rho^2}{1 + \rho^2 - 2\rho \cos \omega}$ (Equation (21)).
- **Note**: Taking $\frac{1}{n}\log$ of the exact finite-blocklength identity in Equation (18) gives
  $$\frac{1}{n} \log \mathbb{E}_{Q_{H^n}}\left[L(h^n)^r\right] = \frac{r}{2} \log(\sigma_h^2) - \frac{r}{2 n} \log \det \Sigma_{H^n} - \frac{1}{2 n} \log \det\left((1 - r) I_n + r \sigma_h^2 \Sigma_{H^n}^{-1}\right).$$
  Because $\lim_{n \to \infty} \frac{1}{n} \log \det \Sigma_{H^n} = \log(1 - \rho^2) = \int_{-\pi}^{\pi} \log S_H(\omega)\,\frac{\mathrm{d}\omega}{2\pi}$ and the Toeplitz symbol of $(1 - r) I_n + r \sigma_h^2 \Sigma_{H^n}^{-1}$ is $(1 - r) + r \sigma_h^2 S_H(\omega)^{-1} = \frac{r \sigma_h^2 - (r - 1) S_H(\omega)}{S_H(\omega)}$, combining the three logarithmic terms into a single integral produces the numerator $(\sigma_h^2)^r S_H(\omega)^{1 - r}$ inside the logarithm rather than $r \sigma_h^2 S_H(\omega)$. The printed right-hand side differs from the limit of the left-hand side by the constant $\frac{1}{2}\big(\log r - (r - 1)\log(\sigma_h^2) + r \log(1 - \rho^2)\big)$.
- **Formalized counterexamples and disproofs** (`Papers/arxiv-2604.16062/RenyiSzegoLimit.lean`):
  - `Papers.arxiv_2604_16062.not_tendsto_inv_nat_mul_log_gaussianRenyiMoment_paper_uncorrelated` and `Papers.arxiv_2604_16062.renyiSzegoLimitIntegral_two_zero_one`: for $r = 2 > 1$, $\rho = 0 \in [0, 1)$, and $\sigma_h = 1$ (which satisfies the strict feasibility condition $\sigma_h^2 = 1 > \frac{1}{2} = \frac{r - 1}{r}\frac{1 + \rho}{1 - \rho}$), $P_{H^n} = Q_{H^n} = \mathcal{N}(0, I_n)$ and $\mathbb{E}_{Q_{H^n}}[L(h^n)^2] = 1$ for every $n \ge 1$, so $\lim_{n \to \infty} \frac{1}{n}\log \mathbb{E}_{Q_{H^n}}[L(h^n)^2] = 0$, whereas the printed integral evaluates to `renyiSzegoLimitIntegralPaper 2 0 1 = (1 / 2) * Real.log 2 ≠ 0`.
  - `Papers.arxiv_2604_16062.not_tendsto_inv_nat_mul_log_gaussianRenyiMoment_paper_correlated` and `Papers.arxiv_2604_16062.renyiSzegoLimitIntegralPaper_ne_correlated`: for $r = 2 > 1$, $\rho = \frac{1}{3} \in (0, 1)$, and $\sigma_h = \sqrt{2}$ (satisfying $\sigma_h^2 = 2 > 1 = \frac{r - 1}{r}\frac{1 + \rho}{1 - \rho}$), the limit `renyiSzegoLimitIntegral 2 (1 / 3) (Real.sqrt 2)` and the printed integral `renyiSzegoLimitIntegralPaper 2 (1 / 3) (Real.sqrt 2)` differ by $\log\frac{9}{8} \ne 0$, directly refuting convergence to the printed integral.
- **Amended statement** (`Papers/arxiv-2604.16062/RenyiSzegoLimit.lean`):
  - `Papers.arxiv_2604_16062.tendsto_inv_nat_mul_log_fadingRNLikelihoodRatio_rpow`, `Papers.arxiv_2604_16062.tendsto_inv_nat_mul_log_gaussianRenyiMoment`, and `Papers.arxiv_2604_16062.renyiSzegoLimitIntegral_eq`: for all $r > 1$, $\rho \in [0, 1)$, and $\sigma_h^2 > \frac{r - 1}{r}\frac{1 + \rho}{1 - \rho}$,
    $$\lim_{n \to \infty} \frac{1}{n} \log \mathbb{E}_{Q_{H^n}}\left[L(h^n)^r\right] = \frac{1}{2} \int_{-\pi}^{\pi} \log \frac{(\sigma_h^2)^r S_H(\omega)^{1 - r}}{r \sigma_h^2 - (r - 1) S_H(\omega)} \frac{\mathrm{d}\omega}{2\pi}.$$

---

### 3. Theorem 3, Equations (31)–(32): Direction of Kullback–Leibler Divergence in the Information Density Upper Bound

- **Source location**: Section III-C, Theorem 3, Equation (31) and Equation (32), `3_Main_Results.tex` lines 211–238 (`arXiv:2604.16062v1`).
- **Compiled statement**: For a reference measure $Q_{H^n} \in \mathcal{Q}$ ($P_{H^n} \ll Q_{H^n}$) and likelihood ratio $L(h^n) = \frac{\mathrm{d}P_{H^n}}{\mathrm{d}Q_{H^n}}(h^n)$, Theorem 3 defines
  $$\varphi(x^n, y^n) \triangleq \log f_{Y^n \mid X^n}(y^n \mid x^n) + D(P_{H^n} \| Q_{H^n}) - \mathbb{E}_{Q_{H^n}}\big[\log f_{Y^n \mid H^n}(y^n \mid H^n)\big]$$
  and states that $\imath(x^n; y^n) \le \varphi(x^n, y^n)$ for every realization $(x^n, y^n)$, identifying $\mathbb{E}_{Q_{H^n}}[\log L(H^n)]$ in the final line of Equation (32) with $-D(P_{H^n} \| Q_{H^n})$.
- **Note**: Since $L(h^n) = \frac{\mathrm{d}P_{H^n}}{\mathrm{d}Q_{H^n}}(h^n)$ has $P_{H^n}$ in the numerator and $Q_{H^n}$ in the denominator, its expectation under the reference measure $Q_{H^n}$ is the negative reverse Kullback–Leibler divergence
  $$\mathbb{E}_{Q_{H^n}}\big[\log L(H^n)\big] = \int \log \left(\frac{\mathrm{d}P_{H^n}}{\mathrm{d}Q_{H^n}}(h^n)\right) \mathrm{d}Q_{H^n}(h^n) = -D(Q_{H^n} \| P_{H^n}),$$
  whereas $D(P_{H^n} \| Q_{H^n}) = \mathbb{E}_{P_{H^n}}[\log L(H^n)]$. When $D(P_{H^n} \| Q_{H^n}) < D(Q_{H^n} \| P_{H^n})$, using $D(P_{H^n} \| Q_{H^n})$ in place of $D(Q_{H^n} \| P_{H^n})$ can violate the inequality $\imath(x^n; y^n) \le \varphi(x^n, y^n)$.
- **Formalized counterexample** (`Papers/arxiv-2604.16062/InfoDensityBounds.lean`):
  - `Papers.arxiv_2604_16062.klInfoDensityUpperBoundPaper_lt_infoDensity_counterexample`: for $n = 1$, $\rho = 0$, $\sigma_z = 1$, unit input $x_0 = (1) \in \mathbb{R}^1$ with $P_{X^1} = \delta_{x_0}$, reference measure $Q_{H^1} = \mathcal{N}(6, 4) \in \mathcal{Q}$ (satisfying $P_{H^1} \ll Q_{H^1}$ and $Q_{H^1} \ll P_{H^1}$), and output $y_0 = (6) \in \mathbb{R}^1$, the information density is $\imath(x_0; y_0) = 0$, whereas the printed expression evaluates to `klInfoDensityUpperBoundPaper` $= \frac{1}{2}\log 2 - \frac{23}{8} < 0 = \imath(x_0; y_0)$.
- **Amended statement** (`Papers/arxiv-2604.16062/InfoDensityBounds.lean`):
  - `Papers.arxiv_2604_16062.infoDensityOf_le_klInfoDensityUpperBoundOf`, `Papers.arxiv_2604_16062.infoDensityOf_le_klInfoDensityUpperBoundOfEReal`, `Papers.arxiv_2604_16062.infoDensity_le_klInfoDensityUpperBound`, and `Papers.arxiv_2604_16062.log_marginalOutputDensityOf_ge_expectation_sub_klDiv`: replacing $D(P_{H^n} \| Q_{H^n})$ by $D(Q_{H^n} \| P_{H^n})$ (`InformationTheory.klDiv Q_H P_Hn`) yields
    $$\imath(x^n; y^n) \le \log f_{Y^n \mid X^n}(y^n \mid x^n) + D(Q_{H^n} \| P_{H^n}) - \mathbb{E}_{Q_{H^n}}\big[\log f_{Y^n \mid H^n}(y^n \mid H^n)\big]$$
    for all $(x^n, y^n) \in \mathbb{R}^n \times \mathbb{R}^n$ (both for general correlated fading $P_{H^n}$ and the Gauss–Markov model). In addition, `Papers.arxiv_2604_16062.infoDensity_le_klInfoDensityUpperBoundPaper_of_klDiv_le` proves that the printed bound holds whenever $D(Q_{H^n} \| P_{H^n}) \le D(P_{H^n} \| Q_{H^n}) < \infty$.

## Source & Attribution

- **Title**: *VLSF Decoding with Reliability Guarantees over Correlated Noncoherent Fading Channels*
- **Author(s)**: Guodong Sun, Samir M. Perlaza, Philippe Mary, Jean-Marie Gorce
- **Copyright**: Copyright © 2026 Guodong Sun, Samir M. Perlaza, Philippe Mary, Jean-Marie Gorce (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2604.16062 (`arXiv:2604.16062v1`); arXiv cs.IT (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

---

## Overview & Scope

This directory contains a Lean 4 formalization of `arXiv:2604.16062v1` in `namespace Papers.arxiv_2604_16062` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **Section II (`2_VLSF_decoder.tex`)**:
  - Discrete-time real-valued noncoherent fading channel $Y_k = H_k X_k + Z_k$ (Eq. (1)) with $Z_k \sim \mathcal{N}(0, \sigma_z^2)$ and first-order Gauss–Markov fading recursion $H_k = \rho H_{k-1} + \sqrt{1 - \rho^2}\,W_k$ (Eq. (2)).
  - Kac–Murdock–Szegő Toeplitz fading covariance matrix $(\Sigma_{H^n})_{i j} = \rho^{\lvert i - j\rvert}$, its exact innovation Cholesky factorization $\Sigma_{H^n} = L_n^{-1} \Delta_n (L_n^{-1})^\top$, determinant $\det \Sigma_{H^n} = (1 - \rho^2)^{n - 1}$, tridiagonal precision matrix $\Sigma_{H^n}^{-1} = L_n^\top \Delta_n^{-1} L_n$ with explicit trace $\mathrm{tr}(\Sigma_{H^n}^{-1}) = \frac{n + (n - 2)\rho^2}{1 - \rho^2}$, and joint Gaussian fading measure $P_{H^n} = \mathcal{N}(0, \Sigma_{H^n})$ (Eq. (3)), including 1-step stationarity $(H_1, \dots, H_n) \sim P_{H^n}$.
  - Input-conditional output distribution, marginal output density and measure, absolute continuity $P_{Y^n \mid X^n = x^n} \ll P_{Y^n}$, and finite-blocklength information density $\imath(x^n; y^n)$ (Eqs. (6)–(9)) for both general correlated fading laws $P_{H^n}$ and the Gauss–Markov specialization.
  - Random-coding ensemble $P_X^\infty = \prod_{k=1}^\infty P_X$, threshold-based VLSF stopping time $\tau$ and unique-crossing decoder $\hat{W}$, **Theorem 1** (see `## Formalization Notes` for the finite-stopping-time adjustment), and its instantiations on both the fixed-message canonical VLSF space and the full joint probability space with uniform random message $W \in \mathrm{Fin}\, M$.
- **Section III (`3_Main_Results.tex`)**:
  - Change-of-measure representation of the marginal output density (Eqs. (11)–(12)) for general correlated fading $P_{H^n}$ and Gauss–Markov fading.
  - **Theorem 2** (Eq. (13)): Hölder inequality upper bound on $f_{Y^n}(y^n)$ (Eq. (14)), Rényi divergence moment identity (Eq. (15)), general-fading and extended-real (`EReal`) lower bounds on $\imath(x^n; y^n)$, and Remark 2 operational reliability guarantees for fixed-message and uniform-message threshold-based VLSF decoding.
  - **Lemma 1**: explicit determinant formula for the $r$-th moment $\mathbb{E}_{Q_{H^n}}[L(h^n)^r]$ (Eq. (18), both for the explicit Gaussian density ratio and the Radon–Nikodym ratio `fadingRNLikelihoodRatio`), sum-of-squares positive-definiteness proof under the feasibility condition $\sigma_h^2 > \frac{r - 1}{r}\frac{1 + \rho}{1 - \rho}$ (Eq. (19)), power spectral density $S_H(\omega)$ (Eq. (21)), and asymptotic Szegő limit (Eq. (20); see `## Formalization Notes` for the numerator correction $(\sigma_h^2)^r S_H(\omega)^{1 - r}$ and direct disproofs of the printed formula).
  - **Lemma 2**: conditional 1D output distribution $P_{Y_k \mid H_k = h_k} = \mathcal{N}(0, \sigma_z^2 + P_0 h_k^2)$ under Gaussian signaling $X_k \sim \mathcal{N}(0, P_0)$, product conditional density (Eq. (23)), $s$-th power Gaussian scaling identity (Eq. (24)), and 1D coordinate factorization of the Hölder envelope (Eq. (25)).
  - **Corollary 1**: computable finite-blocklength lower bound $\psi(x^n, y^n) \le \imath(x^n; y^n)$ (Eq. (28)), its extended-real (`EReal`) form covering the full parameter domain including the boundary $\rho = 0, \sigma_h^2 = \frac{r - 1}{r}$, and fixed- and uniform-message VLSF stopping-error reliability bounds $\le \epsilon$ when decoding is driven by $\psi$.
  - **Theorem 3** (Eq. (31)) and Remark 3: general-fading, extended-real (`EReal`), and Gauss–Markov Jensen upper bounds $\imath(x^n; y^n) \le \varphi(x^n, y^n)$ (see `## Formalization Notes` for the KL divergence direction $D(Q_{H^n} \| P_{H^n})$ and counterexample), closed-form Gaussian KL penalties, 1D-factorized Gaussian log-envelope, and two-sided sandwich $\psi(x^n, y^n) \le \imath(x^n; y^n) \le \varphi_{\mathrm{G}}(x^n, y^n)$.
- **Section IV (`4_Numerical.tex`)**:
  - Concrete parameter verification for $(\rho = 0.3, P_0 = 100, \sigma_z = 1, M = 2^{10}, \epsilon = 10^{-3}, r = 2, \sigma_h = \sqrt{2})$ establishing feasibility, the two-sided information density sandwich, and both fixed-message and uniform-message VLSF error probability guarantees $\le 10^{-3}$ (empirical Monte Carlo sample-path plots in Figures 1 and 2 are not part of the formal statements).

---

## Module Structure

| Source Section | Lean Module | Main Declarations |
|:--- |:--- |:--- |
| Section II (`2_VLSF_decoder.tex`, Gauss–Markov fading) | `Papers/arxiv-2604.16062/FadingProcess.lean` | `gaussMarkovStep`, `gaussMarkovSeq`, `gaussianReal_map_gaussMarkovStep`, `fadingCovMatrix`, `fadingCovMatrix_eq_cholesky`, `det_fadingCovMatrix`, `posSemidef_fadingCovMatrix`, `posDef_fadingCovMatrix`, `inv_fadingCovMatrix`, `trace_inv_fadingCovMatrix`, `fadingMeasure` |
| Section II (`2_VLSF_decoder.tex`, channel & information density) | `Papers/arxiv-2604.16062/ChannelModel.lean` | `condOutputGivenInputFading`, `condOutputGivenInputOf`, `condOutputGivenInput`, `condOutputGivenInput_eq_conv`, `condOutputDensityGivenFading`, `marginalOutputDensityOf`, `marginalOutputMeasureOf`, `marginalOutputDensity`, `marginalOutputMeasure`, `condOutputGivenInput_absolutelyContinuous_marginalOutputMeasure`, `infoDensityOf`, `infoDensity`, `llr_condOutputGivenInputOf_marginalOutputMeasureOf_ae`, `llr_condOutputGivenInput_marginalOutputMeasure_ae` |
| Section II (`2_VLSF_decoder.tex`, Theorem 1) | `Papers/arxiv-2604.16062/VLSFDecoder.lean` | `inputPrefixMeasure`, `codewordMeasure`, `codebookMeasure`, `codewordMeasure_map_seqPrefix`, `vlsfStoppingTime`, `vlsfDecodedMessage`, `vlsf_score_stopping_error_prob_le`, `vlsf_stopping_error_prob_le`, `vlsf_error_prob_le_of_ae_finite` |
| Section II (`2_VLSF_decoder.tex`, canonical sample & joint spaces) | `Papers/arxiv-2604.16062/VLSFSampleSpace.lean` | `codewordMeasure_map_seqPrefix_gaussMarkovSeq`, `codewordMeasure_map_seqPrefix_gaussMarkovSeq_succ`, `vlsfSampleMeasure`, `vlsfSampleMeasure_stopping_error_prob_le`, `vlsfSampleMeasure_error_prob_le_of_ae_finite`, `uniformMessageMeasure`, `vlsfJointMeasure`, `vlsfJointMeasure_score_stopping_error_prob_le`, `vlsfJointMeasure_stopping_error_prob_le`, `vlsfJointMeasure_error_prob_le_of_ae_finite` |
| Section III-A & III-C (`3_Main_Results.tex`, Theorems 2 & 3) | `Papers/arxiv-2604.16062/InfoDensityBounds.lean` | `fadingRNLikelihoodRatioOf`, `fadingRNLikelihoodRatio`, `marginalOutputDensityOf_eq_integral_fadingRNLikelihoodRatioOf`, `holderInfoDensityLowerBoundOf`, `holderInfoDensityLowerBoundOfEReal`, `holderInfoDensityLowerBound`, `infoDensityOf_ge_holderInfoDensityLowerBoundOf`, `infoDensityOf_ge_holderInfoDensityLowerBoundOfEReal`, `infoDensity_ge_holderInfoDensityLowerBound`, `vlsfSampleMeasure_holderInfoDensityLowerBound_stopping_error_prob_le`, `vlsfJointMeasure_holderInfoDensityLowerBound_stopping_error_prob_le`, `klInfoDensityUpperBoundOf`, `klInfoDensityUpperBoundOfEReal`, `klInfoDensityUpperBound`, `klInfoDensityUpperBoundPaper`, `infoDensityOf_le_klInfoDensityUpperBoundOf`, `infoDensityOf_le_klInfoDensityUpperBoundOfEReal`, `infoDensity_le_klInfoDensityUpperBound`, `infoDensity_le_klInfoDensityUpperBoundPaper_of_klDiv_le`, `klInfoDensityUpperBoundPaper_lt_infoDensity_counterexample` |
| Section III-B (`3_Main_Results.tex`, Lemma 1 finite-blocklength & KL) | `Papers/arxiv-2604.16062/RenyiPenalty.lean` | `refFadingMeasure`, `gaussianFadingLikelihoodRatio`, `renyiFadingMatrix`, `le_inner_inv_fadingCovMatrix`, `posDef_renyiFadingMatrix_of_lt`, `posDef_renyiFadingMatrix_of_le`, `gaussianRenyiMomentClosedForm`, `integral_gaussianFadingLikelihoodRatio_rpow`, `integral_fadingRNLikelihoodRatio_refFadingMeasure_rpow`, `renyiMoment_finite_of_feasibility`, `hellingerIntegral_fadingMeasure_refFadingMeasure`, `toReal_renyiDiv_fadingMeasure_refFadingMeasure`, `toReal_klDiv_fadingMeasure_refFadingMeasure`, `toReal_klDiv_refFadingMeasure_fadingMeasure` |
| Section III-B (`3_Main_Results.tex`, Lemma 1 Szegő limit & Note 1) | `Papers/arxiv-2604.16062/RenyiSzegoLimit.lean` | `fadingSpectralDensity`, `renyiSzegoLimitIntegral`, `renyiSzegoLimitIntegralPaper`, `tendsto_inv_nat_mul_log_gaussianRenyiMoment`, `tendsto_inv_nat_mul_log_fadingRNLikelihoodRatio_rpow`, `renyiSzegoLimitIntegral_two_zero_one`, `renyiSzegoLimitIntegralPaper_ne_correlated`, `not_tendsto_inv_nat_mul_log_gaussianRenyiMoment_paper_uncorrelated`, `not_tendsto_inv_nat_mul_log_gaussianRenyiMoment_paper_correlated` |
| Section III-B, III-C & IV (`3_Main_Results.tex`, Lemma 2, Corollary 1, Remark 3; `4_Numerical.tex`) | `Papers/arxiv-2604.16062/GaussianSignaling.lean` | `gaussianSignalingMeasure`, `zeroMeanGaussianPDF`, `fadingCondOutputVar`, `gaussianSignalingMeasure_map_mul_conv_gaussianReal`, `condOutputDensityGivenFading_gaussianSignaling`, `gaussianPowerScale`, `zeroMeanGaussianPDF_rpow`, `condOutputDensityGivenFading_gaussianSignaling_rpow`, `scalarHolderEnvelope`, `gaussianHolderEnvelope`, `integral_condOutputDensityGivenFading_rpow_refFadingMeasure`, `gaussianInfoDensityLowerBound`, `gaussianInfoDensityLowerBoundEReal`, `infoDensity_ge_gaussianInfoDensityLowerBound`, `infoDensity_ge_gaussianInfoDensityLowerBound_of_le`, `infoDensity_ge_gaussianInfoDensityLowerBoundEReal`, `vlsfSampleMeasure_gaussianInfoDensityLowerBound_stopping_error_prob_le`, `vlsfJointMeasure_gaussianInfoDensityLowerBound_stopping_error_prob_le`, `scalarLogEnvelope`, `gaussianLogEnvelope`, `gaussianInfoDensityUpperBound`, `gaussianInfoDensityUpperBound_eq_closedForm`, `infoDensity_le_gaussianInfoDensityUpperBound`, `gaussianInfoDensity_sandwich`, `section4_numerical_parameters_verification` |
| Umbrella Export | `Papers/arxiv-2604.16062.lean` | Re-exports all modules of `Papers.arxiv_2604_16062` |
