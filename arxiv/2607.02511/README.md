# A Probabilistic Sign Rule for Quotients of Positive Series and Integral Transforms

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *A Probabilistic Sign Rule for Quotients of Positive Series and Integral Transforms*
- **Author(s)**: Zakaria Derbazi
- **Copyright**: Copyright © 2026 Zakaria Derbazi (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2607.02511 (`arXiv:2607.02511v1`); arXiv math.CA (2026); LaTeX source `sign_rule_quotient.tex` (2026-07-02)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

- **Package directory**: [`Papers/arxiv_2607_02511/`](Papers/arxiv_2607_02511/) (`Papers.arxiv_2607_02511.*`)
- **Axioms**: Standard Lean axioms only (`propext`, `Classical.choice`, `Quot.sound`); zero `sorry`s and zero custom axioms.

## Scope

This formalization covers every mathematical definition, construction, assumption, lemma, proposition, theorem, corollary, and worked example in Sections 1–3 of `sign_rule_quotient.tex`, all placed inside `namespace Papers.arxiv_2607_02511`:

- **Section 2 (Probabilistic Framework)**: usual stochastic and likelihood-ratio orders (`StochasticLe`, `DensityLikelihoodRatioLe`), parameter and mixed regularity (`HasParamRegularity`, `HasMixedRegularity`), Chebyshev covariance inequality (with strict nondegenerate equality characterization), one-kernel score and quotient sign rules (including Biernacki–Krzyż), two-kernel mixed-derivative covariance rules, log-supermodular/submodular $2 \times 2$ determinants and positive power-series specialization, one-parameter curvature/variance log-convexity (including Laplace transforms and $\Gamma$), and continuous/discrete truncation sign rules (including $\gamma(\lambda, x)$ and $PF_2$ tail-sum Turán inequalities).
- **Sections 1 & 3 (Applications)**: the introductory Kummer quotient log-derivatives (Eq. (1)), generalized hypergeometric ${}_pF_q$ parameter/argument quotient and determinantal inequalities and lower-parameter log-convexity (Subsection 3.1), Karp–Sitnik and Meijer-$G$ generalized Stieltjes transforms with analytic continuation to $x > -1$ and two-sided Jensen/Edmundson–Madansky bounds (Subsection 3.2, Corollary 3.1, Remark 3.2, Proposition 3.3), four-parameter Prabhakar quotient signs across the full convergence domain $0 < q \le 1 + \alpha$, Fox–Wright coefficient log-concavity (Lemma 3.4), and remainder Turán inequalities with $q = 1$ sharpness (Theorem 3.5), the local failure threshold in Baricz's zero-balanced Gauss quotient (Theorem 3.6), and the Kalmykov–Karp shifted hypergeometric Laplace criterion together with its balanced ($p = q$) Meijer-$G$ and unbalanced ($p > q$) additive-convolution corollaries (Subsection 3.5, Proposition 3.7).

Notes on domain conventions and prose-only remarks:

- Remark 2.14 and Section 4 contain prose commentary pointing to weaker likelihood-ratio shape conditions and future extensions outside the formal theorem chain.
- Where Subsection 3.2 treats ${}_{q+1}F_q(\sigma, \mathbf{a}; \mathbf{b}; -x)$ for $x > -1$ by analytic continuation via its generalized Stieltjes integral, we provide three matching levels of formalization: (i) power-series theorems for `Hypergeometric.generalized` on the convergence disk $x \in (-1, 1)$ (`karpSitnikStieltjes_eq_generalized`, `meijerGStieltjes_eq_generalized`, `generalized_karpSitnik_quotient_sign_rule`, `convexOn_log_generalized_karpSitnik`, `meijerG_generalized_quotient_sign_rule`, `karpSitnik_stieltjes_bounds`, `meijerG_stieltjes_bounds`), (ii) real generalized Stieltjes transform theorems on the full domain $x > -1$ (`karpSitnikStieltjes_quotient_sign_rule`, `convexOn_log_karpSitnikStieltjes`, `meijerG_quotient_sign_rule`, `karpSitnikStieltjes_bounds`, `meijerGStieltjes_bounds`, `stieltjes_two_sided_bounds`), and (iii) holomorphic slit-plane continuation theorems on $\mathbb{C} \setminus (-\infty, -1]$ and all real $x > -1$ via `Hypergeometric.generalizedSlit` (`karpSitnikStieltjesC_eq_generalizedSlit`, `meijerGStieltjesC_eq_generalizedSlit`, `eq_karpSitnikStieltjes_of_analyticOnNhd`, `eq_meijerGStieltjes_of_analyticOnNhd`, `generalizedSlit_karpSitnik_quotient_sign_rule`, `convexOn_log_generalizedSlit_karpSitnik`, `karpSitnik_generalizedSlit_stieltjes_bounds`, `meijerG_generalizedSlit_quotient_sign_rule`, `meijerG_generalizedSlit_stieltjes_bounds`).
- Two unguarded Meijer-$G$ statements in Subsection 3.2 omit parameter balance $\sum_{i=1}^q (b_i - a_i) > 0$; explicit counterexamples and repaired theorems under the full positive-balance condition $0 < \sum_{i=1}^q (b_i - a_i)$ are documented in [Formalization Notes](#formalization-notes).

## Mathematical Carriers

All definitions and theorems reuse canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers rather than bespoke local types:

- **Hypergeometric and special functions**: `ordinaryHypergeometric` (`Mathlib.Analysis.SpecialFunctions.OrdinaryHypergeometric`), `Hypergeometric.generalized` and `Hypergeometric.generalizedCoeff` (`PaperLib.Analysis.SpecialFunctions.Racah`), `Hypergeometric.cutPlane` and `Hypergeometric.generalizedSlit` (`PaperLib.Analysis.SpecialFunctions.Hypergeometric.SlitContinuation`), `Real.kummerM` (`PaperLib.Analysis.SpecialFunctions.Hypergeometric.Kummer`), `Real.digamma` and `Real.polygamma` (`PaperLib.Analysis.SpecialFunctions.Polygamma`), `Real.prabhakar` (`PaperLib.Analysis.SpecialFunctions.MittagLeffler`), `TauCeti.lowerIncompleteGamma` (`TauCeti.Analysis.SpecialFunctions.IncompleteGamma.Basic`), and `Real.betaIntegral_eq_gamma_div`, `Real.hasSum_negBinom_of_abs_lt_one`, `Complex.exists_norm_Gamma_add_div_Gamma_add_le` (`PaperLib.Analysis.SpecialFunctions.{GaussHypergeomSum,GammaRatio}`).
- **Complex inversion, uniqueness, and convexity**: `HasHalfPlaneDecay`, `bromwichHalfPlaneReal`, `integral_Ioi_exp_neg_mul_bromwichHalfPlaneReal_eq`, and `eq_of_laplace_eq_of_continuousOn` (`PaperLib.Analysis.LaplaceTransform.{BromwichHalfPlane,LerchLaplaceUniqueness}`), plus `StrictConvexOn.ae_eq_const_or_map_integral_lt_real` (`PaperLib.Analysis.IntervalJensen.Basic`).
- **Measure theory and probability**: `MeasureTheory.Measure`, `ProbabilityTheory.IsProbabilityMeasure`, `ProbabilityTheory.HasLaw`, `ProbabilityTheory.covariance`, `ProbabilityTheory.variance`, `MeasureTheory.Measure.rnDeriv`, and `TauCeti.Probability.StochasticOrder`.

## Module Organization and Source Mapping

| Module | Manuscript Sections & Statements | Principal Formalized Content |
| :--- | :--- | :--- |
| [`Basics.lean`](Papers/arxiv_2607_02511/Basics.lean) | Sec. 2.1 (Eqs. (2)–(6), Lemmas 2.6–2.7) | Sign function `sgn`, monotonicity direction `monotonicitySignOn`, positive weight integrals `weightIntegral`, kernels `lambdaKernel`/`thetaKernel`, induced probability laws `inducedLaw`, Radon–Nikodym `weightRatio`, log-derivative sign & cross-product lemmas |
| [`OrdersAndRegularity.lean`](Papers/arxiv_2607_02511/OrdersAndRegularity.lean) | Sec. 2.1 (Def. 2.1, Lemmas 2.2–2.3, Assump. 2.4–2.5, Lemma 2.8) | `StochasticLe`, `DensityLikelihoodRatioLe`, expectation & weight-ratio characterizations, dominated differentiation under the integral sign `HasParamRegularity`/`HasMixedRegularity`, symmetric mixed derivatives, Chebyshev covariance inequality & strictness |
| [`OneKernelSignRule.lean`](Papers/arxiv_2607_02511/OneKernelSignRule.lean) | Sec. 2.2 (Prop. 2.9, Cor. 2.10, Thm. 2.11, Prop. 2.12, Thm. 2.13, Cor. 2.15) | Score identity, quotient expectation difference, quotient monotonicity under stochastic order, differentiation of parameter-dependent expectations, one-kernel Sign Rule & Biernacki–Krzyż form |
| [`TwoKernelSignRule.lean`](Papers/arxiv_2607_02511/TwoKernelSignRule.lean) | Sec. 2.3 (Prop. 2.16, Thm. 2.17, Cors. 2.18–2.19, Rem. 2.20) | Mixed log-derivative covariance identities, two-kernel Sign Rule, strictness & zero-equality converse (`twoKernel_sign_rule_eq_zero_iff`), $2 \times 2$ log-supermodular/log-submodular determinants, one-parameter shift Turán reduction |
| [`VarianceRule.lean`](Papers/arxiv_2607_02511/VarianceRule.lean) | Sec. 2.4 (Lemmas 2.22–2.23, Ex. 2.24) | Variance-plus-expectation curvature identity, log-convexity criterion, positive Laplace transform log-convexity, $\log \Gamma$ second derivative & Bohr–Mollerup convexity |
| [`Truncation.lean`](Papers/arxiv_2607_02511/Truncation.lean) | Sec. 2.5 (Eq. (7), Lemma 2.25, Cor. 2.26, Ex. 2.27, Lemma 2.28, Rem. 2.30) | Lower/upper truncated integrals & laws, truncation quotient monotonicity & log-supermodularity, `TauCeti.lowerIncompleteGamma` application, discrete forward-ratio kernel, tail-sum Turán inequality & single-law covariance form |
| [`PowerSeriesWeights.lean`](Papers/arxiv_2607_02511/PowerSeriesWeights.lean) | Sec. 2.3 (Cor. 2.21) | Power-series weight `powerSeriesWeight`, universal increasing $x$-kernel $n/x$, regularity constructors on convergence intervals, argument/parameter quotient & mixed sign rules |
| [`HypergeometricKernels.lean`](Papers/arxiv_2607_02511/HypergeometricKernels.lean) | Sec. 3.1 | ${}_pF_q$ convergence domain `HypergeomConverges`, positivity, upper/lower digamma kernels & trigamma parameter derivatives, regularity & sign wrappers for Pochhammer slots |
| [`HypergeometricQuotients.lean`](Papers/arxiv_2607_02511/HypergeometricQuotients.lean) | Sec. 1 (Eq. (1)) & Sec. 3.1 | Four upper/lower ${}_pF_q$ quotient sign rules, mixed determinants (`{}_2F_1` & `Real.kummerM`), lower-parameter log-convexity, upper-parameter sign contrast (`hypergeom_upper_kernel_deriv_integral_nonpos` with strict variance positivity), all three Section 1 Kummer log-derivative signs |
| [`BariczThreshold.lean`](Papers/arxiv_2607_02511/BariczThreshold.lean) | Sec. 3.4 (Thm. 3.6) | Zero-balanced Gauss quotient `zeroBalancedGaussQuotient`, covariance-plus-expectation identity, first-order $x = 0$ expansion, local failure threshold $b > \sqrt{a(a + 1)}$ |
| [`PrabhakarQuotients.lean`](Papers/arxiv_2607_02511/PrabhakarQuotients.lean) | Sec. 3.3 | Four-parameter Prabhakar series `prabhakarFour` on full domain `prabhakarDomain` ($0 \le q \le 1 + \alpha$), $q = 1$ identification with `Real.prabhakar`, mixed & quotient signs in $\gamma, \beta$ |
| [`PrabhakarRemainders.lean`](Papers/arxiv_2607_02511/PrabhakarRemainders.lean) | Sec. 3.3 (Lemma 3.4, Thm. 3.5) | Fox–Wright coefficient log-concavity (Lemma 3.4), remainder Turán inequality & $q = 1$ sharpness (Theorem 3.5) |
| [`KarpSitnikStieltjes.lean`](Papers/arxiv_2607_02511/KarpSitnikStieltjes.lean) | Sec. 3.2 | Recursive Beta convolution density `karpSitnikDensity`, Mellin moments, shift invariance, Stieltjes representation of ${}_{q+2}F_{q+1}$ for all $\sigma \in \mathbb{R}$, Karp–Sitnik ratio sign rule & log-convexity |
| [`KalmykovKarpTransform.lean`](Papers/arxiv_2607_02511/KalmykovKarpTransform.lean) | Sec. 3.5 (Prop. 3.7, Eq. (11)) | Shifted hypergeometric series `shiftedHypergeomSeries`, positive Laplace transform criterion (`shiftedHypergeomTuran_nonpos_of_laplace`), balanced Mellin-density & unbalanced additive-convolution subvector corollaries |
| [`MeijerGContour.lean`](Papers/arxiv_2607_02511/MeijerGContour.lean) | Sec. 3.2 (Cor. 3.1) | Convergent left-bent Hankel contour `bentMellinInv`, polynomial contour bounds, differentiability & differential shift identities on $(0, 1)$, general Cauchy contour equivalence `bentMellinInv_eq_bromwichHalfPlaneReal_of_decay`, continuity & measurability of `meijerGDensity` |
| [`MeijerGDensity.lean`](Papers/arxiv_2607_02511/MeijerGDensity.lean) | Sec. 3.2 (Cor. 3.1) | Unconditional $L^1$ Meijer-$G$ density `meijerGDensity` on $(0, 1)$, two-term Beta subtraction & differential descent proving Laplace representation, shift identity, and Mellin moments across all $0 < \sum_{i=1}^q (b_i - a_i)$, and full `meijerGStieltjes_eq_generalized` for all $\sigma \in \mathbb{R}$ |
| [`MeijerGStieltjes.lean`](Papers/arxiv_2607_02511/MeijerGStieltjes.lean) | Sec. 3.2 (Cor. 3.1, Rem. 3.2, Prop. 3.3) & Sec. 3.5 | Positive Stieltjes family `HasPositiveStieltjesFamily` on $[0, 1]$ for all $\sigma \in \mathbb{R}$, repaired Meijer-$G$ quotient rules under $0 < \sum_{i=1}^q (b_i - a_i)$, two-sided Jensen & Edmundson–Madansky bounds (Proposition 3.3) for both real Stieltjes transforms on $(-1, \infty)$ and power series on $(-1, 1)$, Meijer-$G$ & partial-sum Kalmykov–Karp corollaries |
| [`MeijerGCounterexamples.lean`](Papers/arxiv_2607_02511/MeijerGCounterexamples.lean) | Sec. 3.2 (Cor. 3.1, Prop. 3.3) | Explicit $q = 1$ Beta density identification ($0 < b_0 - a_0$) via Lerch uniqueness and two strictly-positive-density left-bent Mellin–Barnes counterexamples (`cor_stieltjes_meijer_relaxation_counterexample`, `prop_stieltjes_bounds_counterexample`) |
| [`StieltjesContinuation.lean`](Papers/arxiv_2607_02511/StieltjesContinuation.lean) | Sec. 3.2 (Cor. 3.1, Prop. 3.3) | Complex holomorphic continuation `karpSitnikStieltjesC`/`meijerGStieltjesC` on $\mathbb{C} \setminus (-\infty, -1]$, `Hypergeometric.generalizedSlit` identification and uniqueness on $(-1, \infty)$, and full $x > -1$ analytic-continuation theorems for Karp–Sitnik and Meijer-$G$ quotient signs, log-convexity, and Proposition 3.3 bounds |

## Formalization Notes

Two statement discrepancies in Subsection 3.2 of Zakaria Derbazi, *A Probabilistic Sign Rule for Quotients of Positive Series and Integral Transforms* (`arXiv:2607.02511v1`, `sign_rule_quotient.tex`) were identified during formalization, together with the analytic-continuation domain convention between the convergent hypergeometric series on $(-1, 1)$ and its Stieltjes continuation to $(-1, \infty)$. Each discrepancy is witnessed by an explicit positive-density left-bent Mellin–Barnes counterexample in Lean 4 constructed on canonical carriers satisfying every standing assumption in Subsection 3.2, and each is paired with repaired theorems under the parameter-balance hypothesis $0 < \sum_{i=1}^q (b_i - a_i)$:

1. Omitted parameter-balance condition in Corollary 3.1.
2. Omitted parameter-balance condition in the Meijer-$G$ branch of Proposition 3.3.
3. Power-series convergence on $(-1, 1)$ vs. Stieltjes analytic continuation to $x > -1$ in Subsection 3.2.

---

### 1. Omitted parameter-balance hypothesis in Corollary 3.1

- **Source location**: Section 3.2, Corollary 3.1 (lines 792–809) and its proof (lines 811–825) in `sign_rule_quotient.tex` (`arXiv:2607.02511v1`).
- **Source statement**: Let $\mathbf{a} = (a_1, \dots, a_q)$ and $\mathbf{b} = (b_1, \dots, b_q)$ be two positive sequences. Corollary 3.1 asserts that if the Meijer-$G$ density $\rho_{\mathbf{a},\mathbf{b}}(s) = G^{q,0}_{q,q}\!\left(s\,\middle|\begin{smallmatrix}\mathbf{b}\\ \mathbf{a}\end{smallmatrix}\right)$ is nonnegative on $(0, 1)$, then for every $\delta > 0$, $x > -1$, and $\sigma \in \mathbb{R}$,
  $$-\mathrm{sgn}(\sigma)\,\partial_x \frac{{}_{q+1}F_q(\sigma, \mathbf{a} + \delta; \mathbf{b} + \delta; -x)}{{}_{q+1}F_q(\sigma, \mathbf{a}; \mathbf{b}; -x)} \ge 0.$$
- **Discrepancy**: Positivity $a_i, b_i > 0$ together with pointwise nonnegativity $\rho_{\mathbf{a},\mathbf{b}}(s) \ge 0$ on $(0, 1)$ does not ensure integrability of $s \mapsto s^{-1}\rho_{\mathbf{a},\mathbf{b}}(s)$ near $s = 1$, nor does it yield the Karp–Prilepkina generalized Stieltjes representation (`Karp2015Stieltjes`, *J. Math. Anal. Appl.* 393 (2012), 348–359). The balance condition $\sum_{i=1}^q (b_i - a_i) > 0$ is omitted (contrast line 865 of `sign_rule_quotient.tex`, which refers to $\sum_i (b_i - a_i) > 0$ at the end of Subsection 3.2). Without parameter balance, $\rho_{\mathbf{a},\mathbf{b}}$ (defined via the convergent left-bent Mellin–Barnes contour) can be strictly positive everywhere on $(0, 1)$ while $\int_0^1 \rho_{\mathbf{a},\mathbf{b}}(s)\,\frac{\mathrm{d}s}{s}$ diverges at $s = 1$ and the quotient derivative is negative.
- **Lean counterexample** ([`MeijerGCounterexamples.lean`](Papers/arxiv_2607_02511/MeijerGCounterexamples.lean)):
  - `Papers.arxiv_2607_02511.cor_stieltjes_meijer_relaxation_counterexample`: takes $q = 1$, $\mathbf{a} = (2)$, $\mathbf{b} = (1/2)$ (so $a_1, b_1 > 0$ and $b_1 - a_1 = -3/2 \le 0$), proves that the left-bent contour density `meijerGDensity 1 ![2] ![1 / 2]` has the explicit strictly positive formula
    $$\rho_{(2), (1/2)}(s) = \frac{3}{4\sqrt{\pi}}\,s^2(1 - s)^{-5/2} > 0 \qquad \text{for all } s \in (0, 1),$$
    yet at $\sigma = 1$, $\delta = 1$, and $x = 0 \in (-1, 1)$,
    $$-\mathrm{sgn}(1)\,\partial_x \frac{{}_2F_1(1, 3; 3/2; -x)}{{}_2F_1(1, 2; 1/2; -x)}\bigg|_{x=0} = -2 < 0.$$
- **Repaired theorems** ([`MeijerGStieltjes.lean`](Papers/arxiv_2607_02511/MeijerGStieltjes.lean), [`StieltjesContinuation.lean`](Papers/arxiv_2607_02511/StieltjesContinuation.lean)):
  - `Papers.arxiv_2607_02511.stieltjes_family_quotient_sign_rule` and `Papers.arxiv_2607_02511.stieltjes_family_generalized_quotient_sign_rule`: proves the quotient sign rule unconditionally for any positive finite representing measure family $(\beta_\delta)_{\delta \ge 0}$ on $[0, 1]$ satisfying `HasPositiveStieltjesFamily` (Remark 3.2) for all real $\sigma \in \mathbb{R}$.
  - `Papers.arxiv_2607_02511.meijerG_quotient_sign_rule` (Stieltjes transform on $x > -1$, $\sigma \in \mathbb{R}$), `Papers.arxiv_2607_02511.meijerG_generalized_quotient_sign_rule` (power series ${}_{q+1}F_q$ on $x \in (-1, 1)$, $\sigma \in \mathbb{R}$), and `Papers.arxiv_2607_02511.meijerG_generalizedSlit_quotient_sign_rule` (slit-plane analytic continuation `Hypergeometric.generalizedSlit` on $x > -1$, $\sigma \in \mathbb{R}$): proves the repaired Meijer-$G$ quotient sign rules assuming $a_i, b_i > 0$, $\rho_{\mathbf{a},\mathbf{b}}(s) \ge 0$ on $(0, 1)$, and the parameter-balance condition $0 < \sum_{i=1}^q (b_i - a_i)$ (proved across the full positive-balance range via two-term Beta kernel subtraction and differential contour descent in [`MeijerGDensity.lean`](Papers/arxiv_2607_02511/MeijerGDensity.lean)).

---

### 2. Omitted parameter-balance hypothesis in the Meijer-$G$ branch of Proposition 3.3

- **Source location**: Section 3.2, Proposition 3.3 (lines 845–855) and its proof (lines 856–863) in `sign_rule_quotient.tex` (`arXiv:2607.02511v1`).
- **Source statement**: Let $\mu = \prod_{i=1}^q a_i / b_i \in (0, 1)$. Proposition 3.3 asserts that if either the Euler density ($b_k > a_k > 0$) or the Meijer-$G$ density of Corollary 3.1 is nonnegative, then for every $\sigma > 0$ and nonzero $x > -1$,
  $$(1 + x\mu)^{-\sigma} < {}_{q+1}F_q(\sigma, (a_q); (b_q); -x) < (1 - \mu) + \mu(1 + x)^{-\sigma}.$$
- **Discrepancy**: On the Euler branch ($0 < a_k < b_k$), both $\mu \in (0, 1)$ and $\sum_{k=1}^q (b_k - a_k) > 0$ hold automatically and the Beta-convolution density induces a genuine probability measure on $(0, 1)$. On the Meijer-$G$ branch, however, assuming $a_i, b_i > 0$, $\mu = \prod_{i=1}^q a_i/b_i \in (0, 1)$, and $\rho_{\mathbf{a},\mathbf{b}}(s) \ge 0$ on $(0, 1)$ does not guarantee $\sum_{i=1}^q (b_i - a_i) > 0$ or that $\frac{\Gamma(\mathbf{b})}{\Gamma(\mathbf{a})}\rho_{\mathbf{a},\mathbf{b}}(s)\,\frac{\mathrm{d}s}{s}$ is an integrable probability measure representing ${}_{q+1}F_q(\sigma, \mathbf{a}; \mathbf{b}; -x)$.
- **Lean counterexample** ([`MeijerGCounterexamples.lean`](Papers/arxiv_2607_02511/MeijerGCounterexamples.lean)):
  - `Papers.arxiv_2607_02511.prop_stieltjes_bounds_counterexample`: takes $q = 2$, $\mathbf{a} = (3, 1/4)$, $\mathbf{b} = (1, 1)$ (so $a_i, b_i > 0$, $\mu_0 = 3/4 \in (0, 1)$, and $\sum_{i=1}^2 (b_i - a_i) = -5/4 \le 0$), proves that the left-bent contour density is explicitly and strictly positive everywhere on $(0, 1)$,
    $$\rho_{(3, 1/4), (1, 1)}(s) = \frac{s^{1/4}(1 - s)^{-9/4}}{\Gamma(3/4)}\left(2(1 - s)^2 - \frac{3}{4}(1 - s) + \frac{1}{4}\left(\frac{1}{4} + s\right)\right) > 0 \qquad (s \in (0, 1)),$$
    yet at $\sigma = 1$ and $x = 1/2 \in (-1, 1) \setminus \{0\}$, the asserted upper bound fails strictly:
    $$(1 - \mu_0) + \mu_0 (1 + x)^{-\sigma} = \frac{3}{4} < {}_3F_2\left(1, 3, \frac{1}{4}; 1, 1; -\frac{1}{2}\right).$$
- **Repaired theorems** ([`MeijerGStieltjes.lean`](Papers/arxiv_2607_02511/MeijerGStieltjes.lean), [`StieltjesContinuation.lean`](Papers/arxiv_2607_02511/StieltjesContinuation.lean)):
  - `Papers.arxiv_2607_02511.stieltjes_two_sided_bounds`: proves the two-sided strict Jensen and Edmundson–Madansky inequalities for any nondegenerate probability measure $\beta$ supported on $(0, 1)$ with mean $\mu_0$, for all $\sigma > 0$ and all nonzero $x > -1$.
  - `Papers.arxiv_2607_02511.karpSitnikStieltjes_bounds`, `Papers.arxiv_2607_02511.karpSitnik_stieltjes_bounds`, and `Papers.arxiv_2607_02511.karpSitnik_generalizedSlit_stieltjes_bounds`: proves the Euler-density branch ($0 < a_k < b_k$) unconditionally for the Stieltjes transform on nonzero $x > -1$, the convergent power series on nonzero $x \in (-1, 1)$, and `Hypergeometric.generalizedSlit` on nonzero $x > -1$.
  - `Papers.arxiv_2607_02511.meijerGStieltjes_bounds`, `Papers.arxiv_2607_02511.meijerG_stieltjes_bounds`, and `Papers.arxiv_2607_02511.meijerG_generalizedSlit_stieltjes_bounds`: proves the Meijer-$G$ branch under $a_i, b_i > 0$, $0 < \sum_{i=1}^q (b_i - a_i)$, and $\rho_{\mathbf{a},\mathbf{b}}(s) \ge 0$ on $(0, 1)$ for all $\sigma > 0$ across nonzero $x > -1$ (Stieltjes integral and `Hypergeometric.generalizedSlit`) and nonzero $x \in (-1, 1)$ (convergent power series).

---

### 3. Power-series convergence on $(-1, 1)$ vs. analytic continuation to $x > -1$ in Subsection 3.2

- **Source location**: Section 3.2, Subsection *The generalised Stieltjes transform* (lines 766–863) in `sign_rule_quotient.tex` (`arXiv:2607.02511v1`).
- **Convention in `sign_rule_quotient.tex` vs. Lean formalization**: The power series ${}_{q+1}F_q(\sigma, \mathbf{a}; \mathbf{b}; -x)$ (`Hypergeometric.generalized`) converges in the unit disk $|x| < 1$ and is extended to all $x > -1$ (indeed, $\mathbb{C} \setminus (-\infty, -1]$) by analytic continuation via its generalized Stieltjes integral.
- **Formalization across all three levels**:
  - **Convergent power series ($x \in (-1, 1)$)** in [`KarpSitnikStieltjes.lean`](Papers/arxiv_2607_02511/KarpSitnikStieltjes.lean), [`MeijerGStieltjes.lean`](Papers/arxiv_2607_02511/MeijerGStieltjes.lean), and [`StieltjesContinuation.lean`](Papers/arxiv_2607_02511/StieltjesContinuation.lean): `karpSitnikStieltjes_eq_generalized`, `meijerGStieltjes_eq_generalized`, `generalized_karpSitnik_quotient_sign_rule`, `convexOn_log_generalized_karpSitnik`, `meijerG_generalized_quotient_sign_rule`, `karpSitnik_stieltjes_bounds`, and `meijerG_stieltjes_bounds`.
  - **Generalized Stieltjes transforms ($x > -1$)** in [`KarpSitnikStieltjes.lean`](Papers/arxiv_2607_02511/KarpSitnikStieltjes.lean) and [`MeijerGStieltjes.lean`](Papers/arxiv_2607_02511/MeijerGStieltjes.lean): `karpSitnikStieltjes_quotient_sign_rule`, `convexOn_log_karpSitnikStieltjes`, `meijerG_quotient_sign_rule`, `stieltjes_two_sided_bounds`, `karpSitnikStieltjes_bounds`, and `meijerGStieltjes_bounds`.
  - **Holomorphic slit-plane continuation ($\mathbb{C} \setminus (-\infty, -1]$ and $x > -1$)** in [`StieltjesContinuation.lean`](Papers/arxiv_2607_02511/StieltjesContinuation.lean): `karpSitnikStieltjesC` and `meijerGStieltjesC` are holomorphic on `{z : ℂ | -z ∈ Hypergeometric.cutPlane}`, agree unconditionally with `Hypergeometric.generalizedSlit` (`karpSitnikStieltjes_eq_generalizedSlit`, `meijerGStieltjes_eq_generalizedSlit`) and any other holomorphic continuation from $(-1, 1)$ (`eq_karpSitnikStieltjes_of_analyticOnNhd`, `eq_meijerGStieltjes_of_analyticOnNhd`), and yield the full $x > -1$ `Hypergeometric.generalizedSlit` theorems (`generalizedSlit_karpSitnik_quotient_sign_rule`, `convexOn_log_generalizedSlit_karpSitnik`, `karpSitnik_generalizedSlit_stieltjes_bounds`, `meijerG_generalizedSlit_quotient_sign_rule`, `meijerG_generalizedSlit_stieltjes_bounds`).

## Verification

From the repository root:

```bash
lake build
lake exe runLinter --no-build
lake exe module-system Papers.arxiv_2607_02511
lake exe axioms --root Papers
```
