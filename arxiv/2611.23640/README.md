# `arxiv-2611.23640`: Statistical Robustness and Time Consistency in Risk Averse Optimization

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete, `sorry`-free Lean 4 formalization (under standard Lean axioms) of:

> Alexander Shapiro and Yan Li, *Statistical robustness and time consistency in risk averse optimization*, [arXiv:2611.23640v1](https://arxiv.org/abs/2611.23640).

## Overview and Scope

Every declaration in `Papers.arxiv_2611_23640` is proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero custom axioms. All compiled mathematical definitions, axioms, remarks, assumptions, and propositions of Sections 1–3 of `Non-convex-Nov16.tex` (`arXiv:2611.23640v1`) are formalized:

- Section 2: nonatomic probability spaces, linear risk spaces, axioms `(A1)`–`(A4)`, Value-at-Risk `(2.1)`, Average Value-at-Risk `(2.2)` (Rockafellar–Uryasev variational formula, quantile integral formula, coherence), law invariance and CDF factorization `(2.3)`, spectral risk measures `(2.4)`, and generalized risk measures `(2.5)` (with Remark 2.1 motivating the generalized class directly and Section 2.2's non-robustness of arbitrary law-invariant coherent risk measures on nonatomic probability spaces proved unconditionally via Sierpiński's theorem).
- Section 2.1: concavity in the probability measure `(2.6)`, Bernoulli mixture curves `(2.7)`–`(2.9)` (including three verified statement discrepancies and amended statements documented in `## Formalization Notes`), and non-representability of Value-at-Risk as a supremum of concave-in-probability `(A1)`–`(A3)` risk measures.
- Section 2.2: statistical robustness of Value-at-Risk vs. non-robustness `(2.10)` of expectation, concave-in-probability functionals, suprema thereof, spectral coherent risk measures, and law-invariant coherent risk measures on arbitrary nonatomic probability spaces.
- Section 3.1: finite-horizon Markov and history-dependent policies, Remark 3.1, Assumption 3.1, conditional tail risk `(3.1)`, backward-recursive value functions `(3.2)`, Proposition 3.1 (time consistency in bounded, discrete, general risk-space, and history-dependent MDPs), and a concrete two-stage MDP witness with Value-at-Risk.
- Section 3.2: canonical Euclidean stochastic optimal control (SOC) carriers, product disturbance measures, risk-averse DP recursion, Assumption 3.2, conditional tail risk `(3.3)`, nested value functions `(3.4)`, Proposition 3.2 (bounded, general `(A1)`–`(A3)`, and history-dependent cases), and a concrete two-stage Euclidean SOC witness with Value-at-Risk.
- Section 4 (*Concluding remarks*, lines 864–878): prose summary noting non-convexity for statistical robustness and that the constructed policy-dependent conditional risk measures $\widetilde{\mathcal{R}}_t$ are not law invariant.

To build this formalization:

```bash
lake build
```

## Formalization Notes

Reference: Alexander Shapiro and Yan Li, *Statistical robustness and time consistency in risk averse optimization*, [arXiv:2611.23640v1](https://arxiv.org/abs/2611.23640) (`Non-convex-Nov16.tex`).

### Note 1: Boundary Value at $\beta = \tau$ of the Bernoulli Left Quantile

1. **Location**: `arXiv:2611.23640v1`, Section 2.1 (*Concavity of risk measures*), TeX line 602.
   The printed statement reads:
   > Suppose that $Z\sim B_\tau$. Then we have that $F^{B_\tau}(z)=0$ for $z<0$, $F^{B_\tau}(z)=\tau$ for $z\in [0,1)$ and $F^{B_\tau}(z)=1$ for $z\ge 1$. Thus $(F^{B_\tau})^{-1}(\beta)=0$ for $\beta\in [0,\tau)$, and $(F^{B_\tau})^{-1}(\beta)=1$ for $\beta\in [\tau,1]$.

2. **Note**:
   For $B_\tau = \tau\delta_0 + (1-\tau)\delta_1$ with $\tau \in (0, 1)$, the cumulative distribution function satisfies $F^{B_\tau}(0) = \tau$. By the paper's definition of the left-side quantile $(F_Z^P)^{-1}(\beta) := \inf\{z \in \mathbb{R} : F_Z^P(z) \ge \beta\}$ (TeX line 462), when $\beta = \tau$ the point $z = 0$ satisfies $F^{B_\tau}(0) = \tau \ge \beta$ while $F^{B_\tau}(z) = 0 < \tau$ for all $z < 0$. Hence $(F^{B_\tau})^{-1}(\tau) = 0$ rather than $1$, and more generally $(F^{B_\tau})^{-1}(\beta) = 0$ on $(0, \tau]$ and $(F^{B_\tau})^{-1}(\beta) = 1$ on $(\tau, 1]$.

3. **Lean counterexample**:
   - `Papers.arxiv_2611_23640.erratum_bernoulliQuantile_at_half` (`(bernoulliMix (1 / 2)).quantile (1 / 2) = 0` and `≠ 1`) in `Papers/arxiv_2611_23640/ConcavityAndRobustness.lean`.

4. **Formalized statement**:
   - `Papers.arxiv_2611_23640.quantile_bernoulliMix` in `Papers/arxiv_2611_23640/ConcavityAndRobustness.lean` proves `(bernoulliMix τ).quantile u = if u ≤ τ then 0 else 1` for $\tau \in [0, 1]$ and $u \in (0, 1)$.

---

### Note 2: Bernoulli Value-at-Risk Formula in Eq. (2.8) and Concave-Supremum Representability

1. **Location**: `arXiv:2611.23640v1`, Section 2.1 (*Concavity of risk measures*), Eq. (2.8), TeX lines 603–613.
   The printed statement reads:
   > Consider $\mathcal{R}^P(Z):= \mathrm{V@R}^P_{\alpha}(Z)=(F_Z^P)^{-1}(1-\alpha)$ for some $\alpha\in (0,1)$. Then for $Z\sim B_\tau$,
   > $$\mathfrak{p}(\tau)=\begin{cases} 0, & \text{for } \tau\in [0,\alpha),\\ 1, & \text{for } \tau\in [\alpha,1]. \end{cases}$$
   > Here $\mathfrak{p}(\cdot)$ cannot be represented as the supremum of functions concave on the interval $[0,1]$, and hence $\mathrm{V@R}^P_{\alpha}(Z)$ cannot be represented as the supremum of law invariant risk measures concave in $P$.

2. **Note**:
   Two issues occur here:
   - First, since $B_\tau = \tau\delta_0 + (1-\tau)\delta_1$ puts mass $\tau$ at $0$ and mass $1-\tau$ at $1$, substituting $\beta = 1 - \alpha$ into $(F^{B_\tau})^{-1}(\beta) = \mathbf{1}_{(\tau, 1]}(\beta)$ yields
     $$\mathrm{V@R}_\alpha^{B_\tau}(Z) = (F^{B_\tau})^{-1}(1 - \alpha) = \begin{cases} 1, & \text{if } \tau \in [0, 1 - \alpha),\\ 0, & \text{if } \tau \in [1 - \alpha, 1], \end{cases}$$
     which is $\mathbf{1}_{[0, 1-\alpha)}(\tau)$ rather than $\mathbf{1}_{[\alpha, 1]}(\tau)$. (Intuitively, increasing $\tau$ shifts probability mass from $1$ to $0$ and must make the Value-at-Risk nonincreasing in $\tau$, whereas $\mathbf{1}_{[\alpha, 1]}$ is nondecreasing.)
   - Second, the remark at line 612 that $\mathfrak{p}(\cdot)$ cannot be written as a supremum of concave functions on $[0, 1]$ does not hold for $\mathbf{1}_{[0, 1-\alpha)}$: indeed $\mathbf{1}_{[0, 1-\alpha)}(\tau) = \sup_{n \in \mathbb{N}} g_n(\tau)$ on $[0, 1]$, where $g_0(\tau) = 0$ and $g_{k+1}(\tau) = \min\{1, (k+1)(1 - \alpha - \tau)\}$ are concave on $[0, 1]$ (an upper-semicontinuous indicator $\mathbf{1}_{[\alpha, 1]}$ fails concave-supremum representability because concave functions on $(0, 1)$ are continuous, whereas the lower-semicontinuous indicator $\mathbf{1}_{[0, 1-\alpha)}$ can be approximated from below by truncated affine functions).
   - Nevertheless, the main impossibility statement at line 613 holds unconditionally for any nonempty family of `(A1)`–`(A3)` law-invariant risk measures that are concave in $P$, as shown by evaluating at $f(x) = \min(1, \max(0, x))$ under $B_\tau$ directly: concavity in $P$ forces every $\mathcal{R}_i^{B_\tau}(f) \ge 1 - \tau = \alpha/2$ at $\tau = 1 - \alpha/2$, whereas $\mathrm{V@R}_\alpha^{B_\tau}(f) = 0$.

3. **Lean counterexamples**:
   - `Papers.arxiv_2611_23640.erratum_bernoulliVaR_at_one_eighth` (at $\alpha = 1/4$, $\tau = 1/8 < \alpha$: $\mathrm{V@R}_{1/4}^{B_{1/8}}(\mathrm{id}) = 1 \ne 0$)
   - `Papers.arxiv_2611_23640.erratum_bernoulliVaR_at_seven_eighths` (at $\alpha = 1/4$, $\tau = 7/8 \ge \alpha$: $\mathrm{V@R}_{1/4}^{B_{7/8}}(\mathrm{id}) = 0 \ne 1$)
   - `Papers.arxiv_2611_23640.exists_sup_concaveOn_eq_indicator_Ico` ($\mathbf{1}_{[0, 1-\alpha)}$ is a pointwise supremum of concave functions on $[0, 1]$)
   in `Papers/arxiv_2611_23640/ConcavityAndRobustness.lean`.

4. **Amended statements**:
   - `Papers.arxiv_2611_23640.rvValueAtRisk_bernoulliMix_id` gives the exact formula $\mathrm{V@R}_\alpha^{B_\tau}(\mathrm{id}) = \mathbf{1}_{[0, 1-\alpha)}(\tau)$.
   - `Papers.arxiv_2611_23640.not_exists_sup_isConcaveInProb_eq_rvValueAtRisk` proves the intended impossibility result at line 613 unconditionally.

---

### Note 3: Bernoulli Average Value-at-Risk Formula in Eq. (2.9)

1. **Location**: `arXiv:2611.23640v1`, Section 2.1 (*Concavity of risk measures*), Eq. (2.9), TeX lines 615–624.
   The printed statement reads:
   > Consider now $\mathcal{R}^P(Z):= \mathrm{AV@R}^P_{\alpha}(Z)$. In that case by (2.2) we have that for $Z\sim B_\tau$,
   > $$\mathfrak{p}(\tau)=\begin{cases} \alpha^{-1}\tau, & \text{for } \tau\in [0,\alpha),\\ 1, & \text{for } \tau\in [\alpha,1]. \end{cases}$$
   > Of course this function is concave on $[0,1]$.

2. **Note**:
   For $Z \sim B_\tau = \tau\delta_0 + (1-\tau)\delta_1$ and $\alpha \in (0, 1)$, Eq. (2.2) gives
   $$\mathrm{AV@R}_\alpha^{B_\tau}(Z) = \inf_{t \in \mathbb{R}} \left\{ t + \alpha^{-1}\left((1-\tau)[1 - t]_+ + \tau[0 - t]_+\right) \right\} = \min\{1, \alpha^{-1}(1 - \tau)\}$$
   (equivalently $\alpha^{-1}\int_0^\alpha \mathbf{1}_{[0, 1-u)}(\tau)\,du$), which equals $1$ on $[0, 1-\alpha]$ and $\alpha^{-1}(1-\tau)$ on $(1-\alpha, 1]$. For instance, at $\tau = 0$ ($B_0 = \delta_1$), $\mathrm{AV@R}_\alpha^{B_0}(Z) = 1$, whereas the printed formula gives $0$; at $\tau = 1$ ($B_1 = \delta_0$), $\mathrm{AV@R}_\alpha^{B_1}(Z) = 0$, whereas the printed formula gives $1$. The concavity of $\mathfrak{p}$ on $[0, 1]$ noted on line 624 remains true for the corrected curve.

3. **Lean counterexample**:
   - `Papers.arxiv_2611_23640.erratum_bernoulliAVaR_at_three_quarters` (at $\alpha = 1/2$, $\tau = 3/4 \in [\alpha, 1]$: $\mathrm{AV@R}_{1/2}^{B_{3/4}}(\mathrm{id}) = 1/2 \ne 1$) in `Papers/arxiv_2611_23640/ConcavityAndRobustness.lean`.

4. **Amended statements**:
   - `Papers.arxiv_2611_23640.rvExpectedShortfall_bernoulliMix_id` proves $\mathrm{AV@R}_\alpha^{B_\tau}(\mathrm{id}) = \min(1, \alpha^{-1}(1 - \tau))$ for $\alpha \in (0, 1)$ and $\tau \in [0, 1]$.
   - `Papers.arxiv_2611_23640.concaveOn_rvExpectedShortfall_bernoulliMix_id` proves that this corrected function is concave on $[0, 1]$.

## Source & Attribution

- **Title**: *Statistical robustness and time consistency in risk averse optimization*
- **Authors / Creators**: Alexander Shapiro and Yan Li
- **Source**: [arXiv:2611.23640v1](https://arxiv.org/abs/2611.23640) (`https://arxiv.org/abs/2611.23640`)
- **Copyright**: Copyright © 2026 Alexander Shapiro and Yan Li (retained by the authors under the source license).
- **License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`) — [https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/) (legal code: [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)). Provided without warranties per the CC BY 4.0 disclaimer of warranties (Section 5).
- **Modifications / Adaptation Notice**: The Lean 4 modules (`Papers/arxiv_2611_23640.lean` and `Papers/arxiv_2611_23640/*.lean`) and companion documentation (`README.md`) are an AI-generated formalization adapted from the source preprint.
- **Non-Endorsement**: No endorsement by the authors or licensor is implied.

## Module Structure and Source Correspondence

Supporting domain-agnostic definitions and lemmas live in `PaperLib.Probability.Decision.{RiskMeasure,SpectralRiskMeasure}` (`IsMonetaryRiskMeasure`, `IsCoherentRiskMeasure`, `rvValueAtRisk`, `rvExpectedShortfall`, `IsRiskSpectrum`, `spectralRiskMeasure`). The paper-specific formalization is split into five modules under `Papers/arxiv_2611_23640/`:

| Source Item (`arXiv:2611.23640v1`) | Lean Declaration (`namespace Papers.arxiv_2611_23640`) | Module |
|---|---|---|
| Nonatomic probability spaces (ll. 453) | `IsNonatomicMeasure`, `isNonatomicMeasure_volume_Ico`, `not_isNonatomicMeasure_dirac` | `RiskMeasures` |
| Linear risk spaces (ll. 476, 486) | `IsRiskSpace`, `measurableRiskSpace`, `boundedMeasurableRiskSpace`, `integrableRiskSpace` | `RiskMeasures` |
| Axioms `(A1)`–`(A4)` & Def. 2.1 (ll. 477–497) | `IsMonotoneOn`, `IsTransEquivOn`, `IsPosHomOn`, `IsConvexOn`, `IsRiskMeasureOn`, `IsCoherentRiskOn`, bridges `isMonetaryRiskMeasure`/`isCoherentRiskMeasure` | `RiskMeasures` |
| Eq. (2.1) Value-at-Risk (ll. 498–503) | `rvValueAtRisk_eq_sInf_cdf`, `rvValueAtRisk_eq_quantile`, `isRiskMeasureOn_rvValueAtRisk`, `not_isConvexOn_rvValueAtRisk_uniformOn_fin3` | `RiskMeasures` |
| Eq. (2.2) Average Value-at-Risk (ll. 504–511) | `isLeast_range_rvExpectedShortfall`, `rvExpectedShortfall_eq_sInf`, `rvExpectedShortfall_eq_integral_rvValueAtRisk`, `isCoherentRiskOn_rvExpectedShortfall` | `RiskMeasures` |
| Def. 2.2 Law invariance & Eq. (2.3) (ll. 515–535) | `DistEquiv`, `distEquiv_iff_cdf_eq`, `IsLawInvariantOn`, `isLawInvariantOn_iff_exists_cdf_factor`, `rvValueAtRisk_eq_sInf_cdf_fun`, `rvExpectedShortfall_eq_sInf_cdf_measure` | `LawInvarianceAndSpectral` |
| Eq. (2.4) Spectral risk measures (ll. 539–545) | `isLawInvariantOn_spectralRiskMeasure`, `isRiskMeasureOn_spectralRiskMeasure`, `stepApprox_tendsto_spectralRiskMeasure`, `isCoherentRiskOn_spectralRiskMeasure_bounded`, `isCoherentRiskOn_spectralRiskMeasure_integrable` | `LawInvarianceAndSpectral` |
| Remark 2.1, Eq. (2.5), Def. 2.3 (ll. 547–569) | `generalizedRiskMeasure`, `generalizedSpectralRisk`, `isLawInvariantOn_generalizedRiskMeasure`, `isRiskMeasureOn_generalizedRiskMeasure`, `generalizedRiskMeasure_singleton_dirac`, `generalizedSpectralRisk_withDensity`, `not_isCoherentRiskOn_generalizedSpectralRisk_dirac` | `LawInvarianceAndSpectral` |
| Def. 2.4 & Eq. (2.6) (ll. 573–588) | `IsConcaveInProb`, `isConcaveInProb_sInf_expectation`, `isConcaveInProb_rvExpectedShortfall`, `isConcaveInProb_spectralRiskMeasure` | `ConcavityAndRobustness` |
| Eq. (2.7) Bernoulli mixtures (ll. 589–602) — Note 1 | `bernoulliMix`, `bernoulliMix_convexComb`, `bernoulliRisk`, `concaveOn_bernoulliRisk_Icc`, `cdf_bernoulliMix`, `quantile_bernoulliMix`, `erratum_bernoulliQuantile_at_half` | `ConcavityAndRobustness` |
| Eq. (2.8) Bernoulli VaR (ll. 603–613) — Note 2 | `rvValueAtRisk_bernoulliMix_id`, `erratum_bernoulliVaR_at_one_eighth`, `erratum_bernoulliVaR_at_seven_eighths`, `exists_sup_concaveOn_eq_indicator_Ico`, `not_exists_sup_isConcaveInProb_eq_rvValueAtRisk` | `ConcavityAndRobustness` |
| Eq. (2.9) Bernoulli AVaR (ll. 615–624) — Note 3 | `rvExpectedShortfall_bernoulliMix_id`, `concaveOn_rvExpectedShortfall_bernoulliMix_id`, `erratum_bernoulliAVaR_at_three_quarters` | `ConcavityAndRobustness` |
| Sec. 2.2 Contamination, expectation vs. VaR (ll. 628–634) | `contamMeasure`, `cdf_contamMeasure`, `integral_contamMeasure`, `not_robust_integral`, `rvValueAtRisk_contamMeasure_le`, `le_rvValueAtRisk_contamMeasure` | `ConcavityAndRobustness` |
| Eq. (2.10) & suprema/spectral non-robustness (ll. 636–650) | `contamMeasure_ineq_of_isConcaveInProb`, `iSup_contamMeasure_ineq_of_isConcaveInProb`, `spectralRiskMeasure_contamMeasure_ineq`, `not_robust_spectralRiskMeasure` | `ConcavityAndRobustness` |
| Non-robustness on nonatomic spaces (l. 651) | `exists_subset_measure_eq_of_isNonatomic`, `exists_partition_measure_eq_of_isNonatomic`, `nonRobust_of_coherent_isNonatomic` | `ConcavityAndRobustness` |
| Sec. 3.1 MDP setup & Remark 3.1 (ll. 660–678) | `MarkovPolicy`, `HistoryState`, `HistoryPolicy`, `cond_isProbabilityMeasure_of_pos`, `remark3_1_cond_distEquiv`, `remark3_1_lawInvariant` | `TimeConsistencyMDP` |
| Assumption 3.1, Eqs. (3.1)–(3.2) (ll. 693–723) | `MDPNoUniformlyBetter`, `mdpWitnessSet`, `mdpCondMeasure`, `mdpTailRiskWith`, `mdpTailRisk`, `mdpValueFunctionWith`, `mdpValueFunction` | `TimeConsistencyMDP` |
| **Proposition 3.1 (ll. 725–758)** & history extension (ll. 760–766) | `mdp_time_consistency_bounded`, `mdp_time_consistency_discrete`, `mdp_time_consistency`, `mdp_history_time_consistency_bounded`, `witnessMDP_time_consistency`, `witnessMDP_strict_ineq` | `TimeConsistencyMDP` |
| Sec. 3.2 SOC setup, DP recursion, Assumption 3.2 (ll. 772–809) | `socProductMeasure`, `SOCMarkovPolicy`, `SOCHistoryState`, `SOCHistoryPolicy`, `socRiskAverseDPValue`, `SOCNoUniformlyBetter`, `socWitnessSet`, `socCondMeasure` | `TimeConsistencySOC` |
| Eqs. (3.3)–(3.4) (ll. 811–826) | `socTailRisk`, `socTailRisk_bar_eq_zero`, `socValueFunction` | `TimeConsistencySOC` |
| **Proposition 3.2 (ll. 828–861)** & SOC history remark (l. 767) | `soc_time_consistency_bounded`, `soc_time_consistency`, `soc_history_time_consistency_bounded`, `socWitness_timeConsistent` | `TimeConsistencySOC` |
