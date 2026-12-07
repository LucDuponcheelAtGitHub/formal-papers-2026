# Improvement of the Central Limit Theorem for Stationary $\rho$-Mixing Sequences (`arXiv:2609.04638v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Muneya Matsui, *"Can we further improve the central limit theorem for
stationary $\rho$-mixing sequences $?$"*, `arXiv:2609.04638v1` (`math.PR`, 2026).

## Formalization Notes

Under the standing notation $\log x = \log_2 x$ (`n4.tex:339`)
and $\log^{\vee 2} x = \log_2(x \vee 2)$ (`n4.tex:547`), Remarks 2.4(ii), 2.5(ii), 2.7(ii), and
2.8(i) in `arXiv:2609.04638v1` apply natural-logarithm integration formulas ($\int (x \ln x)^{-1}\,dx
= \ln\ln x$, $\ln(\exp y) = y$) when evaluating Bradley's `(1.5)` sum $\sum_{k=1}^n k^{-1}\tau(k)$
and $\log(\exp(\cdot))$ without converting base $2$ to base $e$ via $\ln 2$. All main limit
theorems (Theorems 1.1, 1.2, 2.2, Corollaries 1.3, 2.3, 2.6, and Lemmas 2.1, 3.1–3.3, A.1) are
unaffected. Each statement discrepancy below is accompanied by a compiling Lean 4 disproof and
sharp repaired characterization in `Papers/arxiv_2609_04638/BradleyThresholds.lean` (Remarks
2.4(ii) and 2.7(ii)) and `Papers/arxiv_2609_04638/BradleyExpThresholds.lean` (Remarks 2.5(ii) and
2.8(i)) under standard Lean axioms.

### 1. Remark 2.4(ii) (`n4.tex:556–561`)

- **Compiled statement**: For $\tau(k) = \alpha(\log^{\vee 2} k)^{-1}$ and $q(x) = x^2(\log^+ x)^\gamma$
  ($d, \alpha, \gamma > 0$), `n4.tex:557` states
  $$q\Bigl(n^{1/2}\exp\Bigl(-\frac{d}{2}\sum_{k=1}^n k^{-1}\tau(k)\Bigr)\Bigr) \le q\bigl(n^{1/2}(\log n)^{-d\alpha/2}\bigr),$$
  and `n4.tex:561` concludes that Bradley's `(1.5)` expression is $o(n)$ when $\gamma / \alpha < d$.
- **Note**: With $\log = \log_2$, $\sum_{k=1}^n k^{-1}(\log_2^{\vee 2} k)^{-1} =
  (\ln 2)\ln(\log_2 n) + O(1)$. Because $\ln 2 < 1$, the exponent $-(\ln 2) d\alpha/2$ is strictly
  larger than $-d\alpha/2$, so the inequality at `n4.tex:557` strictly reverses for all sufficiently
  large $n$ (`erratum_remark_2_5_ineq_false`), and the `(1.5)` expression is $o(n)$ if and only if
  $\gamma < (\ln 2) d\alpha$ (`remark_2_5_threshold_o_n_iff`; disproved at $d = \alpha = 1$,
  $\gamma = 4/5$ in `erratum_remark_2_5_threshold_false`).

### 2. Remark 2.5(ii) (`n4.tex:586–600`)

- **Compiled statement**: Along $\beta + \gamma = 1$ ($\beta, \gamma \in (0, 1)$) with
  $\tau(k) = \alpha(\log^{\vee 2} k)^{-\beta}$ and $q(x) = x^2\exp((\log^+ x)^\gamma)$,
  `n4.tex:587–588` state
  $$q\Bigl(n^{1/2}\exp\Bigl(-\frac{d}{2}\sum_{k=1}^n k^{-1}\tau(k)\Bigr)\Bigr) \le q\Bigl(n^{1/2}\exp\Bigl(-\frac{\alpha d}{2(1-\beta)}(\log n)^{1-\beta}\Bigr)\Bigr) = n\exp\Bigl(-\frac{\alpha d}{\gamma}(\log n)^\gamma + 2^{-\gamma}(\log n)^\gamma\Bigl\{1 - \frac{\alpha d}{\gamma}(\log n)^{\gamma-1}\Bigr\}^\gamma\Bigr),$$
  concluding the $o(n)$ condition $\alpha d > \gamma 2^{-\gamma}$ (and $\alpha d \ge \gamma 2^{-\gamma}$
  for $\gamma > 1/2$) at `n4.tex:590–592, 599–600`.
- **Discrepancies**:
  1. Under $\log = \log_2$, $\sum_{k=1}^n k^{-1}(\log_2^{\vee 2} k)^{-\beta} = \frac{\ln 2}{1-\beta}
     (\log_2 n)^{1-\beta} + O(1)$ with $\ln 2 < 1$, so the `≤` inequality at `n4.tex:587` strictly
     reverses for all sufficiently large $n$ (`erratum_remark_2_6_ineq_false`).
  2. Since $\log_2(\exp y) = y / \ln 2$, the term inside $\{\cdots\}^\gamma$ at `n4.tex:588` omits
     $(\ln 2)^{-1} > 1$, making the claimed equality strictly `<` (`erratum_remark_2_6_eq_false` at
     $n = 2^{16}$, $\alpha = d = 1$, $\beta = \gamma = 1/2$).
  3. Combining both factors (note $(\ln 2)$ cancels inside $\{\cdots\}^\gamma$ only), Bradley's
     `(1.5)` expression is $o(n)$ if and only if $(\ln 2)\alpha d > \gamma 2^{-\gamma}$, or
     $\gamma > 1/2$ and $(\ln 2)\alpha d = \gamma 2^{-\gamma}$ (`remark_2_6_threshold_o_n_iff`;
     disproved for the unscaled threshold at $d = 1$, $\beta = \gamma = 1/2$,
     $\alpha = \frac{3}{5}2^{-1/2}$ in `erratum_remark_2_6_threshold_false`).

### 3. Remark 2.7(ii) (`n4.tex:751–755`)

- **Compiled statement**: For $\tau(k) = \alpha(\log^{\vee 2} k)^{-1}(\log^{\vee 2}\log^+ k)^{-1}$
  and $q(x) = x^2(\log^{\vee 2}\log^+ x)^\gamma$, `n4.tex:753–754` invokes the same threshold
  $\gamma / \alpha < d$ as Remark 2.4(ii).
- **Note**: Under $\log = \log_2$, $\sum_{k=1}^n k^{-1}(\log_2^{\vee 2} k)^{-1}
  (\log_2^{\vee 2}\log_2^+ k)^{-1} = (\ln 2)^2 \ln(\log_2\log_2 n) + O(1)$, so Bradley's `(1.5)`
  expression is $o(n)$ if and only if $\gamma < (\ln 2)^2 d\alpha$ (`remark_2_7_threshold_o_n_iff`;
  disproved at $d = \alpha = 1$, $\gamma = 3/5$ in `erratum_remark_2_7_threshold_false`).

### 4. Remark 2.8(i) (`n4.tex:773–780`)

- **Compiled statement**: Along $\beta + \gamma = 1$ ($\gamma \in (0, 1)$) with
  $\tau(k) = \alpha(\log^{\vee 2} k)^{-1}(\log^{\vee 2}\log^+ k)^{-\beta}$ and
  $q(x) = x^2\exp((\log^+\log^+ x)^\gamma)$, `n4.tex:775, 779` state that Bradley's
  counterexample criterion holds in $\{\alpha > \gamma / d\} \cap \{\gamma \in (0, 1)\}$.
- **Note**: Under $\log = \log_2$, $\sum_{k=1}^n k^{-1}(\log_2^{\vee 2} k)^{-1}
  (\log_2^{\vee 2}\log_2^+ k)^{-\beta} = \frac{(\ln 2)^2}{\gamma}(\log_2\log_2 n)^\gamma + O(1)$,
  so Bradley's `(1.5)` expression is $o(n)$ if and only if $\alpha > \gamma / ((\ln 2)^2 d)$
  (`remark_2_8_threshold_o_n_iff`; disproved at $d = 1$, $\beta = \gamma = 1/2$, $\alpha = 2/3$ in
  `erratum_remark_2_8_threshold_false`). Note that rescaling Bradley's constant $d$ in Figure 1 to
  $(\ln 2) d$ (Remarks 2.4–2.5) or $(\ln 2)^2 d$ (Remarks 2.7–2.8) preserves the qualitative
  trichotomy while matching base-$2$ logarithms throughout.

## Source & Attribution

- **Title**: *Can we further improve the central limit theorem for stationary $\rho$-mixing sequences $?$*
- **Author(s)**: Muneya Matsui
- **Copyright**: Copyright © 2026 Muneya Matsui (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.04638 (`arXiv:2609.04638v1`); arXiv `math.PR` (2026-09-04)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Scope

All declarations in `Papers/arxiv_2609_04638/` are formalized on canonical `Mathlib`, `TauCeti`, and
`PaperLib.Statistics.TimeSeries` carriers (`ProbabilityTheory.processRhoMixing`,
`ProbabilityTheory.partialSum`, `ProbabilityTheory.partialSumStd`,
`MeasureTheory.TendstoInDistribution`) inside `namespace Papers.arxiv_2609_04638`, and every
theorem is proved unconditionally under the standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`). Statement discrepancies in Remarks 2.4(ii), 2.5(ii), 2.7(ii), and 2.8(i) under the
paper's base-$2$ logarithm convention are documented with verified disproofs and adjusted
formulations in `## Formalization Notes`.

## Module Map

- `Papers/arxiv_2609_04638.lean`: Top-level umbrella importing all seventeen formalization modules.
- `Papers/arxiv_2609_04638/Defs.lean`: Base-$2$ logarithmic notation (`log2`, `log2Pos`,
  `log2Vee2`, `intPart`), standing assumption `(1.1)` (`IbragimovCondition`), auxiliary slowly
  varying functions (`overlineH`, `underlineH`, `overlineEll`, `underlineEll`, `hDelta`, `hD`),
  truncated dyadic indices (`twoDagger`, `twoStar`, `twoDDagger`), and Peligrad's backward dyadic
  variance inequality (`peligrad_backward_dyadic_ineq`).
- `Papers/arxiv_2609_04638/PeligradBounds.lean`: Peligrad's dyadic exponential variance upper and
  lower bounds (`peligrad_lemma1`, Lemma 2.1 of `arXiv:2609.04638v1`).
- `Papers/arxiv_2609_04638/VarianceBounds.lean`: Refined iterative variance upper and lower bounds
  (`lemm_upper_bound`, Lemma 3.1; `lem_lower_bound`, Lemma 3.2).
- `Papers/arxiv_2609_04638/MomentBounds.lean`: Elementary power inequality (`aux_lem_ineq`,
  Lemma A.1) and one-step dyadic $L^p$ partial-sum moment bound (`pth_moment_two_mul_step`,
  equation `(3.16)`).
- `Papers/arxiv_2609_04638/FourthMomentCorollary.lean`: Dyadic iteration of $L^p$ partial-sum
  moments for $p \in (2, 4]$ (`lem_inq_4th_moment`, Lemma 3.3) and its $2 + \delta$ specialization
  (`rem_for_lem_inq_4th_moment`, Remark 3.4).
- `Papers/arxiv_2609_04638/TruncationVariance.lean`: Tail-truncated processes (`truncProcLeft`,
  `truncProcRight`), stationarity and mixing preservation, variance control, and tail-weighted
  integral convergence (`tendsto_tail_weighted_integral_zero`).
- `Papers/arxiv_2609_04638/TruncationUpperBound.lean`: Uniform dyadic variance upper bound across
  truncated tail processes (`uniform_upper_bound_of_rho_le`).
- `Papers/arxiv_2609_04638/TruncationMoments.lean`: Uniform $L^{2 + \delta'}$ partial-sum moment
  bound for left-truncated processes (`uniform_truncLeft_rpow_moment`) and uniform square
  integrability of normalized partial sums (`uniformIntegrable_sq_of_trunc_split`).
- `Papers/arxiv_2609_04638/SummableRhoCLT.lean`: Direct deduction of the summable dyadic-mixing
  central limit theorem (`tendstoInDistribution_of_summable_dyadic_rho`).
- `Papers/arxiv_2609_04638/LogBounds.lean`: Logarithmic algebra, test function $q_0$ (`qZero`)
  growth and slow-variation bounds, Abel/Cesàro summation lemmas, and sharp sum-to-integral
  estimates (`sum_Icc_inv_le_log`, `sum_Icc_rpow_neg_le`, `sum_Icc_inv_mul_log2_inv_le_sharp`,
  `sum_Icc_inv_mul_log2_rpow_neg_le_sharp`).
- `Papers/arxiv_2609_04638/RemarkRegions.lean`: Figure 1
  parameter-region partitions (`fig1ACltHolds`, `fig1AUnknown`, `fig1ACltFails`,
  `fig1BCltHolds`, `fig1BUnknown`, `fig1BCltFails`), Bradley test weights (`bradleyWeightLog`,
  `bradleyWeightExp`, `bradleyWeightIterLog`, `bradleyWeightIterExp`), and an explicit stationary
  $\rho$-mixing Rademacher witness (`exists_rademacher_ibragimov_witness`).
- `Papers/arxiv_2609_04638/BradleyThresholds.lean`: Bradley `(1.5)` sum definitions
  (`bradleySumArg`, `tauLog`, `tauExp`, `tauIterLog`, `tauIterExp`) and sharp $o(n)$ threshold
  characterizations and formalization note disproofs for Remarks 2.4(ii) and 2.7(ii)
  (`remark_2_5_threshold_o_n_iff`, `remark_2_7_threshold_o_n_iff`,
  `erratum_remark_2_5_ineq_false`, `erratum_remark_2_5_threshold_false`,
  `erratum_remark_2_7_threshold_false`).
- `Papers/arxiv_2609_04638/BradleyExpThresholds.lean`: Sharp Bradley `(1.5)` $o(n)$ threshold
  characterizations and verified disproofs for Remarks 2.5(ii) and 2.8(i) under $\log = \log_2$
  (`remark_2_6_threshold_o_n_iff`, `remark_2_8_threshold_o_n_iff`,
  `erratum_remark_2_6_ineq_false`, `erratum_remark_2_6_eq_false`,
  `erratum_remark_2_6_threshold_false`, `erratum_remark_2_8_threshold_false`).
- `Papers/arxiv_2609_04638/MainCLT.lean`: Truncation threshold `truncArg`, polynomial lower growth
  bounds, and the main central limit theorem (`thm_main1`, Theorem 2.2).
- `Papers/arxiv_2609_04638/ClassicalCLTs.lean`: Deduction of Peligrad's 1987 general CLT
  (`peligrad_1987_clt_thm`, Theorem 1.2) from `thm_main1`, Ibragimov's variance slow-variation
  theorem (`thm_Ibragimov_slowlyVarying`, Theorem 1.1 part 1), and Ibragimov's CLT
  (`thm_Ibragimov`, Theorem 1.1 part 2).
- `Papers/arxiv_2609_04638/LogMixingCorollaries.lean`: Peligrad's logarithmic and
  stretched-exponential corollaries (`peligrad_1987_clt_cor12`, Corollary 1.3), Matsui's sharp
  improvements (`cor_clt_log_mixing`, Corollary 2.3), the stretched-exponential borderline
  specialization (`cor_clt_log_mixing_borderline`, Remark 2.5(ii)), and non-vacuity checks on
  `exists_rademacher_ibragimov_witness`.
- `Papers/arxiv_2609_04638/IteratedLogCorollaries.lean`: Iterated-logarithmic central limit
  theorems (`cor_clt_new_log_mixing`, Corollary 2.6 for all $\alpha > 0$ and $\beta < 1$
  including $\beta \le 0$), the iterated borderline specialization
  (`cor_clt_new_log_mixing_borderline`, Remark 2.8(i)), and joint intended-domain non-vacuity
  instantiations of `thm_main1`, `peligrad_1987_clt_thm`, `thm_Ibragimov`, and
  `cor_clt_new_log_mixing`.
