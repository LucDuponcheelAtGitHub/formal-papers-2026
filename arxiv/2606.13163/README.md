# Formalization of `arXiv:2606.13163` — *A Class of Multiparameter Signless Stirling Numbers of the First Kind and their $q$-Analogues*

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete, `sorry`-free Lean 4 (`v4.36.0`, `module` system) formalization in Lean with standard
axioms (`propext`, `Classical.choice`, `Quot.sound`) of Sections 2.1–2.3 of Piperigou and
Vamvakari, covering all definitions, remarks, lined-cells urn models, chain-composite $q$-Bernoulli
probability spaces, joint probability mass functions, univariate specializations, and $q \to 1$
limits. Two statement discrepancies found during formalization are documented with compiled Lean
counterexamples and amended theorems in `## Formalization Notes`.

## Formalization Notes

Source: `GASCOM2026_7_PIPERVAMV.tex` (Violetta E. Piperigou and
Malvina G. Vamvakari, *A Class of Multiparameter Signless Stirling Numbers of the First Kind and
their $q$-Analogues*, `arXiv:2606.13163` / EPTCS 445, 2026, pp. 158–163,
`doi:10.4204/EPTCS.445.19`).

Each entry below records a statement discrepancy observed during formalization of the compiled source
text prior to `\end{document}`, together with a compiling Lean 4 counterexample satisfying all
standing assumptions of the paper and the amended theorem proved in Lean 4.

---

### 1. Noncentral Index Range and Trial Probability Shift (Section 2.2, Definition 3, Remark 4)

- **Source location**: `GASCOM2026_7_PIPERVAMV.tex`, Section 2.2, lines 199–204, Definition 3
  (lines 211–222), and Remark 4 (lines 223–232).
- **Note**:
  1. In lines 190–192, the noncentral lined-cells urn initially contains $m_j$ balls of color
     $c_{1:j}$ and $b_j$ balls of color $c_{2:j}$ in cell $j$ (with $0$ red balls before the first
     drawing, and $s$ red balls added after each trial as in Section 2.1). At the $i$-th drawing
     ($i = 1, \ldots, n - \sum_{\nu = 0}^{j - 1} x_\nu$), cell $j$ therefore holds $(i - 1) s$ red
     balls, giving trial probabilities
     $$p_{j, i} = \frac{\theta_j}{\theta_j + r_j + i - 1}, \qquad
       p'_{j, i} = \frac{r_j + i - 1}{\theta_j + r_j + i - 1}$$
     ($\theta_j = m_j / s$, $r_j = b_j / s$), whereas line 201 omits $- 1$ and writes
     $\theta_j / (\theta_j + r_j + i)$ and $(r_j + i) / (\theta_j + r_j + i)$.
  2. In Definition 3 (line 220) and Remark 4 (line 230), the combinations
     $\{m_{j, 1}, \ldots, m_{j, n - \sum_{\nu = 1}^j x_\nu}\}$ are taken from the
     $n - \sum_{\nu = 0}^{j - 1} x_\nu - 1$ positive integers
     $\{1, 2, \ldots, n - \sum_{\nu = 0}^{j - 1} x_\nu - 1\}$ rather than from the
     $n - \sum_{\nu = 0}^{j - 1} x_\nu$ nonnegative integers
     $\{0, 1, \ldots, n - \sum_{\nu = 0}^{j - 1} x_\nu - 1\}$ (compare Definition 6 and Remark 7
     in Section 2.3, which do sum over $\{0, 1, \ldots, n - \sum_{\nu = 0}^{j - 1} x_\nu - 1\}$).
     In the central case $r_j = 0$, every subset containing $0$ contributes $0$ to the product, so
     omitting $0$ leaves the sum unchanged; for $r_j > 0$, however, omitting $0$ drops the factor
     $r_j + 0 = r_j \ne 0$ and fails to match either Charalambides' univariate signless noncentral
     Stirling numbers of the first kind (cited in Remark 4) or the probability mass function of
     either the unshifted or shifted noncentral urn model.
  3. Additionally, Definition 3 (line 215) prints the first factor in stage $j$ as $(r_1 + m_{j, 1})$
     with index $r_1$ instead of $(r_j + m_{j, 1})$.
- **Concrete counterexamples** (`Papers/arxiv-2606.13163/MultiparameterStirling.lean`):
  - `Combinatorics.noncentralStirling_literal_def3_counterexample` takes $k = 1$, $n = 2$, $x_1 = 1$,
    $r_1 = 1$, $\theta_1 = 1$ (satisfying $k \ge 1$, $1 \le x_1 \le n$, $\theta_1 > 0$, $r_1 > 0$):
    summing over $1$-combinations of $\{1\}$ gives $2$, whereas Charalambides' univariate signless
    noncentral Stirling number $|s(2, 1; 1)|$ equals $3$, the urn probability with
    $p_{1, i} = \theta_1 / (\theta_1 + r_1 + i - 1)$ equals $3 / 6 = 1 / 2$, and the shifted
    probabilities $p_{1, i} = \theta_1 / (\theta_1 + r_1 + i)$ give $5 / 12$.
  - `Combinatorics.noncentralStirling_literal_stage_index_counterexample` takes $k = 2$, $n = 4$,
    $x = (1, 1)$, $r = (1, 2)$ (satisfying $k \ge 1$, $x_j \ge 1$, $\sum_j x_j \le n$, $r_j > 0$):
    substituting $r_0$ for $r_1$ in the first factor of stage $2$ gives $750$ (over $\{0, \ldots, N_j - 1\}$)
    and $192$ (over $\{1, \ldots, N_j - 1\}$), both disagreeing with
    `Combinatorics.multiparamNoncentralStirlingFirst 4 ![1, 1] ![1, 2] = 1300`.
- **Amended definitions and theorems** (`Papers/arxiv-2606.13163/MultiparameterStirling.lean`):
  - `Combinatorics.multiparamNoncentralStirlingFirst` defines the sum over
    $(n - \sum_{\nu \le j} x_\nu)$-combinations of $\{0, \ldots, n - \sum_{\nu < j} x_\nu - 1\}$
    with stagewise parameter $r_j$ throughout.
  - `Combinatorics.multiparamNoncentralStirlingFirst_fin_one` recovers Charalambides' univariate
    numbers `Combinatorics.noncentralStirlingFirst` when $k = 1$.
  - `Combinatorics.multiparamNoncentralStirlingFirst_zero_right` recovers
    `Combinatorics.multiparamStirlingFirst` when $r = 0$.
  - `ProbabilityTheory.chainTrialMeasure_noncentralUrnProb_pmf` proves the exact joint PMF for
    $p_{j, i} = \theta_j / (\theta_j + r_j + i)$ ($0$-indexed $i$), and
    `ProbabilityTheory.chainTrialMeasure_shiftedNoncentralUrnProb_pmf` proves the corresponding PMF
    with parameter `fun j ↦ r j + 1` for the shifted probabilities $\theta_j / (\theta_j + r_j + i + 1)$.

---

### 2. Base-Inversion Exponent in the Auxiliary Sign Identity (Section 2.3, Theorem 9)

- **Source location**: `GASCOM2026_7_PIPERVAMV.tex`, Section 2.3, Theorem 9, auxiliary identity
  (lines 373–377).
- **Note**:
  The main probability mass function formula of Theorem 9 (lines 362–369),
  $$P(X_1 = x_1, \ldots, X_k = x_k)
    = q^{\sum_{j=1}^k \binom{N_j}{2} + \sum_{j=1}^k N_j r_j}
      (1 - q)^F \, |s_{q^{-1}}(n, x_1, \ldots, x_k; r_1, \ldots, r_k)|,$$
  holds as stated (with $N_j = n - \sum_{\nu=0}^{j-1} x_\nu$ and
  $F = \sum_{j=1}^k (n - \sum_{\nu=1}^j x_\nu)$), where $|s_{q^{-1}}|$ is given by Definition 6 at
  base $q^{-1}$. However, the closing display (lines 374–376) writes
  $$|s_{q^{-1}}(n, x_1, \ldots, x_k; r_1, \ldots, r_k)|
    = (-1)^F q^{-F} s_{q^{-1}}(n, x_1, \ldots, x_k; r_1, \ldots, r_k).$$
  By Definition 6, $|s_{q^{-1}}(n, x; r)| = (q^{-1})^F \Sigma = q^{-F} \Sigma$, where
  $\Sigma = \sum \prod_{j=1}^k \prod_{m \in M_j} [r_j + m]_{q^{-1}}$. By Remark 8,
  $[-1]_{q^{-1}} = -q$, so $s_{q^{-1}}(n, x; r) = (-q)^F \Sigma = (-1)^F q^F \Sigma$. Hence the
  exact conversion factor is $(-1)^F q^{-2F}$, not $(-1)^F q^{-F}$.
- **Concrete counterexample** (`Papers/arxiv-2606.13163/MultiparameterQStirling.lean`):
  - `ProbabilityTheory.multiparamQStirlingFirst_inv_signed_exponent_counterexample` takes $k = 1$,
    $n = 2$, $x_1 = 1$, $r_1 = 1$, $q = 1 / 3$ (satisfying $k \ge 1$, $1 \le x_1 \le n$, $r_1 \ge 0$,
    $0 < q < 1$): here $F = 1$, $|s_3(2, 1; 1)| = 15$, $s_3(2, 1; 1) = -5 / 3$, and the true
    probability is $P(X_1 = 1) = 10 / 27$, whereas $(-1)^1 (1 / 3)^{-1} (-5 / 3) = 5 \ne 15$ and
    substituting $5$ into the PMF formula gives $10 / 81 \ne 10 / 27$.
- **Amended theorems** (`Papers/arxiv-2606.13163/MultiparameterQStirling.lean`):
  - `QAnalogue.multiparamQStirlingFirst_eq_signed`:
    $|s_q(n, x; r)| = (-1)^F q^{2 F} s_q(n, x; r)$ for $q > 0$ and $\sum_j x_j \le n$.
  - `QAnalogue.multiparamQStirlingFirst_inv_eq_signed`:
    $|s_{q^{-1}}(n, x; r)| = (-1)^F q^{-2 F} s_{q^{-1}}(n, x; r)$ for $q > 0$ and $\sum_j x_j \le n$.
  - `ProbabilityTheory.chainTrialMeasure_qChainProbSecond_pmf` (Theorem 9 in terms of
    $|s_{q^{-1}}|$) and `ProbabilityTheory.chainTrialMeasure_qChainProbSecond_pmf_signed`
    (Theorem 9 in terms of $s_{q^{-1}}$ with factor $(-1)^F q^{-2 F}$).

---

### Minor Typographical Notes

1. In `GASCOM2026_7_PIPERVAMV.tex`, line 143 prints the final failure index as
   $i_{1, n - \sum_{j=0}^{k-1} x_j} - 1$ instead of $i_{k, n - \sum_{j=0}^{k-1} x_j} - 1$ (already
   clarified by lines 146 and 150).
2. In `GASCOM2026_7_PIPERVAMV.tex`, line 197 prints $\sum_{\nu=0}^{j-1} x_j$ instead of
   $\sum_{\nu=0}^{j-1} x_\nu$ (already clarified by line 204).

## Source & Attribution

- **Title**: *A Class of Multiparameter Signless Stirling Numbers of the First Kind and their
  $q$-Analogues*
- **Authors**: Violetta E. Piperigou and Malvina G. Vamvakari
- **Copyright**: Copyright © 2026 V. E. Piperigou & M.G. Vamvakari (`\copyright~\copyrightholders`
  retained under the EPTCS Creative Commons license)
- **Source**: [`https://arxiv.org/abs/2606.13163`](https://arxiv.org/abs/2606.13163) (`arXiv:2606.13163v1`,
  staged from `GASCOM2026_7_PIPERVAMV.tex`; published in
  *EPTCS* **445**, 2026, pp. 158–163, `doi:10.4204/EPTCS.445.19`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`),
  [`https://creativecommons.org/licenses/by/4.0/`](https://creativecommons.org/licenses/by/4.0/)
  (legal code:
  [`https://creativecommons.org/licenses/by/4.0/legalcode`](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Disclaimer of Warranties**: Provided without warranties as set forth in Section 5 of the CC BY 4.0
  legal code
  ([`https://creativecommons.org/licenses/by/4.0/legalcode`](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Modifications / Adaptation Notice**: This Lean 4 formalization (`Papers/arxiv-2606.13163.lean`,
  submodules under `Papers/arxiv-2606.13163/`, and `README.md`) is an AI-generated
  adapted work translating the mathematical definitions, probability models, statements, and proofs
  of the source paper into Lean 4. No endorsement by or affiliation with the original authors or
  copyright holders is implied.

## Overview & Dependencies

- **Umbrella module**: `Papers.arxiv_2606_13163`
  ([`Papers/arxiv-2606.13163.lean`](Papers/arxiv_2606_13163/))
- **Namespace**: `Papers.arxiv_2606_13163` (with sub-namespaces `Combinatorics`,
  `ProbabilityTheory`, and `QAnalogue`)
- **Axiom status**: standard Lean axioms only (`propext`, `Classical.choice`, `Quot.sound`);
  zero `sorry`, zero extra axioms.
- **Reused foundations**:
  - `Mathlib`: `Nat.stirlingFirst`, `Polynomial.descPochhammer`, `Polynomial.ascPochhammer`,
    `MeasureTheory.Measure.pi`, `ProbabilityTheory.iIndepFun`, `ProbabilityTheory.HasLaw`,
    `unitInterval`, and real power calculus (`Real.rpow`).
  - `TauCeti.Probability.Distributions.PoissonBinomial.Basic`: `poissonBinomialMeasure`,
    `iIndepFun.hasLaw_sum_poissonBinomialMeasure`, and singleton mass expansions over
    `Finset.powersetCard`.
  - `PaperLib.RingTheory.HabiroRing.QAnalogue` & `PaperLib.Combinatorics.Enumerative.Stirling`:
    `QAnalogue.qInt`, `QAnalogue.signedQInt`, `QAnalogue.one_sub_mul_signedQInt`, and signed
    Stirling / Pochhammer identities.

## Module Inventory

| Module | Lines | Scope |
|:--- | ---: |:--- |
| [`Papers.arxiv_2606_13163`](Papers/arxiv_2606_13163/) | 74 | Top-level paper umbrella re-exporting all 4 submodules |
| [`ChainTrials.lean`](Papers/arxiv_2606_13163/ChainTrials.lean) | 967 | Stage-index budget arithmetic, `chainTrialMeasure`, `iIndepFun`, recursive `chainSuccessCount`, Poisson-binomial product PMF, failure-subset expansion, simplex normalization, abstract-space transfer |
| [`QNumbers.lean`](Papers/arxiv_2606_13163/QNumbers.lean) | 857 | Real $q$-numbers `qReal`, $q$-falling factorials `qDescFactorial`, Vieta symmetric expansions, univariate `noncentralStirlingFirst` and `noncentralQStirlingFirst`, $q \to 1$ convergence |
| [`MultiparameterStirling.lean`](Papers/arxiv_2606_13163/MultiparameterStirling.lean) | 1,168 | Sections 2.1–2.2: `multiparamStirlingFirst`, `multiparamNoncentralStirlingFirst`, `centralUrnProb`, `noncentralUrnProb`, exact joint PMFs, $k = 1$ specializations, Section 2.2 counterexamples & $k = 2$ witness |
| [`MultiparameterQStirling.lean`](Papers/arxiv_2606_13163/MultiparameterQStirling.lean) | 940 | Section 2.3: `multiparamQStirlingFirst`, `multiparamSignedQStirlingFirst`, `qChainProbFirst`, `qChainProbSecond`, exact joint PMFs, $k = 1$ & $q \to 1$ limits, $q^{-2F}$ base-inversion sign conversion, counterexample & $k = 2$ witness |

## Source-to-Lean Correspondence

| Source Location (`GASCOM2026_7_PIPERVAMV.tex`) | Paper Content | Lean Module & Key Declarations |
|:--- |:--- |:--- |
| Sec. 2.1 (lines 85–156) | Central lined-cells urn model, independence factorization (lines 134–138), joint PMF (lines 141–156) | `ChainTrials.lean`: `chainTrialMeasure`, `chainSuccessCount`, `chainTrialMeasure_real_iInter_stage_events`; `MultiparameterStirling.lean`: `centralUrnProb`, `centralUrnProb_ball_ratio`, `chainTrialMeasure_centralUrnProb_pmf_shifted`, `chainTrialMeasure_centralUrnProb_pmf`, `chainTrialMeasure_centralUrnProb_pmf_ascPochhammer`, `iIndepFun.measureReal_centralUrnProb_eq` |
| Sec. 2.1, Def. 1 (lines 157–174) | Multiparameter signless Stirling numbers of the first kind $\lvert s(n, x_1, \ldots, x_k) \rvert$ | `MultiparameterStirling.lean`: `Combinatorics.multiparamStirlingFirst`, `multiparamStirlingFirst_eq_prod_stirlingFirst`, `multiparamStirlingFirst_pos` |
| Sec. 2.1, Remark 2 (lines 177–185) | Univariate specialization $k = 1$ to unsigned Stirling numbers $\lvert s(n, x_1) \rvert$ | `MultiparameterStirling.lean`: `multiparamStirlingFirst_fin_one_eq_sum`, `multiparamStirlingFirst_fin_one` |
| Sec. 2.2 (lines 186–210) | Noncentral lined-cells urn model and joint PMF (with initial-trial index shift repaired) | `MultiparameterStirling.lean`: `noncentralUrnProb`, `noncentralUrnProb_ball_ratio`, `chainTrialMeasure_noncentralUrnProb_pmf`, `chainTrialMeasure_shiftedNoncentralUrnProb_pmf`, `iIndepFun.measureReal_noncentralUrnProb_eq`, `noncentralStirling_literal_def3_counterexample` |
| Sec. 2.2, Def. 3 (lines 211–222) | Multiparameter signless noncentral Stirling numbers $\lvert s(n, x_1, \ldots, x_k; r_1, \ldots, r_k) \rvert$ (repaired pool & stage parameter) | `MultiparameterStirling.lean`: `Combinatorics.multiparamNoncentralStirlingFirst`, `multiparamNoncentralStirlingFirst_eq_prod_noncentralStirlingFirst`, `multiparamNoncentralStirlingFirst_zero_right`, `noncentralStirling_literal_stage_index_counterexample` |
| Sec. 2.2, Remark 4 (lines 223–232) | Univariate specialization $k = 1$ to Charalambides' noncentral Stirling numbers | `QNumbers.lean`: `Combinatorics.noncentralStirlingFirst`; `MultiparameterStirling.lean`: `multiparamNoncentralStirlingFirst_fin_one_eq_sum`, `multiparamNoncentralStirlingFirst_fin_one` |
| Sec. 2.3, Eq. (1) (lines 250–278) | First chain-composite $q$-Bernoulli probabilities $p_{j,i} = 1 / [r_j + i]_q$ and event product | `QNumbers.lean`: `QAnalogue.qReal`; `MultiparameterQStirling.lean`: `qChainProbFirst`, `one_sub_coe_qChainProbFirst`, `chainTrialMeasure_qChainProbFirst_iInter_stage_events` |
| Sec. 2.3, Theorem 5 (lines 280–295) | Joint PMF of $(X_1, \ldots, X_k)$ under Eq. (1) | `MultiparameterQStirling.lean`: `chainTrialMeasure_qChainProbFirst_pmf`, `chainTrialMeasure_qChainProbFirst_pmf_sum`, `iIndepFun.measureReal_qChainProbFirst_eq`, `sum_multiparamQStirlingFirst_div_qDescFactorial_eq_one` |
| Sec. 2.3, Def. 6 (lines 297–312) | Multiparameter signless noncentral $q$-Stirling numbers $\lvert s_q(n, x_1, \ldots, x_k; r_1, \ldots, r_k) \rvert$ | `MultiparameterQStirling.lean`: `QAnalogue.multiparamQStirlingFirst`, `multiparamQStirlingFirst_eq_prod_noncentralQStirlingFirst`, `multiparamQStirlingFirst_one_left`, `tendsto_multiparamQStirlingFirst_one` |
| Sec. 2.3, Remark 7, Eq. (2) (lines 315–327) | Univariate specialization $k = 1$ to signless noncentral $q$-Stirling numbers $\lvert s_q(n, x_1; r_1) \rvert$ | `QNumbers.lean`: `QAnalogue.noncentralQStirlingFirst`; `MultiparameterQStirling.lean`: `multiparamQStirlingFirst_fin_one_eq_sum`, `multiparamQStirlingFirst_fin_one` |
| Sec. 2.3, Remark 8 (lines 329–345) | Signed multiparameter noncentral $q$-Stirling numbers $s_q(n, x_1, \ldots, x_k; r_1, \ldots, r_k)$ | `MultiparameterQStirling.lean`: `QAnalogue.multiparamSignedQStirlingFirst`, `multiparamQStirlingFirst_eq_signed`, `multiparamQStirlingFirst_inv_eq_signed` |
| Sec. 2.3, Eq. (3) (lines 352–359) | Second chain-composite $q$-Bernoulli probabilities $p_{j,i} = q^{r_j + i - 1}$ | `MultiparameterQStirling.lean`: `qChainProbSecond`, `coe_qChainProbSecond`, `one_sub_coe_qChainProbSecond` |
| Sec. 2.3, Theorem 9 (lines 348–379) | Joint PMF via $\lvert s_{q^{-1}} \rvert$ and repaired $q^{-2F}$ conversion to $s_{q^{-1}}$ | `MultiparameterQStirling.lean`: `chainTrialMeasure_qChainProbSecond_pmf`, `chainTrialMeasure_qChainProbSecond_pmf_signed`, `iIndepFun.measureReal_qChainProbSecond_eq`, `sum_qChainProbSecond_pmf_eq_one`, `multiparamQStirlingFirst_inv_signed_exponent_counterexample` |

## Verification Commands

```bash
lake build
lake exe runLinter --no-build
lake exe axioms --module 'Papers.arxiv_2606_13163'
```
