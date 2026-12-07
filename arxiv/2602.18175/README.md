# Strong Law of Large Numbers for $\varphi$-Sub-Gaussian Random Variables under Sub-Linear Expectations

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 (with standard axioms `propext`, `Classical.choice`, `Quot.sound`) of all
compiled definitions, lemmas, theorems, inline claims, and examples in `arXiv:2602.18175v1`.

## Formalization Notes

### Source Notes and Discrepancies (`arXiv:2602.18175v1`)

All main theorems and lemmas of Nyanga Honda Masasila and István Fazekas, *Strong law of large
numbers for $\varphi$-sub-Gaussian random variables under sub-linear expectation spaces*
(`arXiv:2602.18175v1`, `openwork.tex`) — including Lemma 3.3, Theorem 4.1, Theorem 5.1, and the
strong law conclusion in Example 5.2 — hold as stated. Below we record three
minor typographical discrepancies in prose definitions and intermediate displays of
`arXiv:2602.18175v1`, together with Lean counterexamples on the paper's Gaussian credal spaces and
the corresponding amended statements.

---

### 1. Sign slip in the prose definition of mean uncertainty (`arXiv:2602.18175v1`, Section 2, `openwork.tex:228–231`)

* **Source location**: `openwork.tex`, lines 228–231
  (`arXiv:2602.18175v1`, Section 2).
* **Printed text**: After defining the submean $\mathcal{E}(X) = -\hat{\mathbb{E}}(-X)$, lines
  230–231 write: *"If $\mathcal{E}(X) \ne -\hat{\mathbb{E}}(X)$, then $X$ is said to have mean
  uncertainty."*
* **Explanation**: Lines 228–229 define the supermean $\hat{\mathbb{E}}(X)$ and the submean
  $\mathcal{E}(X) = -\hat{\mathbb{E}}(-X)$ and record $\mathcal{E}(X) \le \hat{\mathbb{E}}(X)$. In
  sub-linear expectation theory (see Peng 2019, cited at `openwork.tex:168, 173`), a random variable
  $X$ has mean uncertainty when its submean and supermean differ:
  $\mathcal{E}(X) \ne \hat{\mathbb{E}}(X)$, equivalently $\hat{\mathbb{E}}(-X) \ne -\hat{\mathbb{E}}(X)$.
  The printed formula $\mathcal{E}(X) \ne -\hat{\mathbb{E}}(X)$ combines $\mathcal{E}(X)$ with an
  extra minus sign on the right-hand side:
  1. For the deterministic constant observable $X \equiv 1$ on any sub-linear expectation space
     satisfying Definition 2.3, constant preservation gives
     $\mathcal{E}(1) = 1 = \hat{\mathbb{E}}(1)$ (no ambiguity), yet
     $\mathcal{E}(1) = 1 \ne -1 = -\hat{\mathbb{E}}(1)$.
  2. Conversely, on the Gaussian credal space of Example 5.2 over
     $(\mathbb{R}, \mathcal{B}(\mathbb{R}))$ with $M = [-1, 1]$ and $\sigma = 1$, the canonical
     observable $\xi(\omega) = \omega$ has $\mathcal{E}(\xi) = -1 < 1 = \hat{\mathbb{E}}(\xi)$
     (strict mean ambiguity across $[-1, 1]$), yet
     $\mathcal{E}(\xi) = -1 = -\hat{\mathbb{E}}(\xi)$, so the printed inequality fails.
* **Lean counterexamples**:
  * `Papers.arxiv_2602_18175.not_hasMeanUncertainty_const` and
    `Papers.arxiv_2602_18175.printed_meanUncertainty_cond_const_ne_zero`
    (`Papers/arxiv_2602_18175/PhiSubGaussian.lean`)
  * `Papers.arxiv_2602_18175.gaussianUpperExp_id_strict_gap_and_eq_neg`
    (`Papers/arxiv_2602_18175/GaussianModel.lean`)
* **Formalized statement**: `Papers.arxiv_2602_18175.HasMeanUncertainty`
  (`extendedLowerExpectation Eh X ≠ Eh X`, shown equivalent to
  `extendedLowerExpectation Eh X < Eh X` on real observables in
  `Papers.arxiv_2602_18175.hasMeanUncertainty_iff_lt_of_real`).

---

### 2. Subscript slip in intermediate display (3.8) of the proof of Lemma 3.3 (`arXiv:2602.18175v1`, Section 3, `openwork.tex:362–364`)

* **Source location**: `openwork.tex`, lines 362–364
  (`arXiv:2602.18175v1`, Section 3, proof of Lemma 3.3 `\label{mainLemma}`, display (3.8)).
* **Printed text**: After proving $\hat{\mathbb{V}}(\xi - \underline{m} < \varepsilon) \le e^{-(\lambda\varepsilon - \varphi(a\lambda))}$
  for $\varepsilon < 0$ and $\lambda < 0$ at lines 355–360 (display (3.7)), line 363 (display (3.8))
  writes the optimized bound as
  $$\hat{\mathbb{V}}(\xi - \overline{m} < \varepsilon) \le e^{-\varphi^*(\varepsilon / a)}, \quad \text{for } \varepsilon < 0.$$
* **Explanation**: Line 363 substitutes $\overline{m}$ for $\underline{m}$ (whereas both line 356
  immediately above and the two-sided conclusion of Lemma 3.3 at line 329 write $\underline{m}$).
  With $\overline{m}$ in place of $\underline{m}$, the inequality at line 363 does not hold when
  $\underline{m} < \overline{m}$: on the Gaussian credal space of Example 5.2 with $M = [0, 10]$,
  $\sigma = 1$, $a = 1$, and $\varphi = \varphi_2$, the coordinate observable $\xi(\omega) = \omega$
  satisfies both (3.2) and (3.3) with $\underline{m} = 0$
  and $\overline{m} = 10$, yet at $\varepsilon = -5 < 0$ one has
  $\hat{\mathbb{V}}(\xi - \overline{m} < -5) = \hat{\mathbb{V}}(\xi < 5) \ge P_0(\xi < 5) \ge \frac{1}{2} > e^{-25/2} = e^{-\varphi_2^*(-5/1)}$.
* **Lean counterexamples**:
  * `Papers.arxiv_2602_18175.gaussianUpperProb_sub_sSup_lt_gt_exp`
    (`Papers/arxiv_2602_18175/GaussianModel.lean`), paired with
    `Papers.arxiv_2602_18175.isPhiSubGaussianParam_gaussianUpperExp_id`
    (`Papers/arxiv_2602_18175/StrongLaw.lean`) verifying all hypotheses of Lemma 3.3 on the same
    Gaussian credal model.
  * `Papers.arxiv_2602_18175.lemma3_3_eq3_8_counterexample`
    (`Papers/arxiv_2602_18175/StrongLaw.lean`), bundling all hypotheses of Lemma 3.3 together with
    the violation of display (3.8).
* **Formalized statement**: `Papers.arxiv_2602_18175.IsPhiSubGaussianParam.upperProb_sub_lt_neg_le`
  and `Papers.arxiv_2602_18175.IsPhiSubGaussianParam.upperProb_sub_lt_le`
  (`Papers/arxiv_2602_18175/PhiSubGaussian.lean`), replacing $\overline{m}$ by $\underline{m}$ so
  that Lemma 3.3
  (`Papers.arxiv_2602_18175.IsPhiSubGaussianParam.upperProb_union_tail_le_of_isQuadraticNFunction`)
  follows as stated.

---

### 3. Omitted parentheses in the shifted Gaussian MGF displays of Example 5.2 (`arXiv:2602.18175v1`, Section 5, `openwork.tex:575–585`)

* **Source location**: `openwork.tex`, lines 575–585
  (`arXiv:2602.18175v1`, Section 5, Example 5.2 `\label{SLLNex}`).
* **Printed text**: Lines 576, 578, and 583 write
  $$\mathbb{E}_m e^{\lambda \xi - \overline{m}} = e^{\frac{\lambda^2 \sigma^2}{2} + \lambda(m - \overline{m})}, \qquad \hat{\mathbb{E}} e^{\lambda \xi - \overline{m}} = e^{\frac{\lambda^2 \sigma^2}{2}} \quad (\lambda > 0), \qquad \hat{\mathbb{E}} e^{\lambda X - \underline{m}} = e^{\frac{\lambda^2 \sigma^2}{2}} \quad (\lambda < 0).$$
* **Explanation**: Condition `\eqref{upGa}` (`openwork.tex:497`), which Example 5.2 is verifying at
  lines 579 and 584, has parenthesized exponents $e^{\lambda(\xi - \overline{m})}$ and
  $e^{\lambda(\xi - \underline{m})}$. Without parentheses around $\xi - \overline{m}$ and
  $\xi - \underline{m}$ (and writing $\xi$ consistently in place of $X$ at line 583), the literal
  left-hand side equals $e^{\frac{\lambda^2 \sigma^2}{2} + \lambda m - \overline{m}}$ rather than
  $e^{\frac{\lambda^2 \sigma^2}{2} + \lambda(m - \overline{m})}$. For instance, on Example 5.2 with
  $M = [1, 2]$, $\sigma = 1$, $m = 2 \in M$ ($\overline{m} = 2$, $\underline{m} = 1$), and
  $\lambda = 2 > 0$, one has $\mathbb{E}_2[e^{2\xi - 2}] = e^4 \ne e^2$ and
  $\hat{\mathbb{E}}[e^{2\xi - 2}] = e^4 \ne e^2$, while at $\lambda = -2 < 0$ one has
  $\hat{\mathbb{E}}[e^{-2\xi - 1}] = e^{-1} \ne e^2$.
* **Lean counterexamples**:
  * `Papers.arxiv_2602_18175.gaussianMeasure_unparenthesized_mgf_ne`
  * `Papers.arxiv_2602_18175.gaussianUpperExp_unparenthesized_mgf_ne`
  * `Papers.arxiv_2602_18175.gaussianUpperExp_unparenthesized_mgf_neg_ne`
  (`Papers/arxiv_2602_18175/GaussianModel.lean`).
* **Amended statements**:
  * `Papers.arxiv_2602_18175.extendedIntegral_exp_mul_sub_gaussianMeasure`
  * `Papers.arxiv_2602_18175.gaussianUpperExp_exp_mul_sub_sSup`
  * `Papers.arxiv_2602_18175.gaussianUpperExp_exp_mul_sub_sInf`
  (`Papers/arxiv_2602_18175/GaussianModel.lean`), restoring the parenthesized exponents
  $\lambda(\xi - \overline{m})$ and $\lambda(\xi - \underline{m})$ matching `\eqref{upGa}`.

## Source & Attribution

* **Title**: *Strong law of large numbers for $\varphi$-sub-Gaussian random variables under sub-linear expectation spaces*
* **Authors**: Nyanga Honda Masasila (Doctoral School of Informatics, University of Debrecen, Hungary) and István Fazekas (Faculty of Informatics, University of Debrecen, Hungary)
* **Copyright**: Copyright © 2026 Nyanga Honda Masasila and István Fazekas (retained under CC BY 4.0)
* **Source**: https://arxiv.org/abs/2602.18175 — formalized version `arXiv:2602.18175v1` (submitted 2026-02-20;openwork.tex`)
* **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`) — https://creativecommons.org/licenses/by/4.0/ (legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
* **Disclaimer of Warranties**: The original preprint is provided by its authors without warranties of any kind, as set forth in Section 5 of CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/legalcode).
* **Modifications / Adaptation Notice**: The Lean 4 modules (`Papers/arxiv_2602_18175.lean` and `Papers/arxiv_2602_18175/*.lean`) and companion documentation (`README.md`) are an AI-generated formalization adapted from the source preprint, translating its mathematical definitions, statements, proofs, and examples into Lean 4. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

Every compiled section (Sections 1–5) of `arXiv:2602.18175v1` is formalized and proved in Lean with
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s, zero external
pillar axioms, and zero omitted sections:

1. **Choquet–Huber–Peng capacities and extended sub-linear expectations (Section 2)**:
   axiomatic sub-additive probabilities (`ProbabilityTheory.IsSubadditiveProb`), $\sigma$-sub-additivity
   (`Papers.arxiv_2602_18175.subadditiveProb_ofReal_iUnion_le_tsum`,
   `Papers.arxiv_2602_18175.subadditiveProb_iUnion_le_tsum`), quasi-sure events
   (`ProbabilityTheory.IsQuasiSure`), conjugate lower capacities
   (`ProbabilityTheory.conjLowerCapacity`), credal supremum capacities over families of probability
   measures (`Papers.arxiv_2602_18175.credalUpperProb_isSubadditiveProb`,
   `Papers.arxiv_2602_18175.credalConjLowerCapacity_eq_lowerProb`), extended sub-linear
   expectations on `Ω → EReal` (`ProbabilityTheory.IsExtendedSublinearExpectation`), induced
   capacities (`Papers.arxiv_2602_18175.inducedUpperProb_isSubadditiveProb`), extended
   Markov/Chebyshev and Borel–Cantelli lemmas
   (`Papers.arxiv_2602_18175.sublinearChebyshev_upperProb_ge_le_div`,
   `Papers.arxiv_2602_18175.subadditiveBorelCantelli_limsup_eq_zero`), credal supremum extended
   expectations (`Papers.arxiv_2602_18175.credalExtendedExpectation_isSublinear`,
   `Papers.arxiv_2602_18175.credalExtendedExpectation_indicator_one`), quasi-sure invariance of
   extended expectations (`Papers.arxiv_2602_18175.congr_nonneg_of_isQuasiSure`,
   `Papers.arxiv_2602_18175.credalExtendedUpperExpectation_congr_of_isQuasiSure`), and conjugate
   submeans (`ProbabilityTheory.extendedLowerExpectation`,
   `Papers.arxiv_2602_18175.submean_le_supermean_of_real`) and mean uncertainty
   (`Papers.arxiv_2602_18175.HasMeanUncertainty`).
2. **Orlicz quadratic $N$-functions and two-sided $\varphi$-sub-Gaussian observables (Section 3)**:
   necessity of zero mean for classical sub-Gaussian random variables
   (`Papers.arxiv_2602_18175.integral_eq_zero_of_classical_subGaussian`), Orlicz $N$-functions
   (`IsNFunction`), Buldygin–Kozachenko–Zajkowski quadratic $N$-functions (`IsQuadraticNFunction`),
   closure under Legendre–Fenchel conjugation (`realConvexConjugate`,
   `Papers.arxiv_2602_18175.quadraticNFunction_convexConjugate`), Zajkowski's standardized
   power-quadratic family $\varphi_p$ (`quadPowerNFunction`,
   `Papers.arxiv_2602_18175.quadPowerNFunction_isQuadratic`,
   `Papers.arxiv_2602_18175.quadPowerNFunction_two_eq`) and Hölder–Legendre duality
   $\varphi_p^* = \varphi_q$ (`Papers.arxiv_2602_18175.quadPowerNFunction_convexConjugate`),
   two-sided $\varphi$-sub-Gaussian random variables under sub-linear expectations
   (`Papers.arxiv_2602_18175.IsPhiSubGaussianParam`,
   `Papers.arxiv_2602_18175.IsPhiSubGaussianWith`,
   `Papers.arxiv_2602_18175.IsPhiSubGaussian`), Chernoff–Fenchel tail inequality Lemma 3.3
   (`Papers.arxiv_2602_18175.IsPhiSubGaussianParam.upperProb_union_tail_le_of_isQuadraticNFunction`),
   and the infimal scale functional $\tau_\varphi(\xi)$ (`Papers.arxiv_2602_18175.subGaussianTau`)
   together with infimum attainment and optimal tail bounds.
3. **General $\varphi_p$-sub-Gaussian cluster-point theorem (Section 4)**:
   stretched-exponential Gamma improper integral and series convergence
   (`Papers.arxiv_2602_18175.stretchedExp_integral_Ioi_eq_gamma`,
   `Papers.arxiv_2602_18175.stretchedExp_summable_nat`,
   `Papers.arxiv_2602_18175.stretchedExp_tsum_le_gamma`) and Theorem 4.1
   (`Papers.arxiv_2602_18175.phiSubGaussian_limit_bounds`, proving both upper-capacity zero and
   conjugate lower-capacity one bounds in `EReal` as well as pathwise boundedness and real
   `liminf`/`limsup` bounds under $\tau_{\varphi_p}(Z_n) \le c\,n^{-\alpha}$).
4. **Strong law of large numbers and infinite-product Gaussian credal model (Section 5)**:
   Chen–Wu–Li multiplicative independence (`Papers.arxiv_2602_18175.IsChenIndepSeq`), exponential
   sub-multiplicativity (`Papers.arxiv_2602_18175.IsExpSubmultiplicativeSeq`), Theorem 5.1
   (`Papers.arxiv_2602_18175.strong_law_subGaussian_upper`,
   `Papers.arxiv_2602_18175.strong_law_subGaussian_of_mgf`,
   `Papers.arxiv_2602_18175.strong_law_subGaussian_lower`,
   `Papers.arxiv_2602_18175.strong_law_subGaussian_lower_of_expectation_eq`), and the complete
   Example 5.2 construction on both $\Omega = \mathbb{R}$ and the countable product space
   $\Omega^{(\infty)} = \mathbb{N} \to \mathbb{R}$ equipped with `Measure.infinitePi` of normal
   laws $\mathcal{N}(m, \sigma^2)$ ($m \in M$), establishing exact submean $\inf M$, supermean
   $\sup M$, parameter optimality, Huber negative dependence, exact empirical scale
   $\tau_{\varphi_2}(S_n / n) = \sigma n^{-1/2}$, and the strong law of large numbers
   (`Papers.arxiv_2602_18175.gaussianProduct_strong_law_upper` and
   `Papers.arxiv_2602_18175.gaussianProduct_strong_law_lower`).

Three minor typographical discrepancies in prose/intermediate displays of `arXiv:2602.18175v1` are
documented in [Formalization Notes](#formalization-notes).

## Module Layout

| Module | Contents |
|:--- |:--- |
| `Papers/arxiv_2602_18175.lean` | Paper umbrella re-exporting all formalization modules |
| `PaperLib/Probability/SublinearExpectation/Extended.lean` | Reusable axiomatic sub-additive probabilities, First Borel–Cantelli, extended sub-linear expectations on `EReal`, Markov/Chernoff tail bounds, and credal extended integrals |
| `PaperLib/Analysis/QuadraticNFunction/Basic.lean` | Reusable scalar Legendre–Fenchel conjugates, Orlicz and quadratic $N$-functions, Zajkowski's $\varphi_p$ family ($\varphi_p^* = \varphi_q$), and stretched-exponential Gamma integrals and series |
| `Papers/arxiv_2602_18175/CapacitiesAndNFunctions.lean` | Paper-namespace 1-to-1 recalls of compiled Section 2–4 results on capacities, extended sub-linear expectations, quadratic $N$-functions, and Gamma tail integrals |
| `Papers/arxiv_2602_18175/PhiSubGaussian.lean` | Section 2 quasi-sure invariance and mean uncertainty; Section 3 classical zero-mean lemma, $\varphi$-sub-Gaussian definitions, Lemma 3.3, and $\tau_\varphi$ calculus |
| `Papers/arxiv_2602_18175/GaussianModel.lean` | Section 5 Example 5.2 single-variable and infinite-product Gaussian credal spaces, MGF identities, parameter optimality, Huber negative dependence, and discrepancy counterexamples |
| `Papers/arxiv_2602_18175/StrongLaw.lean` | Section 4 Theorem 4.1 (`MainTheorem`), Section 5 Chen–Wu–Li independence and Theorem 5.1 (`iidSLLN`), Example 5.2 SLLN completion, and concrete intended-domain joint witnesses |

## Source-to-Lean Correspondence

| Compiled Source Item (`openwork.tex`) | Lean Declaration(s) |
|:--- |:--- |
| Eq. (1.1) | `Papers.arxiv_2602_18175.strong_law_subGaussian_lower_of_expectation_eq`, `Papers.arxiv_2602_18175.strong_law_subGaussian_lower`, `Papers.arxiv_2602_18175.gaussianProduct_strong_law_lower` |
| Definition 2.1 | `ProbabilityTheory.IsSubadditiveProb` |
| $\sigma$-sub-additivity (`openwork.tex:143–147`) | `Papers.arxiv_2602_18175.subadditiveProb_ofReal_iUnion_le_tsum`, `Papers.arxiv_2602_18175.subadditiveProb_iUnion_le_tsum` |
| Quasi-sure events & lower capacity (`openwork.tex:149–153`) | `ProbabilityTheory.IsQuasiSure`, `ProbabilityTheory.conjLowerCapacity` |
| Example 2.2 | `Papers.arxiv_2602_18175.credalUpperProb_isSubadditiveProb`, `Papers.arxiv_2602_18175.credalConjLowerCapacity_eq_lowerProb` |
| Chebyshev & Borel–Cantelli (`openwork.tex:168`) | `Papers.arxiv_2602_18175.sublinearChebyshev_upperProb_ge_le_div`, `Papers.arxiv_2602_18175.subadditiveBorelCantelli_limsup_eq_zero` |
| Definition 2.3 & induced $\hat{\mathbb{V}}$ (`\label{defE}`, `openwork.tex:184–207`) | `ProbabilityTheory.IsExtendedSublinearExpectation`, `Papers.arxiv_2602_18175.inducedUpperProb_isSubadditiveProb`, `Papers.arxiv_2602_18175.apply_eq_zero_of_isQuasiSure_eq_zero`, `Papers.arxiv_2602_18175.congr_nonneg_of_isQuasiSure` |
| Example 2.4 | `Papers.arxiv_2602_18175.credalExtendedExpectation_isSublinear`, `Papers.arxiv_2602_18175.credalExtendedExpectation_indicator_one`, `Papers.arxiv_2602_18175.credalExtendedUpperExpectation_congr_of_isQuasiSure` |
| Submean $\mathcal{E}(X) \le \hat{\mathbb{E}}(X)$ & mean uncertainty (`openwork.tex:228–231`) | `ProbabilityTheory.extendedLowerExpectation`, `Papers.arxiv_2602_18175.submean_le_supermean_of_real`, `Papers.arxiv_2602_18175.HasMeanUncertainty` |
| Classical sub-Gaussian zero-mean (`\label{eq:classical_subgaussian}`, `openwork.tex:241–256`) | `Papers.arxiv_2602_18175.integral_eq_zero_of_classical_subGaussian` |
| Orlicz & quadratic $N$-functions (`openwork.tex:267–276`) | `IsNFunction`, `IsQuadraticNFunction` |
| Definition 3.1 (`\varphi_p`, `openwork.tex:279–290`) | `quadPowerNFunction`, `Papers.arxiv_2602_18175.quadPowerNFunction_isQuadratic`, `Papers.arxiv_2602_18175.quadPowerNFunction_two_eq` |
| Definition 3.2 | `Papers.arxiv_2602_18175.IsPhiSubGaussianParam`, `Papers.arxiv_2602_18175.IsPhiSubGaussianWith`, `Papers.arxiv_2602_18175.IsPhiSubGaussian` |
| Convex conjugate properties (`openwork.tex:308–323`) | `realConvexConjugate`, `Papers.arxiv_2602_18175.quadraticNFunction_convexConjugate`, `Papers.arxiv_2602_18175.quadPowerNFunction_convexConjugate`, `Papers.arxiv_2602_18175.convexConjugate_antitone`, `Papers.arxiv_2602_18175.convexConjugate_scaling` |
| Lemma 3.3 | `Papers.arxiv_2602_18175.IsPhiSubGaussianParam.upperProb_union_tail_le_of_isQuadraticNFunction`, `Papers.arxiv_2602_18175.IsPhiSubGaussianParam.upperProb_union_tail_le` |
| Definition 3.4 & eq. `\eqref{V}` | `Papers.arxiv_2602_18175.subGaussianTau`, `Papers.arxiv_2602_18175.IsPhiSubGaussianWith.mem_subGaussianTauSet_subGaussianTau`, `Papers.arxiv_2602_18175.IsPhiSubGaussianWith.upperProb_union_tail_le_subGaussianTau` |
| Theorem 4.1 | `Papers.arxiv_2602_18175.upperProb_liminf_lt_or_limsup_gt_eq_zero`, `Papers.arxiv_2602_18175.conjLowerCapacity_liminf_limsup_mem_Icc_eq_one`, `Papers.arxiv_2602_18175.phiSubGaussian_limit_bounds`, `Papers.arxiv_2602_18175.conjLowerCapacity_real_liminf_limsup_mem_Icc_eq_one` |
| Stretched-exponential Gamma integral & summability (`openwork.tex:439–460`) | `Papers.arxiv_2602_18175.stretchedExp_integral_Ioi_eq_gamma`, `Papers.arxiv_2602_18175.stretchedExp_summable_nat`, `Papers.arxiv_2602_18175.stretchedExp_tsum_le_gamma` |
| Chen–Wu–Li independence & `\eqref{subIndep}` (`openwork.tex:478–491`) | `Papers.arxiv_2602_18175.IsChenIndepSeq`, `Papers.arxiv_2602_18175.IsExpSubmultiplicativeSeq`, `Papers.arxiv_2602_18175.IsChenIndepSeq.isExpSubmultiplicativeSeq`, `Papers.arxiv_2602_18175.isChenIndepSeq_gaussianCoord_singleton` |
| Theorem 5.1 | `Papers.arxiv_2602_18175.strong_law_subGaussian_upper`, `Papers.arxiv_2602_18175.strong_law_subGaussian_of_mgf`, `Papers.arxiv_2602_18175.strong_law_subGaussian_lower`, `Papers.arxiv_2602_18175.IsChenIndepSeq.strong_law_subGaussian_upper` |
| Example 5.2 (`\label{SLLNex}`, `openwork.tex:550–619`) | `Papers.arxiv_2602_18175.gaussianUpperExp_id`, `Papers.arxiv_2602_18175.extendedLowerExpectation_gaussianUpperExp_id`, `Papers.arxiv_2602_18175.gaussianUpperExp_exp_mul_sub_sSup`, `Papers.arxiv_2602_18175.gt_exp_of_lt_sSup_gaussianUpperExp`, `Papers.arxiv_2602_18175.gaussianUpperExp_exp_mul_sub_sInf`, `Papers.arxiv_2602_18175.gt_exp_of_sInf_lt_gaussianUpperExp`, `Papers.arxiv_2602_18175.gaussianProductUpperExp_prod_nonneg_le`, `Papers.arxiv_2602_18175.gaussianProductUpperExp_prod_exp_sub_le`, `Papers.arxiv_2602_18175.subGaussianTau_gaussianProductUpperExp_empiricalMeanRV`, `Papers.arxiv_2602_18175.gaussianProduct_strong_law_upper`, `Papers.arxiv_2602_18175.gaussianProduct_strong_law_lower` |
