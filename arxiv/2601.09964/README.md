# Probabilistic Heterogeneous Stirling Numbers and Bell Polynomials

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) of
all 20 main results (Theorems 2.1–2.18, Lemma 2.19, Theorem 2.20) and foundational generating-function,
moment, and limiting identities in Sections 1–2 of Taekyun Kim and Dae San Kim, *Probabilistic
heterogeneous Stirling numbers and Bell polynomials* (`arXiv:2601.09964v1`). Three index
discrepancies in the printed statements of Eq. (12), Theorem 2.16, and Theorem 2.20 of
`arXiv:2601.09964v1` are documented, disproved via explicit infinite i.i.d. product-space
counterexamples, and repaired in [Formalization Notes](#formalization-notes).

## Source & Attribution

- **Title**: *Probabilistic heterogeneous Stirling numbers and Bell polynomials*
- **Author(s)**: Taekyun Kim, Dae San Kim
- **Copyright**: Copyright © 2026 Taekyun Kim, Dae San Kim (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2601.09964 (`arXiv:2601.09964v1`); arXiv math.NT (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Carriers

- **Carriers**: Random variables and expectations are formalized on `MeasureTheory.Measure Ω` (`[IsProbabilityMeasure μ]`), `ProbabilityTheory.iIndepFun`, `ProbabilityTheory.IdentDistrib`, `ProbabilityTheory.moment`, `ProbabilityTheory.mgf`, `MeasureTheory.Measure.infinitePi`, `ProbabilityTheory.poissonMeasure`, and `ProbabilityTheory.bernoulliMeasure`, with formal exponential generating functions over `PowerSeries ℝ` and polynomials over `ℝ[X]`.
- **Errata Repairs**: Three printed index discrepancies in `arXiv:2601.09964v1` (`TK_Kim_143.tex`) are explicitly disproved on infinite i.i.d. product spaces and repaired in [Formalization Notes](#formalization-notes):
  1. Section 1, Eq. (12) (lines 153–155) prints finite upper summation limit $k = n$ instead of $\infty$ (`exists_probLahBell_dobinski_upper_index_typo_counterexample`, repaired in `probLahBell_eq_exp_neg_mul_tsum` matching line 335).
  2. Theorem 2.16 (lines 545–547) prints $Y_1 + Y_2 + \cdots + Y_n$ instead of $Y_1 + Y_2 + \cdots + Y_k$ in the middle term (`exists_poisson_partialSum_index_typo_counterexample`, repaired in `poisson_degAscMoment_iidPartialSum` and `poisson_degAscMoment_sum_range`).
  3. Theorem 2.20 (lines 623–626) states "For $n \ge 0$" with lower summation bound $j = 1$ instead of $j = 0$ (`exists_bernoulli_partialSum_zero_erratum_counterexample`, repaired in `bernoulli_degAscMoment_iidPartialSum_eq_sum_Icc` for $n \ge 1$ and `bernoulli_degAscMoment_iidPartialSum_eq_sum_range` for $n \ge 0$).

## Module Overview

- [`Papers/arxiv_2601_09964.lean`](Papers/arxiv_2601_09964/): Umbrella module importing all four paper modules.
- [`Papers/arxiv_2601_09964/Defs.lean`](Papers/arxiv_2601_09964/Defs.lean): Moment-generating series convergence, formal EGFs, probabilistic heterogeneous Stirling numbers $H_\lambda^Y(n, k)$ and Bell polynomials $H_{n, \lambda}^Y(x)$, and Theorems 2.1–2.5 and 2.15.
- [`Papers/arxiv_2601_09964/RecurrencesAndDobinski.lean`](Papers/arxiv_2601_09964/RecurrencesAndDobinski.lean): Dobiński-type infinite-series representations and $\lambda \to 0, 1$ limits (Theorem 2.6 and Eq. (12) counterexample), binomial recurrence (Theorem 2.7), and Spivey-type bivariate recurrence (Theorem 2.8).
- [`Papers/arxiv_2601_09964/BellIdentities.lean`](Papers/arxiv_2601_09964/BellIdentities.lean): Partial and complete Bell polynomial representations (Theorem 2.9), binomial argument addition (Theorem 2.10), generalized binomial and falling-factorial Bell-number expansions (Theorem 2.11), shifted generating-power identities (Theorem 2.12), partial Bell polynomial composition (Theorem 2.13), and higher/first derivatives (Theorem 2.14).
- [`Papers/arxiv_2601_09964/Distributions.lean`](Papers/arxiv_2601_09964/Distributions.lean): Poisson and Bernoulli distribution results (Theorems 2.16–2.18, Lemma 2.19, Theorem 2.20), counterexamples for Theorems 2.16 and 2.20, and a joint intended-domain non-vacuity and separation witness (`exists_poisson_and_bernoulli_intended_domain_witness`).

## Statement-by-Statement Correspondence (`arXiv:2601.09964v1`)

| Source item (`TK_Kim_143.tex`) | Lean declaration (`Papers.arxiv_2601_09964.*`) | Module |
| :--- | :--- | :--- |
| Section 1, Eq. (1) & $S_k$ (lines 92–100) | `iidPartialSum`, `integrable_exp_mul_of_tendsto_abs_moment_div_factorial`, `hasSum_moment_div_factorial_eq_mgf`, `mgf_eq_tsum_moment_div_factorial` | `Defs.lean` |
| Section 1, Eqs. (5)–(6), (11)–(12) (lines 123–155) | `probStirlingSecond`, `probLahNumber`, `probStirlingSecond_eq_alternating_sum`, `probLahNumber_eq_alternating_sum`, `probBell`, `probLahBell`, `exists_probLahBell_dobinski_upper_index_typo_counterexample` | `Defs.lean`, `RecurrencesAndDobinski.lean` |
| Section 2, Eqs. (20)–(23) & Theorem 2.1 (lines 214–245) | `probHetStirlingSecond`, `inv_factorial_smul_probDegAscEGF_sub_one_pow`, `probHetStirlingSecond_eq_alternating_sum`, `alternating_sum_iidPartialSum_eq_zero_of_lt`, `tendsto_probHetStirlingSecond_one`, `tendsto_probHetStirlingSecond_zero` | `Defs.lean` |
| Section 2, Eq. (24) & Theorem 2.2 (lines 246–263) | `probHetStirlingSecond_eq_sum_probStirlingSecond_stirlingFirst` | `Defs.lean` |
| Section 2, Eq. (25) & Theorem 2.3 (lines 264–276) | `probLahNumber_eq_sum_probStirlingSecond_stirlingFirst` | `Defs.lean` |
| Section 2, Eq. (26) & Theorem 2.4 (lines 277–302) | `probLahNumber_eq_sum_probHetStirlingSecond_degUnsignedStirlingFirst` | `Defs.lean` |
| Section 2, Eqs. (27)–(28) & Theorem 2.5 (lines 303–319) | `probHetBell`, `probHetBellNumber`, `probHetBellPoly`, `exp_subst_C_mul_probDegAscEGF_sub_one`, `probHetBell_eq_sum_probHetStirlingSecond`, `eval_probHetBellPoly` | `Defs.lean` |
| Section 2, Eq. (29) & Theorem 2.6 (lines 320–341) | `degAscMoment_iidPartialSum_eq_sum_probHetStirlingSecond`, `hasSum_probHetBell_dobinski`, `summable_probHetBell_dobinski`, `probHetBell_eq_exp_neg_mul_tsum`, `tendsto_probHetBell_one`, `tendsto_probHetBell_zero`, `probLahBell_eq_exp_neg_mul_tsum`, `probBell_eq_exp_neg_mul_tsum` | `RecurrencesAndDobinski.lean` |
| Section 2, Eq. (30) & Theorem 2.7 (lines 342–355) | `probHetBell_succ`, `probBell_succ`, `probLahBell_succ` | `RecurrencesAndDobinski.lean` |
| Section 2, Eqs. (31)–(37) & Theorem 2.8 (lines 356–416) | `probHetBell_add_index`, `probBell_add_index`, `probLahBell_add_index` | `RecurrencesAndDobinski.lean` |
| Section 2, Eq. (38) & Theorem 2.9 (lines 417–429) | `probHetBell_eq_sum_partialBellPoly_degAscMoment`, `probHetBell_eq_completeBellPoly_mul_degAscMoment`, `probHetBellNumber_eq_completeBellPoly_degAscMoment`, `probBell_eq_sum_partialBellPoly_moment`, `probLahBell_eq_sum_partialBellPoly_degAscMoment` | `BellIdentities.lean` |
| Section 2, Eq. (39) & Theorem 2.10 (lines 430–442) | `probHetBell_add_arg`, `probHetBellPoly_comp_add`, `probHetBellPoly_taylor`, `probBell_add_arg`, `probLahBell_add_arg` | `BellIdentities.lean` |
| Section 2, Eq. (40) & Theorem 2.11 (lines 443–456) | `probHetBell_eq_sum_choose_mul_partialBellPoly`, `probHetBell_eq_sum_descPochhammer_mul_partialBellPoly`, `probHetBellPoly_eq_sum_descPochhammer_mul_partialBellPoly`, `probHetBell_natCast_eq_sum_choose_mul_partialBellPoly` | `BellIdentities.lean` |
| Section 2, Eqs. (41)–(43) & Theorem 2.12 (lines 457–482) | `choose_mul_probHetBell_mul_arg_eq_partialBellPoly`, `sum_choose_pow_mul_probHetStirlingSecond_eq_partialBellPoly` | `BellIdentities.lean` |
| Section 2, Eq. (44) & Theorem 2.13 (lines 483–496) | `partialBellPoly_probHetBell_eq_sum_stirlingSecond`, `partialBellPoly_probHetBellNumber_eq_sum_stirlingSecond`, `partialBellPoly_probBell_eq_sum_stirlingSecond`, `partialBellPoly_probLahBell_eq_sum_stirlingSecond` | `BellIdentities.lean` |
| Section 2, Eqs. (45)–(46) & Theorem 2.14 (lines 497–519) | `differentiable_probHetBell`, `hasDerivAt_probHetBell`, `deriv_probHetBell_eq_eval_derivative`, `iterated_deriv_probHetBell_eq_eval_iterate_derivative`, `hasseDeriv_probHetBellPoly`, `iterate_derivative_probHetBellPoly`, `iterated_deriv_probHetBell`, `derivative_probHetBellPoly`, `deriv_probHetBell`, `iterated_deriv_probBell`, `deriv_probBell`, `iterated_deriv_probLahBell` | `BellIdentities.lean` |
| Section 2, Eq. (47) & Theorem 2.15 (lines 520–531) | `probHetStirlingSecond_eq_partialBellPoly` | `Defs.lean` |
| Section 2, Eqs. (48)–(49) & Theorem 2.16 (lines 532–548) | `poisson_degAscMoment_nnreal`, `poisson_degAscMoment`, `poisson_probDegAscEGF_nnreal`, `poisson_probDegAscEGF`, `hasLaw_iidPartialSum_poissonMeasure`, `poisson_degAscMoment_iidPartialSum_nnreal`, `poisson_degAscMoment_iidPartialSum`, `poisson_degAscMoment_sum_range`, `exists_poisson_partialSum_index_typo_counterexample` | `Distributions.lean` |
| Section 2, Eq. (50) & Theorem 2.17 (lines 549–561) | `poisson_probHetBell_nnreal`, `poisson_probHetBell` | `Distributions.lean` |
| Section 2, Eqs. (51)–(54) & Theorem 2.18 (lines 562–586) | `bernoulli_degAscMoment_of_pos`, `bernoulli_probDegAscReducedEGF`, `bernoulli_probDegAscEGF`, `bernoulli_probHetStirlingSecond`, `bernoulli_probHetBell` | `Distributions.lean` |
| Section 2, Eq. (55) & Lemma 2.19 (lines 587–599) | `sum_Icc_degenerateAscFactorial_eq_sum_hetStirlingSecond`, `uniformOn_Icc_degAscMoment_eq_sum_hetStirlingSecond` | `Distributions.lean` |
| Section 2, Eqs. (56)–(58) & Theorem 2.20 (lines 600–627) | `bernoulli_degAscMoment_iidPartialSum_eq_sum_range`, `bernoulli_degAscMoment_iidPartialSum_eq_sum_Icc`, `exists_bernoulli_partialSum_zero_erratum_counterexample` | `Distributions.lean` |

## Formalization Notes

All notes below refer to the compiled LaTeX source `TK_Kim_143.tex` of Taekyun Kim and Dae San Kim, *Probabilistic heterogeneous Stirling numbers and Bell polynomials* (`arXiv:2601.09964v1`).

### 1. Section 1, Eq. (12): Upper Summation Bound in Probabilistic Lah–Bell Formula (`TK_Kim_143.tex`, lines 153–155)

- **Source statement**: For probabilistic Lah–Bell polynomials $\mathrm{LB}_n^Y(x)$ ($n \ge 0$), Eq. `(12)` prints
  $$\mathrm{LB}_n^Y(x) = e^{-x} \sum_{k=0}^{n} \frac{E[\langle S_k \rangle_n]}{k!} x^k.$$
- **Discrepancy**: The upper summation index is printed as $n$ instead of $\infty$ (whereas Section 2, line 335 of `TK_Kim_143.tex` states $\lim_{\lambda \to 1} H_{n,\lambda}^Y(x) = e^{-x} \sum_{k=0}^{\infty} \frac{E[\langle S_k \rangle_n]}{k!} x^k = \mathrm{LB}_n^Y(x)$).
- **Counterexample**: [`Papers.arxiv_2601_09964.exists_probLahBell_dobinski_upper_index_typo_counterexample`](Papers/arxiv_2601_09964/RecurrencesAndDobinski.lean) exhibits an infinite i.i.d. product probability space satisfying all moment, MGF, and independence hypotheses of the paper and proves at $n = 0$, $x = 1$ that $\mathrm{LB}_0^Y(1) = 1$, whereas $e^{-1} \sum_{k=0}^0 \frac{\mathbb{E}[\langle S_k \rangle_0]}{k!} 1^k = e^{-1} \neq 1$.
- **Repaired formalization**: [`Papers.arxiv_2601_09964.probLahBell_eq_exp_neg_mul_tsum`](Papers/arxiv_2601_09964/RecurrencesAndDobinski.lean) proves the infinite-series representation $\mathrm{LB}_n^Y(x) = e^{-x} \sum_{k=0}^{\infty} \frac{\mathbb{E}[\langle S_k \rangle_n]}{k!} x^k$ for all $n \ge 0$ and $x \in \mathbb{R}$.

### 2. Theorem 2.16: Middle Partial-Sum Upper Index (`TK_Kim_143.tex`, lines 543–548)

- **Source statement**: For an i.i.d. sequence $(Y_j)_{j \ge 1}$ of Poisson random variables with parameter $\alpha > 0$ and partial sums $S_k = \sum_{j=1}^k Y_j$ ($S_0 = 0$), Theorem 2.16 writes
  $$E\big[\langle S_k \rangle_{n, \lambda}\big] = E\big[\langle Y_1 + Y_2 + \cdots + Y_n \rangle_{n, \lambda}\big] = H_{n, \lambda}(k\alpha), \quad (n \ge 0).$$
- **Discrepancy**: In the middle expression, the upper summation index of the partial sum is printed as $n$ instead of $k$ (whereas the left-hand side $E[\langle S_k \rangle_{n, \lambda}]$, the right-hand side $H_{n, \lambda}(k\alpha)$, and Eq. `(49)` on line 539 of `TK_Kim_143.tex` all use the $k$-term partial sum $S_k = Y_1 + \cdots + Y_k$).
- **Counterexample**: [`Papers.arxiv_2601_09964.exists_poisson_partialSum_index_typo_counterexample`](Papers/arxiv_2601_09964/Distributions.lean) constructs an infinite i.i.d. $\mathrm{Po}(\mathbb{R}, 1)$ product probability space (`Measure.infinitePi (fun _ : ℕ ↦ Po(ℝ, 1))`) satisfying all moment, MGF, and independence hypotheses of the paper, and proves at $\alpha = 1$, $k = 2$, $n = 1$, $\lambda = 1$ that
  $$\mathbb{E}[\langle S_2 \rangle_{1, 1}] = H_{1, 1}(2 \cdot 1) = 2, \qquad \mathbb{E}[\langle S_1 \rangle_{1, 1}] = 1 \neq 2.$$
- **Repaired formalization**: [`Papers.arxiv_2601_09964.poisson_degAscMoment_iidPartialSum`](Papers/arxiv_2601_09964/Distributions.lean) and [`Papers.arxiv_2601_09964.poisson_degAscMoment_sum_range`](Papers/arxiv_2601_09964/Distributions.lean) prove the exact $k$-term identity $\mathbb{E}[\langle S_k \rangle_{n, \lambda}] = H_{n, \lambda}(k\alpha)$ for all $k, n \ge 0$, $\alpha > 0$, and $\lambda \in \mathbb{R}$.

### 3. Theorem 2.20: Lower Summation Bound at $n = 0$ (`TK_Kim_143.tex`, lines 622–627)

- **Source statement**: For an i.i.d. sequence $(Y_j)_{j \ge 1}$ of Bernoulli random variables with success probability $p$, Theorem 2.20 states: "For $n \ge 0$, we have
  $$E\big[\langle S_k \rangle_{n, \lambda}\big] = \sum_{j=1}^{n} \binom{k}{j} p^j j!\, H_\lambda(n, j)."$$
- **Discrepancy**: The preceding derivation in Eq. `(57)` (line 613 of `TK_Kim_143.tex`) sums from $j = 0$ to $n$: $\sum_{j=0}^n \binom{k}{j} p^j j! H_\lambda(n, j)$. Because $H_\lambda(n, 0) = 0$ for all $n \ge 1$, the $j = 0$ term vanishes whenever $n \ge 1$. At $n = 0$, however, $H_\lambda(0, 0) = 1$ and $\langle S_k \rangle_{0, \lambda} = 1$, so $\mathbb{E}[\langle S_k \rangle_{0, \lambda}] = 1$, whereas the empty sum over $1 \le j \le 0$ evaluates to $0$.
- **Counterexample**: [`Papers.arxiv_2601_09964.exists_bernoulli_partialSum_zero_erratum_counterexample`](Papers/arxiv_2601_09964/Distributions.lean) constructs an infinite i.i.d. $\mathrm{Ber}(1, 0, 1/2)$ product probability space satisfying all hypotheses of the paper and proves at $n = 0$, $k = 1$, $\lambda = 1$ that $\mathbb{E}[\langle S_1 \rangle_{0, 1}] = 1$ while $\sum_{j=1}^0 \binom{1}{j} (1/2)^j j!\, H_1(0, j) = 0 \neq 1$.
- **Repaired formalization**: [`Papers.arxiv_2601_09964.bernoulli_degAscMoment_iidPartialSum_eq_sum_range`](Papers/arxiv_2601_09964/Distributions.lean) proves the $j = 0$ to $n$ identity for all $n \ge 0$, and [`Papers.arxiv_2601_09964.bernoulli_degAscMoment_iidPartialSum_eq_sum_Icc`](Papers/arxiv_2601_09964/Distributions.lean) proves the $j = 1$ to $n$ identity for all $n \ge 1$.

### 4. Theorem 2.8 (Eqs. (36)–(37)): Positive-Composition Summation Convention (`TK_Kim_143.tex`, lines 375–416)

- **Convention clarified**: In the derivation of Theorem 2.8 via Eqs. `(36)`–`(37)`, each factor $e_\lambda^{-Y_i}(-y/(1 - \lambda x)) - 1$ has zero constant term in $y$, so the inner sum written $\sum_{l_1 + \cdots + l_j = n}$ runs over positive compositions ($l_i \ge 1$ for all $1 \le i \le j$). The formalization in [`Papers.arxiv_2601_09964.probHetBell_add_index`](Papers/arxiv_2601_09964/RecurrencesAndDobinski.lean) (together with its $\lambda = 0$ and $\lambda = 1$ specializations `probBell_add_index` and `probLahBell_add_index`) makes this constraint (`∀ i ∈ Finset.range j, 1 ≤ l i`) explicit.
