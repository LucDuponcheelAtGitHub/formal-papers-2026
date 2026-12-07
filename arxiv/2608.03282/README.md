# Reliability-Dependent Scaling Laws of Deterministic Identification over Binary Symmetric Channels

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical definitions, intermediate propositions and lemmas, main
rate–reliability theorems, capacity corollaries, and formalization notes counterexamples for `arXiv:2608.03282v1`.

## Formalization Notes

The notes below record statement discrepancies encountered while formalizing
`Reliability-Dependent_Scaling_Laws_of_Deterministic_Identification_over_Binary_Symmetric_Channels.tex`
(`arXiv:2608.03282v1`), together with the corresponding formal counterexamples in
[`Papers/arxiv_2608_03282/ErrataCounterexamples.lean`](Papers/arxiv_2608_03282/ErrataCounterexamples.lean) and the repaired
theorems proved in this formalization.

---

### 1. Finite-Blocklength Sphere-Packing Rate Upper Bound (, Section II-C, L310–318)

- **Source statement (`arXiv:2608.03282v1`, Section II-C, Eq. (1), , L310–318)**:
  For $d_m \le n / 2$, the normalized binary code rate $R := n^{-1} \log_2 A_2(n, d_m)$ is stated to
  satisfy $1 - h(d_m / n) \le R \le 1 - h(d_m / (2n))$.
- **Note**:
  Passing from the Hamming bound $A_2(n, d_m) \le 2^n / \sum_{i=0}^{\lfloor (d_m - 1)/2 \rfloor} \binom{n}{i}$
  to binary entropy introduces both the sublinear polynomial factor $(n + 1)^{-1}$ in
  $\binom{n}{t} \ge 2^{n h_2(t/n)} / (n + 1)$ and the parity rounding
  $\lfloor (d_m - 1) / 2 \rfloor = (d_m - 2) / 2 < d_m / 2$ for even $d_m$. At $n = 4$ and
  $d_m = 2 \le n / 2$, the binary even-weight code has cardinality $8 \le A_2(4, 2)$, giving
  $R \ge 3 / 4 = 0.75$, whereas $1 - h_2(2 / (2 \cdot 4)) = 1 - h_2(1 / 4) \approx 0.1887 < 0.75$.
- **Formal counterexample**:
  `Papers.arxiv_2608_03282.eq_coding_bounds_upper_counterexample_four_two` in
  `ErrataCounterexamples.lean`.
- **Formalization repair**:
  `Papers.arxiv_2608_03282.coding_rate_upper_bound_repaired` proves the exact finite-$n$ bound
  $R \le 1 - h_2(\lfloor (d_m - 1) / 2 \rfloor / n) + \log_2(n + 1) / n$ for all $1 \le d_m$ and
  $d_m \le n$, `coding_rate_upper_bound_odd` specializes to odd distances $2t + 1$, and
  `coding_rate_upper_bound_asymptotic` / `coding_rate_upper_bound_asymptotic_dist` recover the
  asymptotic $\limsup_{n \to \infty}$ entropy form.

---

### 2. Nearest-Neighbor Type-II Shell Claim and Pairwise Support-Splitting Bound (, Section III, L454–488)

- **Source statement (`arXiv:2608.03282v1`, Section III, Geometric Preparation & Proposition 1, , L454–488)**:
  For a Hamming-shell DID code $\mathscr{C}$ of minimum Hamming distance $d_m$ attained by $w$,
  the geometric preparation states $\max_{u \ne v} P_{\mathrm{II}}(u, v) = B_0(D_w)$ (`L454–466`),
  and Proposition 1 (, `L470–488`) states that for an $(n, \lambda_1, \lambda_2)$
  DID code with minimum distance $d_m$,
  $\lambda_2 \le \mathbb{P}(|\sum_{i=1}^{n-d_m} N_i - (n - d_m)\delta| \ge r) + \mathbb{P}(\sum_{i=1}^{d_m} M_i - d_m(1 - \delta) \le 2r - (1 - 2\delta)d_m)$.
- **Note**:
  Because the Hamming shell $D_u(r) = \{y \in \mathbb{F}_2^n : |d_H(u, y) - n\delta| \le r\}$ is a
  two-sided weight annulus around $n\delta$ rather than a monotone Hamming ball, the shifted-shell
  mass $B_0(D_w)$ is not monotone nonincreasing in the Hamming weight of $w$. At $\delta = 2 / 5$,
  $n = 4$, and $r = 2 / 5$ (where $|k - 8 / 5| \le 2 / 5 \iff k = 2$ for $k \in \mathbb{N}$), the
  $3$-codeword Hamming-shell DID code $\{0000, 1000, 1100\}$ has minimum distance $d_m = 1$ attained
  by $(1000, 0000)$ with $P_{\mathrm{II}}(1, 0) = 234 / 625$, whereas the distance-$2$ pair
  $(1100, 0000)$ has strictly larger type-II error $P_{\mathrm{II}}(2, 0) = 241 / 625$. In addition,
  $\lambda_2$ in an $(n, N, \lambda_1, \lambda_2)$ DID code is an upper-bound threshold satisfying
  $\max_{i \ne j} P_{\mathrm{II}}(i, j) \le \lambda_2$, rather than being bounded above by the
  support-splitting sum.
- **Formal counterexample**:
  `Papers.arxiv_2608_03282.nearest_neighbor_typeII_shell_counterexample` in
  `ErrataCounterexamples.lean`.
- **Formalization repair**:
  `Papers.arxiv_2608_03282.didTypeIIError_bscHammingShell_le_binomial_add` proves the
  support-splitting upper bound directly for each off-diagonal pair $(i, j)$ at its exact pairwise
  Hamming distance $d = d_H(u_i, u_j)$, and `achievable_bscHammingShell_of_tail_bounds` bounds both
  binomial tail terms uniformly across all $d \in [d_m, n]$ to certify $\max_{i \ne j} P_{\mathrm{II}}(i, j) \le \lambda_2$.

---

### 3. Two-Sided Binomial Large-Deviation Rate and Exponential-Regime Threshold (Section III, Case 1, L511–637 & Theorem 1, , L323–343)

- **Source statement (`arXiv:2608.03282v1`, Section III, Large Deviation Bound Lemma, L514–550, citing Durrett, *Probability: Theory and Examples*, 5th ed., Theorem 2.7.7; Theorem 1, , L323–343, and Case 1, L511–637)**:
  For $N_i \sim \mathrm{Bernoulli}(\delta)$ ($0 < \delta < 1 / 2$) and $0 < a \le \delta$, the
  lemma defines the lower-tail rate $c_L(x) := h(\delta) - h(\delta - x) - x \ln\frac{1 - \delta}{\delta}$
  and states $\mathbb{P}(|\sum_{i=1}^n N_i - n\delta| / n \ge a) \le 2 e^{-n c_L(a)}$ for all $n$.
  Theorem 1 and Case 1 then state $R_m(n) \ge 1 - h(C_1)$ whenever $-\ln \eta_n \asymp n$ ($\alpha = 1$,
  with $t \le 1 / 2$ at `L601`), without restricting the exponential decay constant $-\ln \eta_n / n$.
- **Note**:
  1. When $0 < \delta < 1 / 2$, the upper-tail Cramér rate $D(\delta + a \,\|\, \delta)$ is strictly
     smaller than the lower-tail rate $c_L(a) = D(\delta - a \,\|\, \delta)$, so $2 e^{-n c_L(a)}$
     can fall strictly below the two-sided tail probability under both natural-logarithm entropy
     $h = h_e$ (`Real.binEntropy`) and base-$2$ binary entropy $h = h_2$ (`Real.qaryEntropyBase 2`,
     where $h_e(1 / 4) \le h_2(1 / 4)$ gives $c_L(1 / 4) \le c_{L,2}(1 / 4)$). At $\delta = 1 / 4$,
     $a = 1 / 4$, and $n = 8$, $2 e^{-8 c_{L,2}(1/4)} \le 2 e^{-8 c_L(1/4)} = 13122 / 65536$, whereas
     the event $|\sum_{i=1}^8 N_i - 2| / 8 \ge 1 / 4$ contains $\{0, 4, 5\}$ of mass $13743 / 65536$.
  2. Over $\mathrm{BSC}(\delta)$ ($0 < \delta < 1 / 2$), every output word $y \in \mathbb{F}_2^n$
     satisfies $W^n(y \mid u) \ge \delta^n$. Consequently, for $\lambda_n = \frac{1}{4}\delta^{2n}$
     (which satisfies $0 < \lambda_n$, $2\lambda_n \le 1 / 2$, and
     $-\ln \eta_n = 2(-\ln \delta)n + \ln 4 = \Theta(n)$), no DID code of size $N \ge 2$ is
     $(\lambda_n, \lambda_n)$-achievable, so $N^*(\mathrm{BSC}(\delta), n, \lambda_n, \lambda_n) = 1$
     and $R_m(n) = 0 < 1 - h_2(C_1)$ for every $n \ge 1$ and every $C_1 \in (0, 1) \setminus \{1 / 2\}$.
- **Formal counterexamples**:
  `Papers.arxiv_2608_03282.large_deviation_lemma_counterexample`,
  `Papers.arxiv_2608_03282.large_deviation_lemma_base2_counterexample`, and
  `Papers.arxiv_2608_03282.exponential_error_zero_rate_counterexample` in
  `ErrataCounterexamples.lean`.
- **Formalization repair**:
  `Papers.arxiv_2608_03282.binomial_empiricalMean_tail_le_hoeffding` and
  `binomial_twoSided_tail_le_hoeffding` establish the two-sided Hoeffding bound $2 e^{-2 n a^2}$ for
  all $n \ge 1$ and $a \ge 0$, and `achievability_case_one` / `theorem_second_order_asymptotics`
  include the explicit regime bound $c_{\mathrm{hi}} < (1 - 2\delta)^2 / 32$ when $\alpha = 1$ so
  that $C_1 = \sqrt{8 c_{\mathrm{hi}}} / (1 - 2\delta) \in (0, 1 / 2)$ yields a positive rate lower
  bound $1 - h_2(C_1) > 0$.

---

### 4. Exponent Slack in the Moderate-Deviation Binomial Tail Bound (Section III, Case 2, L646–659)

- **Source statement (`arXiv:2608.03282v1`, Section III, Moderate Deviation Bound Lemma, L646–659)**:
  For $N_i \sim \mathrm{Bernoulli}(\delta)$, $a > 0$, $c_M := a^2 / (2 \mathrm{Var}(N))$, and any
  sequence $\{b_n\}$ satisfying $b_n / n \to 0$ and $b_n / \sqrt{n} \to \infty$, the lemma states
  that eventually $\mathbb{P}(|\sum_{i=1}^n N_i - n\delta| / b_n \ge a) \le \exp(-c_M b_n^2 / n)$.
- **Note**:
  While $(n / b_n^2) \ln \mathbb{P}(|\sum_{i=1}^n N_i - n\delta| / b_n \ge a) \to -c_M$, an eventual
  pointwise upper bound requires an arbitrarily small positive slack $\varepsilon > 0$ in the
  exponent ($c_M - \varepsilon$), because for $0 < \delta < 1 / 2$ the cubic term in the upper-tail
  binary Kullback–Leibler expansion is negative. Specifically, at $\delta = 1 / 4$, $a = 1$
  ($c_M = 8 / 3$), and $b_n = n^{4/5}$, one has $D(1 / 4 + x \,\|\, 1 / 4) \le \frac{8}{3} x^2 - x^3$
  on $[0, 1 / 8]$; evaluating at $k = \lceil n / 4 + b_n \rceil$ ($x = k / n - 1 / 4 \sim n^{-1/5}$)
  yields a $+n^{2/5}$ cubic gain in the exponent that dominates $-\ln(n + 1)$, so
  $\mathbb{P}(|\sum_{i=1}^n N_i - n / 4| / b_n \ge 1) > \exp(-c_M b_n^2 / n)$ for all sufficiently
  large $n$.
- **Formal counterexample**:
  `Papers.arxiv_2608_03282.moderate_deviation_lemma_zero_eps_counterexample` in
  `ErrataCounterexamples.lean`.
- **Formalization repair**:
  `Papers.arxiv_2608_03282.binomial_twoSided_tail_le_bernstein` proves the non-asymptotic
  two-sided Bernstein inequality from Bennett's inequality, `binomial_moderate_deviation_bound`
  establishes the eventual bound $2 \exp(-(c_M - \varepsilon) b_n^2 / n)$ for every $\varepsilon > 0$,
  and `achievability_case_two` absorbs this $\varepsilon$ slack into $C_1$ for all $\alpha \in (0, 1)$.

---

### 5. Variance Normalization in the Berry–Esseen Central-Limit Bound (Section III, Case 3, L785–812)

- **Source statement (`arXiv:2608.03282v1`, Section III, Central Limit Theorem Lemma, L785–812, citing Chen–Goldstein–Shao, *Normal Approximation by Stein's Method*, Theorem 3.6)**:
  For $N_i \sim \mathrm{Bernoulli}(\delta)$ and $a > 0$, the lemma states
  $\mathbb{P}(|\sum_{i=1}^n N_i - n\delta| / \sqrt{n} \ge a) \le 2 Q(a) + c_C / \sqrt{n}$ with
  $c_C := 9.4 \, \mathbb{E}|N - \delta|^3$, omitting normalization by the standard deviation
  $\sqrt{\mathrm{Var}(N)} = \sqrt{\delta(1 - \delta)}$.
- **Note**:
  In Theorem 3.6 of Chen–Goldstein–Shao, the normal approximation applies to sums normalized to unit
  variance. Without dividing $a$ by $\sigma = \sqrt{\delta(1 - \delta)}$ and the third absolute
  central moment by $\sigma^3$, at $\delta = 10^{-4}$, $n = 1000$, and $a = 10^{-4}$, every integer
  $k \in \mathbb{N}$ satisfies $|k - 0.1| / \sqrt{1000} > 10^{-4}$, so the left-hand probability is
  $1$, whereas $2 Q(10^{-4}) + c_C / \sqrt{1000} < 1$.
- **Formal counterexample**:
  `Papers.arxiv_2608_03282.clt_berry_esseen_missing_variance_counterexample` in
  `ErrataCounterexamples.lean`.
- **Formalization repair**:
  `Papers.arxiv_2608_03282.binomial_berry_esseen_twoSided_bound` restores the standard-deviation
  factor $\sqrt{p(1 - p)}$ in both the Gaussian tail threshold and the Berry–Esseen remainder, and
  `achievability_case_three` propagates this factor into $C_1$.

---

### 6. Converse Total-Variation Upper Bound at Zero and Odd Hamming Weights (Section III, L941–1003)

- **Source statement (`arXiv:2608.03282v1`, Section III, Converse Lemma, L941–1003)**:
  For any $u \in \mathbb{F}_2^n$ of Hamming weight $t$, the lemma states
  $\frac{1}{2}\|B_u - B_0\|_{\mathrm{TV}} \le 1 - 2 e^{-c_0 t}$ for a constant $c_0(\delta) > 0$,
  with proof lower-bounding $\mathbb{P}(\sum_{i=1}^t N_i \ge t / 2)$ by the central term
  $\binom{t}{t/2} \delta^{t/2} (1 - \delta)^{t/2}$.
- **Note**:
  At $t = 0$ ($u = 0$), $\frac{1}{2}\|B_0 - B_0\|_{\mathrm{TV}} = 0 > -1 = 1 - 2 e^{-c_0 \cdot 0}$.
  In addition, $\binom{t}{t/2}$ requires even $t$, and at $t = 1$ one has
  $\frac{1}{2}\|B_u - B_0\|_{\mathrm{TV}} = 1 - 2\delta$, so any bound of the form $1 - 2 e^{-c_0 t}$
  valid at $t = 1$ requires $e^{-c_0} \le \delta$ (i.e. $c_0 \ge -\ln \delta$).
- **Formal counterexample**:
  `Papers.arxiv_2608_03282.converse_tv_zero_weight_counterexample` in
  `ErrataCounterexamples.lean`.
- **Formalization repair**:
  `Papers.arxiv_2608_03282.half_pmfL1Dist_bscOutputPMF_le_one_sub_pow` proves the identity-valid
  bound $\frac{1}{2}\|B_u - B_v\|_1 \le 1 - (2\delta)^{d_H(u, v)}$ for all $u, v \in \mathbb{F}_2^n$,
  `half_pmfL1Dist_bscOutputPMF_le_exp` proves $\frac{1}{2}\|B_u - B_v\|_1 \le 1 - 2 e^{-(-\ln \delta) d_H(u, v)}$
  under the guard $1 \le d_H(u, v)$, and `central_choose_stirling_lower_bound` /
  `central_binomial_bsc_lower_bound` formalize the Stirling lower bound for even weights $t = 2m \ge 2$.

---

### 7. Minimum-Distance and Rate Converse under Asymmetric Errors and Non-Degenerate Error Sums (Section III, L1017–1057 & Theorem 1, , L323–343)

- **Source statement (`arXiv:2608.03282v1`, Section III, Minimum-Distance Proposition, L1033–1044, and Theorem 1, , L323–343, L1046–1056)**:
  From $\lambda_1 + \lambda_2 \ge 2 e^{-c_0 t}$ and $\lambda_1 + \lambda_2 \ge 2\lambda$ where
  $\lambda := \min\{\lambda_1, \lambda_2\}$, the proof concludes $d_C \ge -\ln \lambda / c_0(\delta)$
  for any $(\lambda_1, \lambda_2, n)$ DID code over $\mathrm{BSC}(\delta)$, and applies this to
  obtain the converse $R_m(n) \le 1 - h(C_2 / n^{1 - \alpha})$ in Theorem 1 without an explicit
  separation condition $\lambda_{1,n} + \lambda_{2,n} \le 1 - \varepsilon$.
- **Note**:
  Because $\lambda_1 + \lambda_2 \ge 2 e^{-c_0 t}$ bounds $\lambda_1 + \lambda_2$ from below rather
  than $\min(\lambda_1, \lambda_2)$, if $\lambda_{1,n} + \lambda_{2,n} < 1$ is allowed to approach
  $1$, $\eta_n = \min(\lambda_{1,n}, \lambda_{2,n})$ can decay exponentially while both the minimum
  distance remains $1$ and the optimal DID rate equals $1$:
  1. Over $\mathrm{BSC}(1 / 4)$ for every $n \ge 1$, two codewords at Hamming distance $1$ with
     singleton decoding regions $\mathcal{D}_i = \{u_i\}$ form an achievable DID code with
     $\lambda_1 = 1 - (3 / 4)^n$, $\lambda_2 = \frac{1}{3}(3 / 4)^n$, $\lambda_1 + \lambda_2 < 1$,
     and $-\ln \min(\lambda_1, \lambda_2) = \Theta(n)$, yet $d_C = 1$.
  2. Taking all $2^n$ words in $\mathbb{F}_2^n$ with singleton decoding regions $\mathcal{D}_i = \{u_i\}$
     under the same error sequences $\lambda_{1,n} = 1 - (3 / 4)^n$ and
     $\lambda_{2,n} = \frac{1}{3}(3 / 4)^n$ (satisfying $0 < \lambda_{1,n}, \lambda_{2,n}$,
     $\lambda_{1,n} + \lambda_{2,n} < 1$, and $-\ln \eta_n = \ln(4 / 3) n + \ln 3$ for all $n \ge 1$)
     achieves $N^*(\mathrm{BSC}(1 / 4), n, \lambda_{1,n}, \lambda_{2,n}) = 2^n$ and
     $R_m(n) = 1 > 1 - h_2(C_2)$ for every $n \ge 1$ and every $C_2 \in (0, 1)$.
- **Formal counterexamples**:
  `Papers.arxiv_2608_03282.asymmetric_error_minDist_counterexample` and
  `Papers.arxiv_2608_03282.theorem_one_converse_asymmetric_counterexample` in
  `ErrataCounterexamples.lean`.
- **Formalization repair**:
  - For total-variation arguments, `minDist_lower_bound_of_tv` and `minDist_lower_bound_of_tv_two_mul`
    bound $d_H(u_i, u_j)$ in terms of $-\ln(\lambda_1 + \lambda_2)$.
  - Under the standard non-degenerate identification regime $\lambda_1 + \lambda_2 < 1$ (uniformly
    $\lambda_{1,n} + \lambda_{2,n} \le 1 - \varepsilon$ with $\varepsilon > 0$ along a blocklength
    sequence), the BSC likelihood-ratio inequality (`toReal_bscOutputPMF_le_mul_pow_ratio`) yields
    `minDist_lower_bound_of_likelihood_ratio` and `hammingMinDist_lower_bound_of_likelihood_ratio`,
    recovering the asymmetric $\min(\lambda_1, \lambda_2)$ lower bound
    $d_C \ge (-\ln \min(\lambda_1, \lambda_2) + \ln(1 - (\lambda_1 + \lambda_2))) / \ln\frac{1 - \delta}{\delta}$.
  - At $\alpha = 0$ (where the polynomial sphere-packing remainder $\frac{\log_2(n + 1)}{n}$ is of
    the same order as $h_2(C_2 / n)$), `maxDIDCard_le_const_mul_two_pow_div` and
    `converse_rate_bound_zero` establish $N^*(\mathrm{BSC}(\delta), n, \lambda_{1,n}, \lambda_{2,n}) \le K \cdot 2^n / n$
    via a degree-2 Walsh–Hadamard Bessel inequality on the BSC noise operator, completing the
    converse `converse_rate_bound` and `theorem_second_order_asymptotics` across all $\alpha \in [0, 1]$.

---

### 8. Dependence of Theorem 1 Constants on the Multiplicative Reliability Scaling Factors (Section III, Theorem 1, , L323–343)

- **Source statement (`arXiv:2608.03282v1`, Section III, Theorem 1, , L329–342)**:
  Under the assumption $-\ln \eta_n \asymp n^\alpha$ ($\alpha \in [0, 1]$), Theorem 1 states that
  there exist positive constants $C_1, C_2$, depending *only on $\delta$*, such that
  $1 - h(C_1 / n^{(1 - \alpha)/2}) \le R_m(n) \le 1 - h(C_2 / n^{1 - \alpha})$.
- **Note**:
  Because $-\ln \eta_n \asymp n^\alpha$ holds up to arbitrary multiplicative constants
  $0 < c_{\mathrm{lo}} \le c_{\mathrm{hi}}$ (i.e., $c_{\mathrm{lo}} n^\alpha \le -\ln \eta_n \le c_{\mathrm{hi}} n^\alpha$),
  the constants $C_1, C_2$ cannot depend on $\delta$ alone independently of $(c_{\mathrm{lo}}, c_{\mathrm{hi}})$
  (and $\alpha$). Indeed, the paper's own proof formulas define $C_1$ explicitly in terms of the
  reliability scaling constants $L$ (Case 1, `L614`), $m$ (Case 2, `L747`), and $l$ (Case 3, `L911`).
  Formally, at $\alpha = 1$, for every $0 < \delta < 1 / 2$ and every proposed constant
  $C_2 \in (0, 1)$, choosing a sufficiently small linear rate $c > 0$ and symmetric error thresholds
  $\lambda_n = \frac{1}{4} e^{-c n}$ (satisfying $0 < \lambda_n$, $\lambda_n + \lambda_n \le 1 / 2$,
  and $-\ln \eta_n = c n + \ln 4 = \Theta(n)$) yields eventually
  $1 - h_2(C_2) < R^*(\mathrm{BSC}(\delta), n, \lambda_n, \lambda_n)$.
- **Formal counterexample**:
  `Papers.arxiv_2608_03282.theorem_one_constants_depend_on_scaling_counterexample` in
  `ErrataCounterexamples.lean`.
- **Formalization repair**:
  `Papers.arxiv_2608_03282.achievability_second_order_asymptotics`, `converse_rate_bound`, and
  `theorem_second_order_asymptotics` quantify $C_1, C_2 > 0$ outside $\varepsilon$ and
  $(\lambda_{1,n}, \lambda_{2,n})$, so that $C_1$ depends only on $(\delta, \alpha, c_{\mathrm{hi}})$
  and $C_2$ depends only on $(\delta, \alpha, c_{\mathrm{lo}})$, uniformly over all separation
  margins $\varepsilon > 0$ and all error sequences in the prescribed envelope.

## Source & Attribution

- **Title**: *Reliability-Dependent Scaling Laws of Deterministic Identification over Binary Symmetric Channels*
- **Author(s)**: Zhicheng Liu, Liuquan Yao, Guiying Yan, Zhiming Ma, Zechun Hu
- **Copyright**: Copyright © 2026 Zhicheng Liu, Liuquan Yao, Guiying Yan, Zhiming Ma, Zechun Hu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2608.03282 (`arXiv:2608.03282v1`); arXiv cs.IT (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All declarations are proved inside `namespace Papers.arxiv_2608_03282` strictly under **standard
Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero additional axioms or
unproved hypotheses. Statement adjustments required for finite-blocklength and boundary soundness
are documented with formal counterexamples in `## Formalization Notes` and
[`ErrataCounterexamples.lean`](Papers/arxiv_2608_03282/ErrataCounterexamples.lean).

## Module Structure

| Module | Contents |
|:--- |:--- |
| [`Defs.lean`](Papers/arxiv_2608_03282/Defs.lean) | Deterministic identification (`DIDCode`) codes on `InformationTheory.DiscreteChannel`, type-I/II errors (`didTypeIError`, `didTypeIIError`), `IsAchievableDID`, `maxDIDCard`, `optimalDIDRate`, `firstOrderDIDCapacity`, `reliabilityParam`, `bsc` (`InformationTheory.binarySymmetricChannel`), `bscHammingShell`, and exact `Bin(n, p)` tail identities |
| [`CodingBounds.lean`](Papers/arxiv_2608_03282/CodingBounds.lean) | Gilbert–Varshamov and Hamming sphere-packing bounds (`gv_coding_bound`, `hamming_coding_bound`, `coding_bounds_pair`), binary-entropy rate estimates (`coding_rate_lower_bound`, `coding_rate_upper_bound_repaired`, `coding_rate_upper_bound_asymptotic`), and Hamming-shell DID code reductions |
| [`Concentration.lean`](Papers/arxiv_2608_03282/Concentration.lean) | Support-splitting type-II error bound (`didTypeIIError_bscHammingShell_le_binomial_add`) and two-sided binomial concentration estimates across Hoeffding, Bernstein/moderate-deviation, and Berry–Esseen normal-approximation regimes |
| [`Achievability.lean`](Papers/arxiv_2608_03282/Achievability.lean) | Unified Hamming-shell achievability criteria and Cases 1–3 of Theorem 1 (`achievability_case_one`, `achievability_case_two`, `achievability_case_three`, `achievability_second_order_asymptotics`) |
| [`Converse.lean`](Papers/arxiv_2608_03282/Converse.lean) | Shifted-BSC total-variation upper bounds and Stirling central-binomial estimates, pairwise DID total-variation separation (`one_sub_add_le_half_pmfL1Dist_of_isAchievableDID`), likelihood-ratio and total-variation minimum-distance bounds, Walsh–Hadamard degree-2 Bessel bound at `α = 0`, and `converse_rate_bound` |
| [`MainResults.lean`](Papers/arxiv_2608_03282/MainResults.lean) | Equivalence `maxDIDCard_eq_sSup_of_add_lt_one`, headline rate–reliability theorem (`theorem_second_order_asymptotics`, `theorem_second_order_asymptotics_subexponential`), unrestricted Ahlswede–Cai capacity (`firstOrderDIDCapacity_bsc_eq_one` for `0 < λ₁, λ₂`) and strict separation above Shannon capacity (`infoCapacity_bsc_lt_firstOrderDIDCapacity`), Remark 1 backoff scaling (`remark_rate_backoff_asymptotics`, `remark_exponential_rate_penalty`), and concrete witnesses across all three regimes (`exists_second_order_did_witness`, `exists_second_order_did_witness_const`, `exists_second_order_did_witness_exp`) |
| [`ErrataCounterexamples.lean`](Papers/arxiv_2608_03282/ErrataCounterexamples.lean) | Formal counterexamples verifying each item in `## Formalization Notes` (`eq_coding_bounds_upper_counterexample_four_two`, `nearest_neighbor_typeII_shell_counterexample`, `exponential_error_zero_rate_counterexample`, `large_deviation_lemma_counterexample`, `large_deviation_lemma_base2_counterexample`, `moderate_deviation_lemma_zero_eps_counterexample`, `clt_berry_esseen_missing_variance_counterexample`, `converse_tv_zero_weight_counterexample`, `asymmetric_error_minDist_counterexample`, `theorem_one_converse_asymmetric_counterexample`, `theorem_one_constants_depend_on_scaling_counterexample`) |

## Source-to-Lean Correspondence

| Source item (`arXiv:2608.03282v1`) | Lean declaration(s) |
|:--- |:--- |
| Definition 1 (DID Code, Section II-A, L140–167) | `DIDCode`, `didTypeIError`, `didTypeIIError`, `IsAchievableDID`, `maxDIDCard`, `maxDIDCard_eq_sSup_of_add_lt_one`, `optimalDIDRate` |
| Definition 2 (First-Order DID Capacity, Section II-A, L217–225) & Ahlswede–Cai capacity $C_{\mathrm{DID}}(W, \lambda_1, \lambda_2) = 1 > C_{\mathrm{T}}(W)$ for $0 < \lambda_1, \lambda_2$ (L227–239) | `firstOrderDIDCapacity`, `firstOrderDIDCapacity_bsc_eq_one`, `infoCapacity_bsc_lt_firstOrderDIDCapacity` |
| Definition 3 (Second-Order DID Asymptotics & $\eta_n$, Section II-B, L246–268) | `reliabilityParam`, `didReliabilityExponent` |
| Lemma 1 (, Section II-C, L287–304) | `gv_coding_bound`, `hamming_coding_bound`, `coding_bounds_pair` |
| Normalized Coding Rate Bounds (, Section II-C, L306–318) | `coding_rate_lower_bound`, `coding_rate_upper_bound_repaired`, `coding_rate_upper_bound_asymptotic` |
| Theorem 1 (, Section III, L323–343) | `theorem_second_order_asymptotics`, `theorem_second_order_asymptotics_subexponential` |
| Remark 1 (Rate-backoff orders & $\alpha = 1$ penalty, Section III, L345–353) | `remark_rate_backoff_asymptotics`, `remark_exponential_rate_penalty`, `optimalDIDRate_tendsto_one_of_subexponential` |
| Geometric Preparation: Hamming shells & shifted BSC laws (Section III, L404–466) | `bscHammingShell`, `bscOutputPMF`, `didTypeIError_bscHammingShell_eq_binomial`, `didTypeIIError_bscHammingShell_eq_shift` |
| Proposition 1 (, Section III, L470–488) | `didTypeIIError_bscHammingShell_le_binomial_add` |
| Case 1: Large-Deviation Bound & $\alpha = 1$ Achievability (Section III, L511–637) | `binomial_empiricalMean_tail_le_hoeffding`, `binomial_twoSided_tail_le_hoeffding`, `achievability_case_one` |
| Case 2: Moderate-Deviation Bound & $0 < \alpha < 1$ Achievability (Section III, L643–774) | `binomial_twoSided_tail_le_bernstein`, `binomial_moderate_deviation_bound`, `achievability_case_two` |
| Case 3: Berry–Esseen Bound & $\alpha = 0$ Achievability (Section III, L778–932) | `binomial_berry_esseen_twoSided_bound`, `achievability_case_three` |
| Converse TV Lemma & Stirling Bound (Section III, L941–1003) | `half_pmfL1Dist_bscOutputPMF_le_one_sub_pow`, `half_pmfL1Dist_bscOutputPMF_le_exp`, `central_choose_stirling_lower_bound`, `central_binomial_bsc_lower_bound` |
| Proposition 2 (, Section III, L1006–1015) | `one_sub_add_le_half_pmfL1Dist_dmcExtend`, `one_sub_add_le_half_pmfL1Dist_of_isAchievableDID` |
| Proposition 3 (Minimum-Distance Converse & Rate Converse, Section III, L1033–1057) | `minDist_lower_bound_of_tv`, `minDist_lower_bound_of_likelihood_ratio`, `hammingMinDist_lower_bound_of_likelihood_ratio`, `converse_rate_bound_zero`, `converse_rate_bound` |
