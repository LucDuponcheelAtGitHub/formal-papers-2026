# Formalization of `arXiv:2605.19991v1`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Marat V. Burnashev's preprint *On the exact decoding error probability exponent of the random coding on BSC* (`arXiv:2605.19991v1`), verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero external axioms.

## Formalization Notes

All citations below refer to compiled locations in `RandomCod5e.tex` (`arXiv:2605.19991v1`). Every discrepancy below has a compiling counterexample on canonical definitions in [`Errata.lean`](Papers/arxiv_2605_19991/Errata.lean), verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

### 1. Sign Typo in the First Branch of Eq. (9)

- **Source location**: Section I, Theorem 1, Eq. (9) (line 145) and Eq. (34) (line 488).
- **Note**: Line 145 prints the low-rate branch of $g(p, R)$ as
  $$
  2R - \ln 2 + 2h(r_0) + \ln(\sqrt{pq})
  $$
  (missing the overall minus sign relative to $E_r(R) = \lim_{n \to \infty} \frac{-\ln P_{\mathrm{e}}}{n} = -\max_b f_2(p, R, b)$). At $p = 1/4$ and $R = 0$, the literal expression in Eq. (9) evaluates to $\ln(2\sqrt{3/16}) = \frac{1}{2}\ln(3/4) < 0$ (`paperRawExponentFormula`), whereas the true random coding exponent is strictly positive (`errata_branch1_sign_counterexample` in [`Errata.lean`](Papers/arxiv_2605_19991/Errata.lean)). Notice further that the calculation in Eq. (34) relies on the reversed inequality Eq. (33) ($r_0 \leq \delta_R$); as proved in `fTwo_rZero_eq` (`Analytic.lean`), the actual value of $f_2(p, R, r_0)$ is $R + h(r_0) + \ln\sqrt{p(1 - p)}$, and as detailed in Item 3 below, the true critical rates satisfy $R_{\mathrm{cr}}(p) < R_{\mathrm{crit}}(p)$ and the maximizing parameter in $f_2(p, R, b)$ on $[0, 1]$ is $b_0(p)$ throughout $0 \leq R \leq R_{\mathrm{cr}}(p)$, so `randomCodingExponent` takes the Gallager straight-line value $\ln 2 - 2\ln(\sqrt{1 - p} + \sqrt{p}) - R$ across $[0, R_{\mathrm{cr}}(p)]$ and $E_{\mathrm{sp}}(p, R)$ across $(R_{\mathrm{cr}}(p), C(p)]$.

### 2. Missing Factor of $M$, Incorrect Exponent, and $z = 1$ Endpoint in Theorem 2 (Eq. (14))

- **Source location**: Section II.A, Theorem 2, Eq. (14) (line 252), and Section II.B, Eq. (18) (line 316).
- **Note**: Line 252 asserts that for all $z > 0$ and $n \geq 10$,
  $$
  \mathbf{P}\left\{\left|\ln\frac{S(z, M, n)}{M z^{n/2}}\right| \geq \sqrt{n \ln(n + 1)} \, |\ln z|\right\} \leq (n + 1)^{-M}.
  $$
  This bound fails in two respects:
  1. At $z = 1$, $S(1, M, n) = M$ deterministically and $\ln 1 = 0$, so the non-strict inequality $0 \geq 0$ holds with probability $1 > (n + 1)^{-M}$ for every $n \geq 1$ and $M \geq 1$ (`errata_theorem2_z_one_counterexample` in [`Errata.lean`](Papers/arxiv_2605_19991/Errata.lean)).
  2. For general $M \geq 3$ and $z > 1$ large, the bound $(n + 1)^{-M}$ fails even when $z \neq 1$: whenever a single codeword $c_0$ is all-ones (event of probability $2^{-n}$ independent of $M$) and $z$ is sufficiently large (e.g., $n = 10$, $M = 3$, $z = 2^{20}$), the single term $z^n$ already forces $S(z, M, n)/(M z^{n/2}) > z^{n/2}/M$ beyond the threshold, giving probability at least $2^{-10} = 1/1024 > 1/1331 = 11^{-3}$ (`errata_theorem2_M3_counterexample` in [`Errata.lean`](Papers/arxiv_2605_19991/Errata.lean)).
- **Amended bounds**: [`RandomSum.lean`](Papers/arxiv_2605_19991/RandomSum.lean) assumes $z \neq 1$ and proves the exact $M = 1$ bound `(n + 1)⁻¹` (`theorem2_exact_one`), the sharp two-sided union bound $2M(n+1)^{-2}$ valid for all $M \geq 1$, $n \geq 1$, and $z > 0$ with $z \neq 1$ (`theorem2_union_bound`), and the doubly-exponential lower-tail bound $\exp(-2M(1/2 - \alpha)^2)$ for $0 < z \leq 1$ (`randomWeightSum_lower_tail_le`).

### 3. Reversed Critical-Rate and Threshold Inequalities (Eq. (6), Eq. (33))

- **Source location**: Section I, Eq. (6) (line 116), and Section II.B, Eq. (33) (line 479), Eqs. (31)–(32) (lines 462, 468), and Case 1a (lines 474–490).
- **Note**:
  1. Line 116 states $R_{\mathrm{crit}}(p) < R_{\mathrm{cr}}(p)$ for $0 < p < 1/2$. In fact, the strict inequality holds in the opposite direction: $R_{\mathrm{cr}}(p) < R_{\mathrm{crit}}(p)$ for all $0 < p < 1/2$ (`rCr_lt_rCrit` in [`Analytic.lean`](Papers/arxiv_2605_19991/Analytic.lean), with numerical counterexample at $p = 1/100$ in `errata_critical_rate_order_counterexample`). Notice also that lines 462 and 468 write $(\sqrt{p} - \sqrt{q})\ln z = (\sqrt{q} - \sqrt{p})\ln(q/p)$ with $b_0 \leq r_0 \iff R \leq R_{\mathrm{crit}}(p)$, whereas $R_{\mathrm{crit}}(p)$ plays no active role in the maximization once the correct ordering $R_{\mathrm{cr}}(p) < R_{\mathrm{crit}}(p)$ is used.
  2. Line 479 states $r_0 \leq \delta_R$ for $0 \leq R \leq 1$. In fact, $\delta_R \leq r_0(p, R) \leq 1/2$ holds for all $0 < p < 1/2$ and $0 \leq R \leq C(p)$ (`deltaOfRate_le_rZero` in [`Analytic.lean`](Papers/arxiv_2605_19991/Analytic.lean)), with strict inequality $\delta_{C(p)} = p < r_0(p, C(p))$ at $p = 1/100$ (`errata_critical_rate_order_counterexample`). Consequently, the low-rate subcase $r_0 \leq b \leq \delta_R$ is empty whenever $R > 0$; across all $0 \leq R \leq R_{\mathrm{cr}}(p)$ we have $b_0(p) \leq \delta_R \leq r_0(p, R)$ (except at $R = 0$ where $\delta_0 = r_0 = 1/2$), so the maximum of $f_2(p, R, b)$ is always achieved at $b = b_0(p)$ for $0 \leq R \leq R_{\mathrm{cr}}(p)$ and at $b = \delta_R$ for $R_{\mathrm{cr}}(p) \leq R \leq C(p)$ (`fTwo_le_neg_randomCodingExponent`, `exists_fTwo_eq_neg_randomCodingExponent`).

### 4. Maximal vs. Average ML Error Probability (Eq. (2) vs. Eq. (15))

- **Source location**: Section I, Eq. (2) (lines 69–76), Eq. (3) (lines 90–96), and Section II.B, Eq. (15) (line 287).
- **Note**: Line 73 defines $P_{\mathrm{e}}(\mathcal{C}_n, p, R) = \max_{\boldsymbol{x}_i \in \mathcal{C}_n} \mathbf{P}\{\hat{\boldsymbol{x}} \neq \boldsymbol{x}_i \mid \boldsymbol{x}_i\}$ (maximal error over codewords), whereas Eq. (15) analyzes the per-message error probability averaged over uniformly chosen $\boldsymbol{x}_m$ (`expectedAvgMlErrProb`). Because i.i.d. uniform random coding produces two colliding codewords ($\boldsymbol{x}_j = \boldsymbol{x}_k$ for some $j \neq k$) with birthday probability $1 - \frac{(2^n)!/(2^n - M)!}{2^{nM}} \geq 1 - \exp(-M(M - 1)/(2 \cdot 2^n))$ (`errata_max_error_collision_lower_bound`), and any non-injective codebook has maximal ML error probability $1$ on its colliding message, at $p = 1/100$ and $R = 2/5 \in (0, C(1/100))$ (where $2R > \ln 2$) we have $\mathbf{E}_{\mathcal{C}_n}[P_{\mathrm{e}}(\mathcal{C}_n, p)] \to 1$ and $-\frac{1}{n}\ln \mathbf{E}_{\mathcal{C}_n}[P_{\mathrm{e}}(\mathcal{C}_n, p)] \to 0 < E_r(p, R)$ (`errata_max_error_not_tendsto_randomCodingExponent` in [`Errata.lean`](Papers/arxiv_2605_19991/Errata.lean)), while at $R = 9/40 < R_{\mathrm{cr}}(1/100)$ the pairwise collision exponent $\ln 2 - 2R$ is already strictly below $E_r(1/100, 9/40)$ (`errata_max_vs_avg_exponent_gap`). Thus Theorem 1 holds for the ensemble-averaged *average* ML decoding error probability $P_r(n, M_n, p) = \mathbf{E}_{\mathcal{C}_n}[\mathrm{avgMlErrProb}]$ (`tendsto_neg_log_expectedAvgMlErrProb_div_nat` in [`RandomCoding.lean`](Papers/arxiv_2605_19991/RandomCoding.lean)). Note also that Eq. (20) (line 337) replaces $\mathbf{P}\{T(z, M, n) > z^{d_m} \mid d_m\}$ by $I_{\{d_m > r n\}} + O(n^{-M})$, which fails on the upper tail $d_m \leq r n$ for $M \geq 3$ (whenever $\min_{i \neq m} d_i \leq d_m$, one already has $T(z, M, n) > z^{d_m}$); our formalization bypasses Eq. (20) by deriving the exact combinatorial sum `expectedAvgMlErrProb_eq_sum` directly.

### 5. Non-Degenerate Channel Domain ($0 < p < 1/2$)

- **Source location**: Section I (line 47: $0 \leq p \leq 1/2$; Eq. (6), line 116: $0 < p < 1/2$) and Section II, Eq. (11) (line 205: $z = p/q$).
- **Note**: Theorem 1 (`tendsto_neg_log_expectedAvgMlErrProb_div_nat` and `tendsto_neg_log_expectedAvgMlErrProb_codebookSizeOfRate`) is formalized on the open interval $0 < p < 1/2$ matching Eq. (6) and the Section II parameterization $z = p/(1 - p) \in (0, 1)$ where $\ln z < 0$ is well-defined and nonzero (excluding the noiseless endpoint $p = 0$ and useless-channel endpoint $p = 1/2$).

## Source & Attribution

- **Title**: *On the exact decoding error probability exponent of the random coding on BSC*
- **Author(s)**: Marat V. Burnashev
- **Copyright**: Copyright © 2026 Marat V. Burnashev (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2605.19991 (`arXiv:2605.19991v1`); arXiv cs.IT (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Main Results

All declarations live in `namespace Papers.arxiv_2605_19991` and build directly on canonical `Mathlib` (`Real.binEntropy`, `hammingDist`), `TauCeti` (`TauCeti.card_hammingSphere`), and `PaperLib` (`InformationTheory.binarySymmetricChannel`, `InformationTheory.dmcExtend`, `InformationTheory.infoCapacity`, `InformationTheory.mlErrProb`, `InformationTheory.avgMlErrProb`) carriers.

- **Exact Random Coding Error Probability & Main Theorem 1** ([`RandomCoding.lean`](Papers/arxiv_2605_19991/RandomCoding.lean)):
  - `expectedAvgMlErrProb_eq_sum`: derives the exact non-asymptotic identity $P_r(n, M, p) = \sum_{k=0}^n \binom{n}{k} p^k (1 - p)^{n - k} \bigl(1 - (1 - F_n(k))^{M - 1}\bigr)$ over i.i.d. uniform binary codebooks of size $M \geq 1$.
  - `tendsto_neg_log_expectedAvgMlErrProb_div_nat` and `tendsto_neg_log_expectedAvgMlErrProb_codebookSizeOfRate`: prove $-\frac{1}{n} \ln P_r(n, M_n, p) \to E_r(p, R)$ for every $0 < p < 1/2$, $0 \leq R \leq C(p)$, and $M_n \geq 2$ with $(\ln M_n)/n \to R$, where $E_r(p, R) = \ln 2 - 2\ln(\sqrt{1-p} + \sqrt{p}) - R$ for $R \leq R_{\mathrm{cr}}(p)$ and $E_{\mathrm{sp}}(p, R)$ for $R > R_{\mathrm{cr}}(p)$.
- **Critical Rates & Variational Analysis** ([`Analytic.lean`](Papers/arxiv_2605_19991/Analytic.lean)):
  - Proves $0 < R_{\mathrm{cr}}(p) < R_{\mathrm{crit}}(p)$ (`rCr_lt_rCrit`), $\delta_R \leq r_0(p, R) \leq 1/2$ (`deltaOfRate_le_rZero`), unimodality of $f_1(p, b)$, continuity and positivity of $E_r(p, R)$ on $[0, C(p)]$, and the exact variational identity $\max_{b \in [0, 1]} f_2(p, R, b) = -E_r(p, R)$ (`fTwo_le_neg_randomCodingExponent`, `exists_fTwo_eq_neg_randomCodingExponent`).
- **Non-Asymptotic Binomial & Concentration Bounds** ([`BinomialTail.lean`](Papers/arxiv_2605_19991/BinomialTail.lean), [`RandomSum.lean`](Papers/arxiv_2605_19991/RandomSum.lean)):
  - Proves non-asymptotic binomial entropy bounds, symmetric tail bounds for `halfBinomTail`, collision bounds $\frac{1}{2}\min(1, mx) \leq 1 - (1 - x)^m \leq \min(1, mx)$, exact $M = 1$ Theorem 2 concentration (`theorem2_exact_one`), the general-$M$ union-bound concentration inequality (`theorem2_union_bound`), and doubly-exponential lower-tail concentration for $S(z, M, n)$ when $0 < z \leq 1$ (`randomWeightSum_lower_tail_le`).
- **Source Discrepancies** ([`Errata.lean`](Papers/arxiv_2605_19991/Errata.lean), `## Formalization Notes`):
  - Documents and gives compiling counterexamples for the sign typo in the first branch of Eq. (9), the false $(n + 1)^{-M}$ tail bound in Theorem 2 (Eq. (14)), the reversed inequalities in Eq. (6) and Eq. (33), and maximal vs. average ML decoding error probability in Eq. (2) vs. Eq. (15).

## Module Map

| Module | Summary |
|:--- |:--- |
| [`Defs.lean`](Papers/arxiv_2605_19991/Defs.lean) | BSC channel, capacity, critical rates, $\delta_R$, exponents, random codebooks, ML error probabilities |
| [`Analytic.lean`](Papers/arxiv_2605_19991/Analytic.lean) | Critical-rate orderings, $\delta_R \leq r_0$, $f_1$/$f_2$ identities, continuity, variational optimization |
| [`BinomialTail.lean`](Papers/arxiv_2605_19991/BinomialTail.lean) | Binomial coefficient entropy bounds, `halfBinomTail`, multi-codeword collision inequalities |
| [`RandomSum.lean`](Papers/arxiv_2605_19991/RandomSum.lean) | Hamming-weight MGFs, $M = 1$ Theorem 2, general-$M$ union bound, lower-tail concentration |
| [`RandomCoding.lean`](Papers/arxiv_2605_19991/RandomCoding.lean) | Exact ensemble average identity `expectedAvgMlErrProb_eq_sum` and Main Theorem 1 limit |
| [`Errata.lean`](Papers/arxiv_2605_19991/Errata.lean) | Compiling counterexamples for the source discrepancies in `arXiv:2605.19991v1` |
