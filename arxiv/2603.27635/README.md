# Sharp Hausdorff Dimension Bounds for Sets with Bounded and Growing Digits in $N$-expansions (`arXiv:2603.27635`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The notes below record mathematical statement and proof discrepancies observed in the compiled LaTeX source `Chitu_Sebe_Lascu_2025_v2.tex` (`arXiv:2603.27635v1`), together with compiling Lean counterexamples and repaired arguments inside `Papers.arxiv_2603_27635`.

### 1. Section 1 (line 114): Inclusion Claim $F_{\alpha,N} \subseteq F_N$

- **Compiled claim (`arXiv:2603.27635v1`, Section 1, line 114)**: After defining $F_N$ (Eq. (1.2)) and $F_{\alpha,N}$ (Eq. (1.3)), the source states: *"Clearly, $F_{\alpha,N} \subseteq F_N$ for all $\alpha \geq N$."*
- **Issue**: Numbers in $F_{\alpha,N}$ are only required to satisfy $\varepsilon_n(x) \ge \alpha$ for all $n \ge 1$; their digits need not diverge to $\infty$. In particular, for any integer $d \ge \max(N, \lceil\alpha\rceil)$, the quadratic irrational fixed point $x_d = (\sqrt{d^2 + 4N} - d)/2$ has constant $N$-expansion digits $\varepsilon_n(x_d) = d$, so $x_d \in F_{\alpha,N} \setminus F_N$. (Indeed, $\dim_H(F_{\alpha,N}) > 1/2 = \dim_H(F_N)$ for large $\alpha$ by Theorem 1.2.)
- **Counterexample**: `Papers.arxiv_2603_27635.not_uniformLargeDigitsSet_subset_growingDigitsSet` in `Papers/arxiv_2603_27635/Convergents.lean`, proving `¬ (uniformLargeDigitsSet N α ⊆ growingDigitsSet N)` for every $N \ge 1$ and $\alpha \in \mathbb{R}$ via `constantDigitPoint N (max N ⌈α⌉₊)`.
- **Formalization**: For $\dim_H(F_N) = 1/2$ (`dimH_growingDigitsSet`), the valid reverse relation used in the upper bound is
  $$F_N \subseteq \bigcup_{k \in \mathbb{N}} T_N^{-k}(F_{\alpha,N}),$$
  proved in `growingDigitsSet_subset_iUnion_preimage_uniformLargeDigitsSet` (`Basic.lean`), where each preimage $T_N^{-k}(F_{\alpha,N})$ is covered by countably many 1-Lipschitz Möbius images $M_k(F_{\alpha,N})$.

### 2. Section 4.1 (lines 487–491): Uniform Order Splitting in the Proof of Lemma 4.2

- **Compiled proof step (`arXiv:2603.27635v1`, Section 4.1, Proof of Lemma 4.2, lines 487–491)**: Given an open/arbitrary set $U$ intersecting $E_M$, the proof asks to choose a single uniform order $n \ge 1$ such that all fundamental intervals of order $n$ in $E_M$ have diameter $< |U|$ while all fundamental intervals of order $n - 1$ have diameter $\ge |U|$.
- **Issue**: Fundamental interval lengths vary significantly with the digit sequence at the same depth. For $N = 1$, $M = 2$, and $|U| = 1/4$:
  - at $n = 1$, the digit $1$ gives $|I_1(1)| = 1 / (1 \cdot 2) = 1/2 > 1/4$;
  - at $n = 2$, the digit $2$ gives $|I_1(2)| = 1 / (2 \cdot 3) = 1/6 < 1/4$;
  - for $n \ge 3$, the constant word $(2, \dots, 2)$ of length $n - 1 \ge 2$ satisfies $q_{n-1} \ge 2^{n-1} \ge 4$, so $|I_{n-1}(2, \dots, 2)| \le q_{n-1}^{-2} \le 1/16 < 1/4$.
  Hence no single order $n \ge 1$ satisfies both inequalities simultaneously.
- **Counterexample**: `Papers.arxiv_2603_27635.not_exists_uniform_order_diam_split` in `Papers/arxiv_2603_27635/DistributionCovering.lean`.
- **Formalization**: Replace the uniform depth $n$ with a branch-wise Moran stopping depth $n(\omega) := \min\{n \ge 1 : |I_n(\omega|_n)| \le |U|\}$ (`moran_bound_digitRangeSet` in `DistributionCovering.lean`). Along every infinite branch $\omega \in \{A, \dots, B\}^{\mathbb{N}}$, Proposition 3.3(iii) ensures $\frac{N}{3B^2}|U| < |I_{n(\omega)}(\omega|_{n(\omega)})| \le |U|$, which yields the same uniform bound $3 \cdot \frac{3B^2}{N} + 2$ on the number of intersecting stopping intervals and proves Lemma 4.2 as stated (`le_dimH_boundedDigitsSet_of_sum_rpow_ge` and `le_dimH_digitRangeSet_of_sum_rpow_ge`).

### 3. Section 4.1 (line 585): Decay Rate $|I_n| \le N^{-n} \to 0$ for $N = 1$ in the Proof of Lemma 4.3

- **Compiled proof step (`arXiv:2603.27635v1`, Section 4.1, Proof of Lemma 4.3, line 585)**: To prove $\mathrm{diam}(I_n) \to 0$ as $n \to \infty$, the proof writes $|I_n| \le N^n / q_n^2 \le N^n / N^{2n} = N^{-n} \to 0$.
- **Issue**: When $N = 1$, $N^{-n} = 1$ for all $n \in \mathbb{N}$ and does not converge to $0$.
- **Counterexample**: `Papers.arxiv_2603_27635.not_tendsto_inv_pow_one` in `Papers/arxiv_2603_27635/DistributionCovering.lean`.
- **Formalization**: Use Lemma 3.1(iii) (`pow_mul_two_pow_pred_le_sq_nExpansionDen` in `Convergents.lean`), which gives $q_n^2 \ge N^n \cdot 2^{n-1}$ for all $N \ge 1$, whence $|I_n| \le N^n / q_n^2 \le 2^{-(n-1)} \to 0$ uniformly for all $N \ge 1$ (`diam_fundamentalInterval_le_inv_two_pow` in `FundamentalIntervals.lean`). Lemma 4.3 holds as stated (`dimH_boundedDigitsSet_le_of_sum_rpow_le`).

### 4. Section 5 (lines 959 and 976–979): Half-Tail Inequality in the Proof of Theorem 5.2

- **Compiled proof step (`arXiv:2603.27635v1`, Section 5, Proof of Theorem 5.2, Steps 4–5, lines 959 and 976–979)**: With $t = 1 / \log(\alpha + 2)$ and $s = (1 + t)/2$, after restricting to a finite range $k \in [\alpha, \beta]$ chosen so that $\sum_{k=\alpha}^{\beta} k^{-2s} \ge \frac{1}{2} \sum_{k=\alpha}^{\infty} k^{-2s}$, the proof claims that Eq. (5.12):
  $$N^s 3^{-s} \cdot \frac{\alpha^{-t}}{2t} \ge 1$$
  holds for all $\alpha$ satisfying $\log(\alpha - 1) > \exp(1 + N)$, estimating the logarithm by $t \log\alpha < 2$ and $-\log t > 1 + N$ at lines 976–979 to get $\frac{1}{2}\log\frac{N}{3} + N - \log 2 - 1$.
- **Issue**: At $N = 1$, $\frac{1}{2}\log\frac{1}{3} + 1 - \log 2 - 1 = -\frac{1}{2}\log 3 - \log 2 < 0$, and in fact the half-tail inequality (5.12) itself fails for $N = 1$ and $\alpha = 1620$: $\log(1619) \approx 7.38956 > e^2 \approx 7.38906$, yet with $t = 1/\log(1622) \approx 0.13530$, $s \approx 0.56765$, one has $1^s \cdot 3^{-s} \cdot 1620^{-t} / (2t) \approx 0.729 < 1$.
- **Counterexample**: `Papers.arxiv_2603_27635.not_half_tail_ineq_one_1620` in `Papers/arxiv_2603_27635/GrowingDigits.lean`.
- **Formalization**: Avoid halving the infinite tail first. Because $\sum_{k \ge \lceil\alpha\rceil} k^{-2s} \ge \lceil\alpha\rceil^{-t}/t > (\alpha + 2)^{-t}/t = e^{-1}/t$, the full tail satisfies
  $$N^s 3^{-s} \sum_{k=\lceil\alpha\rceil}^{\infty} k^{-2s} > \frac{1}{2} e^1 > 1$$
  whenever $1 \le N \le \alpha$ and $\log(\alpha - 1) > \exp(1 + N)$ (using $s < 3/5$, $3^{-s} > 1/2$, and $1/t = \log(\alpha + 2) > e^2$). Choosing a finite truncation $\beta \ge \lceil\alpha\rceil$ whose partial sum exceeds $1 / (N^s 3^{-s})$ then yields Theorem 5.2 as stated (`lower_bound_dimH_uniformLargeDigitsSet`).

## Source & Attribution

- **Title**: *Sharp Hausdorff Dimension Bounds for Sets with Bounded and Growing Digits in $N$-expansions*
- **Author(s)**: Andreea Catalina Chitu, Gabriela Ileana Sebe, Dan Lascu
- **Copyright**: Copyright © 2026 Andreea Catalina Chitu, Gabriela Ileana Sebe, Dan Lascu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2603.27635 (`arXiv:2603.27635v1`); arXiv math.NT (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All mathematical results from Sections 1–5 of `arXiv:2603.27635v1` (`Chitu_Sebe_Lascu_2025_v2.tex`) are formalized inside `namespace Papers.arxiv_2603_27635` and proved unconditionally **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero extra axioms. Section 6 ("Open Problems") poses open research problems rather than theorems and is outside the scope of proved results.

Four minor mathematical discrepancies identified in the source preprint during formalization—along with compiling Lean counterexamples and adjusted formulations—are documented in `## Formalization Notes`. In particular, the Good-type bounds in Theorems 5.1, 5.2, and 1.2 explicitly retain the condition `(N : ℝ) ≤ α` from the definition of $F_{\alpha,N}$ in Eq. (1.3) alongside `Real.exp (1 + N) < Real.log (α - 1)`, which is equivalent to the real-logarithm domain condition `1 < α` under the hypothesis `Real.exp (1 + N) < Real.log (α - 1)`.

## Module Map

- **`Papers/arxiv_2603_27635.lean`**: Umbrella module re-exporting the full formalization.
- **`Papers/arxiv_2603_27635/Basic.lean`**: Defines the $N$-expansion transformation `nExpansionMap` ($T_N$), the extended digit valuation `nExpansionEta` ($\eta$), the digit sequence `nExpansionDigit` ($\varepsilon_n$), and the irrational digit-restricted sets `boundedDigitsSet` ($E_M$), `digitRangeSet` ($F_{A,B}$), `growingDigitsSet` ($F_N$), and `uniformLargeDigitsSet` ($F_{\alpha,N}$), together with `growingDigitsSet_subset_iUnion_preimage_uniformLargeDigitsSet`.
- **`Papers/arxiv_2603_27635/Convergents.lean`**: Develops convergent numerators `nExpansionNum` and denominators `nExpansionDen`, the determinant identity `nExpansion_det` ($p_{n-1} q_n - p_n q_{n-1} = (-N)^n$), Möbius maps `nExpansionMobius`, the representation `eq_nExpansionMobius_iterate`, irrationality descent `irrational_of_forall_iterate_mem_Ioo`, quadratic-irrational constant-digit witnesses `constantDigitPoint`, the counterexample `not_uniformLargeDigitsSet_subset_growingDigitsSet`, and Lemma 3.1 (`mul_nExpansionDen_pred_le`, `pow_le_nExpansionDen`, `two_mul_rpow_le_nExpansionDen`).
- **`Papers/arxiv_2603_27635/FundamentalIntervals.lean`**: Formalizes fundamental intervals `fundamentalInterval` (Definition 3.2), endpoint formulas (3.1) (`fundamentalInterval_eq_Ioo_inter_irrational`), Proposition 3.3 (`diam_fundamentalInterval`, `fundamentalInterval_diam_bounds`, `fundamentalInterval_diam_ratio_bounds`), uniform decay `diam_fundamentalInterval_le_inv_two_pow`, 1-Lipschitz Möbius branches `lipschitzOnWith_nExpansionMobius`, sibling separation `fundamentalIntervalClosed_sep_of_add_two_le`, and symbolic coding `digitSeqToReal`.
- **`Papers/arxiv_2603_27635/DistributionCovering.lean`**: Proves the classical Mass Distribution Principle (Theorem 4.1: `mass_distribution_principle`, `mass_distribution_principle_euclidean`), Lemma 4.2 (`le_dimH_digitRangeSet_of_sum_rpow_ge`, `le_dimH_boundedDigitsSet_of_sum_rpow_ge`) using a weak cluster-point Borel measure and a branch-wise Moran stopping cutset, Lemma 4.3 (`dimH_digitRangeSet_le_of_sum_rpow_le`, `dimH_boundedDigitsSet_le_of_sum_rpow_le`), and the counterexamples `not_exists_uniform_order_diam_split` and `not_tendsto_inv_pow_one`.
- **`Papers/arxiv_2603_27635/BoundedDigits.lean`**: Proves Theorem 4.4 (`lower_bound_dimH_boundedDigitsSet`), Theorem 4.5 (`upper_bound_dimH_boundedDigitsSet`), and Theorem 1.1 / Corollary 4.6 (`dimH_boundedDigitsSet_bounds`).
- **`Papers/arxiv_2603_27635/GrowingDigits.lean`**: Proves Theorem 5.1 (`upper_bound_dimH_uniformLargeDigitsSet`), Theorem 5.2 (`lower_bound_dimH_uniformLargeDigitsSet`), Theorem 1.2 / Corollary 5.3 (`dimH_uniformLargeDigitsSet_bounds`, `tendsto_dimH_uniformLargeDigitsSet`), the exact dimension `dimH_growingDigitsSet` ($\dim_H(F_N) = 1/2$), and the half-tail counterexample `not_half_tail_ineq_one_1620`.

## Paper Results Inventory

| Paper Reference | Description | Lean Declaration(s) |
|:--- |:--- |:--- |
| Sec. 1, Eq. (1.1) | Bounded-digit set $E_M$ | `boundedDigitsSet` |
| Sec. 1, Eqs. (1.2), (1.3) | Growing and uniformly large digit sets $F_N$, $F_{\alpha,N}$ | `growingDigitsSet`, `uniformLargeDigitsSet` |
| Sec. 1, Thm. 1.1 & Sec. 4.2, Cor. 4.6 | Two-sided Jarník-type bounds for $\dim_H(E_M)$ | `dimH_boundedDigitsSet_bounds` |
| Sec. 1, Thm. 1.2 & Sec. 5, Cor. 5.3 | Good-type bounds and $\lim_{\alpha\to\infty}\dim_H(F_{\alpha,N})=1/2$ | `dimH_uniformLargeDigitsSet_bounds`, `tendsto_dimH_uniformLargeDigitsSet` |
| Abstract & Sec. 1 | Exact Hausdorff dimension $\dim_H(F_N) = 1/2$ | `dimH_growingDigitsSet` |
| Sec. 2.1, Def. 2.1 | $N$-expansion map $T_N$, digit map $\eta$, digits $\varepsilon_n$ | `nExpansionMap`, `nExpansionEta`, `nExpansionDigit` |
| Sec. 2.1, Eqs. (2.1)–(2.3) | Convergents $p_n, q_n$ and determinant identity $(-N)^n$ | `nExpansionNum`, `nExpansionDen`, `nExpansion_det` |
| Sec. 3, Lemma 3.1(i)–(iii) | Denominator growth bounds ($N q_{n-1}$, $N^n$, $(2N)^{(n-1)/2}$) | `mul_nExpansionDen_pred_le`, `pow_le_nExpansionDen`, `two_mul_rpow_le_nExpansionDen` |
| Sec. 3, Def. 3.2 & Eq. (3.1) | Fundamental intervals $I_n$ and endpoint formulas | `fundamentalInterval`, `fundamentalInterval_eq_Ioo_inter_irrational` |
| Sec. 3, Prop. 3.3(i)–(iii) | Exact length, bounds, and child/parent length ratios | `diam_fundamentalInterval`, `fundamentalInterval_diam_bounds`, `fundamentalInterval_diam_ratio_bounds` |
| Sec. 4.1, Thm. 4.1 | Classical Mass Distribution Principle | `mass_distribution_principle`, `mass_distribution_principle_euclidean` |
| Sec. 4.1, Lemma 4.2 | Mass distribution principle for $E_M$ and $F_{A,B}$ | `le_dimH_boundedDigitsSet_of_sum_rpow_ge`, `le_dimH_digitRangeSet_of_sum_rpow_ge` |
| Sec. 4.1, Lemma 4.3 | Covering argument for $E_M$ and $F_{A,B}$ | `dimH_boundedDigitsSet_le_of_sum_rpow_le`, `dimH_digitRangeSet_le_of_sum_rpow_le` |
| Sec. 4.2, Thm. 4.4 | Improved lower bound for $\dim_H(E_M)$ ($M > 2N+1$) | `lower_bound_dimH_boundedDigitsSet` |
| Sec. 4.2, Thm. 4.5 | Improved upper bound for $\dim_H(E_M)$ ($M > N$) | `upper_bound_dimH_boundedDigitsSet` |
| Sec. 5, Thm. 5.1 | Good-type upper bound for $\dim_H(F_{\alpha,N})$ | `upper_bound_dimH_uniformLargeDigitsSet` |
| Sec. 5, Thm. 5.2 | Good-type lower bound for $\dim_H(F_{\alpha,N})$ | `lower_bound_dimH_uniformLargeDigitsSet` |
