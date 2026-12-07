# Frequency Sensitive Duplicate Detection Using Multi-Metric Spaces

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Debjyoti Chatterjee and Shashi Bajaj Mukherjee, *Frequency Sensitive Duplicate Detection Using Multi-Metric Spaces* (`arXiv:2602.03904v1`).

## Source & Attribution

- **Title**: *Frequency Sensitive Duplicate Detection Using Multi-Metric Spaces*
- **Author(s)**: Debjyoti Chatterjee, Shashi Bajaj Mukherjee
- **Copyright**: Copyright © 2026 Debjyoti Chatterjee, Shashi Bajaj Mukherjee (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2602.03904 (`arXiv:2602.03904v1`); arXiv math.GM (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` (`## Formalization Notes`) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, algebraic and topological theorems, examples, pairwise algorithm properties, blocking and threshold-based pruning results, and sliding-window streaming results from `arXiv:2602.03904v1` are formalized in Lean 4 under standard Lean axioms. All declarations live strictly inside `namespace Papers.arxiv_2602_03904`.

## Formalization Notes

1. **Multiplicative order-compatibility in Section 4.1 (`main.tex:224-225`, `313-316`, `arXiv:2602.03904v1`)**:
   The Section 4.1 theorem states that $(m(\mathbb{R}), \oplus, \otimes)$ is a commutative semiring and that the lexicographic total order $\le$ is compatible with both $\oplus$ and $\otimes$, with the proof at `main.tex:313-316` assuming $R_c^m \in m(\mathbb{R}^+)$ and deducing $a < b \implies ac < bc$.
   - Without restricting $c$, negative real parts reverse inequalities ($R_0^0 \le R_1^0$ while $R_0^0 \otimes R_{-1}^0 > R_1^0 \otimes R_{-1}^0$), verified by `Papers.arxiv_2602_03904.MultiReal.counterexample_mul_order_compat` and `Papers.arxiv_2602_03904.MultiReal.not_mul_le_mul_right`.
   - Even for non-negative multipliers $R_c^m \ge R_0^0$, when $c = 0$ and $m > 0$ we have $R_0^3 \le R_1^0$ and $R_0^0 \le R_0^2$, yet $R_0^3 \otimes R_0^2 = R_0^6 > R_0^0 = R_1^0 \otimes R_0^2$, verified by `Papers.arxiv_2602_03904.MultiReal.counterexample_mul_order_compat_nonneg` and `Papers.arxiv_2602_03904.MultiReal.not_mul_le_mul_right_of_nonneg`.
   - The sharp repaired characterization is proved in `Papers.arxiv_2602_03904.MultiReal.mul_le_mul_right_of_pos_val`, `Papers.arxiv_2602_03904.MultiReal.mul_le_mul_left_of_pos_val`, and `Papers.arxiv_2602_03904.MultiReal.mul_le_mul_right_of_nonneg_iff`: for $R_c^m \ge R_0^0$, multiplication preserves $\le$ if and only if $c > 0$ or $m = 0$ (i.e. $R_c^m = R_0^0$).

2. **Boundary inequality in $m(\mathbb{R}^+)$ and open-ball radii (`main.tex:183-185`, `401-420`, `arXiv:2602.03904v1`)**:
   Section 4, Definition 1 (`main.tex:184`) defines $R_a^k \in m(\mathbb{R}^+)$ via $a > 0$, whereas Sections 5–7 (`main.tex:329, 335, 356, 377, 584, 737`) require $0_m = R_0^0 \in m(\mathbb{R}^+)$ and $R_0^{f(k,\ell)} \in m(\mathbb{R}^+)$ as multi-metric values and thresholds (`Papers.arxiv_2602_03904.NonnegMultiReal.zero_not_strict_pos_val_and_nonneg`).
   - We define `NonnegMultiReal` as $\{x \in m(\mathbb{R}) \mid 0_m \le x\}$, proved equivalent to $0 \le a$ (`Papers.arxiv_2602_03904.NonnegMultiReal.nonneg_iff`), for multi-metric codomains and duplicate thresholds.
   - In Section 5 Definitions 6–7 (`main.tex:401-420`), open-set radii require $0 < r.\mathrm{val}$ (matching the literal $a > 0$ condition of `main.tex:184`), ensuring every open ball contains its center (`Papers.arxiv_2602_03904.MultiMetric.self_mem_openBall_of_pos_val`) and that the multi-metric topology is genuinely non-trivial (`Papers.arxiv_2602_03904.MultiMetric.realLiftMultiMetric_nontrivial_topology`). By contrast, `Papers.arxiv_2602_03904.MultiMetric.openBall_zero` and `Papers.arxiv_2602_03904.MultiMetric.openBall_ofNatMult_one` show $B_d(p, R_0^0) = \emptyset$ and $B_d(p, R_0^1) = \{p\}$, so permitting $r.\mathrm{val} = 0$ radii would collapse $\tau_d$ to the discrete topology on $M_{pt}$.

3. **Arithmetic totals in Section 7 and Section 7.6 examples (`main.tex:611-624`, `947-999`, `arXiv:2602.03904v1`)**:
   - In Section 7 (`main.tex:611-624`), for $T_i = \{a_1^2, a_2^1, a_3^3\}$ and $T_j = \{a_1^1, a_2^2, a_3^2\}$, line 622 evaluates $|3 - 2|$ as $|3 - 1| = 2$ and sums to $R_0^4$ rather than $R_0^3$. With $\varepsilon = R_0^2$, the inequality $\delta(T_i, T_j) = R_0^3 > \varepsilon$ and the non-duplicate classification still hold (`Papers.arxiv_2602_03904.numericalExample_not_duplicate`).
   - In Section 7.6 (`main.tex:947, 982, 991-999`), for $T_1 = \{a^1, b^2, c^0\}$ and $T_3 = \{a^0, b^2, c^1\}$ with $\varepsilon = R_0^2$, lines 993–994 sum $R_0^1 + R_0^0 + R_0^1$ as $R_0^3$ instead of $R_0^2$ and write $\delta(T_3, T_1) > \varepsilon$. In fact $\delta(T_3, T_1) = R_0^2 = \varepsilon$, so the strict criterion $\delta(T_3, T_1) < \varepsilon$ still fails and $T_3$ is still not flagged as a duplicate (`Papers.arxiv_2602_03904.streamingExample_steps`, `Papers.arxiv_2602_03904.streamingExample_streamingStep`).

## Module Map

- `Papers/arxiv-2602.03904.lean`: root module importing all formalization components.
- `Papers/arxiv-2602.03904/Multisets.lean`: multisets, bounded multiset spaces $[X]^w$, multiset operations ($\cup, \cap, \oplus, \ominus$, indexed unions/intersections, complements in $[X]^w$), and multi points $P_x^k$ and $M_{pt}$ (Sections 2.1 and 3).
- `Papers/arxiv-2602.03904/MultiReal.lean`: multi-real numbers $m(\mathbb{R})$, lexicographic total order, commutative semiring structure $(m(\mathbb{R}), \oplus, \otimes)$, additive order compatibility, multiplicative order-compatibility disproofs and sharp characterization, and the non-negative multi-real cone $m(\mathbb{R}^+)$ (Section 4).
- `Papers/arxiv-2602.03904/MultiMetric.lean`: multi-metric spaces $(M, d)$, discrete and classical-metric lift multi-metrics (Examples 1 and 2), open balls $B_d(P_x^i, R_r^k)$, open submultisets $\tau_d$, boundary sharpness lemmas, topological non-triviality witness, and the proof that $\tau_d$ forms a topology on submultisets of $M$ and induces an open-ball topology on $M_{pt}$ (Section 5).
- `Papers/arxiv-2602.03904/DuplicateDetection.lean`: multiset record representation, multi-metric duplicate detection criterion $\delta(T_i, T_j) < \varepsilon$, compatibility with classical Hamming distance, support-collapse and numerical/analytical examples, pairwise detection algorithm (`detectDuplicates`) with soundness/completeness and exact $\binom{n}{2}$ comparison count, blocking soundness and non-vacuity, threshold-based partial-sum pruning ($\delta_Y(T_i, T_j) \ge \varepsilon \implies \neg(\delta(T_i, T_j) < \varepsilon)$), and sliding-window streaming duplicate detection (Sections 6 and 7).
