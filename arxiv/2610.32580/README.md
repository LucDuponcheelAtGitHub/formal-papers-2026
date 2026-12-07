# New Approaches to the Erdős Distinct Subset Sums Problem

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

Source inspected: Aren Hasratyan and Miklós Ruszinkó, *New approaches to the Erdős Distinct Subset
Sums Problem*, `arXiv:2610.32580v1` (`main-3.tex`). All Lean
declarations referenced below reside in `namespace Papers.arxiv_2610_32580`.

---

### 1. Boundary Condition $n \ge 2$ in Theorem 1 and Lemma 2

- **Source location**: `arXiv:2610.32580v1`, `main-3.tex`, Section 2, Theorem 1
  (lines 117–122) and Lemma 2 (lines 167–183).
- **Note**: Theorem 1 states that if $a_1 < a_2 < \cdots < a_n$ are positive integers with
  distinct subset sums, then
  $$a_n \ge 2 \binom{n - 1}{\lfloor (n - 1) / 2 \rfloor}.$$
  Throughout Section 2, the proof implicitly assumes $n \ge 2$ (writing $|\mathcal{F}| = 2^{n-2}$
  in Lemma 2, referencing $a_{n-1}$ on lines 215–232, and dividing by $\sqrt{n - 1}$ on line 305).
  At the degenerate singleton case $n = 1$, the set $A = \{1\}$ consists of a positive integer with
  distinct subset sums ($\emptyset \mapsto 0$, $\{1\} \mapsto 1$), yet $a_1 = 1$ while
  $2 \binom{1 - 1}{\lfloor (1 - 1) / 2 \rfloor} = 2 \binom{0}{0} = 2$.
- **Lean counterexample**: `Papers.arxiv_2610_32580.isPosSumDistinctSeq_singleton_one` and
  `Papers.arxiv_2610_32580.singleton_one_lt_two_mul_choose` (`Papers/arxiv_2610_32580/Defs.lean`
  and `Papers/arxiv_2610_32580/LargestElement.lean`; see also
  `Papers.arxiv_2610_32580.card_lowerHalfSubsets_singleton_one`).
- **Sharp amended statement**: `Papers.arxiv_2610_32580.IsPosSumDistinctSeq.two_mul_choose_le_last`
  and `Papers.arxiv_2610_32580.IsPosSumDistinct.two_mul_choose_le_max'` prove the exact bound for
  all $n \ge 2$ (and `Papers.arxiv_2610_32580.IsPosSumDistinctSeq.ite_two_mul_choose_le_last`
  covers all $n \ge 1$).

---

### 2. Omitted $a_n = o(2^n)$ Hypothesis in Section 3 (Theorem 2 and Lines 416–436)

- **Source location**: `arXiv:2610.32580v1`, `main-3.tex`, Section 3, Theorem 2
  (lines 330–339) and its proof (lines 416–436).
- **Note**: In Section 2 (line 126), the authors observe that if $a_n = \Omega(2^n)$ then
  Theorem 1 holds immediately, so one may assume $a_n = o(2^n)$. In Section 3, however, Theorem 2
  states unconditionally for all positive sum-distinct sequences $a_1 < \cdots < a_n$ that
  $$a_{n-1} \ge \left(\frac{2}{\sqrt{3}} - o(1)\right) \frac{2^{n-1}}{\sqrt{n - 1}},$$
  and lines 416–436 assert that
  $$4 a_n^2 \sum_{i > j} \left\lfloor \frac{i - j}{a_n} \right\rfloor^2
    \ge (1 - o(1)) \frac{2^{4(n-1)}}{3}, \qquad
    \sum_{i=1}^{n-1} a_i^2 \ge (1 - o(1)) \frac{2^{2n}}{3}.$$
  Unlike Theorem 1 (where $a_n$ itself is bounded below, so large $a_n$ only helps), the prefix
  sum of squares $\sum_{i=1}^{n-1} a_i^2$ and $a_{n-1}$ are unaffected when $a_n$ is chosen large:
  1. For the positive sum-distinct set $A_n = \{1, 2, 4, \dots, 2^{n-2}, 2^n\}$
     (`Papers.arxiv_2610_32580.shiftedTwoPowSeq`, $n \ge 2$), $a_n = 2^n > 2^{n-1}$, so every
     index difference $i - j < 2^{n-1}$ satisfies $\lfloor (i - j) / a_n \rfloor = 0$. Consequently
     the floor-square sum vanishes identically and
     $$\sum_{i=1}^{n-1} a_i^2 = \sum_{j=0}^{n-2} 4^j = \frac{2^{2n-2} - 1}{3} < \frac{2^{2n}}{12},$$
     which is bounded away from $\frac{2^{2n}}{3}$ by a factor of $4$ for every $n \ge 2$.
  2. More generally, any positive sum-distinct sequence $b_1 < \cdots < b_m$ can be extended to an
     $(m + 1)$-element positive sum-distinct sequence by appending $b_{m+1} = 1 + \sum_{i=1}^m b_i$
     (`Papers.arxiv_2610_32580.IsPosSumDistinctSeq.snoc_of_gt_sum`), making $b_m$ the
     second-largest element of the extended sequence. Thus an unconditional bound
     $a_{n-1} \ge (c - o(1)) \frac{2^{n-1}}{\sqrt{n-1}}$ for all sum-distinct $n$-tuples is
     logically equivalent to the universal largest-element bound
     $b_m \ge (c - o(1)) \frac{2^m}{\sqrt{m}}$ for all sum-distinct $m$-tuples. In the literature,
     the sharpest unconditionally proved asymptotic constant is
     $\sqrt{2/\pi} \approx 0.7979 < 2/\sqrt{3} \approx 1.1547$ (Dubroff, Fox, and Xu 2021), while
     whether $b_m \ge (2/\sqrt{3} - o(1)) \frac{2^m}{\sqrt{m}}$ — or $b_m \ge c_0 2^m$ for an
     absolute constant $c_0 > 0$ (Erdős's distinct subset sums conjecture) — holds for all
     sum-distinct $m$-tuples remains open.
- **Lean counterexample and equivalence proof**: In `Papers/arxiv_2610_32580/SecondLargestElement.lean`
  (with `isPosSumDistinctSeq_shiftedTwoPowSeq` in `Papers/arxiv_2610_32580/Defs.lean`):
  - `Papers.arxiv_2610_32580.isPosSumDistinctSeq_shiftedTwoPowSeq` proves
    $A_n = \{1, 2, \dots, 2^{n-2}, 2^n\}$ is a strictly increasing sequence of positive integers
    with distinct subset sums for every $n \ge 1$.
  - `Papers.arxiv_2610_32580.pairFloorSqSum_shiftedTwoPowSeq_eq_zero`,
    `Papers.arxiv_2610_32580.three_mul_sum_sq_init_shiftedTwoPowSeq_add_one`,
    `Papers.arxiv_2610_32580.sum_sq_init_shiftedTwoPowSeq_lt_div_twelve`, and
    `Papers.arxiv_2610_32580.not_exists_tendsto_zero_forall_sum_sq_init_ge_div_three` refute the
    unconditional $(1 - o(1)) 2^{2n} / 3$ inequality on line 434.
  - `Papers.arxiv_2610_32580.eventually_second_last_ge_iff_eventually_last_ge` proves the exact
    equivalence between any unconditional asymptotic lower bound on $a_{n-1}$ and the corresponding
    universal asymptotic lower bound on $b_m$.
- **Sharp amended statements and regime note**: In `Papers/arxiv_2610_32580/SecondLargestElement.lean`,
  both the unconditional quantitative inequalities retaining the explicit $a_n / 2^n$ remainder
  term and the conditional asymptotic $2 / \sqrt{3}$ lower bounds under $a_n = o(2^n)$ are proved
  under standard Lean axioms:
  - `Papers.arxiv_2610_32580.IsPosSumDistinctSeq.sum_sq_init_ge` and
    `Papers.arxiv_2610_32580.IsPosSumDistinctSeq.mul_sq_second_last_ge`: unconditionally for all
    $n \ge 2$ and all positive sum-distinct sequences $a_1 < \cdots < a_n$,
    $$\left(1 - \frac{14 a_n}{2^n}\right) \frac{2^{2n}}{3} \le \sum_{i=1}^{n-1} a_i^2 \le (n - 1) a_{n-1}^2.$$
  - `Papers.arxiv_2610_32580.IsPosSumDistinctSeq.second_last_ge_of_last_le`: conditionally
    whenever $14 a_n \le 2^n$,
    $$a_{n-1} \ge \sqrt{1 - \frac{14 a_n}{2^n}} \cdot \frac{2}{\sqrt{3}} \frac{2^{n-1}}{\sqrt{n - 1}}.$$
  - `Papers.arxiv_2610_32580.exists_tendsto_zero_second_last_ge_of_subexponential`,
    `Papers.arxiv_2610_32580.exists_tendsto_zero_second_last_ge_two_pow_of_subexponential`,
    `Papers.arxiv_2610_32580.exists_pos_second_last_ge`, and
    `Papers.arxiv_2610_32580.exists_pos_second_largest_ge_of_isPosSumDistinct`:
    the $(2/\sqrt{3} - o(1)) \frac{2^{n-1}}{\sqrt{n-1}}$ lower bound conditional on the
    subexponential regime $a_n = o(2^n)$ (equivalently $a_n \le \eta 2^n$ with $\eta \to 0$).
    Note that an infinite family of positive sum-distinct sets satisfies $a_n = o(2^n)$ if and only
    if Erdős's open conjecture $a_n = \Omega(2^n)$ fails (and whether any finite sum-distinct set
    satisfies $14 a_n \le 2^n$ is likewise open, as Bohman's upper-bound construction has
    $a_n < 0.22002 \cdot 2^n$).

## Source & Attribution

- **Title**: *New approaches to the Erdős Distinct Subset Sums Problem*
- **Author(s)**: Aren Hasratyan, Miklós Ruszinkó
- **Copyright**: Copyright © 2026 Aren Hasratyan, Miklós Ruszinkó (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2610.32580 (`arXiv:2610.32580v1`, 2026-10-23; `main-3.tex`); arXiv math.CO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Scope**: Section 2 (Theorem 1, Lemmas 1–3, central-binomial asymptotics, and the odd-$n$ Catalan identity) and Section 3's Lemma 4 plus the quantitative floor-square inequality
  $(1 - 14 a_n / 2^n) (2^{2n} / 3) \le \sum_{i=1}^{n-1} a_i^2 \le (n - 1) a_{n-1}^2$ hold unconditionally for all positive sum-distinct sets ($n \ge 2$). Section 3's asymptotic Theorem 2 lower bound $a_{n-1} \ge (2/\sqrt{3} - o(1)) 2^{n-1}/\sqrt{n-1}$ (and its explicit square-root specialization under $14 a_n \le 2^n$) is conditional on the subexponential growth hypothesis $a_n = o(2^n)$ from Section 2 — a regime that is inhabited by an infinite family if and only if Erdős's open conjecture $a_n = \Omega(2^n)$ fails (Bohman's best known upper bound satisfies $a_n < 0.22002 \cdot 2^n$; see `## Formalization Notes`).

## Mathematical Overview

This directory formalizes all compiled sections of `arXiv:2610.32580v1` (`main-3.tex`), including Harper's vertex-isoperimetric theorem on the Boolean cube (proved under standard Lean axioms in `PaperLib.Combinatorics.SetFamily.HarperIsoperimetry`) and the Wallis central-binomial estimates (from `PaperLib.Combinatorics.Enumerative.CentralBinomial`) invoked in Section 2:

1. **Theorem 1 and Section 2 (`LargestElement.lean`, `Defs.lean`, unconditional)**: For every strictly increasing sequence of $n \ge 2$ positive integers $a_1 < a_2 < \cdots < a_n$ with distinct subset sums,
   $$a_n \ge 2 \binom{n - 1}{\lfloor (n - 1) / 2 \rfloor}.$$
   This includes Lemma 1 (pigeonhole spacing modulo $a_n$), Lemma 2 ($|\mathcal{F}| = 2^{n-2}$ via complement pairing $t_i + t_{2^{n-1}+1-i} = T$), the half-cube vertex-isoperimetric step and symmetric midpoint-window bounds around $T / 2$, Lemma 3 (at most $a_n$ prefix subset sums in $(T / 2 - a_n, T / 2 + a_n)$), the central-binomial asymptotic consequence $a_n \ge (\sqrt{2/\pi} - o(1)) 2^n / \sqrt{n-1} \ge (\sqrt{2/\pi} - o(1)) 2^n / \sqrt{n}$, explicit non-asymptotic Wallis bounds, and the exact odd-$n$ Catalan identity
   $$2 \binom{n - 1}{\lfloor (n - 1) / 2 \rfloor} - \binom{n}{\lfloor n / 2 \rfloor} = C_{(n - 1)/2} > 0.$$
2. **Theorem 2, Lemma 4, and Section 3 (`SecondLargestElement.lean`)**: Unconditional exact first-moment, second-moment, and pairwise squared-difference identities
   $$\frac{2^{2(n-1)}}{4} \sum_{i=1}^{n-1} a_i^2 = \sum_{i > j} (t_i - t_j)^2,$$
   the iterated floor lower bound $t_i - t_j \ge 2 a_n \lfloor (i - j) / a_n \rfloor$, the unconditional quantitative estimate
   $$\left(1 - \frac{14 a_n}{2^n}\right) \frac{2^{2n}}{3} \le \sum_{i=1}^{n-1} a_i^2 \le (n - 1) a_{n-1}^2$$
   valid for all $n \ge 2$ without growth assumptions on $a_n$, the conditional explicit bound under $14 a_n \le 2^n$ and conditional asymptotic lower bound
   $$a_{n-1} \ge \left(\frac{2}{\sqrt{3}} - o(1)\right) \frac{2^{n-1}}{\sqrt{n - 1}}$$
   under the subexponential hypothesis $a_n = o(2^n)$ (applying to hypothetical counterexample sequences to Erdős's open $a_n = \Omega(2^n)$ conjecture; see `## Formalization Notes` for the counterexample when $a_n = \Omega(2^n)$), and the constant comparison $\sqrt{2/\pi} < 2/\sqrt{3}$.

## Section-to-Module Mapping

All paper-local declarations below are in `namespace Papers.arxiv_2610_32580`:

| Source section (`main-3.tex`) | Module | Key Lean declarations (`Papers.arxiv_2610_32580.*`) |
|:--- |:--- |:--- |
| Section 1 & Section 2 setup (lines 71–115): sum-distinct sets $A = \{a_1 < \cdots < a_n\}$, sorted prefix subset sums $0 = t_1 < \cdots < t_{2^{n-1}} = T$ | `Papers/arxiv_2610_32580/Defs.lean` | `IsSumDistinct`, `IsPosSumDistinct`, `IsPosSumDistinctSeq`, `initSum`, `initSubsetSum`, `IsPosSumDistinctSeq.sortedInitSubsetSum`, `IsPosSumDistinctSeq.sortedInitSubsetSumEquiv`, `IsPosSumDistinctSeq.sortedInitSubsetSum_add_rev` |
| Section 2, Lemma 1 & Section 3 floor step (lines 130–162, 403–407): $t_{i + a_n} - t_i \ge 2 a_n$ and $t_i - t_j \ge 2 a_n \lfloor (i - j)/a_n \rfloor$ | `Papers/arxiv_2610_32580/Defs.lean` | `IsPosSumDistinctSeq.sortedInitSubsetSum_add_two_mul_last_le`, `IsPosSumDistinctSeq.two_mul_last_le_sortedInitSubsetSum_sub`, `IsPosSumDistinctSeq.two_mul_last_le_sortedInitSubsetSum_sub_one_indexed`, `IsPosSumDistinctSeq.two_mul_last_mul_div_le_sortedInitSubsetSum_sub` |
| Section 2, Lemma 2, Harper boundary, Lemma 3, and Theorem 1 (lines 117–123, 167–287) | `Papers/arxiv_2610_32580/LargestElement.lean` | `lowerHalfSubsets`, `IsPosSumDistinctSeq.card_lowerHalfSubsets`, `IsPosSumDistinctSeq.choose_le_card_cubeVertexBoundary_lowerHalfSubsets`, `IsPosSumDistinctSeq.choose_le_ncard_extBoundarySet_hypercube_lowerHalfSubsets`, `IsPosSumDistinctSeq.two_mul_choose_le_card_midpoint_window_last`, `IsPosSumDistinctSeq.card_midpoint_window_le_last`, `IsPosSumDistinctSeq.two_mul_choose_le_last`, `IsPosSumDistinct.two_mul_choose_le_max'` |
| Section 2, Asymptotic consequence & odd-$n$ Catalan comparison (lines 292–315) | `Papers/arxiv_2610_32580/LargestElement.lean` | `tendsto_choose_half_div_two_pow_div_sqrt`, `exists_tendsto_zero_last_ge_div_sqrt_pred`, `exists_tendsto_zero_last_ge_div_sqrt`, `two_mul_choose_pred_sub_choose_eq_catalan_of_odd`, `choose_lt_two_mul_choose_pred_of_odd`, `IsPosSumDistinctSeq.sqrt_two_div_pi_mul_two_pow_div_sqrt_lt_last_of_odd` |
| Section 3, Lemma 4, quantitative floor-square sum, Theorem 2, and constant comparison (lines 321–458) | `Papers/arxiv_2610_32580/SecondLargestElement.lean` | `IsPosSumDistinctSeq.two_pow_div_four_mul_sum_sq_eq_sum_pair_diff_sq`, `sub_div_three_le_four_mul_sq_mul_pairFloorSqSum`, `IsPosSumDistinctSeq.sum_sq_init_ge`, `IsPosSumDistinctSeq.mul_sq_second_last_ge`, `IsPosSumDistinctSeq.second_last_ge_of_last_le`, `exists_tendsto_zero_second_last_ge_of_subexponential`, `exists_pos_second_last_ge`, `exists_pos_second_largest_ge_of_isPosSumDistinct`, `sqrt_two_div_pi_lt_two_div_sqrt_three` |
