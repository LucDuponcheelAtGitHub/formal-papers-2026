# Formalization of *The asymptotic behavior of the rectangle partition function $p(m,n)$* (`arXiv:2608.22955`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Krystian Gajdzica and Maciej Zakarczemny**, *The asymptotic behavior of the rectangle partition function $p(m,n)$* (`arXiv:2608.22955`, `v1`, 2026-08-24).

## Source & Attribution

- **Title**: *The asymptotic behavior of the rectangle partition function $p(m,n)$*
- **Author(s)**: Krystian Gajdzica, Maciej Zakarczemny
- **Copyright**: Copyright © 2026 Krystian Gajdzica, Maciej Zakarczemny (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2608.22955 (`arXiv:2608.22955v1`, `v1`); arXiv math.CO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, auxiliary lemmas, and main results of `arXiv:2608.22955` (`v1`) — together with the classical Hardy–Ramanujan asymptotic formula for the ordinary integer partition function $p(n)$ cited in Section 2 — are formalized and proved in Lean 4 under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with no additional axioms or conditional hypotheses.

Specifically, for every fixed positive integer $m$, the formalization establishes:
- **Definition 2.1 (`IsRealRectPartition`, `IsRectPartition`, `isRealRectPartition_iff_isRectPartition`, `rectPartitionCount`)**: partitions of $[0, m] \times [0, n] \subset \mathbb{R}^2$ into axis-aligned integer-sided rectangles with disjoint interiors modulo $90^\circ$ block transposition, equivalence with discrete lattice tilings of `Combinatorics.Grid.rectBoard m n`, and the specialization $p(1, n) = p(n)$ (`rectPartitionCount_one_eq`).
- **Lemmas 3.1–3.4, 3.6, and 3.7**: reciprocal-sum telescoping bounds (`log_one_add_lt_and_lt_neg_log_one_sub`, `log_lt_sum_inv_lt_log`, `sum_inv_sq_lt`), Euler-product series estimate $\sum_{j=1}^\infty \log(1/(1 - e^{-ju})) \le \pi^2/(6u)$ (`tsum_log_one_div_one_sub_exp_le`), bounded-largest-part estimate $p_{\le \mu(t)}(t) \ge \tfrac{1}{2} p(t)$ (`half_card_le_restricted_partBound`), restricted partition family asymptotics $\log |\mathcal{A}(A, \ell)| = \pi\sqrt{2\ell/3} + O(\log \ell)$ (`log_card_familyA_sub_isBigO`), greedy horizontal strip packing (`exists_greedy_strip_packing`, Lemma 3.6), and the harmonic remainder inequality $m \sum_{a=2}^m \frac{1}{a^2 \lfloor m/a \rfloor} < H_m$ (`mul_sum_inv_sq_floor_div_lt_harmonic`, Lemma 3.7).
- **Theorem 1.1 (`log_rectPartitionCount_sub_isBigO`, `rectPartitionCount_le_exp`, `rectPartitionCount_asymptotic_and_le_exp`)**: as $n \to \infty$,
  \[
    \log p(m, n) = \pi\sqrt{\frac{2 m H_m}{3}}\sqrt{n} + O(\log n),
  \]
  and $p(m, n) \le \exp\!\bigl(\pi\sqrt{\tfrac{2 m H_m}{3}}\sqrt{n}\bigr)$ for all $n \ge m$, together with the confirmed conjecture $\log p(m, n) = \pi\sqrt{\tfrac{2 m H_m}{3}}\sqrt{n} + o(\sqrt{n})$ (`log_rectPartitionCount_sub_isLittleO_sqrt`) and small-$m$ specializations for $m = 1, 2, 3$.

## Module Map

- `PaperLib/Combinatorics/Enumerative/PartitionAsymptotics.lean`: monotonicity and the Hardy–Ramanujan asymptotic formula $p(n) \sim \frac{1}{4\sqrt{3}\,n}\exp(\pi\sqrt{2n/3})$ (`Nat.Partition.card_isEquivalent_hardyRamanujan`) and $\log p(n) = \pi\sqrt{2n/3} - \log n + O(1)$ (`Nat.Partition.log_card_sub_pi_sqrt_isBigO`) under standard Lean axioms.
- `Papers/arxiv_2608_22955/Defs.lean`: canonical rectangles (`CanonRect`), continuous and discrete rectangle partitions (`IsRealRectPartition`, `IsRectPartition`), `rectPartitionCount`, `unconstrainedAreaCount`, and restricted partition families (`partBound`, `sigmaParam`, `nuParam`, `familyA`).
- `Papers/arxiv_2608_22955/ElementaryBounds.lean`: Lemmas 3.1, 3.2, and 3.7, positivity `rectPartitionCount_pos`, and the Section 4 generating-function upper bound `rectPartitionCount_le_exp` and `card_partition_le_exp`.
- `Papers/arxiv_2608_22955/RestrictedPartitions.lean`: Lemmas 3.3 and 3.4 on partitions with parts in $[A, \nu_\ell]$.
- `Papers/arxiv_2608_22955/StripPacking.lean`: Lemma 3.6 greedy strip packing (`exists_greedy_strip_packing`) and unit-square tiling completion.
- `Papers/arxiv_2608_22955/SingleColumnPacking.lean`: Section 4 single-column strip packing (`packColumn`), canonical multiset construction (`lowerBoundMultiset`), and width-filtered injectivity (`lowerBoundMultiset_injective`).
- `Papers/arxiv_2608_22955/ColumnPacking.lean`: Section 4 multi-column lower-bound packing map (`lowerBoundPack`) and product inequality (`lowerBound_product_le_rectPartitionCount`).
- `Papers/arxiv_2608_22955/LowerBoundParams.lean`: Section 4 parameter sequences (`targetSize`, `colNu`, `colWidth`, `thetaRatio`) and square-root/logarithmic sum asymptotics.
- `Papers/arxiv_2608_22955/MainTheorem.lean`: Theorem 1.1, the $o(\sqrt{n})$ corollary, specializations $m = 1, 2, 3$, and concrete non-vacuity checks.
- `Papers/arxiv_2608_22955.lean`: top-level umbrella re-exporting all modules of the paper.

## Formalization Notes

- **No mathematical divergences**: All definitions, auxiliary lemmas (Lemmas 3.1–3.4, 3.6, and 3.7), and main results (Theorem 1.1) of `arXiv:2608.22955` (`v1`) are formalized faithfully under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
- **Coordinate convention in Lemma 3.6**: In `Papers/arxiv_2608_22955/StripPacking.lean`, horizontal strips are represented explicitly as integer lattice regions `rectCells (strips j) (c j) s` with integer anchor coordinates `strips : Fin k → ℤ × ℤ` and positive rectangle widths `1 ≤ w`, making the implicit lattice coordinate convention of Lemma 3.6 explicit.
