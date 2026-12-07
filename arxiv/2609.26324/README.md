# Proofs of Two Conjectures of Berkovich and Dhar on Hook Lengths

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

- **Author:** Rong Chen (Shanghai Normal University)
- **Source:** `arXiv:2609.26324v1` (`d-b_conj.tex`)
- **Axiomatic Scope:** Complete, unconditional formalization under standard Lean axioms
  (`propext`, `Classical.choice`, `Quot.sound`). No external megatheorems, open-conjecture
  hypotheses, or unformalized sections are used; all cited partition-bijection and hook
  generating-function identities are proved from first principles on canonical `Nat.Partition`,
  `YoungDiagram`, and `PowerSeries` carriers.

## Formalization Notes

**Author:** Rong Chen  
**Source:** `arXiv:2609.26324v1` (`d-b_conj.tex`)

None.

## Source & Attribution

- **Title**: *Proofs of two conjectures of Berkovich and Dhar on hook lengths*
- **Author(s)**: Rong Chen
- **Copyright**: Copyright © 2026 Rong Chen (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.26324 (`arXiv:2609.26324`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Overview

For integers $L \ge 1$ and $m, n \ge 0$, let $a_2(L, m, n)$ denote the number of partitions of $n$
into odd parts at most $2L - 1$ having $m$ cells of hook length two in their Young diagrams, and let
$b_2(L, m, n)$ denote the number of partitions of $n$ into distinct parts at most $L$ having $m$
such cells. Rong Chen proves strengthened forms of two conjectures of Berkovich and Dhar:

1. **Strengthened coefficientwise $q$-series inequality (Theorem 1.2, resolving Conjecture 1.1 /
   Corollary 1.3):** For every integer $L \ge 2$,
   $$
   \frac{1}{(q; q^2)_{L - 1}}
     \left(\frac{1 - q^{2L - 2}}{1 - q^2} + q^3 \begin{bmatrix} L - 1 \\ 2 \end{bmatrix}_{q^2}\right)
   \succeq q \begin{bmatrix} 2L - 2 \\ 2 \end{bmatrix}_q (-q^3; q)_{2L - 4},
   $$
   where $A(q) \succeq B(q)$ denotes coefficientwise nonnegativity of $A(q) - B(q)$ in formal power
   series. Specializing at $L - 1$ for $L \ge 4$ yields Conjecture 4.1 of Berkovich and Dhar
   (Conjecture 1.1 / Corollary 1.3).
2. **Strengthened inequality for pairs of hooks of length two (Theorem 1.5, resolving
   Conjecture 1.4 / Corollary 1.6):** For all integers $L \ge 1$ and $n \ge 0$,
   $$
   \sum_{m \ge 0} \binom{m}{2} a_2(L, m, n) \ge \sum_{m \ge 0} \binom{m}{2} b_2(2L, m, n),
   $$
   increasing the upper bound on distinct parts from $L$ to $2L$ while keeping the upper bound
   $2L - 1$ on odd parts. Monotonicity $b_2(L, m, n) \le b_2(2L, m, n)$ yields Conjecture 2.6 of
   Berkovich and Dhar (Corollary 1.6), and replacing $L$ by $\lceil L / 2 \rceil$ gives the
   common largest-part bound inequality for odd versus distinct partitions of $n$ with parts at
   most $L$.

Both proof strategies given in the paper are formalized in full:
- **Section 2 (Combinatorial proofs):** Explicit weight-preserving injections built from Glaisher's
  bijection $g$ between distinct and odd partitions (`phiInjection`), composed with explicit
  encoding and marking injections (`alphaInjection` and `psiInjection`) between partitions with
  marked pairs of hook-length-two cells.
- **Section 3 (Analytic proofs):** Finite $q$-Pochhammer and Gaussian $q$-binomial identities
  combined with the hook-pair generating functions for bounded odd and distinct partitions
  (proved unconditionally via part-multiplicity indicator expansions and top-part recurrences).

## Section-to-Module Mapping

| Source Section (`d-b_conj.tex`) | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Section 1 (lines 45–90, 155–168) & Section 2 foundations (lines 203–207, 240–242, 277–286, 312–319, 373–377) | `Papers/arxiv_2609_26324/PartitionHooks.lean` | `Nat.Partition.boundedOdds`, `Nat.Partition.boundedDistincts`, `Nat.Partition.oddHookTwoCount`, `Nat.Partition.distinctHookTwoCount`, `Nat.Partition.oddHookTwoPairs`, `Nat.Partition.distinctHookTwoPairs`, `Nat.Partition.glaisherEquiv`, `Nat.Partition.bottomHorizHookCell`, `Nat.Partition.secondBottomVertHookCell` |
| Section 1 (Conjecture 1.1, Theorem 1.2, Corollary 1.3) & Section 3 finite-product inequalities (lines 412–509) | `Papers/arxiv_2609_26324/QSeriesInequalities.lean` | `PowerSeries.CoeffLe`, `QAnalogue.qBinom_two_right_eq_sum`, `PowerSeries.pos_identity_inv`, `PowerSeries.inv_qPochhammer_odd_eq`, `PowerSeries.qSeries_hookTwo_strengthened`, `PowerSeries.berkovich_dhar_coeff_conjecture`, `PowerSeries.mixedOddHookSum_eq_qBinom_three` |
| Section 1 (Conjecture 1.4, Theorem 1.5, Corollary 1.6, common bound) & Section 2 combinatorial proofs (lines 173–410) | `Papers/arxiv_2609_26324/CombinatorialInjections.lean` | `Nat.Partition.phiInjection`, `Nat.Partition.alphaInjection`, `Nat.Partition.psiInjection`, `Nat.Partition.hookTwoPairInjection`, `PowerSeries.qSeries_hookTwo_strengthened_combinatorial`, `PowerSeries.berkovich_dhar_coeff_conjecture_combinatorial`, `Nat.Partition.sum_choose_two_distinctHookTwoCount_two_mul_le`, `Nat.Partition.berkovich_dhar_hook_pair_conjecture`, `Nat.Partition.sum_choose_two_distinctHookTwoCount_le_oddHookTwoCount_ceil_half` |
| Section 3 generating-function identities & analytic proof of Theorem 1.5 (lines 493–536) | `Papers/arxiv_2609_26324/GeneratingFunctions.lean` | `PowerSeries.oddHookTwoPairSeries`, `PowerSeries.distinctHookTwoPairSeries`, `PowerSeries.oddHookTwoPairSeries_eq`, `PowerSeries.oddHookTwoPairSeries_lower_bound`, `PowerSeries.distinctHookTwoPairSeries_two_mul_eq`, `PowerSeries.distinctHookTwoPairSeries_coeffLe_oddHookTwoPairSeries`, `Nat.Partition.sum_choose_two_distinctHookTwoCount_two_mul_le_analytic`, `Nat.Partition.berkovich_dhar_hook_pair_conjecture_analytic` |
| Paper umbrella | `Papers/arxiv_2609_26324.lean` | Re-exports all four modules |
