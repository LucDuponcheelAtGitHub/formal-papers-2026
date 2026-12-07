# Engel's Interval Packing Problem in the Boolean Lattice

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Yuxian Dong and Jianxi Mao, *Engel's Interval Packing Problem in the Boolean Lattice* (`arXiv:2607.04794v2`).

## Source & Attribution

- **Title**: *Engel's Interval Packing Problem in the Boolean Lattice*
- **Author(s)**: Yuxian Dong, Jianxi Mao
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2607.04794 (`arXiv:2607.04794v2`); arXiv math.CO (2026)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

All definitions, intermediate lemmas, constructions, worked examples, main theorems, and corollaries of `arXiv:2607.04794v2` are formalized in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s inside `namespace Papers.arxiv_2607_04794`:

1. **Interval packings and necessary bounds (Section 1)**: Defines the slice poset $\mathcal{P}_{\alpha; \ell, u}$ (`booleanSlicePoset`), maximal intervals (`IsMaximalInterval`), interval packings (`IsIntervalPacking`), and the interval packing number $\nu_{\alpha; \ell, u}$ (`intervalPackingNum`), proving the elementary upper bound $\nu_{\alpha; \ell, u} \le \binom{|\alpha|}{\ell}$, complementation duality (`intervalPackingNum_compl`), ground-set lifting (`intervalPackingNum_lift_fin`), and the necessary condition $u \le (n + \ell^2)/(\ell + 1)$ whenever $\nu_{n; \ell, u} = \binom{n}{\ell}$ (`le_bound_of_intervalPackingNum_eq`).
2. **Negative-sum cycle lemma and the critical case (Section 2)**: Proves the negative-sum cycle lemma (Lemma 2.1, `existsUnique_cyclicPartialSum_neg`), defines subset weight sequences $w_T$, partial sums $s_T$, total weight sums (Proposition 2.2, `subsetPartialSum_self_eq_r_and_neg_one`), nice positions, and extension sets $C_T$, proves the explicit first-occurrence characterization $|C_T| = r$ (Lemma 2.3, `childrenSet_eq_image_firstPrefixIndex`, `card_childrenSet`), verifies Example 2.4 and the partial-sum diagram (Figure 1) on $[11]$ with $\ell = 3, r = 2$ (`example_ps_eleven_three_two`), and proves the critical-case equality $\nu_{n; \ell, \ell + r} = \binom{n}{\ell}$ at $n = (\ell + 1) r + \ell$ (Proposition 2.5, `intervalPackingNum_critical`).
3. **General construction and resolution of Engel's problem (Sections 1, 3, and Appendix)**: Formalizes the recursive endpoint construction `constructUpper` (Algorithm 1), proves correctness (`constructUpper_spec`) and pairwise interval disjointness (`disjoint_constructUpper_intervals`), settles Theorem 1.2 ($\nu_{n; \ell, \ell + r} = \binom{n}{\ell}$ for all $n \ge (\ell + 1) r + \ell$; `intervalPackingNum_eq_choose`, `intervalPackingNum_eq_choose_of_fintype`), and establishes the full affirmative resolution and exact iff characterization for Engel's Problem 1.1 (`engel_problem_affirmative`, `intervalPackingNum_eq_choose_iff`).
4. **Weakly cross-intersecting set-pair systems and three-level bounds (Section 4)**: Bridges `Finset.IsCrossDisjointPairs` and `Finset.IsSkewCrossDisjointPairs`, proves the exact correspondence between interval packings in $\mathcal{P}_{\alpha; p, |\alpha| - q}$ and uniform $(p, q)$ weakly cross-intersecting set-pair systems (`exists_isSkewCrossDisjointPairs_iff_exists_isIntervalPacking`), proves Corollary 4.1 (`intervalPackingNum_ge_choose_set_pair`, `exists_isSkewCrossDisjointPairs_card_eq_choose`), and proves the three-level upper bound and extreme-range evaluations (`intervalPackingNum_add_two_le`, `intervalPackingNum_add_two_of_ge`, `intervalPackingNum_add_two_of_two_mul_le`). The open central-range question from Section 4.2 (Problem 4.2) is formalized as the `Prop` predicate `ThreeLevelCentralRangeProblem` together with its central-range equivalence (`threeLevelCentralRangeProblem_iff_central_range`) and unconditional verification outside $(3\ell + 4)/2 < n < 3\ell + 2$.

## Module Map

| Source section (`Engel_s_interval_packing_problems_921.tex`) | Lean module | Main formalized content |
| :--- | :--- | :--- |
| Section 1 (definitions, elementary bounds, necessary condition) | [`Defs.lean`](Papers/arxiv_2607_04794/Defs.lean) | `booleanSlicePoset`, `IsMaximalInterval`, `isMaximalInterval_iff_maximal_in_slice`, `IsIntervalPacking`, `intervalPackingNum`, `intervalPackingNum_le_choose`, `intervalPackingNum_compl`, `intervalPackingNum_lift_fin`, `le_bound_of_intervalPackingNum_eq`, `lt_sub_and_choose_le_of_bound` |
| Section 2 (Lemma 2.1, cyclic intervals, discrete IVT) | [`CycleLemma.lean`](Papers/arxiv_2607_04794/CycleLemma.lean) | `prefixSum`, `cyclicPartialSum`, `maxPrefixSum`, `existsUnique_cyclicPartialSum_neg`, `cyclicDist`, `cyclicIco`, `exists_cyclic_adj_of_disjoint_nonempty`, `exists_prefixSum_eq_of_step_le_one`, `firstPrefixIndex`, `firstPrefixIndex_spec` |
| Section 2 (Proposition 2.2, Lemma 2.3, Example 2.4 / Figure 1, Proposition 2.5) | [`CriticalCase.lean`](Papers/arxiv_2607_04794/CriticalCase.lean) | `weightSeq`, `subsetPartialSum`, `subsetPartialSum_self_eq_r_and_neg_one`, `IsNicePosition`, `nicePosition`, `childrenSet`, `childrenSet_eq_image_firstPrefixIndex`, `card_childrenSet`, `example_ps_eleven_three_two`, `disjoint_critical_intervals`, `intervalPackingNum_critical` |
| Section 1 (Problem 1.1, Theorem 1.2), Section 3, Appendix (Algorithm 1) | [`MainTheorem.lean`](Papers/arxiv_2607_04794/MainTheorem.lean) | `constructUpper`, `constructUpper_spec`, `disjoint_constructUpper_intervals`, `constructedIntervalFamily`, `isIntervalPacking_constructedIntervalFamily`, `intervalPackingNum_eq_choose`, `intervalPackingNum_eq_choose_of_fintype`, `engel_problem_affirmative`, `intervalPackingNum_eq_choose_iff`, `example_engel_twelve_three_five` |
| Section 4.1 (Corollary 4.1) & Section 4.2 (three-level case & Problem 4.2) | [`Consequences.lean`](Papers/arxiv_2607_04794/Consequences.lean) | `isSkewCrossDisjointPairs_of_isCrossDisjointPairs`, `disjoint_Icc_iff_not_disjoint_compl`, `exists_isSkewCrossDisjointPairs_iff_exists_isIntervalPacking`, `intervalPackingNum_ge_choose_set_pair`, `exists_isSkewCrossDisjointPairs_card_eq_choose`, `threeLevelBound`, `intervalPackingNum_add_two_le`, `intervalPackingNum_add_two_of_ge`, `intervalPackingNum_add_two_of_two_mul_le`, `ThreeLevelCentralRangeProblem`, `threeLevelCentralRangeProblem_iff_central_range` |
| Umbrella export | [`Papers/arxiv_2607_04794.lean`](Papers/arxiv_2607_04794/) | Publicly re-exports all modules of the formalization |

## Conditional Hypotheses

- **Explicit conjecture/preprint hypotheses (not kernel axioms):** `Papers.arxiv_2607_04794.ThreeLevelCentralRangeProblem` (open three-level central-range problem, Problem 4.2 from Section 4.2, formalized as a `Prop` predicate and explicit hypothesis in `Papers.arxiv_2607_04794.threeLevelCentralRangeProblem_iff_central_range`).

## Formalization Notes

- **0-indexed ground sets**: The manuscript indexes $[n] = \{1, \dots, n\}$ starting at $1$, whereas the Lean formalization uses 0-indexed `Fin n` (and generalizes the main theorem to arbitrary finite types `α` with `[Fintype α]` in `intervalPackingNum_eq_choose_of_fintype`). In `example_ps_eleven_three_two`, the worked example $T = \{3, 4, 10\} \subseteq [11]$ with $C_T = \{2, 9\}$ (Example 2.4 / Figure 1) is correspondingly represented on `Fin 11` as `T = {2, 3, 9}` with `childrenSet 2 T = {1, 8}`.
- **Minor hypothesis generalizations**: Lemma 2.1 (`existsUnique_cyclicPartialSum_neg`) is proved for any integer sequence `a : Fin N → ℤ` summing to `-1` without requiring the unused upper bound `a_i ≤ 1`, and Corollary 4.1 (`intervalPackingNum_ge_choose_set_pair`, `exists_isSkewCrossDisjointPairs_card_eq_choose`) holds for all `0 < p` and `q : ℕ` (including `q = 0`). No substantive adjustments to the statements or proofs of `arXiv:2607.04794v2` were required.
