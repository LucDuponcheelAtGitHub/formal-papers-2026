# Formalization of `arXiv:2608.10376`: *Online Interval Selection on a Simple Chain*

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Online Interval Selection on a Simple Chain*
- **Author(s)**: Yaqiao Li, Ali Mohammad Lavasani, Denis Pankratov
- **Copyright**: Copyright © 2026 Yaqiao Li, Ali Mohammad Lavasani, Denis Pankratov (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2608.10376 (`arXiv:2608.10376v1`); DOI: https://doi.org/10.1016/j.tcs.2026.116195
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Notes

- **Advice complexity lower bound (Theorem 11, `arxivmain.tex:460-470`, `arXiv:2608.10376v1`)**:
  The compiled theorem statement in `arxivmain.tex:462` claims *"The advice complexity of the Online Interval Selection on a simple chain is at least $n/4$."*
  1. For `n ∈ {1, 2, 4}`, the deterministic memoryless `basicGreedyOnlineAlg` (using `0` bits of advice) achieves the exact offline optimum `OPT(n) = ⌈n / 2⌉` on every simple-chain arrival stream (`Papers.arxiv_2608_10376.basicGreedyOnlineAlg_solves_zero_advice_one`, `Papers.arxiv_2608_10376.basicGreedyOnlineAlg_solves_zero_advice_two`, and `Papers.arxiv_2608_10376.basicGreedyOnlineAlg_solves_zero_advice_four`), refuting the literal universal inequality `b ≥ n / 4` (`Papers.arxiv_2608_10376.advice_lb_literal_false`, proved under standard Lean axioms).
  2. For `n = 4k + 1` with `k ≥ 1`, the construction in `arxivmain.tex:467-470` builds a prefix of `2k` intervals with `2^{k-1}` gap choices extended to length `4k + 1`, establishing the sharp repaired lower bound `k - 1 = (n - 5) / 4` bits of advice (`Papers.arxiv_2608_10376.advice_lb_repaired` and `Papers.arxiv_2608_10376.advice_lb_repaired_real`) rather than `n / 4 = k + 1 / 4`.
- **Adversarial `3/4` upper bound (Theorem 10, `arxivmain.tex:438`)**: The informal proof states *"without loss of generality we can assume that ALG chooses exactly one interval in each pair"*. In `Papers/arxiv_2608_10376/AdversarialUpperBound.lean` (`interval_rev_ub_witness` and `interval_rev_ub`), pairs where the algorithm holds zero intervals (`(R, R)`) are tracked directly without an auxiliary reduction, proving unconditionally that `8 * |ALG(xs)| ≤ 3 * |xs| + 6` (`≤ (3 / 4) * OPT(xs) + 3 / 4`).

## Mathematical Scope

This formalization covers all definitions, constructions, lemmas, propositions, theorems, corollaries, numerical tables, and remarks in `arxivmain.tex` (`arXiv:2608.10376v1`) in `namespace Papers.arxiv_2608_10376`, stated on canonical `SimpleGraph.pathGraph`, `SimpleGraph.indepNum`, `SimpleGraph.unitIntervalGraph`, and `Equiv.Perm` carriers and verified strictly under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero external megatheorems:

- **Section 2 (Random-order model)**: Includes a direct elementary proof of the Freedman–Shepp (1962) expected-size bound for Basic Greedy (Theorem 1, `basicGreedy_randomOrder_compRatio`, ratio `1 - exp(-2)`), the exact combinatorial recurrences (Lemma 3, Proposition 4, Corollaries 5–8) and Table 1 values (`1 ≤ n ≤ 6`) for `RevtoL`, the integral representation limit `D_n / (n + 1)! → 1 - exp(-1/2)` (Proposition 9), the monotonicity and alternation of the odd and even ratio subsequences, and the random-order competitive ratio `2(1 - exp(-1/2))` (Theorem 2, `revToLeft_randomOrder_compRatio`).
- **Section 3 (Adversarial model and advice complexity)**: Proves the `3/4` upper bound for every deterministic online revoking algorithm (Theorem 10, `interval_rev_ub`) directly across all gap and pair configurations. On the advice complexity lower bound (Theorem 11), `advice_lb_literal_false` refutes `b ≥ n / 4` and `advice_lb_repaired` / `advice_lb_repaired_real` prove the sharp `k - 1 = (n - 5) / 4` lower bound for `n = 4k + 1` (`k ≥ 1`).

## Module Map

- [Defs.lean](Papers/arxiv_2608_10376/Defs.lean): Interval overlap, unit-length simple chains (`IsSimpleChain`, `canonicalSimpleChain`), `SimpleGraph.pathGraph` optimal independent set (`pathGraph_indepNum`), basic greedy / `RevtoL` algorithms over permutations, and `OnlineRevokingAlg` / `SolvesOptWithAdvice` definitions.
- [ChainEquiv.lean](Papers/arxiv_2608_10376/ChainEquiv.lean): Graph-theoretic equivalence between simple chains and `SimpleGraph.pathGraph n`, uniqueness of the odd-path maximum independent set (`pathGraph_odd_unique_maxIndepSet`), geometric-to-combinatorial algorithm correspondence, and permutation invariance of `expectedChainCard`.
- [OnlineModel.lean](Papers/arxiv_2608_10376/OnlineModel.lean): Stream implementations (`basicGreedyOnlineAlg`, `revToLeftOnlineAlg`), per-permutation cardinality and expected-size bridges, one-directional and memorylessness properties of `RevtoL`, simple-chain stream characterization (`isUnitSimpleChainList_iff_unitPath`), and non-vacuity of `SolvesOptWithAdvice`.
- [GreedyRandomOrder.lean](Papers/arxiv_2608_10376/GreedyRandomOrder.lean): Freedman–Shepp recurrence, exact Taylor formula, `O(1)` asymptotic bound, and random-order competitive ratio `1 - exp(-2)` for Basic Greedy (Theorem 1).
- [RevToLReduction.lean](Papers/arxiv_2608_10376/RevToLReduction.lean): Combinatorial counts `dEntry`, `dLastCount`, `DTotal`, involution sequence `involutionSeq` (OEIS A000085, verified via `involutionPerm_card`), and `one_step_reduction` (Lemma 3).
- [RevToLLastCount.lean](Papers/arxiv_2608_10376/RevToLLastCount.lean): Last-arrival decomposition `dLastCount_eq_partition`, small exact values (`1 ≤ n ≤ 3`), and difference recurrence `formula_dn_difference` (Proposition 4).
- [RevToLCombinatorics.lean](Papers/arxiv_2608_10376/RevToLCombinatorics.lean): Exact recurrences (`formula_dn`, `dn_sub_prev_eq_involutionSeq`, `DTotal_recursion`, `DTotal_ratio_eq_partialSum`; Corollaries 5–8) and Table 1 values (`1 ≤ n ≤ 6`).
- [RevToLAsymptotics.lean](Papers/arxiv_2608_10376/RevToLAsymptotics.lean): Exponential generating function series, integral limit `1 - exp(-1/2)` (Proposition 9), odd/even subsequence monotonicity, and random-order competitive ratio `2(1 - exp(-1/2))` for `RevtoL` (Theorem 2).
- [PairGapConstruction.lean](Papers/arxiv_2608_10376/PairGapConstruction.lean): Pair-and-gap interval family (`pairI`, `pairJ`, `gapSingle`, `gapLeft`, `gapRight`, `tailExt`), `chainStream`, and `isUnitSimpleChainList_chainStream` (Figure 3).
- [AdversarialUpperBound.lean](Papers/arxiv_2608_10376/AdversarialUpperBound.lean): Adversarial `3/4` upper bound (Theorem 10, `interval_rev_ub_witness`, `interval_rev_ub`).
- [AdversarialAndAdvice.lean](Papers/arxiv_2608_10376/AdversarialAndAdvice.lean): Zero-advice optimality for `n ∈ {1, 2, 4}` (`advice_lb_literal_false`), and sharp repaired `k - 1` advice lower bound for `n = 4k + 1` (Theorem 11, `advice_lb_repaired`, `advice_lb_repaired_real`).

## Source Correspondence

| Source Reference (`arxivmain.tex`) | Lean Declaration(s) (`Papers.arxiv_2608_10376`) |
| :--- | :--- |
| Simple chain (Figure 1, `L62, 84`) | `IsSimpleChain`, `canonicalSimpleChain`, `IsSimpleChain.intervalConflictGraph_eq_pathGraph`, `IsSimpleChain.unitIntervalGraph_eq_pathGraph`, `IsUnitSimpleChainList` |
| Offline optimum (`L123, 409`) | `pathGraph_indepNum`, `pathGraph_odd_unique_maxIndepSet` |
| Competitive ratio defs (`L78, 84`) | `expectedChainCard`, `expectedRandomOrderCard`, `HasRandomOrderCompRatioAtLeast`, `HasRandomOrderCompRatio` |
| Theorem 1 (Basic Greedy ratio, `L118-124`) | `freedman_shepp_bound`, `freedman_shepp_tendsto`, `basicGreedy_randomOrder_compRatio`, `basicGreedy_randomOrder_compRatio_forall_chain` |
| `RevtoL` definition (Figure 2, `L157`) | `revToLeftFinset`, `pathRevToLeftFinset`, `IsSimpleChain.revToLeftFinset_eq_pathRevToLeft`, `revToLeftOnlineAlg` |
| Theorem 2 (`L159-162, 407-413`) | `revToLeft_expected_ge_limit`, `revToLeft_randomOrder_compRatio`, `revToLeft_randomOrder_compRatio_forall_chain` |
| Table 1 (`L171-185`) | `table1_data` |
| Lemma 3 (`L188-197`) | `one_step_reduction`, `one_step_reduction_descFactorial` |
| Proposition 4 (`L205-266`) | `dLastCount_eq_partition`, `formula_dn_difference` |
| Corollary 5 (`L271-288`) | `formula_dn` |
| Corollary 6 (`L299-315`) | `dn_sub_prev_eq_involutionSeq` |
| Corollary 7 (`L322-335`) | `DTotal_recursion` |
| Corollary 8 (`L337-350`) | `DTotal_ratio_eq_partialSum` |
| Proposition 9 (`L354-404`) | `revToLeft_ratio_tendsto` |
| Odd/even monotonicity remark (`L415`) | `revToLeftRatioSeq_odd_antitone`, `revToLeftRatioSeq_even_antitone`, `revToLeftRatioSeq_alternating`, `revToLeftRatioSeq_tendsto` |
| Theorem 10 (`L430-449`) | `interval_rev_ub_witness`, `interval_rev_ub` |
| Theorem 11 (`L460-470`) | Disproved by `advice_lb_literal_false`; repaired by `advice_lb_repaired`, `advice_lb_repaired_real` (see `## Formalization Notes`) |
