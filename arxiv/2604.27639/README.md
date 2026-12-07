# How Large Part of a Graph Can Be Covered by the Neighborhoods of $k$ Vertices?

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of János Pach, *"How large part of a graph can be covered by the neighborhoods of $k$ vertices?"* (`arXiv:2604.27639`, dated `2026-04-30`).

## Scope

All results in this formalization are proved unconditionally **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with no `sorry` and no external axioms or megatheorems.

The formalization covers every compiled mathematical result and proof argument in `GriffithsProblem.tex`:
- **Theorem 1 and boundary cases** ($k = 1$, $c = 0$, and the vacuity of $c = 1$ for finite simple graphs via $\overline{d}(G) < n$), proved in full generality on Mathlib's `SimpleGraph V` and `PaperLib`'s `SimpleGraph.averageDegree`.
- **Lemma 2** via the paper's exact two-case factorization ($P(x)$ and $Q(x)$) and Descartes' rule of signs (`Polynomial.roots_countP_pos_le_signVariations`).
- **Regular $k = 2$ complement averaging estimate (Eq. (1))** via exact unordered-pair double counting over `Finset.powersetCard 2`.
- **Section 1 tightness constructions**: Example 1 (Erdős–Rényi random graph $G(n, c)$ on `SimpleGraph.binomialRandom`, exact binomial law and expectation $(n - k)(1 - (1 - c)^k)$, finite-$n$ multiplicative Chernoff + union bound, and almost-sure asymptotic upper bound) and Example 2 (the clique-plus-isolated graph $G'$ of clique size $\lceil \sqrt{c}\, n \rceil + 1$). The unproved closing remark mentioning quasi-random graphs (citing Chung–Graham–Wilson) is a literature pointer rather than a proved statement in the paper.
- **Formalization notes**: See `## Formalization Notes` and `Papers/arxiv_2604_27639/Errata.lean` for the omitted positive denominator in the Case 1 evaluation of $P(1 - \sqrt{c})$ (line 250) and the parenthesization typo in the Theorem 1 display (line 98).

## Module Map

- `Papers/arxiv_2604_27639.lean`: Root umbrella exporting all submodules.
- `Papers/arxiv_2604_27639/Calculus.lean`: Concave coverage profile `pachConcaveFn` (Eq. (3)), chord-slope monotonicity, auxiliary functions `pachF` and `pachG`, Case 1 and Case 2 polynomials `pachPPoly` and `pachQPoly` (with the Case 2 factorization in Eq. (4)), exact Descartes sign-variation counts, and the proof of Lemma 2 (`pachF_ge_min_pachG_sqrt`).
- `Papers/arxiv_2604_27639/MainTheorem.lean`: Degree bounds (`averageDegree_le_maxDegree`, `averageDegree_lt_card`), neighborhood union `neighborUnion` and extremal coverage number `maxNeighborUnionCard` ($h(G)$), regular $k = 2$ complement averaging (`exists_pair_card_inter_compl_le_of_isRegular`, `exists_pair_neighborUnion_ge_of_isRegular`, establishing Eq. (1)), maximum-degree vertex split (yielding Eq. (2)), and the proof of Theorem 1 (`exists_neighborUnion_ge_of_le_averageDegree`, `exists_neighborUnion_ge`, `exists_neighborUnion_ge_one`, `exists_neighborUnion_ge_zero`, `le_maxNeighborUnionCard_of_le_averageDegree`, `exists_neighborUnion_ge_literal_main`).
- `Papers/arxiv_2604_27639/Examples.lean`: Tightness Example 1 (`externalNeighborUnion`, `binomialRandom_real_notMem_neighborUnion`, `hasLaw_card_externalNeighborUnion_binomialRandom`, `integral_card_externalNeighborUnion_binomialRandom`, `binomialRandom_real_exists_externalNeighborUnion_ge_le_exp`, `tendsto_binomialRandom_real_forall_neighborUnion_le`), Tightness Example 2 (`cliquePlusIsolated`, `averageDegree_cliquePlusIsolated`, `averageDegree_cliquePlusIsolated_ge`, `card_neighborUnion_cliquePlusIsolated_le`, `maxNeighborUnionCard_cliquePlusIsolated_le`, `exists_cliquePlusIsolated_tight`), and concrete non-vacuity witness (`exists_nontrivial_main_theorem_witness`).
- `Papers/arxiv_2604_27639/Errata.lean`: Compiling witnesses for the two compiled-source discrepancies recorded in `## Formalization Notes`.

## Formalization Notes

Compiled-source discrepancies noted in János Pach, *"How large part of a graph can be covered by the neighborhoods of $k$ vertices?"* (`arXiv:2604.27639`, staged preprint dated `2026-04-30`, `GriffithsProblem.tex`).

1. **Omitted denominator in Case 1 endpoint evaluation of $P(x_0)$ (`GriffithsProblem.tex`, Proof of Lemma 2, line 250)**:
   - **Printed display**: At $x_0 := 1 - \sqrt{c}$ (under $k \ge 2$, $0 < c < 1$, and $G(c) \le \sqrt{c}$), line 250 writes
     $$P(x_0) = \frac{F(\sqrt{c}) - G(c)}{1 - c - x_0} = \sqrt{c} - G(c) \ge 0.$$
   - **Note**: Substituting $F(\sqrt{c}) = \sqrt{c}$ and $1 - c - x_0 = \sqrt{c} - c$ leaves the factor $\sqrt{c} - c \in (0, 1)$ in the denominator, so the exact value is
     $$P(1 - \sqrt{c}) = \frac{\sqrt{c} - G(c)}{\sqrt{c} - c},$$
     which differs strictly from $\sqrt{c} - G(c)$ whenever $G(c) < \sqrt{c}$.
   - **Compiling witness**: `Papers.arxiv_2604_27639.pachPPoly_eval_one_sub_sqrt_ne_sub_example` ($k = 2$, $c = 1/4$: $G(1/4) = 7/16 \le 1/2 = \sqrt{1/4}$, yet $P(1/2) = 1/4 \ne 1/16 = \sqrt{1/4} - G(1/4)$) and `Papers.arxiv_2604_27639.pachPPoly_eval_one_sub_sqrt_ne_sub_of_lt` in `Papers/arxiv_2604_27639/Errata.lean`.
   - **Formalization**: Because $\sqrt{c} - c > 0$ for all $0 < c < 1$, dividing $\sqrt{c} - G(c) \ge 0$ by $\sqrt{c} - c$ still yields $P(1 - \sqrt{c}) \ge 0$, so the Descartes sign-change argument and Lemma 2 hold unchanged (`Papers.arxiv_2604_27639.pachPPoly_eval_one_sub_sqrt` and `Papers.arxiv_2604_27639.pachPPoly_nonneg_of_ge_one_sub_sqrt` in `Papers/arxiv_2604_27639/Calculus.lean`).

2. **Misplaced closing parenthesis in Theorem 1 display (`GriffithsProblem.tex`, Theorem 1, line 98)**:
   - **Printed display**: Line 98 writes $\min\{(1 - (1 - c))^k n,\, \sqrt{c}\, n\}$ in place of $\min\{(1 - (1 - c)^k) n,\, \sqrt{c}\, n\}$ (which is the formula stated in the abstract, line 196, line 201, and Lemma 2).
   - **Note**: Literally parsed, $(1 - (1 - c))^k = c^k$, which is strictly smaller than $1 - (1 - c)^k$ for $k \ge 2$ and $0 < c < 1$ (e.g. $1/16 < 7/16$ at $k = 2$, $c = 1/4$).
   - **Compiling witness**: `Papers.arxiv_2604_27639.literal_main_parenthesization_ne_intended` in `Papers/arxiv_2604_27639/Errata.lean`.
   - **Formalization**: Both the intended stronger theorem (`Papers.arxiv_2604_27639.exists_neighborUnion_ge`) and the weaker literal parenthesization (`Papers.arxiv_2604_27639.exists_neighborUnion_ge_literal_main`) are proved in `Papers/arxiv_2604_27639/MainTheorem.lean`.

## Source & Attribution

- **Title**: *How large part of a graph can be covered by the neighborhoods of k vertices?*
- **Author(s)**: János Pach
- **Copyright**: Copyright © 2026 János Pach (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2604.27639 (`arXiv:2604.27639v1`); arXiv math.CO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
