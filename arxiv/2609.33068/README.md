# Counting Reachable Positions in a Simplified Model of Connect Four

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Counting Reachable Positions in a Simplified Model of Connect Four*
- **Author(s)**: Alistair Folster
- **Copyright**: Copyright © 2026 Alistair Folster (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.33068 (`arXiv:2609.33068v1`); DOI: https://doi.org/10.61091/jcmcc131-04; J. Comb. Math. Comb. Comput. 131 (2026) 57-65
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This formalization covers all definitions, lemmas, propositions, theorems, corollaries, numerical bound derivations, and asymptotic conjecture equivalences in `arXiv:2609.33068v1` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **Exact combinatorial and asymptotic theorems (Sections 2–4)**: Every theorem, lemma, proposition, and corollary in Sections 2, 3, and 4 is proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
- **Numerical growth-rate bounds (Subsection 4.1)**: `growthRate_two_bounds` (`1.73322 < λ_2 < 1.85296`), `growthRate_three_bounds` (`1.73322 < λ_3 ≤ 2`), and `growthRate_ge_four_bounds` (`1.84504 < λ_n ≤ 2` for `n ≥ 4`) are proved **unconditionally** under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), combining `[1, 1, 0, 0]`-avoiding minimal-rank move sequences (`growthRate_two_lt_upper`) and finite-window transfer-matrix sub-eigenvector witnesses (`lt_growthRate_two`, `lt_growthRate_four`). The root-bound derivations from the external OEIS/BFS counts cited in Subsection 4.1 (`growthRate_two_le_of_F_count` and `le_growthRate_two_of_uniformHeight`) are also formalized.
- **Open conjecture (Subsection 4.2)**: The asymptotic relation $T_{k, n} \sim F(n, k)$ for fixed $n$ is formalized as a `Prop` predicate `FixedColumnsDominanceConjecture n` and proved equivalent for $n \ge 1$ to $F(n - 1, k) = o(F(n, k))$ and $\lim_{k \to \infty} T_{k, n} / F(n, k) = 1$.

## Module Map

| Source Section | Results | Lean Module | Key Declarations |
|:--- |:--- |:--- |:--- |
| Sections 1–2, 3, 4 | Core definitions (`Position`, `Reachable`, `F`, `T`, `growthRate`) | [`Defs.lean`](Papers/arxiv_2609_33068/Defs.lean) | `TokenColor`, `Position`, `size`, `IsColorBalanced`, `colorInvertPos`, `applyMoves`, `Reachable`, `F`, `T`, `growthRate` |
| Section 2 | Preliminary upper bound (Eq. 1) | [`FixedSize.lean`](Papers/arxiv_2609_33068/FixedSize.lean) | `card_positions_of_size`, `card_colorBalanced_of_size`, `F_le_choose_mul_choose` |
| Section 3 | Expansion in $T_{k, i}$ (Eq. 2) & polynomiality (Theorem 1) | [`FixedSize.lean`](Papers/arxiv_2609_33068/FixedSize.lean) | `F_eq_sum_T`, `F_eq_sum_T_Icc`, `T_one_right`, `T_diag_eq`, `exists_polynomial_F` |
| Section 3 | Crown removal (Lemma 2), reachability threshold $i > k/2$ (Theorem 3), partial formula (Corollary 4) | [`FixedSize.lean`](Papers/arxiv_2609_33068/FixedSize.lean) | `reachable_of_crown_removal`, `reachable_of_two_mul_support_gt`, `T_eq_choose_mul_choose`, `T_zero_one_ne_choose` |
| Section 3 | Unreachable color-balanced polynomial (Corollary 5) & $n \to \infty$ asymptotics (Corollary 6) | [`FixedSize.lean`](Papers/arxiv_2609_33068/FixedSize.lean) | `card_unreachable_colorBalanced_of_size`, `exists_polynomial_unreachable_colorBalanced`, `F_isEquivalent_as_cols_tendsto_atTop` |
| Section 4 | Submultiplicativity & existence of $\lambda_n \le 2$ (Theorem 7) | [`GrowthRate.lean`](Papers/arxiv_2609_33068/GrowthRate.lean) | `F_mul_le`, `tendsto_F_rpow_growthRate`, `growthRate_le_two` |
| Section 4 | Even-size submonoid & finite generating set (Proposition 8) | [`GrowthRate.lean`](Papers/arxiv_2609_33068/GrowthRate.lean) | `reachable_mul_of_even_size`, `evenReachableSubmonoid`, `card_evenReachableGenerators`, `evenReachableSubmonoid_eq_closure` |
| Section 4 | Monotonicity & $\lim_{n \to \infty} \lambda_n = 2$ (Theorem 9) | [`GrowthRate.lean`](Papers/arxiv_2609_33068/GrowthRate.lean) | `F_mono_cols`, `growthRate_mono`, `centralBinom_rpow_le_growthRate_two_mul`, `tendsto_growthRate_atTop` |
| Subsection 4.1 | Unconditional upper bound $\lambda_2 < 1.85296$ via `[1, 1, 0, 0]`-avoidance | [`UpperBoundTwo.lean`](Papers/arxiv_2609_33068/UpperBoundTwo.lean) | `growthRate_two_lt_upper` |
| Subsection 4.1 | Unconditional lower bounds $1.73322 < \lambda_2$ & $1.84504 < \lambda_4$ via transfer-matrix witnesses | [`NumericalBounds.lean`](Papers/arxiv_2609_33068/NumericalBounds.lean) | `lt_growthRate_two`, `lt_growthRate_four` |
| Subsection 4.1 | Uniform-height free submonoid bound & numerical bounds on $\lambda_2, \lambda_3, \lambda_n$ ($n \ge 4$) | [`BoundsAndConjecture.lean`](Papers/arxiv_2609_33068/BoundsAndConjecture.lean) | `uniformHeightReachableCount`, `pow_uniformHeightReachableCount_le_F`, `uniformHeight_rpow_le_growthRate`, `growthRate_two_le_of_F_count`, `le_growthRate_two_of_uniformHeight`, `growthRate_two_bounds`, `growthRate_three_bounds`, `growthRate_ge_four_bounds` |
| Subsection 4.2 | Dominance conjecture $T_{k, n} \sim F(n, k)$ & equivalences | [`BoundsAndConjecture.lean`](Papers/arxiv_2609_33068/BoundsAndConjecture.lean) | `FixedColumnsDominanceConjecture`, `fixedColumnsDominanceConjecture_iff_isLittleO`, `fixedColumnsDominanceConjecture_iff_tendsto_div` |

## Formalization Notes

- **Corollary 4 and single-column count $T_{k, 1} = 1$ (Section 3, `Counting_Reachable_Positions_in_a_Simplified_Model_of_Connect_Four.tex:84,117-120`)**: The paper introduces $T_{k, i}$ in the standing context $k > 0$ (line 74), though Corollary 4 and the remark $T_{k, 1} = 1$ omit an explicit $k > 0$ guard. At $k = 0, i = 1$, $T_{0, 1} = 0$ whereas $\binom{0-1}{1-1}\binom{0}{0} = 1$ (witnessed in `T_zero_one_ne_choose`). Both `T_one_right` and `T_eq_choose_mul_choose` include `hk : 0 < k`; for all $k \ge 1$ and $i > k / 2$ (including $i > k$, where both sides vanish), `T_eq_choose_mul_choose` holds unconditionally.
- **Subsection 4.1 numerical bounds (`Counting_Reachable_Positions_in_a_Simplified_Model_of_Connect_Four.tex:211-226`)**: The source paper derives `1.73322 < λ_2 < 1.85296`, `1.73322 < λ_3 ≤ 2`, and `1.84504 < λ_n ≤ 2` ($n \ge 4$) by citing $F(2, 35) = 2{,}372{,}700{,}708$ from OEIS A320452 and reporting BFS enumerations of $43{,}986{,}734$ (for $16 \times 2$) and $2{,}421{,}904$ (for $6 \times 4$). In this formalization, `growthRate_two_bounds`, `growthRate_three_bounds`, and `growthRate_ge_four_bounds` are proved **unconditionally** under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) using `[1, 1, 0, 0]`-avoiding minimal-rank move representatives (`growthRate_two_lt_upper` in `UpperBoundTwo.lean`) and finite-window transfer-matrix sub-eigenvector witnesses (`lt_growthRate_two` and `lt_growthRate_four` in `NumericalBounds.lean`). The exact derivations of the root bounds from those three cited finite counts are also preserved conditionally in `growthRate_two_le_of_F_count` and `le_growthRate_two_of_uniformHeight`.
- **Subsection 4.1 uniform-height free submonoid (`Counting_Reachable_Positions_in_a_Simplified_Model_of_Connect_Four.tex:213-214`)**: `list_prod_injective_uniformHeightReachable` requires `0 < n` and `0 < m` (when `n = 0` or `m = 0`, `uniformHeightReachable n m = {1}`, whose generated submonoid `{1}` is trivial rather than free on `{1}`).
- **Subsection 4.2 conjecture equivalences (`Counting_Reachable_Positions_in_a_Simplified_Model_of_Connect_Four.tex:234-247`)**: `fixedColumnsDominanceConjecture_iff_isLittleO` and `fixedColumnsDominanceConjecture_iff_tendsto_div` include the natural domain guard `1 ≤ n` so that $F(n - 1, k)$ and $T_{k, n} / F(n, k)$ avoid the degenerate $n = 0$ case ($F(0, k) = 0$ for $k \ge 1$).
