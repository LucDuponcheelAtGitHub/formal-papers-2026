# Formalization of `arXiv:2606.15618v1`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *A sharp $p$-biased product bound for $r$-cross-intersecting families* (`arXiv:2606.15618v1`, `cross-int-Jun12.tex`).

## Source & Attribution

- **Title**: *A sharp $p$-biased product bound for $r$-cross-intersecting families*
- **Author(s)**: Fan Chang, Hong Liu, Miao Liu
- **Copyright**: Copyright © 2026 Fan Chang, Hong Liu, Miao Liu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2606.15618 (`arXiv:2606.15618v1`); arXiv math.CO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, intermediate lemmas, propositions, theorems, corollaries, and sharpness/counterexample constructions compiled in `cross-int-Jun12.tex` (`arXiv:2606.15618v1`) are formalized and proved under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero external `megatheorem` axioms.

Notes on faithful scope:
- **Frankl–Tokushige unequal-bias conjecture (`Conjecture A`)**: formalized as the canonical open-conjecture predicate `BooleanFunction.FranklTokushigeCrossIntersectingConjecture` in `PaperLib.Combinatorics.SetFamily.CrossIntersectingTuple`. Its equal-bias case is proved (`Papers.arxiv_2606_15618.frankl_tokushige_equal_bias`), Tokushige's $r = 3$ conjecture (`Algebr. Comb.` 5 (2022), Conjecture 4.11) is confirmed unconditionally (`tokushige_three_cross_intersecting_product`), and the log-balanced unequal-bias range is proved (`prod_pBiasedMeasure_le_prod_of_log_balanced`).
- **Binomial tail estimates (`UniformConsequences.lean`)**: Corollaries 5.1 and 5.2 deduce $\mathbb{P}(\mathrm{Bin}(n, p) \ge k) \to 1$ cleanly from Chebyshev's inequality (`ExtremalProduct.pBiasedMeasure_card_lt_le`) rather than Chernoff bounds, proving the exact paper statements under the exact same assumptions.
- **Redundant parameter in Corollary 5.3 (`HypergraphProduct.lean`)**: the paper's condition $s = \lceil 1/(1 - q_0)\rceil \le r$ follows automatically from $p_i \in (0, 1)$ and the log-balance hypothesis `hBal` (proved separately as `ceil_one_div_one_sub_le_of_log_balanced`), so `prod_pBiasedMeasure_le_prod_of_log_balanced` omits that redundant assumption.

## Module Map

### `PaperLib` Foundations (Paper-Independent Reusable API)

- [`PaperLib.Combinatorics.BooleanFunction.BiasedFKN`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Combinatorics/BooleanFunction/BiasedFKN.lean): monotone $p$-biased Friedgut–Kalai–Naor theorem (`exists_star_or_const_of_isUpperSet_pBiasedFourierTail_le`), log-measure two-point and product comparison (`pBiasedMeasure_le_rpow_div_log_of_isUpperSet`, `pBiasedMeasure_principalUpper_eq_rpow_div_log`), and principal star/anti-star API.
- [`PaperLib.Combinatorics.SetFamily.CrossIntersectingTuple`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Combinatorics/SetFamily/CrossIntersectingTuple.lean): $r$-cross-intersecting tuple predicate (`Set.IsCrossIntersectingTuple`), Alexander dual families (`BooleanFunction.dualFamily`), $r$-coloring coordinate projections and critical-bias sum/product bounds (`sum_pBiasedMeasure_critical_le_of_isCrossIntersectingTuple`, `prod_pBiasedMeasure_critical_le_of_isCrossIntersectingTuple`), and `BooleanFunction.FranklTokushigeCrossIntersectingConjecture`.

### `Papers.arxiv_2606_15618`

- [`Papers/arxiv_2606_15618.lean`](Papers/arxiv_2606_15618/): root export module.
- [`ExtremalProduct.lean`](Papers/arxiv_2606_15618/ExtremalProduct.lean): critical bias `criticalBias`, Cartwright–Field AM–GM stability (`am_gm_stability_cartwright_field`, `agm_stability_sub_sum`), `critical_sum_le`, `comparison_lemma`, sharp product bound (`prod_pBiasedMeasure_le_pow`, `frankl_tokushige_equal_bias`, `tokushige_three_cross_intersecting_product`), binomial variance/Chebyshev lower tail (`pBiasedMeasure_card_lt_le`), and supercritical Hamming sharpness (`supercriticalHammingFamily`, `eventually_supercritical_prod_gt_pow`).
- [`AdditiveStability.lean`](Papers/arxiv_2606_15618/AdditiveStability.lean): `biased_fkn_monotone`, Alexander-dual covering (`dual_family_covering`, `dual_family_properties`), uniform $r$-coloring Fourier characters (`coloringCoordChar`, `coloringBasis`, `coloringBasis_gram_quadForm_ge`), critical-bias additive stability (`critical_additive_stability`, Theorem 1.3), and balanced stability (`balanced_critical_additive_stability`, Corollary 4.4).
- [`ProductStability.lean`](Papers/arxiv_2606_15618/ProductStability.lean): quantitative product-form stability (`prod_pBiasedMeasure_stability`, Theorem 1.2) via coordinate slices (`sliceZero`, `sliceOne`), the $r = 2, p = 1/2$ majority counterexample (`majorityFamily`, `majorityFamily_symmDiff_principalStar_ge`), and the linear-$\varepsilon$ deletion sharpness family (`deletionStarFamily`, `prod_pBiasedMeasure_deletionStar`).
- [`UniformConsequences.lean`](Papers/arxiv_2606_15618/UniformConsequences.lean): uniform $1$-stars (`uniformStarFinset`), upward local LYM bridge (`card_div_choose_le_upperClosure_slice`, `pBiasedMeasure_upperClosure_ge_of_sized`), asymptotic uniform product bound (`uniform_prod_limsup_le`, Corollary 5.1), and uniform stability (`uniform_prod_stability`, Corollary 5.2).
- [`HypergraphProduct.lean`](Papers/arxiv_2606_15618/HypergraphProduct.lean): log-balanced unequal-bias bound (`ceil_one_div_one_sub_le_of_log_balanced`, `prod_pBiasedMeasure_le_prod_of_log_balanced`, Corollary 5.3; `log_balanced_top_range_eq`), index-hypergraph product bound (`prod_pBiasedMeasure_le_pow_hypergraphCoverNum`, Theorem 5.4), fractional matching LP strong duality (`hypergraphWeightedCoverNum_eq_sSup_dual`, `hypergraphWeightedCoverNum_toHypergraph_eq_mul_fracMatchingNum`), strong-independence product bound (`prod_pBiasedMeasure_le_pow_strongIndepNum`, Corollary 5.5), and $(k, q)$-piercing bound with tightness witness (`prod_pBiasedMeasure_le_pow_piercing`, `piercingTightnessFamily_spec`).

## Verification

- `lake build PaperLib.Combinatorics.BooleanFunction.BiasedFKN PaperLib.Combinatorics.SetFamily.CrossIntersectingTuple`
- `lake exe runLinter --no-build PaperLib.Combinatorics.BooleanFunction.BiasedFKN PaperLib.Combinatorics.SetFamily.CrossIntersectingTuple`
- `lake exe module-system 'Papers.arxiv_2606_15618' PaperLib.Combinatorics.BooleanFunction.BiasedFKN PaperLib.Combinatorics.SetFamily.CrossIntersectingTuple`
- `lake exe axioms --module 'Papers.arxiv_2606_15618'`
