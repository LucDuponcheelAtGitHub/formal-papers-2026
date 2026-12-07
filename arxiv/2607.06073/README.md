# `arxiv-2607.06073`: Product-Free Subsets of `(0, 1)`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Product-free subsets of $(0,1)$* by Leonardo Franchi, W. T. Gowers, and Fredy Yip. All declarations live strictly in `namespace Papers.arxiv_2607_06073` and are proved without `sorry` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Product-free subsets of $(0,1)$*
- **Author(s)**: Leonardo Franchi, W. T. Gowers, Fredy Yip
- **Copyright**: Copyright © 2026 Leonardo Franchi, W. T. Gowers, Fredy Yip (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2607.06073v1 (`arXiv:2607.06073v1`, submitted 2026-07-07, updated 2026-07-08); arXiv math.CO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Coverage

- **Coverage**: Formalizes all 49 definitions, lemmas, propositions, theorems, and corollaries in `product_set_arxiv.tex` (`arXiv:2607.06073v1`, submitted 2026-07-07, updated 2026-07-08), together with the finite and bi-infinite geometric open product-free families approaching measure `1 / 3` inside `(0, 1)`, the single-interval, arithmetic-progression, and interval-minus-small-set equality families for Theorem 1.2, the discrete block equality family for Corollary 1.6, the period-`3` equality witness for Lemma 2.1, and the `[0, 1] ∪ [4, 6] ∪ [8, 11]` counterexample to the hypothetical endpoint-discrepancy inequality.

## Formalization Notes

- **Borel vs. Lebesgue measurability**: On `ℝ`, `MeasurableSet` denotes Borel measurability (`BorelSpace ℝ`), matching Theorem 1.2 and Corollary 1.5 directly; for Lemma 1.3 (`posDiscrepancy_le_of_nullMeasurableSet_disjoint_sub`) and Lemma 2.1 (`cumMeasure_triple_sum_le_of_nullMeasurableSet`, `cumMeasure_triple_sum_le_of_nullMeasurableSet_of_isLeast`), both the Borel and full Lebesgue-measurable (`NullMeasurableSet A volume`) statements are proved.
- **Nonemptiness in Corollary 3.14**: In `volume_real_add_ge_of_posDiscrepancy_ge` and `volume_real_sub_ge_of_posDiscrepancy_ge` (Corollary 3.14), the hypothesis `B.Nonempty` is made explicit (matching Theorem 3.12, and required when `d(B) = 0` since `|A + ∅| = 0`).

## Module Map

- `Papers/arxiv_2607_06073.lean`: Root module exporting all paper modules.
- `Papers/arxiv_2607_06073/Defs.lean`: Interval/positive/endpoint/edge discrepancies, cumulative measure `f(u) = |A ∩ [0, u]|`, nearest gap endpoints `lastBefore`/`firstAfter`, balanced intervals, and `IsFiniteClosedIntervalUnion`.
- `Papers/arxiv_2607_06073/Discrepancy.lean`: Lipschitz continuity and compact attainment of discrepancies, arbitrary-interval supremum characterization (`posDiscrepancy_eq_sSup_ordConnected`), connected closed-intersection criterion, Lemmas 1.3 and 1.4 (`posDiscrepancy_le_of_disjoint_sub`, `posDiscrepancy_le_of_nullMeasurableSet_disjoint_sub`, `posDiscrepancy_lt_of_isClosed_disjoint_sub`, `posDiscrepancy_le_of_forall_length_le`, `posDiscrepancy_le_of_forall_interval_le`), Lemma 4.1 (`sub_lt_one_of_isMax_intervalDiscrepancy`), and sum-free interval measure bounds.
- `Papers/arxiv_2607_06073/BalancedIntervals.lean`: Canonical disjoint closed-interval decompositions (`intervalCount`) and Section 3.1 theory of left/right-balanced intervals, maximal balanced partitions, and one-sided sumset bounds (Lemmas/Corollaries 3.3–3.11).
- `Papers/arxiv_2607_06073/EndpointBoost.lean`: Section 4.2 Lemmas 4.2 (`leftEndDiscrepancy_eq_zero_of_mem`) and 4.3 (`two_mul_volume_real_inter_le_sum_inter`, `two_mul_volume_real_inter_le_diff_inter`), maximizing-interval mass/trimmed bounds, and Lemma 4.10 (`two_mul_cumMeasure_add_inter_sub_le_diff`).
- `Papers/arxiv_2607_06073/PeriodicApproximation.lean`: Lemma 3.13 (`periodicGridSet`, `volume_real_inter_periodicGridSet_bounds`, `volume_real_inter_periodicGridSet_bounds_of_ordConnected`), continuous discrepancy thinning (`exists_thinning_posDiscrepancy_eq`), compact outer approximation by finite closed-interval unions, and integer-translate amplification bounds.
- `Papers/arxiv_2607_06073/ProductFreeReduction.lean`: Section 2 `-log`/`exp(-·)` correspondence, Tonelli integration by parts, `1 / 2` bound, positive lower-bound gap for open sum-free sets, exponential `< 1 / 3` deduction, inner-compact/outer-interval regularity reductions, and Lemma 4.4 (`exists_interval_neighborhood_of_triple_gt`).
- `Papers/arxiv_2607_06073/SumsetDiscrepancy.lean`: Theorem 3.12 (`volume_real_add_ge_of_posDiscrepancy_eq`), Theorem 1.2 (`ofReal_four_mul_sub_two_mul_posDiscrepancy_le_volume_{add,sub}` and real forms), Corollaries 1.5, 1.6, 2.2, 3.14, Section 2 cumulative-measure bounds (`cumMeasure_le_add_posDiscrepancy_div_three`, `cumMeasure_le_add_min_div_three`), and small-doubling convex-hull stability Corollary 3.15 (`min_convexHull_sdiff_le_volume_real_add_sub_two`, `sSup_sub_sInf_le_of_volume_real_add_le_of_lt_three`, `eq_Icc_sInf_sSup_of_volume_real_add_le_two_mul`).
- `Papers/arxiv_2607_06073/SharpnessExamples.lean`: Finite and bi-infinite geometric product-free families approaching measure `1 / 3` inside `(0, 1)`, period-`3` equality set, single-interval, arithmetic-progression, and interval-minus-small-set equality families for Theorem 1.2, discrete block equality family for Corollary 1.6, and the `[0, 1] ∪ [4, 6] ∪ [8, 11]` endpoint-discrepancy counterexample.
- `Papers/arxiv_2607_06073/MaximizingInterval.lean`: Subsections 4.3–4.6 (`one_sub_posDiscrepancy_lt_cumMeasure_sub`, `disjoint_Icc_sub_one_sub_length`, `right_endpoint_lt`, `left_endpoint_lt_sub_one`, `one_le_firstAfter_sub_lastBefore`, `two_mul_cumMeasure_add_inter_le_diff`, `firstAfter_le_left_endpoint_of_lt`, `three_mul_cumMeasure_sub_one_le`, `right_endpoint_lt_sub_one`, `three_lt_add_one_sub`).
- `Papers/arxiv_2607_06073/RangeReduction.lean`: Subsections 4.7–4.8 (`two_lt_left_endpoint`, `diff_eq_sub_one`, `alt_diff_eq`, `sumsetGapSlack_nonneg`, `sub_two_lt_lastBefore`, `Icc_subset_and_disjoint_lastBefore_add_right_sub_one`, `one_le_firstAfter_x_sub_lastBefore_x`, `one_half_lt_posDiscrepancy_inter`, `nonempty_inter_Icc_sub_two_sub_one`, `inter_sub_two_mul_le_sumsetGapSlack`, `sub_lt_four_sub_prevBlockReach_add`, `sub_lt_three_add_length`).
- `Papers/arxiv_2607_06073/TripleSumBound.lean`: Subsections 4.9–4.11 (`cumMeasure_b_sub_two_sub_a_sub_two_gt`, `lastBefore_two_and_firstAfter_two_bounds`, `two_mul_cumMeasure_add_two_inter_le_diff`, `double_boost_diff_inter_bounds`, `lastBefore_lt_two_and_eq`, `cumMeasure_triple_prep_le`, `false_of_max_intervalDiscrepancy_triple_gt`), Lemma 2.1 (`cumMeasure_triple_sum_le`, `cumMeasure_triple_sum_le_of_isLeast`, `cumMeasure_triple_sum_le_of_nullMeasurableSet`, `cumMeasure_triple_sum_le_of_nullMeasurableSet_of_isLeast`), and Theorem 1.1 (`volume_real_lt_one_third_of_isOpen_isMulFree`, `volume_lt_one_third_of_isOpen_isMulFree`).
