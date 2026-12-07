# Sparse Polynomial-Weighted Expansions (`arXiv:2606.24972v4`)

> This formalization is of v4 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 (`v4.36.0`) of Han Wang, *Sparse Polynomial-Weighted Expansions* (`arXiv:2606.24972v4`, `math.NT`, 2026).

## Source & Attribution

- **Title**: *Sparse Polynomial-Weighted Expansions*
- **Author(s)**: Han Wang
- **Copyright**: Copyright © 2026 Han Wang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2606.24972 (`arXiv:2606.24972v4`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, intermediate lemmas, propositions, main theorems, corollaries, and the motivating arithmetic-progression non-uniformity example from the compiled source (`EP260_v5.tex`, Sections 1–3) are formalized inside `namespace Papers.arxiv_2606_24972` and proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

Three slight generalizations in formal signatures preserve full faithfulness to the source:

- `polynomial_window_density` (`Theorem 1.1`) holds for every $\theta > 0$ (specializing immediately to $0 < \theta \le 1$, since $N^\theta \le W \le N$ is empty for $N \ge 2$ when $\theta > 1$), allows any infinite $S \subseteq \mathbb{N}$ (which includes $S \subseteq \mathbb{N}_+$), and states the coprime-to-$b$ denominator divisibility condition directly using `Nat.radicalCoprimePart` (`PaperLib.NumberTheory.SmoothNumbers.Basic`).
- `erdos_problem_260_seq` permits $a_1 = 0$ (which contributes $0 \cdot 2^0 = 0$ to the series).
- `nonuniformity_window_density_const` holds for all $p \in \mathbb{Q}[X]$ (including $p = 0$), restricts to $S \subseteq \mathbb{N}_+$, and assumes $\theta \le 1$, matching the arithmetic-progression family $S = q\mathbb{N}_+$ and the non-empty dyadic window $W = N \ge N^\theta$.

## Module Map

- **`Papers/arxiv_2606_24972.lean`**: top-level umbrella module re-exporting all twelve submodules.
- **`Papers/arxiv_2606_24972/Defs.lean`** (Sections 1–2): `weightedSeries`, `leastIntMultiplier`, `exists_dvd_pow_radicalPart`, `binomialPoly`, `newtonCoeff`, `carrySeq`, `supportEnum`, `supportGap`, `windowWord`, `windowSpan`, `graphStep`, `graphWalk`, `topState`, `stateStep`, `stateWalk`, `IsInteriorState`, `IsStrictlyExteriorState`, `triangularDim`, `lockConst`, `extConst`, `contConst`, and `wordEntropyExp` (reusing `Nat.radicalPart`, `Nat.radicalCoprimePart`, `Polynomial.intValuedInt`, `TauCeti.binomialPolynomialBasis`, and `ProbabilityTheory.lowerAsymptoticDensity`).
- **`Papers/arxiv_2606_24972/Normalization.lean`** (Section 1): tail sign/denominator normalization (`normalizedWeight`, `tailPosCutoff`, `exists_rat_weightedSeries_tailPosCutoff`), arithmetic-progression rationality and density (`progSupport`, `weightedSeries_progSupport_mem_rat`, `lowerAsymptoticDensity_progSupport`), and density/gap bridges (`pos_lowerAsymptoticDensity_of_dyadic_windows`, `lowerAsymptoticDensity_eq_zero_iff_limsup_enum_div_nat_top`, `eventually_supportGap_le_rpow`, `tendsto_log_supportGap_div_log_supportEnum`).
- **`Papers/arxiv_2606_24972/CarriesWindows.lean`** (Section 2, Lemma 2.1–Lemma 2.3): carry recurrence and polynomial bounds (`carrySeq_succ`, `carrySeq_mem_int`, `carrySeq_bounds`, `supportGap_le_logb_add`), degree-zero density (`window_density_of_natDegree_eq_zero`), local-scale estimates (`windowDensity_ge_inv_logScale`, `windowWordLen_tendsto_unif`, `supportEnum_le_three_mul_and_window_disp`), window mass and short-window bounds (`sum_windowSpan_ge_one_sub_mul`, `sum_short_windowSpan_le`), and word entropy (`card_positiveWords_le_rpow_add`, `tendsto_wordEntropyExp_nhdsGT_zero`).
- **`Papers/arxiv_2606_24972/PolynomialLocking.lean`** (Section 2, Lemma 2.4): word carry recurrence (`wordCorrectionPoly`, `carrySeq_word_recurrence`), binomial-Vandermonde determinant identities and Cramer-rule denominator bounds (`det_ringChoose_mul_prod_factorial`, `det_ringChoose_bounds_and_cramer`), and polynomial locking on repeated prefixes (`exists_lockedGraph`).
- **`Papers/arxiv_2606_24972/InteriorBlocks.lean`** (Section 3, Lemma 3.2): $b$-primary denominator clearing and coprime denominator preservation (`coprime_den_preserved_step`, `coprime_den_preserved_walk`), interior numerator recurrence and mean-gap bound (`interior_step_num_recurrence`, `interior_walk_pow_mean_le_two_mul_den`), dyadic bands and greedy blocks (`blockScale`, `greedyBlocks`, `retainedBlocks`, `span_le_sixteen_mul_sum_retainedBlocks`), and block-word entropy and endpoint determination (`card_retainedBlockWordSet_mul_blockScale_le`, `retainedBlockWord_determines_endpoints`).
- **`Papers/arxiv_2606_24972/DichotomySampling.lean`** (Sections 2–3, Lemma 2.5, Lemma 3.3): top-Newton dynamics (`topState_graphStep`, `interior_successor_unique`, `strictlyExterior_forward_invariant`), trajectory decomposition (`interiorPrefix`, `canonicalInteriorWalk`, `transitionMidWord`, `exteriorSuffix`, `interior_exterior_dichotomy`), polynomial sublevel bound (`card_int_sublevel_le`), dense integer Lagrange sampling (`sup_abs_eval_le_of_int_samples`), and Vandermonde integral-fibre cardinality bound (`card_int_fibre_le`).
- **`Papers/arxiv_2606_24972/WindowPartition.lean`** (Section 2): four-way window index partition (`shortWindowSet`, `rareLongWindowSet`, `exteriorWindowSet`, `interiorWindowSet`, `sum_windowSpan_four_way_eq`), rare-prefix total span bound (`sum_rareLongWindowSet_le`), locked prefix carry-graph specification (`lockedPrefixGraph_spec`), and exterior-window span lower bound (`exteriorWindow_span_ge`).
- **`Papers/arxiv_2606_24972/ExteriorContribution.lean`** (Section 3, Proposition 3.1): initial strictly exterior gap lower bound (`strictlyExterior_initial_gap_ge`), leading-coefficient growth (`strictlyExterior_graphWalk_leadingCoeff_ge`), subpower exterior window count (`card_exteriorWindowSet_le`), and uniform $o(m W)$ exterior-window span bound (`sum_exteriorWindowSet_le`).
- **`Papers/arxiv_2606_24972/Coalescence.lean`** (Section 3, Lemma 3.4): high-frequency coalescence of exact block-end carry graphs (`high_frequency_coalescence`).
- **`Papers/arxiv_2606_24972/InteriorCells.lean`** (Section 3): interior error threshold (`interiorErrorBound`, `tendsto_interiorErrorBound_nhdsGT_zero`), canonical interior-window clearing and cell decomposition (`clearedDenBand`, `windowZBand`, `windowRetainedFinset`, `cellCarryGraph`, `pairCell`, `interiorWindow_canonical_spec`), and source-map endpoint cardinality bound (`card_subPairs_le_mul_endPts`).
- **`Papers/arxiv_2606_24972/InteriorContribution.lean`** (Section 3, Proposition 3.5): uniform $(\varepsilon_{\mathrm{int}}(\delta_0) + \varepsilon) m W$ interior-window span bound (`sum_interiorWindowSet_le`).
- **`Papers/arxiv_2606_24972/WindowDensity.lean`** (Section 1, Theorem 1.1, Corollary 1.2): uniform polynomial-window density (`polynomial_window_density`, `polynomial_window_density_int`), positive lower asymptotic density and logarithmic/subpower gap bounds (`lowerAsymptoticDensity_pos_of_rat_weightedSeries`, `liminf_prefixCard_div_pos_of_rat_weightedSeries`, `supportGap_le_logb_add_of_rat_weightedSeries`, `supportGap_le_rpow_of_rat_weightedSeries`, `supportGap_subpower_of_rat_weightedSeries`), irrationality criteria and bundled Corollary 1.2 (`irrational_weightedSeries_of_lowerAsymptoticDensity_eq_zero`, `irrational_weightedSeries_of_limsup_enum_div_top`, `cor_erdos`), Erdős Problem 260 (`erdos_problem_260`, `erdos_problem_260_seq`), arithmetic-progression non-uniformity (`nonuniformity_window_density_const`), and non-vacuity witnesses (`polynomial_window_density_nonvacuous`, `erdos_problem_260_pow_two_irrational`).

## Formalization Notes

Statement discrepancies: None.
