# Formalization of `arXiv:2601.17401`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *An identity relating $n$-nacci numbers, partitions, and products of binomial coefficients* by Dušan Dragutinović (`arXiv:2601.17401v1`, dated 2026-01-24).

## Source & Attribution

- **Title**: *An identity relating $n$-nacci numbers, partitions, and products of binomial coefficients*
- **Author(s)**: Dušan Dragutinović
- **Copyright**: Copyright © 2026 Dušan Dragutinović (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2601.17401 (`arXiv:2601.17401v1`); arXiv math.CO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, lemmas, propositions, theorems, corollaries, examples, remarks, and combinatorial Hasse-diagram relations in `arXiv:2601.17401` (Sections 1–4) are formalized and proved in Lean 4 with standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) via the umbrella module [`Papers.arxiv_2601_17401`](Papers/arxiv_2601_17401/).

- **Section 1 & Section 3**: $n$-nacci numbers via upstream `Nat.kBonacci`, Lucas's Fibonacci binomial identity (`kBonacci_two_add_one`), counts `finalTypeCount` and `finalTypeCountZ`, Lemma on non-increasing $n$-tuple sums (`finalTypeCount_eq_sum_nonincSumTuples`), Pascal-telescoping recurrence (`finalTypeCountZ_recurrence`), identification `finalTypeCount_eq_kBonacci`, main identity `kBonacci_add_sub_one_eq_sum_nonincSumTuples`, and the $n = g$ specialization `kBonacci_two_mul_sub_one` / `sum_partition_prodAdjChoose_via_kBonacci`.
- **Section 2**: final types `FinalType g` backed by `EkedahlOort.IsElementarySeq` (`equivElementarySeq`, `orderIsoElementarySeq`, `card_finalType`), fixed index `fixedIndex` (`fixedIndex_eq_pRank`, `isGreatest_fixedIndex`, `card_finalType_fixedIndex_eq_zero`), associated partitions `deltaOfFinalType`, checkpoint characterization `hasPartitionWith_iff`, enumeration `card_hasPartitionWith`, `2^(g - 1)` binomial-product sum `sum_partition_prodAdjChoose`, and the rectangular uniqueness criterion `card_hasPartitionWith_eq_one_iff`. (Subsection 2.4 gives informal algebro-geometric motivation via Ekedahl–Oort types and Dieudonné modules of principally polarized abelian varieties over $\overline{\mathbb{F}}_p$, referencing [Oor01] and [HW36], with no new definitions or numbered claims.)
- **Section 4**: partial orders `FinalTypeLe` ($\le_{ft}$), `PartialPartitionLe` ($\le_{pp}$), `RightDominanceLe` ($\le_{do}$), and `LeftDominanceLe` ($\le_{do'}$, equated with `Nat.Partition.Dominates` via `leftDominanceLe_iff_dominates`), extension invariance (`finalTypeLe_extend_iff`), grouping monotonicity (`finalTypeLe_of_partialPartitionLe`), equal-length incomparability (`not_finalTypeLe_of_card_parts_eq`), dominance implication (`card_parts_le_and_rightDominanceLe_of_finalTypeLe`), adjacent-length bounds (`not_finalTypeLe_succ_and_bounds_of_finalTypeLe`), $\delta'_{n+1} = 1$ equivalence (`finalTypeLe_iff_partialPartitionLe_of_last_eq_one`), equality on $g \le 5$ (`finalTypeLe_iff_partialPartitionLe_of_le_five`), minimal separation at $g = 6$ (`exmp_genus6_p33_p222`), and the full comparison summary (`summary_partition_orders`).

## Module Map

| Source section | Lean module | Main declarations |
| :--- | :--- | :--- |
| Section 2 | [`FinalTypes.lean`](Papers/arxiv_2601_17401/FinalTypes.lean) | `FinalType`, `FinalType.equivElementarySeq`, `FinalType.orderIsoElementarySeq`, `FinalType.fixedIndex`, `FinalType.fixedIndex_eq_pRank`, `deltaOfFinalType`, `HasPartitionWith`, `prodAdjChoose`, `card_hasPartitionWith`, `sum_partition_prodAdjChoose`, `card_hasPartitionWith_eq_one_iff` |
| Sections 1 & 3 | [`NNacci.lean`](Papers/arxiv_2601_17401/NNacci.lean) | `finalTypeCount`, `finalTypeCountZ`, `nonincSumTuples`, `tupleAdjChoose`, `finalTypeCount_eq_sum_nonincSumTuples`, `exactPartSum_recurrence`, `finalTypeCountZ_recurrence`, `kBonacci_two_add_one`, `finalTypeCount_eq_kBonacci`, `kBonacci_add_sub_one_eq_sum_nonincSumTuples`, `kBonacci_two_mul_sub_one`, `sum_partition_prodAdjChoose_via_kBonacci` |
| Section 4 (foundations) | [`PartitionOrdersBase.lean`](Papers/arxiv_2601_17401/PartitionOrdersBase.lean) | `FinalTypeLe`, `maxFinalType`, `finalTypeLe_iff_maxFinalType_le`, `PartialPartitionLe`, `RightDominanceLe`, `LeftDominanceLe`, `leftDominanceLe_iff_dominates`, `extendPartition`, `finalTypeLe_extend_iff` |
| Section 4.1 (comparisons) | [`PartitionOrders.lean`](Papers/arxiv_2601_17401/PartitionOrders.lean) | `finalTypeLe_of_mergeTwoParts`, `finalTypeLe_of_partialPartitionLe`, `not_finalTypeLe_of_card_parts_eq`, `card_parts_le_and_rightDominanceLe_of_finalTypeLe`, `not_finalTypeLe_succ_and_bounds_of_finalTypeLe`, `finalTypeLe_iff_partialPartitionLe_of_last_eq_one` |
| Section 4 & Section 1 summary | [`PartitionExamples.lean`](Papers/arxiv_2601_17401/PartitionExamples.lean) | `partOfList`, `finalTypeLe_iff_partialPartitionLe_of_le_five`, `fig_genus345_edges`, `remark_do_genus4`, `exmp_genus6_p33_p222`, `fig_genus6_edges`, `summary_partition_orders` |

## Formalization Notes

Four minor discrepancies in `arXiv:2601.17401v1` (one order-reversal typo in the prose of Proposition 4.8, one omitted Hasse arrow `42 → 321` in Figure 2, and two localized proof-step inaccuracies where the stated theorems remain valid) are documented with Lean witnesses below.

All references below are to the compiled LaTeX source `main.tex` of `arXiv:2601.17401v1` (dated 2026-01-24).

### 1. Reversed shorthand `δ' ≤_{do} δ` in Proposition 4.8

- **Source location**: `main.tex`, Section 4.1, lines 540 and 544 (Proposition 4.8).
- **Discrepancy**: Line 540 and the statement of Proposition 4.8 (line 544) write that `δ ≤_{ft} δ'` implies `δ' ≤_{do} δ`, immediately followed by "i.e., `∑_{i=m-k}^m δ'_i ≤ ∑_{i=n-k}^n δ_i` for any `k ≥ 0`" (where `|δ| = n` and `|δ'| = m`). Under the paper's definition of `≤_{do}` (Section 4, line 461), the inequality `∑_{i=m-k}^m δ'_i ≤ ∑_{i=n-k}^n δ_i` is `δ ≤_{do} δ'`, rather than `δ' ≤_{do} δ`. Remark 4.3, Proposition 4.12, and the Section 1 summary proposition all use the intended direction `δ ≤_{do} δ'`.
- **Lean counterexample**: `Papers.arxiv_2601_17401.exists_finalTypeLe_not_reverse_rightDominanceLe` in [`PartitionExamples.lean`](Papers/arxiv_2601_17401/PartitionExamples.lean) shows that for `g = 3`, `δ = 3`, and `δ' = 21`, both `FinalTypeLe p3 p21` and `RightDominanceLe p3 p21` hold, while `¬ RightDominanceLe p21 p3`.
- **Repaired formalization**: `Papers.arxiv_2601_17401.card_parts_le_and_rightDominanceLe_of_finalTypeLe` in [`PartitionOrders.lean`](Papers/arxiv_2601_17401/PartitionOrders.lean) proves `FinalTypeLe δ δ' → δ.parts.card ≤ δ'.parts.card ∧ RightDominanceLe δ δ'`.

### 2. Omitted arrow `42 → 321` in Figure 2

- **Source location**: `main.tex`, Example 4.11 (lines 608–645), Figure 2 (lines 614–644).
- **Discrepancy**: The caption describes Figure 2 as indicating the relations `δ ≤_{ft} δ'` among all partitions `δ ⊢ 6`. In the `tikzcd` diagram (lines 616–640), `42` (entry `5-3`) has arrows to `411` and `222`, omitting the covering arrow `42 → 321` (`5-3` to `4-1`); neither `411` nor `222` precedes `321`, so `42 ≤_{ft} 321` does not appear in the transitive closure of the drawn arrows.
- **Lean witness and verification**: `Papers.arxiv_2601_17401.p42_finalTypeLe_p321` in [`PartitionExamples.lean`](Papers/arxiv_2601_17401/PartitionExamples.lean) proves `PartialPartitionLe p42 p321 ∧ FinalTypeLe p42 p321`, and `Papers.arxiv_2601_17401.fig_genus6_edges` verifies all 16 drawn solid arrows, the omitted arrow `42 → 321`, the dashed relation `33 → 222`, and `51 ≰_{ft} 222`.

### 3. Shifted formula `ν'(f + i) = f + ν(i)` in the proof of Lemma 4.4

- **Source location**: `main.tex`, proof of Lemma 4.4 (line 484).
- **Discrepancy**: The proof asserts that a final type `ν'` realizing `h δ₁ … δₘ f` satisfies `ν'(i) = 0` for `1 ≤ i ≤ f` and `ν'(f + i) = f + ν(i)` for `1 ≤ i ≤ g`. Whenever `f ≥ 2`, `ν'(f) = 0` and the unit-step bound give `ν'(f + 1) ≤ 1 < f ≤ f + ν(1)`. The equality `ν'(f + i) = f + ν(i)` holds on `δₘ ≤ i ≤ g`, while on `[f, f + δₘ]` the function `ν'` transitions from `0` to `f`. The statement of Lemma 4.4 remains valid.
- **Lean counterexample**: `Papers.arxiv_2601_17401.exists_extension_shift_ne` in [`PartitionExamples.lean`](Papers/arxiv_2601_17401/PartitionExamples.lean) verifies at `g = 2`, `δ = 2`, `h = 2`, `f = 2` that realizing final types `ν` of `2` and `ν'` of `222` exist and satisfy `ν' (2 + 1) ≠ 2 + ν 1` for every such pair.
- **Repaired formalization**: `Papers.arxiv_2601_17401.finalTypeLe_extend_iff` in [`PartitionOrdersBase.lean`](Papers/arxiv_2601_17401/PartitionOrdersBase.lean) proves Lemma 4.4 directly by analyzing the three intervals `[0, f + δₘ]`, `[f + δₘ, f + g]`, and `[f + g, f + g + h]`.

### 4. Induction step in the proof of Corollary 4.10

- **Source location**: `main.tex`, proof of Corollary 4.10 (lines 600–602).
- **Discrepancy**: In the case `δₙ = δ'ₙ + 1`, the proof cites equation (4.4) (`∑_{i=j}^n δᵢ ≤ ∑_{i=j}^{n+1} δ'ᵢ`) for `i = n - 1` to obtain `δ_{n-1} ≤ δ'_{n-1}` and concludes by induction from equation (4.4) alone that `δᵢ ≤ δ'ᵢ` for all `1 ≤ i < n`. While equation (4.4) gives `δ_{n-1} ≤ δ'_{n-1}`, strict inequality `δ_{n-1} < δ'_{n-1}` allows even the full two-sided suffix inequalities of Proposition 4.9 (`∑_{i=j+1}^{n+1} δ'ᵢ ≤ ∑_{i=j}^n δᵢ ≤ ∑_{i=j}^{n+1} δ'ᵢ`, line 568, hence equation (4.4) as well) to hold simultaneously with `δ₁ > δ'₁` when `≤_{ft}` is not invoked again. The statement of Corollary 4.10 remains valid.
- **Lean counterexample**: `Papers.arxiv_2601_17401.exists_bounds_last_succ_not_part_le` in [`PartitionExamples.lean`](Papers/arxiv_2601_17401/PartitionExamples.lean) constructs `δ = [5, 3, 3]` and `δ' = [4, 4, 2, 1]` at `g = 11`, satisfying all two-sided suffix inequalities of Proposition 4.9 (and hence equation (4.4)), `δ₃ = δ'₃ + 1`, `δ'₄ = 1`, `δ₁ ≠ δ'₁`, and `δ₃ ≠ δ'₄`, while `δ'₁ < δ₁` (and `¬ FinalTypeLe δ δ'`).
- **Repaired formalization**: `Papers.arxiv_2601_17401.finalTypeLe_iff_partialPartitionLe_of_last_eq_one` in [`PartitionOrders.lean`](Papers/arxiv_2601_17401/PartitionOrders.lean) proves Corollary 4.10 completely by tracking suffix-sum differences `T' k - T k ∈ {0, 1}` via `FinalTypeLe`.
