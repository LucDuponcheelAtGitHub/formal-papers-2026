# Formalization of `arXiv:2608.23275v1`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Pei Wu and Stefan Grünewald, *"On the Maximum Size of 2-Weakly Compatible
Split Systems"* (`arXiv:2608.23275v1`), including the complete discharging proof of the
`O(n^(5/2))` upper bound, the Section 5 two-layer grid sharpness construction, Conjecture 1 with its
conditional consequences, and finite counterexamples witnessing seven repaired boundary hypotheses.

## Formalization Notes

Notes on minor statement and proof discrepancies identified while formalizing Pei Wu and
Stefan Grünewald, *"On the Maximum Size of 2-Weakly Compatible Split Systems"*
(`arXiv:2608.23275v1`, source file `2-wc_0726.tex`). Each item
below is resolved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with an
explicit finite counterexample demonstrating necessity of the amended condition and a complete
proof of the sharp corrected statement; Theorems 1, 2, and 3 hold unconditionally as stated.

### Note

#### 1. Missing `#X ≥ 2` hypothesis in Proposition 1
* **Location**: `2-wc_0726.tex:102-107` (, ,
  `arXiv:2608.23275v1`).
* **Note**: The identity `#S - #(S|_{X - x}) = #∂_x S` is stated for any split system `S`
  on `X` and `x ∈ X`, without requiring `#X ≥ 2` (equivalently `(X.erase x).Nonempty`). Because
  splits are allowed to include the empty split (`2-wc_0726.tex:82, 109`), when `X = {x}` and
  `S = {∅ | {x}}`, restricting to `X \ {x} = ∅` gives `S|_∅ = {∅ | ∅}` of cardinality `1`, while
  `∂_x S = {∅ | ∅}` also has cardinality `1`; hence `#S - #(S|_∅) = 1 - 1 = 0 ≠ 1 = #∂_x S`.
* **Counterexample and formalization**: `Papers.arxiv_2608_23275.not_card_sub_card_splitRestrict_erase_one`
  (`Papers/arxiv_2608_23275/ErrataCounterexamples.lean`) verifies the `#X = 1` counterexample.
  Adding `(X.erase x).Nonempty` yields the exact identity in
  `Papers.arxiv_2608_23275.card_sub_card_splitRestrict_erase`
  (`Papers/arxiv_2608_23275/Preliminaries.lean`). Every downstream invocation in the paper applies
  Proposition 1 on sets of size `m > k + 1 > 1` (hence `m ≥ 2`), where the hypothesis holds.

#### 2. Missing `#A ≥ 4` hypothesis in Lemma 2(iii)
* **Location**: `2-wc_0726.tex:151-158, 173-194` (,
  `arXiv:2608.23275v1`).
* **Note**: Lemma 2(iii) states that no vertex `A` is a partner of two distinct hard
  6-vertices without a lower bound on `#A`. In the proof (`2-wc_0726.tex:173-193`), the forbidden
  configuration at line 186 requires `a₁` and `a₂` to remain distinct from two in-neighbours of
  `A - a₂ + b₂`, which fails when `#A = 3`. Explicitly, on `Fin 9` with root `8`, the `19`-split
  `2`-weakly compatible split system `counterexPartnerSystem` has the size-`3` vertex `{0, 1, 2}`
  as a partner of both `{1, 2, 3}` and `{0, 2, 4}`.
* **Counterexample and formalization**: `Papers.arxiv_2608_23275.isTwoWeaklyCompatible_counterexPartnerSystem`
  and `Papers.arxiv_2608_23275.exists_partner_two_distinct_hardSix_card_three`
  (`Papers/arxiv_2608_23275/ErrataCounterexamples.lean`) establish the `#A = 3` counterexample.
  Adding `4 ≤ #A` repairs Lemma 2(iii) in
  `Papers.arxiv_2608_23275.eq_of_isPartner_of_four_le_card`
  (`Papers/arxiv_2608_23275/PartnerUniqueness.lean`), which suffices for Lemma 4 where every
  hard 6-vertex satisfies `5 ≤ #H ≤ #X - 5` (so its partners satisfy `#A = #H ≥ 5`).

#### 3. Missing boundary size bounds `2 ≤ #A ≤ #X - 2` in Lemma 3(i)
* **Location**: `2-wc_0726.tex:198-204, 207` (, `arXiv:2608.23275v1`).
* **Note**: Lemma 3(i) states that `C_1(A) < 0` implies `A` is a hard 6-vertex for every
  `A ∈ V`, relying on Lemma 1(i) (`d(A) ≤ 6`), which holds only when `2 ≤ #A ≤ #X - 2`. For
  `A = ∅` (or `#A ∈ {1, #X - 1}`), `d(A)` can reach `#X - 1 > 6`, so `C_1(A) < 0` can occur even
  when `d(A) ≠ 6`. On `Fin 8` with root `7`, the `8`-split `2`-weakly compatible system
  `counterexEmptySystem = {∅, {0}, ..., {6}}` satisfies `deg(∅) = 7` and `charge₁(∅) = -2 < 0`,
  yet `∅` is not a hard 6-vertex.
* **Counterexample and formalization**: `Papers.arxiv_2608_23275.isTwoWeaklyCompatible_counterexEmptySystem`
  and `Papers.arxiv_2608_23275.exists_charge₁_neg_not_isHardSixVertex_empty`
  (`Papers/arxiv_2608_23275/ErrataCounterexamples.lean`) witness the `#A = 0` failure. Adding
  `2 ≤ #A` and `#A ≤ #X - 2` restores Lemma 3(i) in
  `Papers.arxiv_2608_23275.isHardSixVertex_of_charge₁_neg`
  (`Papers/arxiv_2608_23275/FirstCharge.lean`), which covers all vertices needed in Lemma 4 and
  Theorem 2.

#### 4. Boundary charge lower bound in the proof of Theorem 2
* **Location**: `2-wc_0726.tex:325-329` (Proof of Theorem 2, `arXiv:2608.23275v1`).
* **Note**: Line 327 writes `C_1(A) ≥ min{0, 5 - d(A)}` for every `A ∈ V`, yielding
  `-(n + 1)(n - 6)` over `#A ∈ {0, 1, n - 1}`. However, a vertex `A` with `#A ∈ {0, 1, n - 1}`
  and `d(A) = n - 1` can still have `d^+(A) = 1` or `d^-(A) = 1` (since `d^-(A) ≤ 1` when
  `#A = 1`, and symmetrically `d^+(A) ≤ 1` when `#A = n - 1`) and send `1` unit of charge in
  Step 1 to a `6`-vertex or partner, reducing its charge to `4 - d(A)`. On `Fin 8` with root
  `7`, the `13`-split `2`-weakly compatible system `counterexDegSevenSystem` gives `deg({0}) = 7`
  and `charge₁({0}) = -3 < -2 = min(0, 5 - 7)`.
* **Counterexample and formalization**: `Papers.arxiv_2608_23275.exists_charge₁_lt_min_five_sub_deg`
  (`Papers/arxiv_2608_23275/ErrataCounterexamples.lean`) witnesses `charge₁({0}) = -3`. The sharp
  uniform lower bound is `C_1(A) ≥ min{0, 4 - d(A)}`
  (`Papers.arxiv_2608_23275.min_four_sub_deg_le_charge₁` in `FirstCharge.lean`), yielding
  `-(n + 1)(n - 5) - (13/6) C(n, 2) = -(25/12) n^2 + (61/12) n + 5 > -(25/12) n^2`, so
  Theorem 2 holds with the exact same constant `c = 25 / 24`
  (`Papers.arxiv_2608_23275.arcCount_splitDigraph_le_five_halves_add` in `EdgeBound.lean`).

#### 5. Missing `1 ≤ k` hypothesis in Lemma 5
* **Location**: `2-wc_0726.tex:373-386` (, `arXiv:2608.23275v1`).
* **Note**: Lemma 5 states `(n - 1) / (n - 1 - k) ≤ ((n - k) / (n - 1 - k))^k` for all
  `n > k + 1 > 1` (i.e. `k > 0`). However, the `log`-concavity proof at line 383 uses weights
  `1 / k` and `(k - 1) / k`, which are nonnegative only when `1 ≤ k`. When `0 < k < 1`, the
  inequality fails; in particular, at `n = 2` and `k = 1 / 2`, the left-hand side is `2` whereas
  the right-hand side is `√3 < 2`.
* **Counterexample and formalization**: `Papers.arxiv_2608_23275.not_rpow_div_le_rpow_pow_half`
  (`Papers/arxiv_2608_23275/Recurrence.lean`) refutes the inequality at `n = 2, k = 1 / 2`.
  Adding `1 ≤ k` repairs Lemma 5 in `Papers.arxiv_2608_23275.rpow_div_le_rpow_pow`. Moreover,
  Theorem 3 still holds for the full stated range `0 < ℓ < k` by handling `0 < k < 1` directly
  via the exact product weight `∏_{j=2}^m (j - 1) / (j - 1 - k)`
  (`Papers.arxiv_2608_23275.card_le_const_mul_rpow_lt_one` and `isBigO_card_splitSystem` in
  `Recurrence.lean`).

#### 6. Cardinality of the two-layer grid split system in Section 5
* **Location**: `2-wc_0726.tex:435-440` (Section 5, `arXiv:2608.23275v1`).
* **Note**: For `twoLayerGridSplitSystem n`, the text states `#S = n(n - 1)`. Because the
  first layer (`[i..j] | ...`) and second layer (`{1} ∪ [i..j] | ...`) represent the same splits
  on `2(n - 2)` boundary pairs (`gridSplit₀ n 2 j = gridSplit₁ n (j + 1) n` for `2 ≤ j < n`, and
  `gridSplit₀ n i n = gridSplit₁ n 2 (i - 1)` for `2 < i ≤ n`), the true cardinality for `n ≥ 2`
  is `n(n - 1) - 2(n - 2) = n^2 - 3n + 4`. At `n = 4`, `#S_4 = 8 ≠ 12 = 4(4 - 1)`.
* **Counterexample and formalization**: `Papers.arxiv_2608_23275.card_twoLayerGridSplitSystem_four_ne`
  verifies `#(twoLayerGridSplitSystem 4) = 8 ≠ 4 * (4 - 1)`. Exact cardinalities are proved in
  `Papers.arxiv_2608_23275.card_twoLayerGridSplitSystem_of_two_le` (`n^2 + 4 - 3n` for
  `2 ≤ n`) and `card_twoLayerGridSplitSystem` (`n^2 - 3n + 4` for `3 ≤ n`) in
  `Papers/arxiv_2608_23275/TwoLayerGrid.lean`.

#### 7. Interior degree index range in Section 5
* **Location**: `2-wc_0726.tex:440-448` (Section 5, `arXiv:2608.23275v1`).
* **Note**: For `twoLayerGridSplitSystem n` with root `2`, the text states that every pair
  `2 < i < j < n` gives total degree `5` in `G_2(S)` via neighbours labelled `1, i, j, i - 1, j + 1`.
  When `i = 3`, however, `i - 1 = 2` is the root `r = 2`, which cannot label an arc in `G_2(S)`.
  Thus at `n = 5` and `(i, j) = (3, 4)` (`2 < 3 < 4 < 5`), `{3, 4}` has degree `4 ≠ 5`.
* **Counterexample and formalization**: `Papers.arxiv_2608_23275.deg_twoLayerGridSplitSystem_five_ne`
  proves `deg 2 (twoLayerGridSplitSystem 5) {3, 4} = 4`. Tightening the interior range to
  `3 < i < j < n` yields degree `5` in both layers
  (`Papers.arxiv_2608_23275.deg_twoLayerGridSplitSystem_eq_five₀` and
  `deg_twoLayerGridSplitSystem_eq_five₁` in `Papers/arxiv_2608_23275/TwoLayerGrid.lean`), and the
  asymptotic average degree remains `5 - o(1)` (`tendsto_avgDegree_twoLayerGridSplitSystem`),
  preserving sharpness of `5 / 2` in Theorem 2.

## Source & Attribution

- **Title**: *On the Maximum Size of 2-Weakly Compatible Split Systems*
- **Author(s)**: Pei Wu, Stefan Grünewald
- **Copyright**: Copyright © 2026 Pei Wu, Stefan Grünewald (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2608.23275 (`arXiv:2608.23275`, staged version `arXiv:2608.23275v1`); arXiv math.CO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, intermediate lemmas, propositions, theorems, Section 5 sharpness results,
conditional consequences of Conjecture 1, and formalization notes counterexamples in this formalization are
proved under **standard Lean axioms** only (`propext`, `Classical.choice`, `Quot.sound`), with
zero custom axioms or megatheorems. All declarations live strictly inside namespace
`Papers.arxiv_2608_23275` on top of the reusable split-system and digraph carriers in
`PaperLib`.

See `## Formalization Notes` for the seven statement and proof boundary discrepancies identified
during formalization (in `2-wc_0726.tex`, `arXiv:2608.23275v1`),
together with their compiling finite counterexamples and repairs.

## Module Map

### Shared Library Carriers (`PaperLib`)
- [`PaperLib/Combinatorics/SetFamily/Split.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Combinatorics/SetFamily/Split.lean):
  `Finset.Split`, `Split.ofSubset`, `Split.ofPair`, `Split.size`, `Split.emptySplit`,
  `Split.avoiding`, `Split.avoidingEquiv`, `Split.restrict`, `Split.transport`, `Split.mapEquiv`,
  and cardinality/lift APIs.
- [`PaperLib/Combinatorics/SetFamily/SplitSystem.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Combinatorics/SetFamily/SplitSystem.lean):
  `Finset.SplitSystem`, `SplitSystem.restrict`, `SplitSystem.mapEquiv`, `SplitSystem.Iso`,
  `SplitSystem.xPairs`, `SplitSystem.IsCompatible`, `Finset.kWeakForbidden`,
  `SplitSystem.IsKWeaklyCompatible`, `SplitSystem.IsWeaklyCompatible`,
  `SplitSystem.IsTwoWeaklyCompatible`, and `isTwoWeaklyCompatible_iff_not_exists_six`.
- [`PaperLib/Combinatorics/Digraph/Basic.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Combinatorics/Digraph/Basic.lean):
  `Digraph`, `Digraph.outDegree`, `Digraph.inDegree`, `Digraph.arcCount`, and degree-sum lemmas.

### Paper Modules (`Papers/arxiv-2608.23275`)
- [`Papers/arxiv_2608_23275.lean`](Papers/arxiv_2608_23275/): umbrella module exporting all paper
  modules below.
- [`Preliminaries.lean`](Papers/arxiv_2608_23275/Preliminaries.lean): root-avoiding vertex set `splitVertexSet`, split
  digraph `splitDigraph` (`G_r(S)`), arc-vs-`x`-pair bijection (`arcCount_splitDigraph_eq_sum_xPairs`),
  amended Proposition 1 (`card_sub_card_splitRestrict_erase`), and the six-element forbidden
  configuration refutation helper.
- [`DegreeBounds.lean`](Papers/arxiv_2608_23275/DegreeBounds.lean): set-level degrees (`outDeg`, `inDeg`, `deg`) and
  Lemma 1 (`outDeg_le_three_of_one_lt_card`, `inDeg_le_three_of_card_lt_sub_one`,
  `deg_le_six_of_not_empty_or_trivial`, `deg_le_five_of_size_eq_two`, `deg_le_card_sub_one`).
- [`HardPartners.lean`](Papers/arxiv_2608_23275/HardPartners.lean): `IsSixVertex`, `IsHardSixVertex`, `IsPartner`, and
  Lemma 2(i)–(ii) (`exists_partner_of_isHardSixVertex`, `outDeg_erase_eq_two_of_isPartner`,
  `inDeg_insert_eq_two_of_isPartner`).
- [`PartnerUniqueness.lean`](Papers/arxiv_2608_23275/PartnerUniqueness.lean): amended Lemma 2(iii)
  (`eq_of_isPartner_of_four_le_card`) showing no vertex of size at least `4` is a partner of two
  distinct hard `6`-vertices.
- [`FirstCharge.lean`](Papers/arxiv_2608_23275/FirstCharge.lean): initial charge `charge₀`, Step 1 discharging `charge₁`,
  charge conservation (`sum_charge₁_eq_sum_charge₀`), `min_four_sub_deg_le_charge₁`, and
  Lemma 3(i)–(ii) (`isHardSixVertex_of_charge₁_neg`, `charge₀_le_charge₁_of_isPartner`).
- [`SecondChargeOut.lean`](Papers/arxiv_2608_23275/SecondChargeOut.lean): Case 1 (`exists_partner_deg_le_four_of_not_all_partners`)
  and the out-degree branch of Case 2 (`exists_partner_good_of_two_outDeg_three`) for Lemma 4.
- [`SecondCharge.lean`](Papers/arxiv_2608_23275/SecondCharge.lean): Step 2 discharging `charge₂`, layer conservation
  (`sum_charge₂_filter_card_eq`), Case 2 in-degree branch, and Lemma 4
  (`nonneg_charge₂_of_five_le_card`).
- [`EdgeBound.lean`](Papers/arxiv_2608_23275/EdgeBound.lean): `3`-split and `4`-split counting families
  (`splitSizeThreeFamily`, `splitSizeFourFamily`) and Theorem 2
  (`arcCount_splitDigraph_le_five_halves_add`, `exists_const_arcCount_splitDigraph_le` with
  `c = 25 / 24`).
- [`Recurrence.lean`](Papers/arxiv_2608_23275/Recurrence.lean): amended Lemma 5 (`rpow_div_le_rpow_pow` for `1 ≤ k`),
  counterexample `not_rpow_div_le_rpow_pow_half`, and Theorem 3
  (`card_le_const_mul_rpow_of_arcCount_bound`, `isBigO_card_splitSystem` for all `0 < l < k`).
- [`MainTheorem.lean`](Papers/arxiv_2608_23275/MainTheorem.lean): all-sizes extension
  (`arcCount_splitDigraph_le_five_halves_add_all`), extremal function `maxTwoWeaklyCompatibleCard`
  (`M_2(n)`), and Theorem 1 (`card_le_const_mul_rpow_five_halves`,
  `maxTwoWeaklyCompatibleCard_le_const_mul_rpow_five_halves`, `isBigO_maxTwoWeaklyCompatibleCard`,
  `isBigO_twoWeaklyCompatible_card`).
- [`TwoLayerGrid.lean`](Papers/arxiv_2608_23275/TwoLayerGrid.lean): Section 5 construction `twoLayerGridSplitSystem n`,
  `2`-weak compatibility, exact cardinality `n^2 - 3n + 4` (`card_twoLayerGridSplitSystem`),
  interior degree `5` for `3 < i < j < n` (`deg_twoLayerGridSplitSystem_eq_five₀`,
  `deg_twoLayerGridSplitSystem_eq_five₁`), and limiting average degree `5`
  (`tendsto_avgDegree_twoLayerGridSplitSystem`).
- [`ErrataCounterexamples.lean`](Papers/arxiv_2608_23275/ErrataCounterexamples.lean): explicit finite counterexamples for
  Proposition 1, Lemma 2(iii), Lemma 3(i), and the boundary charge bound in Theorem 2.
- [`Discussion.lean`](Papers/arxiv_2608_23275/Discussion.lean): Section 1.1 compatibility quartet characterization
  (`isCompatible_iff_not_exists_four`), `5 / 2` slope sharpness
  (`tendsto_arcCount_div_vertexCard_twoLayerGridSplitSystem`,
  `exists_twoLayerGridSplitSystem_lt_arcCount`), quadratic lower bound
  `choose_two_le_maxTwoWeaklyCompatibleCard`, Section 5 Conjecture 1
  (`QuadraticErrorConjecture`) with conditional `O(n^2 log n)` and `o(n^(2+ε))` consequences, and
  intended-domain non-vacuity (`exists_joint_witness_theorem_two`).
