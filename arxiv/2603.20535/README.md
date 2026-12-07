# Lehmer Parking Functions and Their Outcomes (`arXiv:2603.20535v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Lehmer Parking Functions and Their Outcomes* (`arXiv:2603.20535v1`,
compiled from `Final_Article_August_2025.tex`). Every definition,
lemma, proposition, theorem, corollary, and concrete running example from Sections 1–4 is
formalized inside `namespace Papers.arxiv_2603_20535` under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`), with zero megatheorems and zero open-conjecture axioms. Two
local statement discrepancies in Section 3.1.2 (Lemma 3.5 and the
`n - i + 1 ∉ F` index formula in Corollary 3.2 and Definition 3.5) are
accompanied by explicit counterexample theorems under standard Lean axioms and repaired
statements; see [Formalization Notes](#formalization-notes).

## Formalization Notes

The Lean 4 formalization in `Papers/arxiv_2603_20535/` identifies and resolves two local statement
discrepancies in `Final_Article_August_2025.tex` (`arXiv:2603.20535v1`).
All counterexample theorems and amended results below are proved under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

### 1. Covering Condition in the Matching-Pair Characterization (Lemma 3.5)

- **Source location**: Section 3.1.2, Lemma 3.5 (`Final_Article_August_2025.tex:598-606`),
  `arXiv:2603.20535v1`.
- **Note**: After listing the three properties of the matching pairs `{(f_i, ℓ_i)}_{i ∈ [k]}`
  (`F = {f_i}`, `L = {ℓ_i}`, `f_i ≤ ℓ_i`, and avoidance of `f_i < f_j ≤ ℓ_i < ℓ_j`) together with
  canonical ordering `f_i < f_j` for `i < j`, Lemma 3.5 states that under this assumption these
  properties give an equivalent definition of a balanced spaced parenthesization. Without an
  additional covering condition requiring every space `x ∈ [n]` to lie in at least one interval
  `[f_i, ℓ_i]`, the converse direction fails because the parenthesization depth `d_x` can drop to
  `0` at an uncovered space.
- **Lean counterexamples**: At `n = 4` (zero-indexed `Fin 4`), taking `F = {0, 3}` and
  `L = {1, 3}` with strictly sorted pairs `[(0, 1), (3, 3)]` (1-indexed `F = {1, 4}`, `L = {2, 4}`,
  pairs `(1, 2)` and `(4, 4)`) satisfies all three listed conditions and strict sorting (`0 < 3`),
  yet `d_2 = 0` (`parenthesisDepth {0, 3} {1, 3} 2 = 0`). Both the unordered set version and the
  strictly sorted list version have counterexamples formalized in `Papers/arxiv_2603_20535/MatchingPairs.lean`:
  - `Papers.arxiv_2603_20535.isMatchingPairs_not_isBalanced_witness_fin4`
  - `Papers.arxiv_2603_20535.sorted_matchingPairsList_not_isBalanced_witness_fin4`
- **Amended formalization**: Adding the covering requirement
  `covers : ∀ i : Fin n, ∃ p ∈ pairs, p.1 ≤ i ∧ i ≤ p.2` in
  `Papers.arxiv_2603_20535.NestedIntervalPairs` yields the exact equivalence
  `Papers.arxiv_2603_20535.balancedSpacedParenthesisEquivNestedIntervalPairs`
  (`BalancedSpacedParenthesis n ≃ NestedIntervalPairs n`), alongside the uniqueness characterization
  `Papers.arxiv_2603_20535.existsUnique_matchingPairs` and the partial arm-leg realization
  `Papers.arxiv_2603_20535.existsUnique_partialArmLeg_of_bsp`.

### 2. Index Condition `n - i + 1 ∉ F` vs. `i ∉ F` in Section 3.1.2 (Corollary 3.2 and Definition 3.5)

- **Source location**: Section 3.1.2, Corollary 3.2 (`Final_Article_August_2025.tex:681-684`) and
  Definition 3.5 (`Final_Article_August_2025.tex:693-695`), `arXiv:2603.20535v1`.
- **Note**: In the proof of Lemma 3.6 (lines 651–665), the proof text
  of Corollary 3.2 (line 686), Figures 9 and 10 (`figBSPtoITO.png`,
  `figconstructionbelowantidiagonal.png`), and the set-partition fiber formula in Corollary 3.3
  (Section 3.2, line 772), the empty rows below the antidiagonal are indexed by `i ∉ F`
  (equivalently row `n - i + 1` has no peak, giving `d_i` column choices at step `i`, zero-indexed
  `i ∉ b.left`). However, the displayed product in Corollary 3.2 (line 683) writes
  `∏_{n - i + 1 ∉ F} d_i`, and Definition 3.5 (lines 694–695) writes
  `g = (g_i)_{n - i + 1 ∉ F}` with `g_i ∈ [1, d_i]` for `n - i + 1 ∉ F`. Because `F` need not be
  symmetric under `i ↦ n - i + 1`, the literal `n - i + 1 ∉ F` indexing yields different fiber
  products and a different total cardinality than `Out(LPF_n)`.
- **Lean counterexamples**: In `Papers/arxiv_2603_20535/ArmLegBijection.lean`, we formalize both
  the repaired structure `GBalancedSpacedParenthesis` (`i ∉ bsp.left`) and the literal printed
  definition `PaperGBalancedSpacedParenthesis` (`i.rev ∉ bsp.left`) and prove at `n = 4`:
  - `Papers.arxiv_2603_20535.paperGBSP_fiber_discrepancy_fin4`: for `b₀ = ({0, 1}, {1, 3})`
    (1-indexed `({1, 2}, {2, 4})`), the true fiber of `armLegPhi` has size `∏_{i ∉ b₀.left} d_i = 1`,
    whereas `∏_{i.rev ∉ b₀.left} d_i = 2`.
  - `Papers.arxiv_2603_20535.card_nonIntersectingArmLegPerm_fin4` (`15`) vs.
    `Papers.arxiv_2603_20535.card_paperGBalancedSpacedParenthesis_fin4` (`18`).
  - `Papers.arxiv_2603_20535.not_nonempty_equiv_paperGBSP_fin4`: explicit refutation proving
    `¬ Nonempty (NonIntersectingArmLegPerm 4 ≃ PaperGBalancedSpacedParenthesis 4)`.
- **Amended formalization**: Using the index condition `i ∉ b.left` matching the paper's proof
  construction and Section 3.2 restores the exact fiber formula
  `Papers.arxiv_2603_20535.card_fiber_armLegPhi` and bijection
  `Papers.arxiv_2603_20535.nonIntersectingArmLegEquivGBSP`, which composes cleanly with
  `Papers.arxiv_2603_20535.finpartitionEquivGBSP` to prove the main theorem
  `Papers.arxiv_2603_20535.lehmerOutcomesEquivFinpartition` and
  `Papers.arxiv_2603_20535.card_lehmerOutcomes`.

### 3. Minor Proof-Prose Notes in Section 4

- **Source location**: Section 1 (line 303) and Section 4, proofs of Proposition 4.1 and Lemma 4.1
  (`Final_Article_August_2025.tex:834-856`), `arXiv:2603.20535v1`.
- **Note**: The statements of Proposition 4.1, Lemma 4.1, and Theorem 4.2 are unaffected by a few
  minor typographical slips in the surrounding prose (`i < k < j` in place of `i < j < k` and
  "weakly increasing parking function" in place of "weakly decreasing Lehmer parking function" in
  the proof of Proposition 4.1, `LPF_n^↑` in place of `LPF_n^↓` in the proof of Lemma 4.1, and
  "weakly increasing outcomes" in the Section 1 outline). In `Papers/arxiv_2603_20535/Catalan.lean`,
  the proof of Proposition 4.1 compares spots `i` and `j` directly using
  `Combinatorics.parkingOrder_lt_of_between`, without invoking car `π_{k-1}`.

## Source & Attribution

- **Title**: *Lehmer Parking Functions and Their Outcomes*
- **Author(s)**: Melissa Beerbower, Jennifer Elder, Pamela E. Harris, Ilana Lavene, Lucy Martinez, Adam Martinson, Molly Oldham
- **Copyright**: Copyright © 2026 Melissa Beerbower, Jennifer Elder, Pamela E. Harris, Ilana Lavene, Lucy Martinez, Adam Martinson, Molly Oldham (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2603.20535 (`arXiv:2603.20535v1`); arXiv math.CO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Coordinate Conventions and Shared Carriers

- **Zero-indexed coordinates**: The paper indexes cars, spots, and grid axes by `[n] = {1, …, n}`.
  The formalization uses `i : Fin n` (`0 ≤ i < n`), so 1-indexed `a_i ≤ n - i + 1` becomes
  `x i ≤ i.rev` (where `i.rev.val = n - 1 - i.val`), 1-indexed `π_i ≥ n - i + 1` becomes
  `i.rev ≤ π i`, and 1-indexed spaces `1, …, n` become `0, …, n - 1`.
- **Canonical shared carriers**:
  - `Combinatorics.IsParkingFunction`, `Combinatorics.parkingFunctions`,
    `Combinatorics.isParkingFunction_iff_exists_perm_le`
    (`PaperLib.Combinatorics.ParkingFunction.Basic`)
  - `Combinatorics.InversionSequence` (`PaperLib.Combinatorics.ParkingFunction.InversionSequence`)
  - `Combinatorics.parkingOrder`, `Combinatorics.antitoneParkingFunctions`,
    `Combinatorics.card_antitoneParkingFunctions`
    (`PaperLib.Combinatorics.ParkingFunction.OutcomeExt`)
  - `PatternPerm.perm132`, `Equiv.Perm.AvoidsPattern`,
    `Equiv.Perm.card_avoidsPattern_perm132_eq`
    (`PaperLib.Combinatorics.PermutationPattern.SmallPatterns`,
    `PaperLib.Combinatorics.PermutationPattern.CatalanPatterns`)
  - `Finpartition (Finset.univ : Finset (Fin n))`, `Finpartition.card_finpartition`, `Nat.bell`,
    and `catalan` (`Mathlib` and `PaperLib.Combinatorics.Enumerative.Twelvefold`)

## Module Map

- [Papers/arxiv_2603_20535.lean](Papers/arxiv_2603_20535/) — Top-level entry module re-exporting
  all 10 leaf modules below.
- [LehmerParking.lean](Papers/arxiv_2603_20535/LehmerParking.lean) — Section 1 & Section 2 intro: Lehmer parking
  functions `LPF_n`, bijection with inversion sequences (`n!`), inclusion `LPF_n ⊆ PF_n`,
  surjectivity `Out(PF_n) = S_n`, and `Out(LPF_n)`.
- [Characterization.lean](Papers/arxiv_2603_20535/Characterization.lean) — Section 2: antidiagonal, arms, legs,
  non-intersecting arm-leg diagrams, forward/backward characterization, pattern `n - j + 1 <
  n - i + 1 ≤ π_j < π_i`, `n ≤ 2` boundary, and `132` / `341526` / `341625` witnesses.
- [BalancedSpacedParentheses.lean](Papers/arxiv_2603_20535/BalancedSpacedParentheses.lean) — Section 3.1.1 & Definition 3.3:
  `permArms`, `permLegs`, `parenthesisDepth`, `BalancedSpacedParenthesis`, `PartialArmLeg`, box
  depth count, balancedness of `(Arms_π, Legs_π)`, and `armLegPhi`.
- [MatchingPairs.lean](Papers/arxiv_2603_20535/MatchingPairs.lean) — Section 3.1.2: matching algorithm `matchingPairs` /
  `matchClose` / `matchingPairsList`, repaired equivalence `NestedIntervalPairs` with `Fin 4`
  counterexamples, and unique partial arm-leg realization `partialArmLegOfBSP`.
- [ArmLegBijection.lean](Papers/arxiv_2603_20535/ArmLegBijection.lean) — Section 3.1.2: completion of partial diagrams,
  surjectivity of `Φ`, fiber cardinality, repaired `GBalancedSpacedParenthesis` & bijection `Φ'`,
  literal-formula `PaperGBalancedSpacedParenthesis` refutation at `n = 4` (`15 ≠ 18`), and
  `Fin 6` running example.
- [SetPartitionExtrema.lean](Papers/arxiv_2603_20535/SetPartitionExtrema.lean) — Section 3.2: `blockMins`, `blockMaxs`,
  active-block depth decomposition, positivity, and Bell-number count `card_finpartition_univ`.
- [SetPartitionNestedPairs.lean](Papers/arxiv_2603_20535/SetPartitionNestedPairs.lean) — Section 3.2: `openBlockCount`,
  endpoint blocks `pairBlock`, and `finpartitionOfNestedPairs`.
- [SetPartitionFiber.lean](Papers/arxiv_2603_20535/SetPartitionFiber.lean) — Section 3.2: stepwise prefix-partition
  fiber bijection `finpartitionFiberEquiv`, exact fiber product `card_filter_blockMins_blockMaxs_eq`,
  surjectivity `exists_finpartition_blockMins_blockMaxs_eq`, and `Fin 6` / `Fin 3` witnesses.
- [Catalan.lean](Papers/arxiv_2603_20535/Catalan.lean) — Section 4: weakly decreasing Lehmer parking functions
  `LPF_n^↓`, `LPF_n^↓ = PF_n^↓`, Catalan enumeration, `132`-avoidance, injectivity of `parkingOrder`
  on `LPF_n^↓`, bijection `Out(LPF_n^↓) = Av_n(132)`, monotone contrast, and `n = 3` witnesses.
- [MainBijection.lean](Papers/arxiv_2603_20535/MainBijection.lean) — Section 3 & Section 4 synthesis: balancedness of
  `(min_B, max_B)`, map `Ψ`, surjectivity `setPartitionPsi_surjective`, fiber cardinality,
  bijection `Ψ' : Π_n ≃ gBSP_n`, main bijection `lehmerOutcomesEquivFinpartition`, Bell-number
  corollary `card_lehmerOutcomes` (`|Out(LPF_n)| = B_n`), small-`n` evaluations, and Catalan
  comparison `catalan_le_bell`.

## Source-to-Lean Correspondence

| Paper Reference (`Final_Article_August_2025.tex`) | Lean Declaration(s) (`Papers.arxiv_2603_20535.*`) | Module | Notes |
|:--- |:--- |:--- |:--- |
| §1 `PF_n` examples `(2,2,1)`, `(2,2,3)` (L207, L310) | `isParkingFunction_221_witness_fin3`, `not_isParkingFunction_223_witness_fin3` | `LehmerParking` | `Fin 3` witnesses |
| Definition 1.1 (L209–212) | `IsLehmerParkingFunction`, `lehmerParkingFunctions`, `lehmerParkingFunctionsEquivInversionSequence`, `card_lehmerParkingFunctions` | `LehmerParking` | `card = n!` via `InversionSequence` |
| Lemma 1.1 (L215–217) | `isParkingFunction_of_isLehmerParkingFunction`, `lehmerParkingFunctions_subset_parkingFunctions`, `lehmerParkingFunctions_ssubset_parkingFunctions` | `LehmerParking` | Generalized to all `n : ℕ` |
| §1–2 `(5,2,4,2,1,1)` / `524316` (L213, L225, L315) | `isLehmerParkingFunction_witness_fin6`, `perm524316Fin6`, `parkingOrder_witness_fin6_eq`, `isLehmerOutcome_perm524316Fin6` | `LehmerParking` | Uses `parkingOrder_witness_fin6` |
| §2 `(2,2,1) ↦ 312`, `(3,1,1) ↦ 231` (L314) | `Combinatorics.parkingOrder_witness_fin3_a`, `Combinatorics.parkingOrder_witness_fin3_b` | `Outcome` (shared) | Verified sequential parking |
| §2 `Out(PF_n) = S_n` and `Out(LPF_n)` (L327–341) | `parkingOutcomes`, `parkingOutcomes_eq_univ`, `IsLehmerOutcome`, `lehmerOutcomes` | `LehmerParking` | Uses `parkingOrder_perm_symm` |
| §2 `132` non-example (Figure 4, L329–337) | `perm132Fin3`, `not_isLehmerOutcome_perm132Fin3`, `lehmerOutcomes_eq_univ_iff` | `Characterization` | Sharp boundary `n ≤ 2` |
| Definition 2.1 (L342–356) | `antidiagonal`, `IsAtOrAboveAntidiagonal`, `armSegment`, `legSegment`, `AreArmsAndLegsDisjoint`, `HasNonIntersectingArmLeg`, `hasNonIntersectingArmLeg_iff_arms_legs_disjoint`, `NonIntersectingArmLegPerm` | `Characterization` | Geometric and pattern forms |
| Running example (Figure 5, L358–366) | `perm341526Fin6`, `isLehmerOutcome_perm341526Fin6`, `perm341625Fin6`, `mem_armSegment_inter_legSegment_perm341625Fin6`, `not_isLehmerOutcome_perm341625Fin6` | `Characterization` | Non-intersecting vs intersecting |
| Proposition 2.1 (L370–372) | `hasNonIntersectingArmLeg_of_isLehmerOutcome` | `Characterization` | Direct forward implication |
| Proposition 2.2 (L392–394) | `isLehmerOutcome_of_hasNonIntersectingArmLeg` | `Characterization` | Witness `x k = min (π.symm k) k.rev` |
| Theorem 2.1 (L414–418) | `isLehmerOutcome_iff_hasNonIntersectingArmLeg`, `isLehmerOutcome_iff_rev`, `lehmerOutcomesEquivNonIntersectingArmLeg` | `Characterization` | Equivalence & decidability |
| Theorem 3.1 (L427–429) | `lehmerOutcomesEquivFinpartition`, `isLehmerOutcomeEquivFinpartition`, `card_lehmerOutcomes_eq_card_finpartition` | `MainBijection` | Composes `Φ'` and `(Ψ')⁻¹` |
| Corollary 3.1 `|Out(LPF_n)| = B_n` (L434–437) | `card_lehmerOutcomes`, `card_lehmerOutcomes_zero`–`card_lehmerOutcomes_four` | `MainBijection` | Bell-number enumeration |
| Definition 3.1 `Arms_π`, `Legs_π` (L469–477) | `permArms`, `permLegs`, `card_permArms_eq_card_permLegs` | `BalancedSpacedParentheses` | Equal cardinalities |
| Definition 3.2 (L485–491) | `parenthesisDepth`, `IsBalancedSpacedParenthesis`, `BalancedSpacedParenthesis`, `BalancedSpacedParenthesis.depth`, `bspSet` | `BalancedSpacedParentheses` | Positive depth at all spaces |
| Example 1 (L493–507) | `zero_mem_left_of_pos`, `last_mem_right_of_pos`, `isBalanced_witness_fin7`, `not_isBalanced_card_witness_fin4`, `not_isBalanced_depth_witness_fin4` | `BalancedSpacedParentheses` | Positive and negative checks |
| Lemma 3.2 (L519–521) | `parenthesisDepth_perm_eq_card_box`, `parenthesisDepth_perm_nonneg` | `BalancedSpacedParentheses` | Box `[i, n) × [i.rev, n)` |
| Lemma 3.3 (L539–541) | `isBalanced_permArms_permLegs` | `BalancedSpacedParentheses` | Pigeonhole on top rows |
| Equation (1) (`Φ`, L555–557) | `armLegPhi`, `armLegPhiOfOutcome` | `BalancedSpacedParentheses` | Well-defined map `Φ` |
| Definition 3.3 (L567–569) | `PartialArmLeg`, `PartialArmLeg.arms`, `PartialArmLeg.legs`, `PartialArmLeg.IsNonIntersecting`, `PartialArmLeg.ofPerm`, `empty_partialArmLeg_ne_ofPerm` | `BalancedSpacedParentheses` | Partial diagrams & peaks |
| Lemma 3.4 (L577–579) | `partialArmLegOfBSP`, `existsUnique_partialArmLeg_of_bsp` | `MatchingPairs` | Unique realization & count `k` |
| Definition 3.4 (L584–591) | `matchingPairs`, `matchClose`, `matchingPairsList`, `matchingPairsList_sorted` | `MatchingPairs` | Canonical non-crossing pairing |
| Lemma 3.5 (L598–606) | `IsMatchingPairs`, `matchingPairs_spec`, `matchingPairs_unique`, `NestedIntervalPairs`, `balancedSpacedParenthesisEquivNestedIntervalPairs`, `sorted_matchingPairsList_not_isBalanced_witness_fin4` | `MatchingPairs` | Repaired with covering; see [Formalization Notes](#formalization-notes) |
| Lemma 3.6 (L646–649) | `armLegPhi_surjective` | `ArmLegBijection` | Iterative row-by-row completion |
| Corollary 3.2 & Definition 3.5 (L681–695) | `card_fiber_armLegPhi`, `GBalancedSpacedParenthesis`, `PaperGBalancedSpacedParenthesis`, `paperGBSP_fiber_discrepancy_fin4`, `not_nonempty_equiv_paperGBSP_fin4` | `ArmLegBijection` | Repaired `i ∉ F` index; see [Formalization Notes](#formalization-notes) |
| Lemma 3.7 (L699–701) | `nonIntersectingArmLegEquivGBSP`, `running_example_fin6` | `ArmLegBijection` | Explicit two-sided inverse |
| Lemma 3.8 (L723–725) | `blockMins`, `blockMaxs`, `card_filter_blockMaxs_lt_lt_card_filter_blockMins_le`, `isBalanced_blockMins_blockMaxs` | `SetPartitionExtrema`, `MainBijection` | Active-block depth `> 0` |
| Equation (6) (`Ψ`, L735–738) | `setPartitionPsi` | `MainBijection` | `P ↦ (blockMins P, blockMaxs P)` |
| Lemma 3.9 (L742–744) | `finpartitionOfNestedPairs`, `exists_finpartition_blockMins_blockMaxs_eq`, `setPartitionOfBSP`, `setPartitionPsi_surjective` | `SetPartitionNestedPairs`, `SetPartitionFiber`, `MainBijection` | Constructive & stepwise realizations |
| Corollary 3.3 (L769–775) & Section 3.2 Remark (L761–764) | `finpartitionFiberEquiv`, `card_filter_blockMins_blockMaxs_eq`, `card_fiber_setPartitionPsi`, `setPartition_fiber_witness_fin6` | `SetPartitionFiber`, `MainBijection` | Fiber product `∏_{i ∉ F} d_i` |
| Lemma 3.10 (L784–786) | `finpartitionEquivGBSP`, `card_gBalancedSpacedParenthesis_eq_bell`, `mainBijection_running_example_fin6` | `MainBijection` | Bijection `Π_n ≃ gBSP_n` |
| §4 `LPF_n^↓` & `LPF_n^↓ = PF_n^↓` (L819–830) | `IsAntitoneLehmerParkingFunction`, `antitoneLehmerParkingFunctions_eq_antitoneParkingFunctions`, `card_antitoneLehmerParkingFunctions` | `Catalan` | Catalan count `catalan n` |
| Proposition 4.1 (L834–836) | `avoidsPattern_perm132_of_antitone_parkingOrder`, `antitoneLehmerOutcomes_subset_avoids132` | `Catalan` | Generalized to all `n : ℕ` |
| Lemma 4.1 (L845–847) | `eq_of_antitone_parkingOrder_eq`, `antitoneLehmerOutcomeMap_injective` | `Catalan` | Injective outcome map |
| Theorem 4.2 (L859–861) | `antitoneLehmerEquivAvoids132`, `antitoneLehmerOutcomes_eq_avoids132`, `card_antitoneLehmerOutcomes`, `antitoneLehmerOutcomes_ssubset_lehmerOutcomes_four` | `Catalan`, `MainBijection` | `Out(LPF_n^↓) = Av_n(132)`, `C_n ≤ B_n` |
