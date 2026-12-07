# Counting $\ell$-Interval Fubini Rankings Through their Parking Outcomes

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Counting $\ell$-Interval Fubini Rankings Through their Parking Outcomes* by Bjorn Andreas Ager-Hart, Melissa Beerbower, Pamela E. Harris, Joakim Jakovleski, and Matt McClinton (`arXiv:2603.00693v1`).

## Source & Attribution

- **Title**: *Counting $\ell$-Interval Fubini Rankings Through their Parking Outcomes* (source metadata title: *Counting $\ell$-interval Fubini rankings through their parking outcome*)
- **Authors**: Bjorn Andreas Ager-Hart, Melissa Beerbower, Pamela E. Harris, Joakim Jakovleski, Matt McClinton
- **Copyright**: Copyright © 2026 Bjorn Andreas Ager-Hart, Melissa Beerbower, Pamela E. Harris, Joakim Jakovleski, and Matt McClinton (retained by the authors under CC BY 4.0)
- **Source**: `arXiv:2603.00693v1` (2026-02-28), [https://arxiv.org/abs/2603.00693](https://arxiv.org/abs/2603.00693); compiled LaTeX sources `Final.tex` (`L122–L1351`) and `13_Fubini_Rankings_of_Length3.tex`
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`), [https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/) (legal code: [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Disclaimer of Warranties**: Pursuant to Section 5 of CC BY 4.0 ([https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)), the licensed material and this adapted formalization are provided "as-is" without warranties of any kind.
- **Modifications / Adaptation Notice**: This Lean 4 formalization (`Papers/arxiv_2603_00693.lean` and `Papers/arxiv_2603_00693/*.lean`) and companion documentation (`README.md`) are an AI-generated adaptation of the source preprint, translating its definitions, theorems, proofs, and worked examples into Lean 4 and documenting five source discrepancies with compiling counterexamples and sharp repairs. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Scope**: Complete formalization of all definitions, lemmas, propositions, theorems, corollaries, identities, and worked examples in Sections 1–5 of `arXiv:2603.00693v1`, plus compiling counterexamples and sharp repairs for five minor source discrepancies (see [Formalization Notes](#formalization-notes)).
- **Section 5 coverage**: All formal definitions, structural properties, inclusions, boundary enumerations, and the Section 5.3 lemma (`card_mfrSet`) from Section 5 are proved in `Generalizations.lean` and `MaxRankAndRestricted.lean` (Section 5 also poses four open enumerative research questions, `Questions 5.1–5.4`, asking for future outcome-level formulas).
- **Canonical carriers & namespace**: A ranking `(a_1, …, a_n) ∈ [n]^n` is represented on canonical finite types as `α : Fin n → Fin n` (where `α i` encodes rank `(α i : ℕ) + 1 ∈ {1, …, n}`). All paper declarations live in `namespace Papers.arxiv_2603_00693`, reusing canonical `PaperLib` carriers including `Combinatorics.parkingOutcome`, `Combinatorics.prefCount`, `Combinatorics.IsRectParkingFunction`, `Combinatorics.rectParkingFunctions`, `BooleanChain.IsOrderedPartition`, `Nat.orderedBell`, `Nat.eulerianNumber`, `Nat.cast_eulerianNumber_eq_sum`, `Nat.kBonacci`, and `Composition`.

## Module Overview

| Module | Mathematical Content |
| :--- | :--- |
| [`ParkingOutcome.lean`](Papers/arxiv_2603_00693/ParkingOutcome.lean) | Spot-indexed parking outcome `parkingOutcome` wrapping `Combinatorics.parkingOutcome`, uniqueness characterization, `O(π) = π⁻¹`, and `(4,1,1,1,5) ↦ 23415`. |
| [`FubiniRankings.lean`](Papers/arxiv_2603_00693/FubiniRankings.lean) | `IsFubiniRanking`, permutation invariance, rank-count and sorting characterizations (`Lemma 2.1`), and parking-function inclusion. |
| [`OrderedPartitionDefs.lean`](Papers/arxiv_2603_00693/OrderedPartitionDefs.lean) | Bijection `fubiniEquivOrderedPartition` with `BooleanChain.IsOrderedPartition` (`Lemma 2.2`), cumulative block-rank formula (`Lemma 2.3`), and `Proposition 2.1`. |
| [`OrderedPartitionChain.lean`](Papers/arxiv_2603_00693/OrderedPartitionChain.lean) | Strict-chain bijection on `Finset.univ`, `Nat.orderedBell n` count, and the `13` length-3 Fubini rankings witness (`Figure 1`). |
| [`PermRuns.lean`](Papers/arxiv_2603_00693/PermRuns.lean) | Maximal increasing runs via `Composition n`, Worpitzky's formula (`Eq. 1`), `compPermCount` (`A(n, c)`), multinomial coarsening recurrence, and `371246598` / `n = 3` witnesses. |
| [`BlockParking.lean`](Papers/arxiv_2603_00693/BlockParking.lean) | Sequential parking of tied blocks (`Lemma 2.4`), rank monotonicity (`Lemma 2.5`), flattening `O(α) = Flatten(ψ(α))` (`Theorem 2.1`), and worked examples. |
| [`IdentityOutcomeAndRuns.lean`](Papers/arxiv_2603_00693/IdentityOutcomeAndRuns.lean) | Preimage bijection `ψ(O⁻¹(π)) = Flatten⁻¹(π)` (`Theorem 2.2`), `2^{n - 1}` monotone identity-outcome characterization (`Lemma 2.6`), and run-block structure (`Lemmas 2.7–2.9`). |
| [`FlattenPreimageCount.lean`](Papers/arxiv_2603_00693/FlattenPreimageCount.lean) | Composition refinement bijection `flattenPreimageEquiv` and `|Flatten⁻¹(π)| = 2^{n - k}` (`Corollary 2.1`). |
| [`RunRestrictions.lean`](Papers/arxiv_2603_00693/RunRestrictions.lean) | Run restrictions `FR_τ` (`Definition 2.2`), run-coordinate decomposition `runEquiv`, and multiplicity-preserving gluing construction `glueRuns`. |
| [`OutcomeProductFormula.lean`](Papers/arxiv_2603_00693/OutcomeProductFormula.lean) | Shift bijection (`Lemma 2.10`), product formula `|O⁻¹(π)| = 2^{n - k}` (`Corollary 2.2`), `π = 1324` / `π = 36145278` examples, and Eulerian formulas (`Corollary 2.3`, `Eq. 1–2`). |
| [`IntervalFubiniDefs.lean`](Papers/arxiv_2603_00693/IntervalFubiniDefs.lean) | `ℓ`-interval and unit Fubini rankings (`FR_n(ℓ)`, `UFR_n`), `ℓ = 0` (`n!`), stabilization (`ℓ ≥ n - 1`), `(1,1,1,4,5)`, and `|UFR_3| = 12`. |
| [`UnitFubiniRecurrence.lean`](Papers/arxiv_2603_00693/UnitFubiniRecurrence.lean) | First-block insertion recurrence for `|FR_n(ℓ)|`, OEIS A080599 recurrence for `|UFR_n|`, and `√3` closed form (`Section 3`). |
| [`UnitFubiniEnumeration.lean`](Papers/arxiv_2603_00693/UnitFubiniEnumeration.lean) | Weakly increasing `ℓ`-interval recurrence, `|UFR_n^↑| = F_n` (`Corollary 3.1`), `Theorem 3.1`, composition sum (`Corollary 3.2`), and `n = 3` witness. |
| [`PingalaEnumeration.lean`](Papers/arxiv_2603_00693/PingalaEnumeration.lean) | `ℓ`-Pingala numbers `pingalaNumber` via `Nat.kBonacci`, weakly increasing count (`Eq. 9`), `FR_τ(ℓ)` bijection (`Lemma 4.1`), `Theorem 4.2`, `π = 1342`, and `Corollary 4.1`. |
| [`PingalaFin5Witness.lean`](Papers/arxiv_2603_00693/PingalaFin5Witness.lean) | All `16` values of `A(5, c)` and full `Corollary 4.1` verification `|FR_5(2)| = 530`. |
| [`Generalizations.lean`](Papers/arxiv_2603_00693/Generalizations.lean) | `(m, n)`-Fubini rankings embedded into `Combinatorics.IsRectParkingFunction` / `Combinatorics.rectParkingFunctions` (`Section 5.1`) and `b`-Fubini rankings (`Section 5.2`). |
| [`MaxRankAndRestricted.lean`](Papers/arxiv_2603_00693/MaxRankAndRestricted.lean) | `|MFR_n(m)| = C(n, n - m + 1) · Fub_{m - 1}` (`Section 5.3`) and `k`-restricted Fubini rankings `RFR_n(k)` with sharp partition over `0 ≤ k ≤ ⌊n/2⌋` (`Section 5.4`). |
| [`ExamplesAndErrata.lean`](Papers/arxiv_2603_00693/ExamplesAndErrata.lean) | Remaining Section 2 examples (`π = 4213`, `Flatten(({3,4,7},{1},{2,5,6}))`), compiling counterexamples on genuine carriers for the five `arXiv:2603.00693v1` discrepancies, and proved sharp repairs. |

## Source-to-Lean Correspondence (`arXiv:2603.00693v1`)

### Section 1: Introduction (`Final.tex`, `L138–L280`)
- Runs, descents, and `371246598` (`L139–L141`): `Papers.arxiv_2603_00693.runComposition`, `Papers.arxiv_2603_00693.runCount`, `Papers.arxiv_2603_00693.runSlice`, `Papers.arxiv_2603_00693.permRuns_witness_371246598`.
- Eulerian numbers, Worpitzky's formula, and symmetry (`L143–L147`, `L254`): `Equiv.Perm.card_filter_descentCount_eq_eulerianNumber`, `Papers.arxiv_2603_00693.eulerianNumber_eq_worpitzky_sum`, `Nat.eulerianNumber_sub`.
- Fubini rankings and Figure 1 (`def:Fubini rankings`, `fig:Fubini ex`, `13_Fubini_Rankings_of_Length3.tex`): `Papers.arxiv_2603_00693.IsFubiniRanking`, `Papers.arxiv_2603_00693.fubiniRankings`, `Papers.arxiv_2603_00693.fubiniRankings_witness_fin3`.
- Equations (1)–(2) (`eq:formula for Fubs`, `eq:main results together`): `Papers.arxiv_2603_00693.orderedBell_eq_sum_eulerian_alt`, `Papers.arxiv_2603_00693.orderedBell_eq_sum_two_pow_mul_eulerian`.
- Greedy parking simulation, outcome `O(α)`, and Figure 2 (`fig:parking 41115`): `Papers.arxiv_2603_00693.parkingSpot`, `Papers.arxiv_2603_00693.parkingOutcome` (wrapping `Combinatorics.parkingOutcome`), `Papers.arxiv_2603_00693.parkingOutcome_witness_41115`.
- `ℓ`-interval and unit Fubini rankings (`L257–L263`): `Papers.arxiv_2603_00693.IsIntervalFubiniRanking`, `Papers.arxiv_2603_00693.intervalFubiniRankings`, `Papers.arxiv_2603_00693.intervalFubiniRankings_witness_11145`, `Papers.arxiv_2603_00693.card_intervalFubiniRankings_zero`, `Papers.arxiv_2603_00693.IsUnitFubiniRanking`, `Papers.arxiv_2603_00693.unitFubiniRankings`.

### Section 2: Enumerating Fubini Rankings by their Parking Outcome (`L282–L974`)
- Definition 2.1 (`def:Fubini rankings`): `Papers.arxiv_2603_00693.IsFubiniRanking`, `Papers.arxiv_2603_00693.fubiniRankings`, `Papers.arxiv_2603_00693.isParkingFunction_of_isFubiniRanking`.
- Lemma 2.1 (`lemma: weakly increasing Fubini proof`) & Example `(5,1,2,5,3,1)` (`L362–L365`): `Papers.arxiv_2603_00693.isFubiniRanking_iff_sort_eq`, `Papers.arxiv_2603_00693.fubiniRankings_witness_fin3`.
- Lemma 2.2 (`lem:bijection between Fubini rankings and ordered set partitions`): `Papers.arxiv_2603_00693.fubiniEquivOrderedPartition`, `Papers.arxiv_2603_00693.orderedPartitionEquivStrictChain`, `Papers.arxiv_2603_00693.card_fubiniRankings`.
- Example (`Surprise!`, `L376–L379`): `Papers.arxiv_2603_00693.parkingOutcome_flatten_witness_515222`.
- Lemma 2.3 (`lemma: ranks determined by number of tied competitors`): `Papers.arxiv_2603_00693.ranks_eq_sum_card_blocks`.
- Proposition 2.1 (`prop:equivalent characterizations of Fubini`): `Papers.arxiv_2603_00693.prop_equivalent_characterizations`.
- Lemma 2.4 (`lemma: competitor outcome for ties`): `Papers.arxiv_2603_00693.tied_park_sequential`.
- Permutation inverse example `π = 4213` and identity `O(π) = π⁻¹` (`L470–L478`): `Papers.arxiv_2603_00693.parkingOutcome_perm`, `Papers.arxiv_2603_00693.parkingOutcome_perm_4213_witness`.
- Lemma 2.5 (`lem:lemma with lots of parts`) & Remark (`L495–L498`): `Papers.arxiv_2603_00693.lt_rank_imp_spot_lt`, `Papers.arxiv_2603_00693.not_lt_rank_imp_spot_lt_witness_11142`.
- Flattening example (`L501`), Theorem 2.1 (`thm:ordered set partition is the outcome`), & Remark (`L555–L558`): `Papers.arxiv_2603_00693.flattenList`, `Papers.arxiv_2603_00693.flattenList_witness_3471256`, `Papers.arxiv_2603_00693.parkingOutcome_eq_flatten`, `Papers.arxiv_2603_00693.parkingOutcome_ne_flatten_witness_121`.
- Theorem 2.2 (`thm: OSP preimage = flatten preimage`): `Papers.arxiv_2603_00693.fubiniOutcomeEquivFlattenPreimage`.
- Lemma 2.6 (`lem:weakly increasing Fubinis park in identity order`): `Papers.arxiv_2603_00693.parkingOutcome_eq_one_iff_monotone`, `Papers.arxiv_2603_00693.card_monotone_fubiniRankings`.
- Lemma 2.7 (`lemma: equal ranks in runs`): `Papers.arxiv_2603_00693.equal_ranks_in_run`.
- Lemma 2.8 (`lemma: ties do not break over runs`): `Papers.arxiv_2603_00693.ties_not_across_runs`.
- Lemma 2.9 (`lem:descent force blocks`): `Papers.arxiv_2603_00693.descent_forces_block_boundary`.
- Corollary 2.1 (`corr: count of flat(pi) is 2^n-k`): `Papers.arxiv_2603_00693.flattenPreimageEquiv`, `Papers.arxiv_2603_00693.card_flatten_preimage`.
- Definition 2.2 (`def:restrict alpha to a run`) & Example (`L721–L724`, `π = 1324`): `Papers.arxiv_2603_00693.runRestriction`, `Papers.arxiv_2603_00693.runRestrictionSet`, `Papers.arxiv_2603_00693.runRestriction_witness_1324`.
- Lemma 2.10 (`lem:save us`): `Papers.arxiv_2603_00693.runRestrictionEquivMonotone`, `Papers.arxiv_2603_00693.card_runRestrictionSet`.
- Remark (`remark: a normalized run is a fubini ranking`) & Example (`L835–L921`, `π = 36145278`): `Papers.arxiv_2603_00693.fubiniOutcomeEquivRunRestrictions`, `Papers.arxiv_2603_00693.fubiniOutcomeEquivMonotoneTuple`, `Papers.arxiv_2603_00693.card_fubiniOutcomePreimage_eq_prod`, `Papers.arxiv_2603_00693.runRestriction_witness_36145278`.
- Corollary 2.2 (`cor: fubini count is 2^n-k`): `Papers.arxiv_2603_00693.card_fubiniOutcomePreimage`, `Papers.arxiv_2603_00693.card_fubiniOutcomePreimage_eq_prod`.
- Corollary 2.3 (`corr: fubini numbers are odd`): `Papers.arxiv_2603_00693.orderedBell_eq_sum_card_fubiniOutcomePreimage`, `Papers.arxiv_2603_00693.orderedBell_eq_sum_two_pow_mul_eulerian`.

### Section 3: Enumerating Unit Fubini Rankings by their Parking Outcome (`L976–L1072`)
- OEIS A080599 recurrence and `√3` closed formula (`L980–L983`): `Papers.arxiv_2603_00693.card_unitFubiniRankings_recurrence`, `Papers.arxiv_2603_00693.card_unitFubiniRankings_recurrence_real`, `Papers.arxiv_2603_00693.card_unitFubiniRankings_closed_form`.
- Corollary 3.1 (`cor:outcome identity is all weakly increasing`): `Papers.arxiv_2603_00693.card_monotone_unitFubiniRankings`.
- Theorem 3.1 (`thm:number of UFR with outcome pi`): `Papers.arxiv_2603_00693.card_unitOutcomePreimage`.
- Corollary 3.2 (`cor:formula for uni fubini using compositions`) & Remark (`L1039–L1045`): `Papers.arxiv_2603_00693.compPermCount`, `Papers.arxiv_2603_00693.compPermCount_add_sum_gt`, `Papers.arxiv_2603_00693.card_unitFubiniRankings_eq_sum_comp`.
- Section 3 Example (`|UFR_3| = 12`, `L1047–L1072`): `Papers.arxiv_2603_00693.unitFubiniRankings_witness_fin3`, `Papers.arxiv_2603_00693.compPermCount_fin3_witness`, `Papers.arxiv_2603_00693.unit_fin3_comp_witness`.

### Section 4: Enumerating $\ell$-Interval Fubini Rankings by their Outcome (`L1074–L1292`)
- Basic properties & containment (`L1075–L1083`): `Papers.arxiv_2603_00693.intervalFubiniRankings_mono`, `Papers.arxiv_2603_00693.card_intervalFubiniRankings_zero`, `Papers.arxiv_2603_00693.intervalFubiniRankings_of_sub_one_le`.
- Theorem 4.1 (`thm:recurrences for weakly increasing ell frs`): `Papers.arxiv_2603_00693.card_monotone_intervalFubiniRankings_recurrence`, `Papers.arxiv_2603_00693.card_monotone_intervalFubiniRankings_recurrence_of_le`.
- Definition 4.1 (`def:ell-Pingala`) & Eq. (9) (`eq:pingala count`): `Papers.arxiv_2603_00693.pingalaNumber` (wrapping `Nat.kBonacci`), `Papers.arxiv_2603_00693.card_monotone_intervalFubiniRankings_eq_pingala`, `Papers.arxiv_2603_00693.pingalaNumber_one_eq_fib`.
- Restricted run set `FR_τ(ℓ)` (`L1110–L1113`) & Lemma 4.1 (`restricting to ell-interval is still cool`): `Papers.arxiv_2603_00693.intervalRunRestrictionSet`, `Papers.arxiv_2603_00693.intervalRunRestrictionEquivMonotone`, `Papers.arxiv_2603_00693.card_intervalRunRestrictionSet`.
- Theorem 4.2 (`thm:big theorem`): `Papers.arxiv_2603_00693.smallRunLengths`, `Papers.arxiv_2603_00693.largeRunLengths`, `Papers.arxiv_2603_00693.card_intervalOutcomePreimage`, `Papers.arxiv_2603_00693.card_intervalOutcomePreimage_eq_prod_pingala`.
- Example `π = 1342, ℓ = 2` (`L1203–L1208`): `Papers.arxiv_2603_00693.intervalOutcomePreimage_witness_1342` (see [Formalization Notes](#formalization-notes) for the `S_π` / `B_π` assignment note).
- Corollary 4.1 (`cor:formula for ell fubini using compositions`): `Papers.arxiv_2603_00693.card_intervalFubiniRankings_eq_sum_comp` (see [Formalization Notes](#formalization-notes) for the proof display exponent note).
- Example `|FR_5(2)| = 530` (`L1236–L1292`): `Papers.arxiv_2603_00693.compPermCount_fin5_witness`, `Papers.arxiv_2603_00693.interval_5_2_witness`.

### Section 5: Future Work (`L1294–L1347`)
- Section 5.1 (`(m, n)`-Fubini rankings): `Papers.arxiv_2603_00693.mnPrefCount`, `Papers.arxiv_2603_00693.IsMNFubiniRanking`, `Papers.arxiv_2603_00693.mnFubiniRankings`, `Papers.arxiv_2603_00693.isRectParkingFunction_of_isMNFubiniRanking`, `Papers.arxiv_2603_00693.mnFubiniRankings_subset_rectParkingFunctions`, `Papers.arxiv_2603_00693.isMNFubiniRanking_self_iff`, `Papers.arxiv_2603_00693.mnFubini_witness_4_3` (reusing `Combinatorics.IsRectParkingFunction` and `Combinatorics.rectParkingFunctions`).
- Section 5.2 (`b`-Fubini rankings): `Papers.arxiv_2603_00693.IsBFubiniRanking`, `Papers.arxiv_2603_00693.bFubiniRankings`, `Papers.arxiv_2603_00693.bFubiniRankings_le_one`, `Papers.arxiv_2603_00693.card_bFubiniRankings_of_le`, `Papers.arxiv_2603_00693.bFubiniRankings_witness_fin3_2`.
- Section 5.3 (`MFR_n(m)` & Lemma): `Papers.arxiv_2603_00693.mfrSet`, `Papers.arxiv_2603_00693.card_mfrSet`, `Papers.arxiv_2603_00693.sum_card_mfrSet`, `Papers.arxiv_2603_00693.mfrSet_witness_fin3` (see [Formalization Notes](#formalization-notes) for the lemma proof notes).
- Section 5.4 (`RFR_n(k)`): `Papers.arxiv_2603_00693.rfrSet`, `Papers.arxiv_2603_00693.rfrSet_zero_eq_perms`, `Papers.arxiv_2603_00693.rfrSet_eq_empty_of_div_lt`, `Papers.arxiv_2603_00693.biUnion_range_rfrSet`, `Papers.arxiv_2603_00693.sum_card_rfrSet`, `Papers.arxiv_2603_00693.rfrSet_witness_fin3` (see [Formalization Notes](#formalization-notes) for the `k = 0` union-range repair).

## Formalization Notes

Five minor discrepancies in `Final.tex` (`arXiv:2603.00693v1`, 2026-02-28) are formalized with compiling counterexamples on canonical finite types and proved sharp repairs in [`ExamplesAndErrata.lean`](Papers/arxiv_2603_00693/ExamplesAndErrata.lean):

1. **Fibonacci indexing seed in the Introduction (`Final.tex:268`, `arXiv:2603.00693v1`)**:
   - The Introduction writes that for $\ell = 1$, $P_1(n) = F_n$ with seed values $F_1 = 1$ and $F_2 = 1$, and $|\mathrm{FR}_n^\uparrow(1)| = P_1(n)$ (note also that Section 1 writes $P_\ell(n)$ whereas Definition 4.1 writes $P_n(\ell)$). Under $F_1 = F_2 = 1$, at $n = 2$ one gets $F_2 = 1$, whereas $P_2(1) = |\mathrm{FR}_2^\uparrow(1)| = 2$ (enumerating $(1, 1)$ and $(1, 2)$). Section 3 (`Final.tex:988`) resolves this by shifting the seeds to $F_1 = 1, F_2 = 2$.
   - Counterexample and sharp repair: `Papers.arxiv_2603_00693.erratum_intro_pingala_one_seed_counterexample` (`pingalaNumber 1 2 = 2 ≠ 1 = Nat.fib 2`), repaired for all `n : ℕ` in `Papers.arxiv_2603_00693.pingala_one_seed_sharp_repair` (`pingalaNumber 1 n = Nat.fib (n + 1)` and `(Finset.univ.filter fun α : Fin n → Fin n ↦ IsUnitFubiniRanking α ∧ Monotone α).card = Nat.fib (n + 1)`).

2. **Partition of run lengths into $S_\pi$ and $B_\pi$ for $\pi = 1342, \ell = 2$ (`Final.tex:1204`, `arXiv:2603.00693v1`)**:
   - For $\pi = 1342$ and $\ell = 2$, the runs are $\tau_1 = 134$ (length $3$) and $\tau_2 = 2$ (length $1$). Theorem 4.2 (`Final.tex:1147–1151`) places run lengths $\le \ell + 1 = 3$ in $S_\pi$ and run lengths $> 3$ in $B_\pi$, so $S_\pi = \{3, 1\}$ and $B_\pi = \emptyset$; the worked example at `Final.tex:1204` writes $B_\pi = \{3\}$ and $S_\pi = \{1\}$ (the final count $4$ is unaffected since $P_3(2) = 2^{3-1} = 4$).
   - Counterexample and sharp repair: `Papers.arxiv_2603_00693.erratum_sec4_example_1342_splits`, repaired in `Papers.arxiv_2603_00693.sec4_example_1342_sharp_repair`.

3. **Exponent typo $2^{c_1 - 1}$ in the proof display of Corollary 4.1 (`Final.tex:1229`, `arXiv:2603.00693v1`)**:
   - Corollary 4.1 (`Final.tex:1215`) correctly states the factor $2^{c_i - 1}$ for parts $c_i \le \ell + 1$, whereas the proof display (`Final.tex:1229`) prints $2^{c_1 - 1}$. Already at $n = 3, \ell = 1$, for $c = (1, 2)$ the factor evaluates to $2^{1-1} \cdot 2^{1-1} = 1 \ne 2$ and the full composition sum gives $14 \ne 12 = |\mathrm{FR}_3(1)|$.
   - Counterexample and sharp repair: `Papers.arxiv_2603_00693.erratum_cor41_proof_first_part_exponent`, with the unconditionally proved formula in `Papers.arxiv_2603_00693.cor41_sharp_repair` (`Papers.arxiv_2603_00693.card_intervalFubiniRankings_eq_sum_comp`).

4. **Remaining length and unsorted subtuple in the proof of the Section 5.3 Lemma (`Final.tex:1327–1328`, `arXiv:2603.00693v1`)**:
   - The lemma statement $|\mathrm{MFR}_n(m)| = \binom{n}{n - m + 1}\mathrm{Fub}_{m-1}$ for $1 \le m \le n$ holds unconditionally as stated (`Papers.arxiv_2603_00693.card_mfrSet`). Inside its proof (`Final.tex:1327–1328`), removing the $n - m + 1$ entries equal to $m$ leaves $m - 1$ entries rather than $n - m + 1$, and Lemma 2.1 characterizes the weakly increasing rearrangement $\beta^\uparrow$ rather than the unsorted subtuple $\beta$ (witnessed at $n = 4, m = 4$ by $\alpha = (4, 2, 1, 2) \in \mathrm{MFR}_4(4)$, leaving $\beta = (2, 1, 2)$ of length $3 \ne 1$).
   - Counterexample and sharp lemma: `Papers.arxiv_2603_00693.erratum_sec53_proof_length_and_unsorted` and `Papers.arxiv_2603_00693.sec53_card_mfrSet_sharp_repair`.

5. **Union index range for $k$-restricted Fubini rankings (`Final.tex:1339, 1346`, `arXiv:2603.00693v1`)**:
   - Section 5.4 defines $\mathrm{RFR}_n(k)$ for $k \in [n]$ (`Final.tex:1339`) and states $\bigcup_{k=1}^n \mathrm{RFR}_n(k) = \mathrm{FR}_n$ (`Final.tex:1346`), omitting $k = 0$ ($\mathrm{RFR}_n(0) = \mathfrak{S}_n$, the $n!$ Fubini rankings with zero ties, such as the identity ranking $(1, 2, \dots, n)$) and including empty strata for $k > \lfloor n / 2 \rfloor$. For $n = 1$ the union over $k \in [1]$ has cardinality $0 \ne 1$, and for $n = 3$ it has cardinality $7 \ne 13$ with $\mathrm{RFR}_3(2) = \mathrm{RFR}_3(3) = \emptyset$.
   - Counterexample and sharp repair: `Papers.arxiv_2603_00693.erratum_sec54_union_range_counterexample`, repaired for all `n : ℕ` in `Papers.arxiv_2603_00693.sec54_rfrSet_union_sharp_repair` (`(Finset.range (n / 2 + 1)).biUnion (rfrSet n) = fubiniRankings n` and `∑ k ∈ Finset.range (n / 2 + 1), (rfrSet n k).card = Nat.orderedBell n`).
