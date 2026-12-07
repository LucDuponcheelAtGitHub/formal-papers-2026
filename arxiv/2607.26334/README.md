# The Combinatorics of Multi-Lane Merging (`arXiv:2607.26334`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Source paper**: Aurora Hiveley and Doron Zeilberger, *"The Combinatorics of Multi-Lane Merging"*, arXiv:2607.26334 (v1, 2026), <https://arxiv.org/abs/2607.26334>.
- **Copyright & License**: Original paper copyright (c) 2026 Aurora Hiveley and Doron Zeilberger, licensed under Creative Commons Attribution 4.0 International (`CC BY 4.0`, <https://creativecommons.org/licenses/by/4.0/>; legal code: <https://creativecommons.org/licenses/by/4.0/legalcode>), provided without warranties (see Section 5 of the CC BY 4.0 legal code).
- **Adaptation & Modifications**: Adapted (AI-generated Lean 4 formalization) from `main.tex`. Modifications: all definitions, lemmas, propositions, theorems, bijections, examples, and tabulated statistics were translated into Lean 4 and proved mechanically against Mathlib, TauCeti, and PaperLib; no endorsement by or affiliation with the original authors is implied.

## Overview & Scope

This package provides a complete, sorry-free, megatheorem-free Lean 4 formalization of *"The Combinatorics of Multi-Lane Merging"* (`arXiv:2607.26334v1`). In the `k`-lane merging model (generalizing the 2-lane model of Bardenova et al.), each of `n` sequential cars has a preferred lane in `{1, ..., k}` (represented 0-indexed as `Fin k`, ordered from right to left) and enters the rightmost shortest lane among lanes `0` through its preferred lane.

All six sections of the source paper are formalized in full:

1. **Section 1 (`Defs.lean`)**: `k`-lane arrival sequences, preference resolution (`arrivalStep`, `arrivalLengthsAt`, `arrivalEndState`), weak decrease of lane occupancies from right to left, car bounces (`IsBounce`, `isBounce_iff_exists_tie`), ordered lane car lists, and Example 1 (`11222121` resolving to `(5, 3)`).
2. **Section 2 (`TableauEnumeration.lean`)**: Saturated chains in Young's lattice and standard Young tableaux (`arrivalTableau`) associated to arrival sequences, corner bounce factors `β(c)` (`bounceFactor`), the corner-deletion bijection (`arrivalFiberCornerEquiv`) and recurrence `#A(T) = β(c) · #A(T')` (Lemma 1), the tableau product formula `#A(T) = ∏_{c ∈ T} β(c)` (Proposition 2), the first-column falling-factorial product `k^{\underline{m}}` and divisibility `k ∣ #A(T)` (`m ≥ 1`), Figure 2 (`12131233`), and the complete 12-sequence fiber of Example 2 (`shape (3, 1, 1)`).
3. **Section 3 (`MajorityVoting.lean`)**: `k`-candidate majority voting sequences (`VotingSeq`), popularity-sorted cumulative states (`sortCountsDesc`, `votingStateAt`, `votingEndState`) and standard Young tableaux (`votingTableau`), the voting bounce recurrence (Lemma 4), tableau-by-tableau equinumeracy `#A(T) = #V(T)` (Lemma 5), Example 3 / Figure 3 (`111223333`), and the Remark 6 witness proving `arrivalFiber 3 exampleShape311Tableau ≠ votingFiber 3 exampleShape311Tableau`.
4. **Section 4 (`ClosedForm.lean`)**: Frequency-notation partitions `(p_1, ..., p_r)` of `k` (`freqPartition`), the closed-form product of multinomials `F(x_1, ..., x_k)` (`closedForm`), Lemma 7, Example 4 (`F(4, 3, 3, 2) = 3,326,400`), main Theorem 1, and the 2-lane specialization matching Theorem 6 of Bardenova et al.
5. **Section 5 (`Bijection.lean`)**: The computable 2-lane bounce-parity bijection `φ` and its explicit inverse (`twoLanePhi`, `twoLanePhiInv`, `twoLaneEquiv`), step-by-step Young-diagram and SYT preservation (`votingTableau_twoLanePhi`), Example 5 / Figure 4 (`12221222` ↦ `12212112`), and the general-`k` recursive tableau- and end-state-preserving bijection (`tableauFiberEquiv`, `multiLaneEquiv`).
6. **Section 6 (`LaneStatistics.lean`)**: Summed and expected lane lengths (`laneLengthSum`, `expectedLaneLength`), conservation `∑_i laneLengthSum k n i = n · k^n`, the OEIS A265080 fullest-box identity (`laneLengthSum_rightmost_eq_sum_sup_voteCounts`), the OEIS A019538 leftmost-lane surjection identities for `n < 2k` (`= 0` for `n < k`, `= k!` for `n = k`) together with the `k = 2, n = 4` divergence witness (`20 ≠ 14`), the OEIS A230137 initial sequence (`n = 0..14`), and complete verification of Table 1, Table 2, and Table 3.

## Module Map & Key Declarations

| Module | Paper Section | Key Declarations |
| :--- | :--- | :--- |
| `Papers/arxiv_2607_26334.lean` | Umbrella | Publicly imports all six leaf modules |
| `Papers/arxiv_2607_26334/Defs.lean` | Section 1 | `ArrivalSeq`, `arrivalStep`, `arrivalLengthsAt`, `arrivalEndState`, `ArrivalResolvesToEndState`, `IsBounce`, `isBounce_iff_exists_tie`, `arrivalEndState_exampleArrivalSeq` |
| `Papers/arxiv_2607_26334/TableauEnumeration.lean` | Section 2 | `diagramOfVec`, `arrivalDiagram`, `arrivalTableau`, `ArrivalResolvesTo`, `arrivalCount`, `bounceFactor`, `arrivalFiberCornerEquiv`, `arrivalCount_eq_bounceFactor_mul_restrict`, `arrivalCount_div_restrict`, `arrivalCount_eq_prod_bounceFactor`, `prod_firstCol_bounceFactor`, `exampleShape311Seqs_complete` |
| `Papers/arxiv_2607_26334/MajorityVoting.lean` | Section 3 | `VotingSeq`, `voteCounts`, `sortCountsDesc`, `votingEndState`, `votingTableau`, `votingCount`, `votingFiberCornerEquiv`, `votingCount_eq_bounceFactor_mul_restrict`, `arrivalCount_eq_votingCount`, `card_arrivalResolvesTo_eq_card_votingResolvesTo`, `votingTableau_exampleVotingSeq_entries`, `arrivalFiber_ne_votingFiber_exampleShape311` |
| `Papers/arxiv_2607_26334/ClosedForm.lean` | Section 4 | `freqPartition`, `closedForm`, `card_functions_into_finset_with_counts`, `card_votingEndState_eq_closedForm`, `closedForm_example4EndState`, `card_arrivalEndState_eq_closedForm`, `card_arrivalEndState_two_lanes` |
| `Papers/arxiv_2607_26334/Bijection.lean` | Section 5 | `parityVec`, `twoLanePhi`, `twoLanePhiInv`, `twoLaneEquiv`, `votingTableau_twoLanePhi`, `example5_bounces_parity_and_image`, `tableauFiberEquiv`, `multiLaneEquiv`, `votingTableau_multiLaneEquiv` |
| `Papers/arxiv_2607_26334/LaneStatistics.lean` | Section 6 | `laneLengthSum`, `expectedLaneLength`, `sum_laneLengthSum`, `laneLengthSum_rightmost_eq_sum_sup_voteCounts`, `laneLengthSum_leftmost_eq_card_surjective`, `laneLengthSum_leftmost_self`, `laneLengthSum_leftmost_ne_card_surjective_witness`, `oeis_A230137_initial`, `table1_rightLaneSum`, `table2_secondLaneSum`, `table3_leftmostLaneSum` |

## Formalization Notes

### Indexing Convention and Bounce Factor Off-by-One in Lemma 1

Lanes, candidates, Young diagram coordinates, and car/voter indices are formalized 0-indexed (`Fin k`, `ℕ × ℕ`, `Fin n`), matching Mathlib's `YoungDiagram` and `TauCeti.StandardYoungTableau` conventions (`0` = rightmost lane / top row / leftmost column).

In the displayed formula of Lemma 1 (`main.tex:253-256`), the printed 1-indexed cases write `#{c' = (i', j - 1) : i' > i and T[c'] < T[c]}` (for `j > 1`) and `k - i` (for `j = 1`), omitting the non-bouncing preference `i` itself (`+1` in both cases). As confirmed by the paper's own proof (`main.tex:261-264`, which includes preference `i` alongside bouncing preferences `i' > i`), Example 2 (`main.tex:312-324`, computing `β = 3, 2, 1, 2, 1` for `k = 3`), the first-column falling factorial `k^{\underline{m}}` (`main.tex:328-330`), and the proof of Lemma 4 (`main.tex:442`), the exact 1-indexed formula uses `i' ≥ i` for `j > 1` and `k - i + 1` for `j = 1`—which in 0-indexed coordinates `(i, j)` is `#{c' = (i', j - 1) ∈ μ | i ≤ i' ∧ T[c'] < T[c]}` for `j > 0` and `k - i` for `j = 0` (`bounceFactor`). In addition, the remark `k ∣ #A(T)` (`main.tex:328`) holds whenever `T` is nonempty (`0 < μ.card`, i.e., `m ≥ 1`), since `#A(∅) = 1`.

### Weakly Decreasing End-State Convention (Lemma 7, Theorem 1)

Both `arrivalEndState A` and the popularity-sorted `votingEndState V` always satisfy `Antitone` (`x_1 ≥ x_2 ≥ ⋯ ≥ x_k`) and `∑ i, x_i = n` (including trailing `0` entries for empty lanes or unvoted candidates when forming the frequency partition `(p_1, ..., p_r)` of `k`). In `ClosedForm.lean`, Lemma 7 (`card_votingEndState_eq_closedForm`) and Theorem 1 (`card_arrivalEndState_eq_closedForm`) state `Antitone x` and `∑ i, x i = n` explicitly, accompanied by companion lemmas showing the counts vanish whenever either condition fails.

### Parity Vector Recurrence Notation in Section 5 (`main.tex:520, 523`)

In the definition of the 2-lane map `φ` (`main.tex:520`), item 1(ii) prints `A[i] = (A[i - 1] mod 2) + 1` and `A[i] = A[i - 1]` as a typographical slip for the parity vector recurrence `P[i] = (P[i - 1] mod 2) + 1` and `P[i] = P[i - 1]`, and the 1-indexed rule `C := A + P mod 2` (`main.tex:523`) corresponds in 0-indexed `Fin 2` (`0` = lane/candidate 1, `1` = lane/candidate 2) to `C[t] = A[t] + P[t]`. Both match Example 5 (`A = 12221222`, `P = 11122221`, `C = 12212112`, `main.tex:561-563`), which is mechanically verified in `example5_bounces_parity_and_image`.
