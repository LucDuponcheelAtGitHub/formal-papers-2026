# Certification of Bilateral Patience Sort in Theorema and Rocq (`arXiv:2609.34889`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

- **Authors**: Isabela Drămnesc, Tudor Jebelean, and Sorin Stratulat
- **Source**: [arXiv:2609.34889v1](https://arxiv.org/abs/2609.34889) (EPTCS 452, 2026, pp. 138–157, DOI `10.4204/EPTCS.452.10`; source in `main.tex`)
- **Entry point**: `Papers.arxiv_2609_34889` ([`Papers/arxiv_2609_34889.lean`](Papers/arxiv_2609_34889/))
- **Dependencies**: `Mathlib` (standard Lean axioms: `propext`, `Classical.choice`, `Quot.sound`)

## Formalization Notes

None. (See `## Formalization Notes`.)

## Source & Attribution

- **Title**: *Certification of Bilateral Patience Sort in Theorema and Rocq*
- **Author(s)**: Isabela Drămnesc, Tudor Jebelean, Sorin Stratulat
- **Source**: https://arxiv.org/abs/2609.34889 (`arXiv:2609.34889`; EPTCS 452, 2026, pp. 138–157; DOI `10.4204/EPTCS.452.10`)
- **Copyright**: Copyright © 2026 Isabela Drămnesc, Tudor Jebelean, Sorin Stratulat (retained by the authors under CC BY 4.0).
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: The source work and this adaptation are provided without warranties as set out in Section 5 of the CC BY 4.0 legal code.
- **Modifications**: AI-generated Lean 4 formalization adapted from the source preprint (mathematical statements, algorithms, and proofs translated and formalized in Lean 4); no endorsement by the original authors or licensors is implied.

## Overview & Scope

Complete, `sorry`-free formalization in Lean 4 (`v4.36.0`, `module` system) using standard axioms only (`propext`, `Classical.choice`, `Quot.sound`) of *Certification of Bilateral Patience Sort in Theorema and Rocq* (`arXiv:2609.34889`).

Every algorithm, specification predicate, lemma, and correctness theorem presented in the compiled TeX source (`main.tex` — Sections 2.2–2.4, 3.2.2, 3.3.1–3.3.2, and Appendix A) is formalized directly over Mathlib's `List`, `List.Perm`, `List.SortedLE`, and `Multiset`:

- All Theorema specifications (using multisets over an arbitrary `[LinearOrder α]`) and all Rocq specifications (specialized to `List ℕ` in the source) are formalized over general `[LinearOrder α]`, with the paper's `List.PatPermutation` and `List.PatIsSorted` predicates proven equivalent to Mathlib's `List.Perm`, `Multiset` equality, and `List.SortedLE`.
- All three bilateral patience sort algorithms—`List.patSort1` (`PatSort1`), `List.patSort2` (`PatSort2`), and `List.patSort3` (`PatSort3`)—are proven to be sound sorting algorithms (`List.IsSortingAlgorithm`, `List.SortedLE`, and multiset/permutation preservation) and are shown extensionally equal on every `[LinearOrder α]` (`List.patSort1_eq_patSort2`, `List.patSort2_eq_patSort3`, `List.patSort1_eq_patSort3`).
- Concrete non-degenerate evaluation witnesses on `List ℕ` verify exact algorithmic outputs for `selSorted`, `selRest`, `patSplit`, `patSort1`, `patSort2`, and `patSort3`.

Sections 1 and 4 contain informal background, system comparisons, and future-work discussion without formal theorems.

## Module Inventory

| Module | Lines | Scope |
|:--- | ---: |:--- |
| [`Papers.arxiv_2609_34889`](Papers/arxiv_2609_34889/) | 73 | Root umbrella re-exporting all 4 submodules |
| [`MergeAndBackground.lean`](Papers/arxiv_2609_34889/MergeAndBackground.lean) | 316 | `PatPermutation`, `PatIsSorted`, `IsSortingAlgorithm`, equivalences with `List.Perm`/`Multiset`/`SortedLE`, `patMerge`, `Merge-Preserves`, `Merge-Sorted`, and Appendix A auxiliary lemmas |
| [`PatSort1.lean`](Papers/arxiv_2609_34889/PatSort1.lean) | 404 | `selSorted`, `selRest`, `patSort1`, strict length/multiset decrease of `selRest`, `PatSort1-Preserves`, `PatSort1-Sorted`, and `IsSortingAlgorithm` certificate |
| [`PatSplitAndSort2.lean`](Papers/arxiv_2609_34889/PatSplitAndSort2.lean) | 389 | Tail-recursive `patSplit`, `patComb`, `patSort2`, `PatSplit-Invariant`, `PatSplit-correct`, `PatSort2-correct`, and Appendix A `PatSplit_*` lemmas |
| [`PatSort3.lean`](Papers/arxiv_2609_34889/PatSort3.lean) | 274 | Tail-recursive `patJoin`, `patMix`, `patSort3`, `PatJoin-correct`, Rocq `PatJoin`/`PatSort3` lemmas, `PatSort3_is_correct`, extensional equivalence of all three algorithms, and `List ℕ` witnesses |
| **Total** | **1,456** | Root umbrella plus 4 leaf modules |

## Source-to-Lean Correspondence

| Source Location (`main.tex`) | Paper Item | Lean Module & Declaration(s) |
|:--- |:--- |:--- |
| Sec. 2.2, Def. 1 (, ll. 242–251) | `PatSort1` | `PatSort1.lean`: `List.patSort1`, `List.patSort1_nil`, `List.patSort1_cons` |
| Sec. 2.2, Def. 2 (, ll. 276–288) | `SelSorted`, `SelRest` | `PatSort1.lean`: `List.selSorted`, `List.selRest`, `List.selSorted_selRest_cons_of_le_head`, `List.selSorted_selRest_cons_of_last_le`, `List.selSorted_selRest_cons_of_between`, `List.selSorted_cons_eq_append_of_eq_head_and_last` |
| Sec. 2.3, Def. 3 (, ll. 372–385) & Sec. 3.3.2 (ll. 767–783) | `PatSplit` | `PatSplitAndSort2.lean`: `List.patSplit`, `List.patSplit_nil`, `List.patSplit_cons_of_le_left`, `List.patSplit_cons_of_right_le`, `List.patSplit_cons_of_right_le_of_sortedLE`, `List.patSplit_cons_of_between` |
| Sec. 2.3, Def. 4 (, ll. 406–418) | `PatSort2`, `PatComb` | `PatSplitAndSort2.lean`: `List.patSort2`, `List.patComb`, `List.patComb_mk`, `List.patSort2_nil`, `List.patSort2_singleton`, `List.patSort2_cons_cons_of_le`, `List.patSort2_cons_cons_of_not_le` |
| Sec. 2.4, Def. 5 (, ll. 428–436) & Sec. 3.3.2 (l. 867) | `PatSort3` | `PatSort3.lean`: `List.patSort3`, `List.patSort3_def` |
| Sec. 2.4, Def. 6 (, ll. 438–450) & Sec. 3.3.2 (ll. 827–852) | `PatJoin`, `PatMix` | `PatSort3.lean`: `List.patJoin`, `List.patMix`, `List.patMix_mk`, `List.patJoin_nil`, `List.patJoin_singleton`, `List.patJoin_cons_cons_of_le`, `List.patJoin_cons_cons_of_gt` |
| Sec. 3.2.2 (ll. 559–563, 579) | `PatSort1-Preserves`, `PatSort1-Sorted`, `SelRest` decrease | `PatSort1.lean`: `List.patSort1_multiset`, `List.patSort1_sortedLE`, `List.patSort1_isSortingAlgorithm`, `List.selRest_length_lt`, `List.selRest_multiset_lt` |
| Sec. 3.2.2 (ll. 566–568) | `Merge-Preserves`, `Merge-Sorted` | `MergeAndBackground.lean`: `List.patMerge_multiset`, `List.patMerge_sortedLE` |
| Sec. 3.2.2 (l. 585) | `PatSort2-correct` | `PatSplitAndSort2.lean`: `List.patSort2_correct`, `List.patSort2_isSortingAlgorithm` |
| Sec. 3.2.2 (, ll. 594–609) | `PatSplit-correct` | `PatSplitAndSort2.lean`: `List.patSplit_correct` |
| Sec. 3.2.2 (, ll. 613–629) | `PatSplit-Invariant` | `PatSplitAndSort2.lean`: `List.patSplit_invariant` |
| Sec. 3.2.2 (ll. 634–644) | `PatJoin-correct`, `PatSort3` correctness | `PatSort3.lean`: `List.patJoin_correct`, `List.patSort3_correct` |
| Sec. 3.3.1 (ll. 703–729) | `permutation`, `IsSorted`, `is_a_sorting_algorithm` | `MergeAndBackground.lean`: `List.PatPermutation`, `List.patPermutation_iff_perm`, `List.patPermutation_iff_multiset_eq`, `List.PatIsSorted`, `List.patIsSorted_iff_sortedLE`, `List.IsSortingAlgorithm` |
| Sec. 3.3.2 (ll. 857–877) | `permutation_PatJoin`, `sorted_PatJoin`, `PatSort3_permutation`, `PatSort3_is_sorted` | `PatSort3.lean`: `List.patPermutation_patJoin`, `List.patIsSorted_patJoin`, `List.patSort3_patPermutation`, `List.patSort3_patIsSorted` |
| App. A (, ll. 968–1033) | `sorted_sorted`, `sorted_sorted_rev`, `sorted_app`, `sorted_conc`, `count_app`, `Merge`, `Merge_nil`, `Merge_In`, `count_Merge`, `permutation_Merge`, `sorted_le`, `Merge_sorted`, `sorted_cons_del`, `sorted_app_del` | `MergeAndBackground.lean`: `List.patIsSorted_of_cons`, `List.patIsSorted_cons_of_forall_le`, `List.patIsSorted_append_singleton`, `List.patIsSorted_append_elim`, `List.count_append_eq`, `List.patMerge`, `List.patMerge_nil_left`, `List.mem_patMerge_iff`, `List.count_patMerge`, `List.patPermutation_patMerge`, `List.forall_le_of_patIsSorted_cons`, `List.patMerge_patIsSorted`, `List.patIsSorted_cons_del`, `List.patIsSorted_app_del` |
| App. A (, ll. 1036–1044) | `PatSplit_sorted`, `PatSplit_A_notempty`, `PatSplit_permutation` | `PatSplitAndSort2.lean`: `List.patSplit_patIsSorted`, `List.patSplit_fst_ne_nil`, `List.patSplit_patPermutation` |
| App. A (, l. 1047) | `PatSort3_is_correct` | `PatSort3.lean`: `List.patSort3_isSortingAlgorithm` |
| Cross-algorithm equivalence & `List ℕ` witnesses | `patSort1 = patSort2 = patSort3`, concrete runs | `PatSort3.lean`: `List.patSort1_eq_patSort2`, `List.patSort2_eq_patSort3`, `List.patSort1_eq_patSort3`, `List.patSort_nat_witness`, `List.patSplit_nat_witness`, `List.selSorted_selRest_nat_witness` |

## Verification Commands

```bash
lake build
lake exe runLinter --no-build
lake exe module-system PaperLib Papers
lake exe axioms --module 'Papers.arxiv_2609_34889'
```
