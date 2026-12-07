# A Comparison of Two Dynamic k-d Trees (`arXiv:2607.22764`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of the data structures, insertion and deletion algorithms,
size invariants, rebalancing properties, and amortized rebuild-work analysis in Russell A. Brown,
*A Comparison of Two Dynamic k-d Trees* (`arXiv:2607.22764`).

## Source & Attribution

- **Title**: *A Comparison of Two Dynamic k-d Trees*
- **Author(s)**: Russell A. Brown
- **Copyright**: Copyright © 2026 Russell A. Brown (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2607.22764 (`arXiv:2607.22764`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

The paper studies the logarithmic *k*-d tree—a dynamic key-to-multiple-values map composed of an
AVL-tree dictionary and a sequence of static *k*-d trees $T_0, T_1, \dots$ whose sizes satisfy the
Overmars–van Leeuwen relaxed power-of-two bounds—and analyzes its insertion, efficient deletion,
optional post-deletion rebalancing, and improved non-full insertion algorithms (Sections 1–2.4).
Sections 2.5–2.6 of `main.tex` report empirical Java execution-time and hardware cache-miss
(`LLC-load-misses`) benchmarks on an Intel i7-14700T processor, which are experimental measurements
and therefore outside formal proof scope.

All mathematical definitions, invariants, algorithmic transformations, height bounds, and amortized
work bounds from Sections 1–2.4 are formalized completely without `sorry`, `admit`, or extra axioms
under namespace `Papers.arxiv_2607_22764` and exported via `Papers/arxiv_2607_22764.lean`.

## Module Structure

| Module | Paper Section(s) | Main Definitions & Verified Theorems |
| --- | --- | --- |
| `Papers.arxiv_2607_22764.SuperKey` | §1 (`main.tex:105-111`), §2.3 (`main.tex:199`) | Cyclic super-key orderings (`superKey`, `superKeyEquiv`, `superKeyLt`, `superKey_add_dim`, `superKey_mod`, `superKey_injective`, `superKey_3d_cyclic_example`); static *k*-d trees on `Mathlib`'s `BinaryTree` (`kdElements`, `KdOrdered`, `kdContains`, `kdSearchVisits_le_height`); balanced median-splitting construction (`buildKdTree`, `kdElements_buildKdTree`, `kdOrdered_buildKdTree`, `numNodes_buildKdTree`, `height_buildKdTree_le`); single-tree insertion/rebalancing (`kdInsert`, `kdRebalance`); depth-preserving deletion (`kdDelete`, `kdElements_kdDelete`, `kdOrdered_kdDelete`, `numNodes_kdDelete_of_mem`, `height_kdDelete_le`). |
| `Papers.arxiv_2607_22764.LogKdTree` | §2 (`main.tex:116-134`, Fig. 1), §2.1 Eq. (1) (`main.tex:138-145`), §2.4 Eq. (8) (`main.tex:212-216`) | `SizeBound` (Eq. 1), `HalfFull`, `NonFullBound` (Eq. 8); `LogKdTree` multimap carrier pairing `Cslib.DataStructure.AVLTree` with the static *k*-d tree array, `kdIndex` pointer map, and per-tuple `Finset β` value sets; `LogKdTree.Valid`, `LogKdTree.Valid.disjoint_trees_of_ne`, `LogKdTree.Valid.lookup_via_avl_iff`, `LogKdTree.Valid.avl_numNodes_eq_totalTuples`, `LogKdTree.Valid.avl_cachedHeight_le_two_mul_log`, sharp active-index bound `LogKdTree.Valid.index_le_log_add_two` (`i ≤ Nat.log 2 n + 2`), and `LogKdTree.Valid.card_nonempty_trees_le`. |
| `Papers.arxiv_2607_22764.Insertion` | §2.1 (`main.tex:135-155`, Eq. 2), §2.4 (`main.tex:205-218`, Eq. 8) | `literalInsertTarget` and compiling counterexamples `literalInsertTarget_violates_sizeBound_all` and `LogKdTree.literalInsert_violates_sizeBound_concrete`; repaired `insertTarget`, `insertTarget_halfFull`, `LogKdTree.insertUnimproved`, `LogKdTree.valid_insertUnimproved`, `LogKdTree.values_insertUnimproved`, `LogKdTree.avl_elements_insertUnimproved`, `LogKdTree.height_rebuilt_insertUnimproved`; improved insertion `LogKdTree.insertImproved`, `LogKdTree.valid_insertImproved`, `LogKdTree.values_insertImproved`, `LogKdTree.avl_elements_insertImproved`, `LogKdTree.height_updated_insertImproved`, `LogKdTree.no_nonFull_implies_all_full`, and `LogKdTree.fallback_is_binary_increment`. |
| `Papers.arxiv_2607_22764.Deletion` | §2.2 (`main.tex:156-195`, Cases 1–4, Eqs. 3–7), §2.3 (`main.tex:196-203`) | Case-by-case size arithmetic (`delete_lt_two_sizeBound`, `delete_case1_eq_pow_sub_two`, `delete_case1_sizeBound`, `delete_case2a_eq_T1less2`, `delete_case2a_eq_T1less1`, `delete_case2b_eq_T1greater`, `delete_case3_eq_T2less2`, `delete_case3_eq_T2less1`, `delete_case4_swap_sizeBound`); `RebalanceMode` (`none`, `allCases`, `cases1And4`); `LogKdTree.delete`, `LogKdTree.valid_delete`, `LogKdTree.values_delete`, `LogKdTree.avl_elements_delete`, redundancy of rebalancing before Cases 2 and 3 (`LogKdTree.delete_allCases_eq_cases1And4`), and height monotonicity in Cases 1 and 4 (`LogKdTree.height_delete_none_case1_le`, `LogKdTree.height_delete_none_case4_le`). |
| `Papers.arxiv_2607_22764.Amortized` | §§2.1–2.2 amortized work & 3D witnesses | Two-part Overmars–van Leeuwen potential (`deletionCredit`, `slotPotential`, `LogKdTree.potential`), `LogKdTree.insertUnimprovedWork`, `LogKdTree.deleteWork`, `LogKdTree.insertUnimproved_amortized_work` (`≤ 4 * K + 1`), `LogKdTree.delete_amortized_work` (`≤ 11`), telescoping mixed-sequence bound `LogKdTree.runWork_amortized_le`, and unconditional non-degenerate 3D witnesses `nonvacuity_3d_multimap_and_operations` and `insertTarget_case_i_sub_one_witness`. |
| `Papers.arxiv_2607_22764` | Umbrella export | Public re-export of all five modules. |

## Upstream Dependencies

This formalization directly builds upon canonical upstream data structures from `Mathlib` and
`CslibFrontier`:

- `Mathlib.Data.Tree.Basic` (`BinaryTree`, `BinaryTree.numNodes`, `BinaryTree.height`)
- `Mathlib.Order.PiLex` (`Lex (Fin k → α)` total linear ordering on *k*-dimensional tuples)
- `CslibFrontier.DataStructure.SearchTree.Basic` (`Cslib.DataStructure.SearchTree.elements`)
- `CslibFrontier.DataStructure.AVLTree.Basic` (`Cslib.DataStructure.AVLTree`, `AVLTree.Valid`,
  `AVLTree.insert`, `AVLTree.Valid.cachedHeight_le_two_mul_log`, `AVLTree.card_elements`)
- `CslibFrontier.DataStructure.AVLTree.Erase` (`AVLTree.erase`, `AVLTree.valid_erase`,
  `AVLTree.elements_erase`)

## Formalization Notes

1. **Off-by-one target-slot threshold in unimproved insertion (`main.tex:151-154`, `arXiv:2607.22764`)**:
   In Section 2.1, Equation (2) (`main.tex:151`) defines $s = \sum_{j=0}^{i-1} |T_j|$ (the sum of
   sizes of the existing static trees prior to appending the newly inserted tuple), while
   `main.tex:154` states: *"If the sum of static tree sizes $s \le 2^{i-1}$, the new static k-d
   tree is $T_{i-1}$. But if $s > 2^{i-1}$, the new static k-d tree is $T_i$."* Because the newly
   built static tree contains $s + 1$ tuples (the $s$ harvested nodes plus the newly inserted
   node), two edge cases arise under the literal test on $s$:
   - When $i = 0$ ($T_0$ is empty), $T_{i-1}$ does not exist and the 1-node tree must be placed in
     $T_0$.
   - For every $i \ge 1$, whenever $s = 2^{i-1}$ (for instance $|T_0| = 1$ and $|T_j| = 2^{j-1}$
     for $1 \le j < i$), the literal test assigns a tree of size $s + 1 = 2^{i-1} + 1$ to
     $T_{i-1}$, exceeding the upper bound $|T_{i-1}| \le 2^{i-1}$ of Equation (1).

   Both phenomena are formally verified in `Papers/arxiv_2607_22764/Insertion.lean` via the
   standard-Lean-axiom counterexample theorems
   `Papers.arxiv_2607_22764.literalInsertTarget_violates_sizeBound_all` (for every $i \ge 1$)
   and `Papers.arxiv_2607_22764.LogKdTree.literalInsert_violates_sizeBound_concrete` (an explicit valid
   3D `LogKdTree` at $i = 2$ with $|T_0| = |T_1| = 1$). The sharp repair is to place the tree in
   $T_0$ when $i = 0$ and otherwise test the rebuilt size $s + 1 \le 2^{i-1}$ (`insertTarget`).
   With this boundary adjustment, `insertTarget_halfFull` and `LogKdTree.valid_insertUnimproved`
   establish that the rebuilt tree is always half-full in its destination slot and satisfies
   Equation (1) universally; the $T_{i-1}$ branch is still genuinely reachable starting at $i = 4$
   (witnessed by `insertTarget_case_i_sub_one_witness` with sizes $[1, 1, 2, 3, 0]$, $s = 7$,
   $s + 1 = 8 \le 2^3$).

2. **Empirical benchmark sections (`main.tex:219-293`)**:
   Sections 2.5 and 2.6 report empirical wall-clock timings and hardware `LLC-load-misses`
   measurements for Java implementations on an Intel i7-14700T workstation, and Section 3 summarizes
   those empirical observations. These experimental measurements are outside formal proof scope;
   all algorithmic definitions, invariants, and structural/height/amortized properties from
   Sections 1–2.4 are formally proved.
