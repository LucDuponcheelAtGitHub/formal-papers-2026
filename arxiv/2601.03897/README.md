# Implementing Binary Search Trees in GP 2 (Extended Abstract)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *"Implementing Binary Search Trees in GP 2 (Extended Abstract)"* by Ziad Ismaili Alaoui and Detlef Plump (`arXiv:2601.03897`, GCM 2025, DOI `https://doi.org/10.4204/EPTCS.440.2`).

## Source & Attribution

- **Title**: *Implementing Binary Search Trees in GP 2 (Extended Abstract)*
- **Author(s)**: Ziad Ismaili Alaoui, Detlef Plump
- **Copyright**: Copyright © 2026 Ziad Ismaili Alaoui, Detlef Plump (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2601.03897v1 (`arXiv:2601.03897v1`); DOI: https://doi.org/10.4204/EPTCS.440.2
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Verification Summary

Every mathematical definition, abstract BST property, GP 2 operational rule, loop-termination bound, end-to-end correctness theorem, and complexity claim from Sections 2–4 of `arXiv:2601.03897` is formalized and proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`, zero custom axioms, and zero megatheorem dependencies.

- **Abstract BST specification (Section 2)**: built directly on `Mathlib.Data.Tree.Basic` (`BinaryTree`) and `CslibFrontier` (`Cslib.DataStructure.SearchTree`, `Cslib.DataStructure.AVLTree`), proving correctness of LKCLS deletion (`eraseLeftMax`), set-theoretic equivalence with `SearchTree.erase`, `O(log n)` height for height-balanced trees via `AVLTree.Valid.cachedHeight_le_two_mul_log`, exact `Nat.log 2 (n + 1)` height for fully balanced (perfect) trees, and Figure 1's 6-node example (`fig1BST`).
- **GP 2 operational semantics and BST program (Section 3)**: formalizes rooted labelled/marked multigraphs, DPO rule applications (constructive `buildPushout` + `PushoutResult`), big-step operational semantics `Eval`, both mark-separated (`rootedMatchWork`) and total-degree (`totalDegMatchWork`) rooted-matching work models, all 22 literal rules of Figures 2–3 (`literalMainProg`), and the minimal repaired 23-rule program (`repairedMainProg`).
- **End-to-end correctness and Claim 1 (`c:complexity`, `main.tex:347-352`)**: proves universal termination and functional equivalence with `execOps` (`repairedMain_correct`), exact dashed-edge search witnesses (`SearchDashedSpec`), the exact garbage-node reachability characterization (`GraphState.unmarkedReach_from_green_iff`), linear step/work bounds for `Insert`, `Search`, and `Delete` (`claim1_insert_linear`, `claim1_search_linear`, `claim1_delete_linear`, `claim1_isBigO_linear`), direct `≤ n` termination of the literal Figure 2 search loop (`literal_searchLoop_terminates_le_numNodes`), logarithmic bounds on balanced and perfect BSTs (`balanced_*_log_bound`, `balanced_isBigO_log`, `perfect_searchLoop_le_log`, `perfect_delete_log_bound`), and concrete non-vacuity witnesses (`fig1_validInput_and_main_witness`, `case3_all_depths_witness`).
- **Section 4 empirical measurements (Figures 4–5)**: the hardware runtime benchmarks (`main.tex:605-648`) are empirical measurements rather than mathematical theorems and are out of scope for formal proof; the worst-case linear and balanced/perfect logarithmic complexity properties they illustrate are formalized in `Complexity.lean`.

## Formalization Notes

When translating the literal Figure 2–3 GP 2 listings (`main.tex:113-597`, `arXiv:2601.03897`) into exact GP 2 operational semantics, four small presentation discrepancies appear relative to the intended behaviour described in Sections 2–3 (and relative to the companion GP 2 repository implementation). Each discrepancy is witnessed by a compiling counterexample theorem in `Discrepancies.lean` under standard Lean axioms, and repaired minimally in `repairedMainProg` while keeping all six Case 3 swap rules (`swap1`–`swap6`), `go_right1`, `go_left1`, `go_left2`, `go_right2`, `match`, `add_leaf`, `save_node`, `insert`, `search`, `delete`, and `next_op` completely unchanged:

1. **`delete_midl` RHS label (`main.tex:384`, `arXiv:2601.03897`)**: in the literal Figure 3 diagram of `delete_midl(x,y,z:list)`, interface node `3` on the right-hand side carries label `{y}` instead of `{z}`, which overwrites the surviving child's key with the deleted parent's key. Witnessed by `Papers.arxiv_2601_03897.literal_deleteMidl_overwrites_child_key`; repaired in `ruleDeleteMidl` by keeping label `z` on node `3`.
2. **Missing key-match check in `Delete` (`main.tex:120-121, 360-390`, `arXiv:2601.03897`)**: literal `Delete` proceeds from `{go_right1, go_left1}!` directly to `Case1`/`Case2`/`Case3` without checking that the reached grey node holds the requested key. When deleting a key absent from the BST, `delete_leaf` or `delete_midl` disconnects the dead-end vertex instead. Witnessed by `Papers.arxiv_2601_03897.literal_delete_removes_nonexistent_key`; repaired in `repairedDeleteProg` by guarding `Case1`/`Case2`/`Case3` with `if match`.
3. **Unrooting the grey BST cursor (`main.tex:117-126, 252, 366, 383`, `arXiv:2601.03897`)**: literal `Search`, `delete_leaf`, `delete_midl`, and duplicate-key `Insert` leave a grey node rooted when an operation completes. Because GP 2 root nodes persist across procedure calls, a subsequent `Insert` can match its `add_leaf` or search rules at the stale (or disconnected garbage) root rather than at the top of the BST. Witnessed by `Papers.arxiv_2601_03897.literal_search_leaves_root_corrupts_next_insert`; repaired by unrooting node `2` in `ruleDeleteLeaf`/`ruleDeleteMidl` and invoking `ruleUnrootGrey` at the end of `Search`, duplicate-key `Insert`, and absent-key `Delete`.
4. **`break` inside procedures (`main.tex:113-120`, `arXiv:2601.03897`)**: literal `Insert`, `Search`, and `Delete` use `break` to exit early on duplicate-key insertion or an empty tree. Under standard GP 2 semantics, `break` exits the innermost enclosing `!` loop (`Main`'s instruction loop), terminating the entire program before subsequent instructions are processed. Witnessed by `Papers.arxiv_2601_03897.literal_break_aborts_main_loop`; repaired by using `try root then ...` and `ruleUnrootGrey` rather than `break`.

Additional modeling remarks:

- **Rooted green dummy node (`main.tex:190-225`)**: keeping the green dummy node rooted in `ruleMakeRoot`, `ruleRoot`, and `ruleAddRoot` ensures every left-hand-side component of all 23 rules contains a root (`|roots| ≤ 4`, `maxCoreDeg ≤ 4`), matching the Bak–Plump constant-time rooted-matching hypothesis underlying Claim 1 (`main.tex:347-352`).
- **Dashed search edges and degree bounds (`main.tex:252-264`)**: repeated searches for the same key add multiple incoming dashed edges to that BST vertex. Accordingly, we prove unconditional `O(n)` bounds under mark-separated `rootedMatchWork` (which traverses unmarked/red adjacency lists of degree `≤ 4`) alongside the parameterized total-degree bound `claim1_totalDeg_per_rule_bound` (`totalDegMatchWork G r ≤ totalDegWorkConst D` when each vertex has at most `D` incident dashed edges).
- **Fully balanced (perfect) tree vertex visits (`main.tex:609`)**: Section 4 remarks that operations on a balanced tree visit "at most $\log n$ vertices"; precisely, a perfect binary tree of height $h \ge 1$ has $n = 2^h - 1$ nodes and a root-to-leaf path visits up to $h = \lfloor \log_2(n + 1) \rfloor = \lfloor \log_2 n \rfloor + 1$ vertices (`height_eq_log_of_isPerfect`, `perfect_searchLoop_le_log`).

## Source-to-Lean Correspondence

| Paper Item (`main.tex`) | Lean Declaration(s) in `Papers.arxiv_2601_03897` | Module |
| :--- | :--- | :--- |
| Section 2 BST invariant, Figure 1 (`main.tex:58-87`) | `Cslib.DataStructure.SearchTree.Ordered`, `fig1BST`, `fig1BST_ordered`, `fig1BST_eq_execOps` | `BSTSpec.lean` |
| Section 2 LKCLS deletion (`main.tex:82-86`) | `splitMax`, `eraseLeftMax`, `ordered_eraseLeftMax`, `elements_eraseLeftMax_eq_erase` | `BSTSpec.lean` |
| Section 2 balanced tree $O(\log n)$ height (`main.tex:87`) | `IsBalanced`, `height_le_two_mul_log_of_isBalanced` | `BSTSpec.lean` |
| Section 3 input specification & garbage nodes (`main.tex:93-112`) | `InstListSpec`, `IsValidInput`, `GraphState`, `GraphState.unmarkedReach_from_green_iff` | `Invariant.lean` |
| Figures 2–3 literal GP 2 rules & program (`main.tex:113-597`) | `literalMainProg`, `ruleDeleteLeafLiteral`, `ruleDeleteMidlLiteral`, `ruleSwap1`–`ruleSwap6` | `Program.lean` |
| Literal Figure 2–3 discrepancy witnesses (`main.tex:113-391`) | `literal_deleteMidl_overwrites_child_key`, `literal_delete_removes_nonexistent_key`, `literal_search_leaves_root_corrupts_next_insert`, `literal_break_aborts_main_loop` | `Discrepancies.lean` |
| Repaired GP 2 program & rule bounds (`main.tex:113-597`) | `repairedMainProg`, `wellFormed_repairedRules`, `sizeBounds_repairedRules` | `Program.lean` |
| Per-rule correctness & applicability (23 rules) | `ruleMakeRoot_step`, `ruleRoot_spec`, `ruleAddRoot_spec`, `ruleMatch_spec`, `ruleGoRight1_spec`, `ruleGoLeft1_spec`, `ruleAddLeaf_spec`, `ruleSaveNode_spec`, `ruleGoLeft2_spec`, `ruleGoRight2_spec`, `ruleDeleteLeaf_spec`, `ruleDeleteMidl_spec`, `ruleSwap1_step`–`ruleSwap6_step`, `ruleSwap1234_applicable`, `ruleSwap56_applicable` | `RuleSteps.lean`, `SearchSteps.lean`, `DeleteSteps.lean`, `SwapSteps.lean`, `SwapApplicable.lean` |
| Loop & procedure correctness (`main.tex:337-344`) | `eval_searchLoop`, `eval_goRight2Loop`, `repairedInsert_correct`, `repairedSearch_correct`, `repairedDelete_correct`, `repairedMain_correct` | `LoopSteps.lean`, `Correctness.lean` |
| Claim 1 (`c:complexity`, `main.tex:347-352`) | `claim1_insert_linear`, `claim1_search_linear`, `claim1_delete_linear`, `claim1_isBigO_linear`, `claim1_totalDeg_per_rule_bound`, `literal_searchLoop_terminates_le_numNodes` | `Complexity.lean` |
| Section 2 & 4 balanced / perfect $O(\log n)$ bounds (`main.tex:87, 609`) | `balanced_insert_log_bound`, `balanced_search_log_bound`, `balanced_delete_log_bound`, `balanced_isBigO_log`, `perfect_searchLoop_le_log`, `perfect_delete_log_bound` | `Complexity.lean` |
| Concrete non-vacuity witnesses (`main.tex:58-75, 410-596`) | `isValidInput_mkValidInputGraph`, `fig1_validInput_and_main_witness`, `case3_all_depths_witness` | `Complexity.lean` |

## Upstream Libraries Reused

- `Mathlib.Data.Tree.Basic` (`BinaryTree`, `BinaryTree.height`, `BinaryTree.numNodes`, `BinaryTree.map`)
- `Mathlib.Analysis.Asymptotics.Defs` (`Asymptotics.IsBigO`) and `Mathlib.Analysis.SpecialFunctions.Log.Basic` (`Real.log`)
- `CslibFrontier.DataStructure.SearchTree.{Basic,Cost,Erase}` (`Cslib.DataStructure.SearchTree.{Ordered,elements,contains,insert,erase}`)
- `CslibFrontier.DataStructure.AVLTree.Basic` (`Cslib.DataStructure.AVLTree`, `AVLTree.Valid.cachedHeight_le_two_mul_log`)
