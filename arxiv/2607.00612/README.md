# Online computation of maximal closed substrings (`arXiv:2607.00612`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete Lean 4 (`v4.36.0`) formalization of Hiroki Shibata, Haruki Umezaki, Takuya Mieno, Yuto Nakashima, and Shunsuke Inenaga, *Online computation of maximal closed substrings* (`arXiv:2607.00612`), covering all 14 numbered theorems, lemmas, propositions, and corollaries in `main.tex` (including Appendices A.1–A.3), together with executable `TimeM`-instrumented algorithms and concrete ground witnesses.

## Source & Attribution

- **Title**: *Online computation of maximal closed substrings*
- **Author(s)**: Hiroki Shibata, Haruki Umezaki, Takuya Mieno, Yuto Nakashima, Shunsuke Inenaga
- **Copyright**: Copyright © 2026 Hiroki Shibata, Haruki Umezaki, Takuya Mieno, Yuto Nakashima, Shunsuke Inenaga (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2607.00612 (`arXiv:2607.00612`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Main Results (1:1 Mapping to `main.tex`)

All declarations live under `namespace Papers.arxiv_2607_00612`.

| Paper item | Source location | Lean declaration(s) | Summary |
| :--- | :--- | :--- | :--- |
| **Lemma 1** (`lem:closed_maximality`) | `main.tex:153-160`, App. A.1 `585-619` | `closed_maximality` (`Strings.lean`) | Left- and right-maximality of a closed substring `T[l..r]` via border-adjacent characters |
| **Theorem 1** (`thm:weiner`) | `main.tex:196-199` | `OnlineSTree.weiner_online_total_time`, `OnlineSTree.weiner_online_total_time_fintype`, `OnlineSTree.weiner_online_step_amortized_fintype` (`WeinerComplexity.lean`) | Online suffix tree (`STree(T)` + superimposed DAWG) in `O(n)` space and `O(n log min{σ, n})` time |
| **Lemma 2** (`lem:lcst_solid_path_lastpos`) | `main.tex:245-270` | `lcst_solid_path_lastpos` (`LCSTSpec.lean`) | Solid path containing explicit node `v` in `LCST(T_i)` ends at leaf `ℓ_j` iff `lastPos_{T_i}(v) = j` |
| **Corollary 1** (`cor:lcst_edge_lastpos`) | `main.tex:274-277` | `lcst_edge_lastpos` (`LCSTSpec.lean`) | Edge `(u, v)` in `LCST(T_i)` is solid iff `lastPos_{T_i}(u) = lastPos_{T_i}(v)` |
| **Lemma 3** (`lem:lcst_Di_lastpos_change`) | `main.tex:282-331` | `lcst_Di_lastpos_change` (`LCSTSpec.lean`) | Exact equality `ℬ_i = { T_i[k..i] | lastPos_{T_{i-1}}(T_i[k..i]) ≠ lastPos_{T_{i-1}}(T_i[k-1..i]) }` |
| **Corollary 2** (`cor:lcst_Di_second_rightmost`) | `main.tex:335-342` | `secondRightmostFromDi_correct`, `secondRightmostFromDi_time_le` (`LCSTSpec.lean`) | `O(|D_i|)` scan of `D_i` computes `lastPos_{T_{i-1}}(T_i[j..i])` for any `j` |
| **Theorem 2** (`thm:lcst_complexity`) | `main.tex:347-351`, App. A.2 `621-661` | `lcst_online_complexity` (`LCSTOnline.lean`) | Online `LCST(T)` in `O(n log n)` total time, `O(n)` space, exact dashed labels and `D_i` tuples (`∑|D_i| = O(n log n)`) |
| **Lemma 4** (`lem:mcsuf_lastpos_characterization`) | `main.tex:360-413` | `mcsuf_lastpos_characterization` (`OnlineMCS.lean`) | Bijection between `ℬ_i` and maximal closed suffixes (MCSufs) of `T_i` |
| **Corollary 3** (`cor:Di_MCSuf_borders_new`) | `main.tex:431-435` | `cor_Di_MCSuf_borders_new` (`OnlineMCS.lean`) | 1-to-1 correspondence between edges `(u, v) ∈ D_i` and MCSufs of `T_i` |
| **Lemma 5** (`lem:online_mcsuf_time`) | `main.tex:439-450` | `online_mcsuf_time` (`OnlineMCS.lean`) | Online computation of all MCSufs after each character append in `O(n log n)` total time and `O(n)` working space |
| **Theorem 3** (`thm:online_mcsset_time`) | `main.tex:459-482` | `online_mcsset_time` (`OnlineMCS.lean`) | Online maintenance of all MCSs in `O(n log n)` total time and `O(n + |MCS|)` working space |
| **Proposition 1** (`prop:online_rmlz`) | `main.tex:504-529` | `online_rmlz_complexity` (`ApplicationsRmLZ.lean`) | Online rightmost LZ77 factorization in `O(n log n)` total time and `O(n)` working space |
| **Proposition 2** (`prop:mrm`) | `main.tex:540-558` | `mrm_complexity`, `mrm_query_time_fintype` (`ApplicationsMRM.lean`) | Online Most Recent Match (MRM) index in `O(n log n)` total update time, `O(n)` space, and `O(m log min{σ, n})` / `O(m log σ)` query time |
| **Theorem 4** (`thm:online_nonoverlapping_rmlz`) | `main.tex:569-572`, App. A.3 `663-717` | `online_nonoverlapping_rmlz_complexity` (`ApplicationsNonOverlappingRmLZ.lean`) | Online non-overlapping rightmost LZ77 factorization in `O(n log n)` total time and `O(n)` working space |

## Module Structure

- **String & Suffix Tree Foundations**: `Strings.lean` (slices, `lastPos`, closed substrings, MCS, MCSuf, Lemma 1, sentinel-embedding lemmas), `AVLMap.lean` (key-value balanced map wrapper over `CslibFrontier.DataStructure.AVLTree.Basic`), `SuffixTreeSpec.lean` (explicit nodes, edges, reversed-suffix-tree / DAWG equivalence).
- **Online Suffix Tree (Weiner's Algorithm)**: `OnlineSuffixTree.lean`, `OnlineSuffixTreeStep.lean`, `OnlineSuffixTreeAttach.lean`, `OnlineSuffixTreeInv.lean`, `WeinerComplexity.lean` (executable `TimeM` Weiner online suffix tree + superimposed DAWG, Theorem 1).
- **Link-Cut Tree & LCST**: `LinkCutTreeBase.lean`, `LinkCutTree.lean`, `LinkCutTreeHelpers.lean`, `LinkCutTreeSplice.lean`, `LinkCutTreeExpose.lean`, `LinkCutTreeAttach.lean`, `LinkCutTreeSplit.lean` (executable `TimeM` Sleator–Tarjan link-cut tree with solid/dashed edge partition, dashed-edge leaf labels, `expose`/`splay`/`attachLeafExposed`/`splitEdgeExposed`, and potential analysis via `CslibFrontier.DataStructure.SplayTree.AccessLemma`); `LCSTSpec.lean` (abstract `LCST`, Lemmas 2–3, Corollaries 1–2); `LCSTOnlineBase.lean`, `LCSTOnline.lean` (executable `LCSTState`, Theorem 2).
- **Online MCS & Applications**: `OnlineMCS.lean` (Lemma 4, Corollary 3, Lemma 5, Theorem 3); `ApplicationsRmLZ.lean` (Proposition 1); `ApplicationsMRM.lean` (Proposition 2); `ApplicationsNonOverlappingRmLZ.lean` (Theorem 4).
- **Witnesses & Entrypoint**: `Witnesses.lean` (ground witnesses for `main.tex:89` `"aabbaba"`, Fig. 2 `main.tex:419` `"$bbaababaaba"`, all 14 main results, and the `"aaaa"` overlapping vs. non-overlapping rmLZ separation), `Papers/arxiv_2607_00612.lean` (barrel export).

## Upstream Reuse

This formalization directly reuses the following upstream libraries:

- **`Cslib.Algorithms.Lean.TimeM`**: `TimeM`, `TimeM.tick`, `TimeM.ret`, `TimeM.time`, and monad laws for explicit, faithful step-cost instrumentation of all online algorithms.
- **`CslibFrontier.Algorithms.Lean.KMP.Basic`**: `IsBorder`, `maxBorderLen`, and border-length theory for closed substrings and Lemma 1.
- **`CslibFrontier.DataStructure.AVLTree.Basic`**: balanced AVL tree operations and logarithmic height bounds backing `AVLMap` for suffix-tree child and DAWG transition tables.
- **`CslibFrontier.DataStructure.SplayTree.Basic` & `CslibFrontier.DataStructure.SplayTree.AccessLemma`**: `BinaryTree`, `Frame`, `plug`, `inOrder`, `splayUp`, `subtreeWeight`, `nodeRank`, `potential`, and `splayUp_splayTime_amortized_le` for the Sleator–Tarjan link-cut tree amortized `O(log n)` analysis.
- **`Mathlib`**: finite sets, lists, logarithms, order theory, and real-number arithmetic (`linarith`/`nlinarith`).

## Formalization Notes

- Every theorem, lemma, proposition, and corollary in `main.tex` (14 items total) is mathematically sound and proved unconditionally under standard Lean axioms.
- For results stated on an arbitrary string `T` without an explicit sentinel assumption (Lemma 5, Theorem 3, Proposition 1, Proposition 2, Theorem 4), the executable algorithms internally prepend a fresh sentinel `⊥ : WithBot α` via `withSentinel T := ⊥ :: T.map WithBot.some`, so the top-level theorem statements apply to arbitrary `T : List α` over any `[LinearOrder α]` with no extra sentinel hypothesis.
- In `OnlineRmLZState.step` (Proposition 1), when the current phrase cannot be extended and a new single-character phrase `f_{k+1} = [c]` begins at position `i`, the algorithm runs `secondRightmostFromDi` a second time at `j = i + 1` (still `O(|D_i|)` total work) so that `f_{k+1}` correctly receives its rightmost prior reference whenever `c` has already occurred in `T[0..i-1]`.
