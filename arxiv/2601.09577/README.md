# Permutation Matching Under Parikh Budgets: Linear-Time Detection, Packing, and Disjoint Selection

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **arXiv:2601.09577v1**, proving all six theorems, three algorithms, and the
all-matches enumeration remark under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`) with zero `sorry`s and zero megatheorem axioms.

## Source & Attribution

- **Title:** *Permutation Matching Under Parikh Budgets: Linear-Time Detection, Packing, and Disjoint Selection*
- **Author(s):** MD Nazmul Alam Shanto, Md. Tanzeem Rahat, Md. Manzurul Hasan
- **Copyright:** Copyright © 2026 MD Nazmul Alam Shanto, Md. Tanzeem Rahat, Md. Manzurul Hasan (retained under CC BY 4.0).
- **Source:** https://arxiv.org/abs/2601.09577v1 (`arXiv:2601.09577v1`)
- **Source Paper License:** Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties:** Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice:** These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

The paper studies three linear-time string problems governed by the Parikh vector (character
frequency multiset) $\mathrm{freq}(P)$ of a pattern $P \in \Sigma^m$ over a text $T \in \Sigma^n$
with alphabet size $\sigma = |\Sigma|$:

1. **Permutation (jumbled/Abelian) matching** (§3, Algorithm 1, Theorems 1–2): sliding-window
   maintenance of the Parikh-difference vector $\Delta_i(c) = \mathrm{freq}(W_i)(c) - \mathrm{freq}(P)(c)$
   and nonzero coordinate counter $nz_i = |\{c \in \Sigma : \Delta_i(c) \ne 0\}|$ in $O(n + \sigma)$
   time and $O(\sigma)$ space (both decision and all-matches enumeration).
2. **Maximum Feasible Substring under Pattern Supply (MFSP)** (§4, Algorithm 2, Theorems 3–4):
   two-pointer sliding-window maintenance of supply-feasible substrings
   ($\mathrm{freq}(S) \preceq \mathrm{freq}(P)$) with an $O(1)$-maintained violation counter
   $viol = |\{c \in \Sigma : \mathrm{cnt}(c) > \mathrm{sup}(c)\}|$ in $O(n + \sigma)$ time and
   $O(\sigma)$ space.
3. **Maximum Non-overlapping Permutation Matching** (§5, Algorithm 3, Theorems 5–6): greedy
   left-to-right equal-length interval packing over the match set $\mathcal{M}$, optimal by an
   exchange argument, running in $O(n)$ time given $\mathcal{M}$ and $O(n + \sigma)$ time (plus
   output size) and $O(\sigma)$ space when streamed end-to-end with Algorithm 1.

Both functional correctness (over abstract alphabets) and machine-level time/space complexity
(on the standard Word RAM model `Cslib.WordRAM` from `CslibFrontier.Computability.WordRAM.*`,
plus `Cslib.Algorithms.Lean.TimeM` for Algorithm 1) are proved end to end.

## Main Results

All declarations live in `namespace Papers.arxiv_2601_09577` and are exported by
`Papers/arxiv_2601_09577.lean`.

| Paper item | Lean declaration(s) | Module |
| :--- | :--- | :--- |
| §2 Preliminaries | `freq`, `window`, `subwordRange`, `subword`, `subwordInt`, `IsFeasible`, `parikhDiff`, `nonzeroCount`, `updateDelta`, `updateNz`, `matchSet`, `matchInterval`, `IsNonOverlapping` | `Prelims.lean` |
| Algorithm 1 | `PermState`, `permMatchDecide`, `permMatchAll`, `permMatchDecideTimed` | `PermMatch.lean` |
| **Theorem 1** | `permMatchDecide_eq_true_iff`, `permMatchDecide_eq_true_iff_perm` | `PermMatch.lean` |
| Remark: enumerating all matches | `mem_permMatchAll_iff`, `permMatchAll_toFinset`, `pairwise_lt_permMatchAll`, `permMatchesCode_exec`, `permMatchesProgram_computesListInTime` | `PermMatch.lean`, `WordRAM/PermMatch.lean` |
| **Theorem 2** | `permMatchCode_exec`, `permMatchProgram_computesInTime`, `permMatch_time_isBigO`, `permMatch_space_isBigO`, `permMatchDecideTimed_time_le` | `WordRAM/PermMatch.lean`, `PermMatch.lean` |
| Algorithm 2 | `MfspState`, `violCountOn`, `violCount`, `mfspRun`, `mfspSubstr` | `MFSP.lean` |
| **Theorem 3** | `mfsp_feasible`, `mfsp_length_eq`, `mfsp_endpoints`, `mfsp_optimal`, `mfsp_optimal_isInfix`, `mfsp_correct` | `MFSP.lean` |
| **Theorem 4** | `mfspCode_exec`, `mfspProgram_computesListInTime_general`, `mfspProgram_computesListInTime`, `mfsp_time_isBigO`, `mfsp_space_isBigO`, `mfsp_left_le_length` | `WordRAM/MFSP.lean`, `MFSP.lean` |
| Algorithm 3 | `greedyScanAux`, `greedyPackingList`, `greedyPacking`, `greedyStreamAux` | `Packing.lean` |
| **Theorem 5** | `greedyScanAux_card_ge`, `greedyPacking_subset_matchSet`, `greedyPacking_nonOverlapping`, `greedyPacking_optimal`, `greedyPacking_isGreatest` | `Packing.lean` |
| **Theorem 6** | `greedyScanCode_exec`, `greedyScanProgram_computesListInTime`, `greedyScan_time_isBigO`, `packingCode_exec`, `packingProgram_computesListInTime`, `packing_time_isBigO`, `packing_space_isBigO` | `WordRAM/Packing.lean` |
| Figures 2–4 non-vacuity witnesses | `fig2_permMatch_witness`, `fig3_mfsp_witness`, `packing_witness` | `Examples.lean` |

## Formalization Notes

A few implicit standing conventions from the paper are stated explicitly in the Lean theorems:

- **Nonempty pattern precondition (`0 < |P|`):** Theorems 5 and 6 (`greedyPacking_optimal`, `greedyPacking_isGreatest`, `greedyScanCode_exec`, and `packingProgram_computesListInTime`) make explicit the paper's implicit assumption `0 < |P|` (together with `|P| ≤ |T|`), which is needed for non-degenerate match intervals $[i, i + m - 1]$ and termination of the greedy jump $i \gets i + m$.
- **Pattern-length convention in Theorem 4:** `mfspCode_exec` and `mfspProgram_computesListInTime_general` prove the unconditional $O(m + n + \sigma)$ Word-RAM time bound ($\le 7\sigma + 9m + 38n + 40$), while `mfspProgram_computesListInTime` and `mfsp_time_isBigO` specialize this to $O(n + \sigma)$ ($\le 47n + 7\sigma + 41$) under the paper's §2 standing convention $|P| \le |T|$, making explicit how computing $\mathrm{sup} = \mathrm{freq}(P)$ from scratch is absorbed into $O(n + \sigma)$.
- **Word-RAM word-size bounds (`Fits`):** The machine-level complexity theorems carry explicit admissibility predicates (`PermFits`, `MfspFits`, `GreedyScanFits`) ensuring that input lengths, memory addresses, and counters fit within $w$-bit Word-RAM machine words.
- **Streaming implementation for Theorem 6's $O(\sigma)$ space bound:** In `WordRAM/Packing.lean`, `greedyScanCode` formalizes the standalone $O(n)$-time greedy scan over a precomputed match array, while `packingCode` streams matches directly from Algorithm 1's sliding window into the greedy selector (`nextAllowed` tracking) without materializing an $O(n)$ match array, achieving $O(n + \sigma)$ time and strictly $\sigma$ words ($O(\sigma)$) of auxiliary working memory outside the output list.

## Upstream Dependencies

- **`Mathlib`**: `List.Perm`, `Finset`, `Function.update`, `Asymptotics.IsBigO`.
- **`Cslib`**: `Cslib.Algorithms.Lean.TimeM` (step-cost monad for `permMatchDecideTimed`).
- **`CslibFrontier`**: `CslibFrontier.Computability.WordRAM.{ListOutput,InputArray,CountingLoop,Notation,SymbolicExec}` (`Cslib.WordRAM.Code`, `Program.ComputesInTime`, `Program.ComputesListInTime`, `ExecWithin.loop_count`, `ExecWithin.loop_potential`, `wram_exec`).
