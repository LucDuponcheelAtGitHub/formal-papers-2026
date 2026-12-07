# A Polynomial-Time Algorithm for Recognizing High-Bandwidth Graphs (`arXiv:2602.01755`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Luis M. B. Varona, *"A polynomial-time algorithm for
recognizing high-bandwidth graphs"* (`arXiv:2602.01755`).

## Source & Attribution

- **Title**: *A polynomial-time algorithm for recognizing high-bandwidth graphs*
- **Author(s)**: Luis M. B. Varona
- **Copyright**: Copyright © 2026 Luis M. B. Varona (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2602.01755 (`arXiv:2602.01755v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All mathematical definitions, structural characterizations, lower bounds, exactness theorems, and
Word-RAM time and auxiliary-space complexity bounds in Sections 2–4 (`main.tex:204-483`) are
formalized and proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`). Section 5 (`main.tex:490-640`) reports empirical Julia runtime benchmarks on
randomly generated graphs and is outside the scope of formal proof.

## Modules

| Module | Contents |
| :--- | :--- |
| [Papers/arxiv_2602_01755.lean](Papers/arxiv_2602_01755/) | Public umbrella re-exporting all submodules |
| [Defs.lean](Papers/arxiv_2602_01755/Defs.lean) | Definitions 1–4, Facts 1–2, candidate sets `A_j`, lower bounds `α(G)` and `γ(G)`, `blockedMap`, `IsBlockedArr` |
| [HallCharacterization.lean](Papers/arxiv_2602_01755/HallCharacterization.lean) | Lemma 3.1, Theorem 3.2 (Hall marriage characterization), Corollary 3.3 (backward greedy completion), Proposition 4.1 |
| [LowerBounds.lean](Papers/arxiv_2602_01755/LowerBounds.lean) | Proposition 3.4(i) (`α(G), γ(G) ≤ β(G)`) and Proposition 3.4(iii) (non-dominance via `K_{n,n}` and lollipop `L_{n,n}`) |
| [Algorithm.lean](Papers/arxiv_2602_01755/Algorithm.lean) | Functional specification of Algorithm 1, binary-search counting (`lowerBound` / `lowerBoundQ`), combinatorial counts, witnesses |
| [WordRAMCSR.lean](Papers/arxiv_2602_01755/WordRAMCSR.lean) | CSR graph representation (`CSRGraph`), BFS shortest-path ball lemmas, shared `Fin 32` register conventions |
| [WordRAMAlphaGamma.lean](Papers/arxiv_2602_01755/WordRAMAlphaGamma.lean) | Proposition 3.4(ii) Word-RAM program (`alphaGammaProgram`) in `O(mn)` time and `O(n)` auxiliary space |
| [WordRAMCheckSort.lean](Papers/arxiv_2602_01755/WordRAMCheckSort.lean) | Word-RAM `blockedMap` construction (`fillBMapCode`) and linear-time counting sort (`countingSortCode`) |
| [WordRAMCheck.lean](Papers/arxiv_2602_01755/WordRAMCheck.lean) | Word-RAM binary-search Hall verification (`hallBinarySearchCode`), layout construction (`buildLayoutCode`), and `checkAndBuildCode` |
| [WordRAMAlgorithm.lean](Papers/arxiv_2602_01755/WordRAMAlgorithm.lean) | Full Word-RAM Algorithm 1 (`highBandwidthProgram`) in `O(n ^ (n - k + 1))` time and `O(n)` auxiliary space, with concrete witnesses |

## Paper-to-Lean Correspondence

All declarations live under `namespace Papers.arxiv_2602_01755`.

| Paper item (`main.tex`) | Lean declaration(s) |
| :--- | :--- |
| Definition 1 (`definition:1`, `main.tex:228-230`) | `Layout` |
| Definition 2 (`definition:2`, `main.tex:232-234`) | `layoutBandwidth`, `graphBandwidth`, `graphBandwidth_iso` |
| Fact 1 (`fact:1`, `main.tex:238-240`) | `layoutBandwidth_le_card_sub_one`, `graphBandwidth_le_card_sub_one` |
| Fact 2 (`fact:2`, `main.tex:242-244`) | `componentBandwidth`, `graphBandwidth_eq_iSup_connectedComponents`, `graphBandwidth_eq_sup_connectedComponents` |
| Definition 3 (`definition:3`, `main.tex:248-255`) | `LeftPartialLayout`, `RightPartialLayout`, `Induces`, `Compatible`, `compatible_iff_disjoint_range` |
| Lemma 3.1 (`lemma:3.1`, `main.tex:265-277`) | `layoutBandwidth_le_iff_outer_nonadj` |
| Definition 4 (`definition:4`, `main.tex:281-283`) | `IsFeasiblePair`, `isFeasiblePair_iff_nonadj`, `isFeasiblePair_iff_exists_layout` |
| Theorem 3.2 (`theorem:3.2`, `main.tex:299-320`) | `candidateSet`, `exists_feasible_rightPartialLayout_iff_hall` |
| Corollary 3.3 (`corollary:3.3`, `main.tex:324-330`) | `exists_unused_in_candidateSet`, `isFeasiblePair_of_backward_greedy`, `greedyRightPartialLayout`, `greedyRightPartialLayout_feasible` |
| Proposition 3.4(i) (`proposition:3.4`, `main.tex:334-340`) | `alphaBound`, `gammaBound`, `alphaBound_le_graphBandwidth`, `gammaBound_le_graphBandwidth` |
| Proposition 3.4(ii) (`proposition:3.4`, `main.tex:340, 346`) | `CSRGraph`, `alphaGammaCode`, `alphaGammaProgram`, `alphaGammaCode_execBounded`, `alphaGammaProgram_computesListInTime`, `alphaGammaProgram_isRandFree`, `alphaGammaProgram_not_readsWidth`, `witness_csr_pathGraph_five` |
| Proposition 3.4(iii) (`proposition:3.4`, `main.tex:341, 348-352`) | `alphaBound_completeBipartiteGraph`, `gammaBound_completeBipartiteGraph`, `alphaBound_lt_gammaBound_completeBipartiteGraph`, `lollipopGraph`, `alphaBound_lollipopGraph`, `gammaBound_lollipopGraph`, `gammaBound_lt_alphaBound_lollipopGraph`, `proposition_3_4_non_dominance` |
| Proposition 4.1 (`proposition:4.1`, `main.tex:373-393`) | `blockedMap`, `IsBlockedArr`, `rightPartialLayoutOfBlockedArr`, `rightPartialLayoutOfBlockedArr_feasible`, `layoutOfLeftAndBlockedArr`, `layoutOfLeftAndBlockedArr_bandwidth_le` |
| Algorithm 1 (`algorithm:1`, `main.tex:397-466`) | `blockedVal`, `sortedBlockedArr`, `blockedCountByBinarySearch`, `blockedCountByBinarySearch_eq_card`, `blockedCountByBinarySearch_queries_le`, `highBandwidthRecognition`, `highBandwidthRecognition_sound`, `highBandwidthRecognition_complete`, `highBandwidthRecognition_isSome_iff`, `highBandwidthRecognition_eq_none_iff`, `HBInstance`, `highBandwidthCode`, `highBandwidthProgram`, `highBandwidthCode_execBounded`, `highBandwidthProgram_executesList`, `highBandwidthProgram_isRandFree`, `highBandwidthProgram_not_readsWidth` |
| Subsection 4.1 (`subsection:4.1`, `main.tex:468-483`) | `card_leftPartialLayout`, `card_leftPartialLayout_le_pow`, `card_compatible_rightPartialLayout`, `naive_check_pairs_sum`, `per_left_layout_cost_le`, `total_loop_cost_le`, `alpha_gamma_cost_le_total_loop`, `highBandwidthCode_execBounded` (`400 * n ^ (n - k + 1)` instructions and `7 * n + 3 = O(n)` auxiliary words) |
| Non-degenerate witnesses | `witness_pathGraph_five_affirmative`, `witness_completeGraph_five_negative`, `witness_csr_pathGraph_five`, `witness_hb_pathGraph_five`, `witness_hb_completeGraph_five` |

## Upstream Reuse and Implementation Notes

- **Canonical carriers (`Mathlib` & `CslibFrontier`)**: Graphs use `Mathlib.Combinatorics.SimpleGraph.Basic` (`SimpleGraph V`), graph distances use `SimpleGraph.dist` and `SimpleGraph.edist`, Hall's marriage theorem uses `Finset.all_card_le_biUnion_card_iff_exists_injective`, binary-search correctness and `O(log k)` query-complexity bounds reuse `Cslib.Algorithms.Lean.lowerBound` and `Cslib.Query.lowerBoundQ` (`CslibFrontier.Algorithms.Lean.Query.BinarySearch`), and Word-RAM time and auxiliary-space bounds reuse `Cslib.WordRAM.Code .standard 32`, `ExecBounded`, `ExecutesList`, and `ComputesListInTime` (`CslibFrontier.Computability.WordRAM.*`).
- **0-indexed positions**: Layouts map `V ≃ Fin (Fintype.card V)`, matching the paper's 0-based indexing `{0, ..., n - 1}` (`main.tex:222, 229`), with left partial layout domain `{0, ..., n - k - 2}` (`Fin (n - k - 1)`) and right partial layout domain `{k + 1, ..., n - 1}` (`RightPos n k`).
- **CSR Word-RAM encoding & space certification**: Both `alphaGammaProgram` (Proposition 3.4(ii)) and `highBandwidthProgram` (Algorithm 1) operate on standard compressed sparse row (CSR) encodings (`CSRGraph`, `HBInstance`). Memory usage is certified strictly via `Cslib.WordRAM.ExecBounded`: `alphaGammaCode` accesses only `2 * n + 3 = O(n)` words past the encoded input, and `highBandwidthCode` accesses only `7 * n + 3 = O(n)` words past the encoded input (reusing the `lBase` and `usedBase` arrays across Phase 1 BFS and Phase 2 iterative DFS).
